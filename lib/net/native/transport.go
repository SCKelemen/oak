// The native HTTP/2 and gRPC transport for Oak. A request's handler owns
// its stream and ResponseWriter until Oak finishes it or the peer leaves.
package main

import (
	"context"
	"crypto/tls"
	"errors"
	"io"
	"mime"
	"net"
	"net/http"
	"strings"
	"sync"
	"sync/atomic"
	"time"

	"github.com/quic-go/quic-go/http3"

	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/credentials"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/grpc/status"
)

const messageLimit = 4 << 20

// Oak supplies serialized protobuf. grpc-go owns the envelope and trailers.
type wireCodec struct{}

func (wireCodec) Name() string                  { return "proto" }
func (wireCodec) Marshal(v any) ([]byte, error) { return *v.(*[]byte), nil }
func (wireCodec) Unmarshal(data []byte, v any) error {
	*v.(*[]byte) = append([]byte(nil), data...)
	return nil
}

var invalid = status.Error(codes.InvalidArgument, "invalid argument")
var expired = status.Error(codes.FailedPrecondition, "closed or invalid handle")
var tooLarge = status.Error(codes.ResourceExhausted, "message exceeds buffer or transport limit")

func wireCode(err error) int64 {
	if err == nil {
		return 0
	}
	if errors.Is(err, io.EOF) {
		return -17
	}
	if errors.Is(err, context.Canceled) || errors.Is(err, context.DeadlineExceeded) {
		return -int64(status.FromContextError(err).Code())
	}
	code := status.Code(err)
	if code == codes.OK || code > codes.Unauthenticated {
		// Canonical gRPC status codes are 0..16; -17 is reserved for io.EOF.
		code = codes.Unknown
	}
	return -int64(code)
}

// Integer handles keep Go pointers out of Oak. IDs are never recycled.
var nextID atomic.Int64

type handles[T any] struct{ items sync.Map }

func (h *handles[T]) add(value T) int64 {
	id := nextID.Add(1)
	h.items.Store(id, value)
	return id
}
func (h *handles[T]) get(id int64) (T, bool) {
	v, ok := h.items.Load(id)
	if ok {
		return v.(T), true
	}
	var zero T
	return zero, false
}
func (h *handles[T]) take(id int64) (T, bool) {
	v, ok := h.items.LoadAndDelete(id)
	if ok {
		return v.(T), true
	}
	var zero T
	return zero, false
}
func (h *handles[T]) remove(id int64) { h.items.Delete(id) }

type listener struct {
	ln       net.Listener
	web      *http.Server
	rpc      *grpc.Server
	h3       *http3.Server
	packet   net.PacketConn
	stopOnce sync.Once
	incoming chan int64
	done     chan struct{}
}
type operation struct {
	run       func() error
	terminal  bool
	status    error
	bodyChunk []byte
}
type operationResult struct {
	n   int
	err error
}

type request struct {
	ctx          context.Context
	path, method string
	stream       interface {
		RecvMsg(any) error
		SendMsg(any) error
	}
	http    *http.Request
	bodyErr error // accessed by the dispatch loop
	writer  http.ResponseWriter
	ops     chan operation
	ack     chan operationResult
	done    chan struct{}
}

var servers handles[*listener]
var requests handles[*request]
var channels handles[*grpc.ClientConn]

func newListener(ln net.Listener) *listener {
	s := &listener{ln: ln, incoming: make(chan int64), done: make(chan struct{})}
	s.rpc = grpc.NewServer(grpc.MaxRecvMsgSize(messageLimit), grpc.MaxSendMsgSize(messageLimit),
		grpc.ForceServerCodec(wireCodec{}), grpc.UnknownServiceHandler(func(_ any, stream grpc.ServerStream) error {
			path, _ := grpc.MethodFromServerStream(stream)
			return s.dispatch(&request{ctx: stream.Context(), path: path, stream: stream})
		}))
	protocols := new(http.Protocols)
	protocols.SetHTTP1(true)
	protocols.SetHTTP2(true)
	protocols.SetUnencryptedHTTP2(true)
	s.web = &http.Server{Handler: s, Protocols: protocols, ReadHeaderTimeout: 10 * time.Second, IdleTimeout: 2 * time.Minute}
	return s
}
func (s *listener) ServeHTTP(w http.ResponseWriter, r *http.Request) {
	if s.h3 != nil && r.ProtoMajor != 3 {
		_ = s.h3.SetQUICHeaders(w.Header())
	}
	media, _, _ := mime.ParseMediaType(r.Header.Get("Content-Type"))
	if media == "application/grpc" || strings.HasPrefix(media, "application/grpc+") {
		if media != "application/grpc" && media != "application/grpc+proto" {
			http.Error(w, "unsupported gRPC codec", http.StatusUnsupportedMediaType)
			return
		}
		s.rpc.ServeHTTP(w, r)
		return
	}
	if err := s.dispatch(&request{ctx: r.Context(), path: r.URL.Path, method: r.Method, http: r, writer: w}); err != nil {
		http.Error(w, "server unavailable", http.StatusServiceUnavailable)
	}
}
func (s *listener) dispatch(r *request) error {
	r.ops = make(chan operation)
	r.ack = make(chan operationResult)
	r.done = make(chan struct{})
	id := requests.add(r)
	defer requests.remove(id)
	defer close(r.done)
	select {
	case s.incoming <- id:
	case <-r.ctx.Done():
		return status.FromContextError(r.ctx.Err()).Err()
	case <-s.done:
		return status.Error(codes.Unavailable, "server stopped")
	}
	for {
		select {
		case <-s.done:
			return status.Error(codes.Unavailable, "server stopped")
		case <-r.ctx.Done():
			return status.FromContextError(r.ctx.Err()).Err()
		case op := <-r.ops:
			var result operationResult
			if op.bodyChunk != nil {
				result.n, result.err = readHTTPChunk(r.http.Body, op.bodyChunk, &r.bodyErr)
			} else {
				result.err = op.run()
			}
			// Both channels are unbuffered. Only the sender of this operation
			// can receive its result before dispatch accepts another operation.
			r.ack <- result
			if op.terminal {
				if result.err != nil {
					return result.err
				}
				return op.status
			}
		}
	}
}
func (r *request) apply(run func() error, terminal bool, final error) error {
	return r.perform(operation{run: run, terminal: terminal, status: final}).err
}
func (r *request) perform(op operation) operationResult {
	select {
	case r.ops <- op:
		return <-r.ack
	case <-r.ctx.Done():
		return operationResult{err: status.FromContextError(r.ctx.Err()).Err()}
	case <-r.done:
		return operationResult{err: expired}
	}
}
func (s *listener) accept() (int64, error) {
	select {
	case id := <-s.incoming:
		return id, nil
	case <-s.done:
		return 0, status.Error(codes.Unavailable, "server closed")
	}
}
func startServer(address, cert, key string, withHTTP3 bool) (*listener, error) {
	if (cert == "") != (key == "") || (withHTTP3 && cert == "") {
		return nil, invalid
	}
	var conf *tls.Config
	var err error
	if cert != "" {
		conf, err = serverTLS(cert, key, "")
		if err != nil {
			return nil, err
		}
	}
	ln, err := net.Listen("tcp", address)
	if err != nil {
		return nil, status.Error(codes.Unavailable, err.Error())
	}
	s := newListener(ln)
	s.web.TLSConfig = conf
	if withHTTP3 {
		// Resolve the TCP address first so port zero selects the same UDP port.
		packet, err := net.ListenPacket("udp", ln.Addr().String())
		if err != nil {
			s.close()
			return nil, status.Error(codes.Unavailable, err.Error())
		}
		s.packet = packet
		s.h3 = &http3.Server{TLSConfig: s.web.TLSConfig.Clone(), Handler: s, IdleTimeout: 2 * time.Minute}
		go func() { _ = s.h3.Serve(packet); s.close() }()
	}
	go func() {
		defer s.close()
		if cert != "" {
			_ = s.web.ServeTLS(ln, "", "")
		} else {
			_ = s.web.Serve(ln)
		}
	}()
	return s, nil
}
func (s *listener) close() {
	s.stopOnce.Do(func() {
		close(s.done)
		_ = s.web.Close()
		_ = s.ln.Close()
		if s.h3 != nil {
			_ = s.h3.Close()
			_ = s.packet.Close()
		}
		s.rpc.Stop()
	})
}

func connect(target string, secure bool, roots string) (*grpc.ClientConn, error) {
	if target == "" {
		return nil, invalid
	}
	var cred credentials.TransportCredentials = insecure.NewCredentials()
	if secure {
		conf, err := clientTLS(0, roots)
		if err != nil {
			return nil, err
		}
		cred = credentials.NewTLS(conf)
	}
	return grpc.NewClient(target, grpc.WithTransportCredentials(cred),
		grpc.WithDefaultCallOptions(grpc.ForceCodec(wireCodec{}), grpc.MaxCallRecvMsgSize(messageLimit), grpc.MaxCallSendMsgSize(messageLimit)))
}
func deadline(ms uint32) (context.Context, context.CancelFunc) {
	return context.WithTimeout(context.Background(), time.Duration(ms)*time.Millisecond)
}

type clientStream struct {
	grpc.ClientStream
	cancel context.CancelFunc
}

var streams handles[*clientStream]

func validMethod(path string) bool {
	service, method, ok := strings.Cut(strings.TrimPrefix(path, "/"), "/")
	return strings.HasPrefix(path, "/") && ok && service != "" && method != "" && !strings.Contains(method, "/")
}
func readMessage(stream interface{ RecvMsg(any) error }, into []byte, unary bool) (int, error) {
	var msg []byte
	if err := stream.RecvMsg(&msg); err != nil {
		if unary && err == io.EOF {
			return 0, status.Error(codes.InvalidArgument, "missing unary request")
		}
		return 0, err
	}
	if len(msg) > len(into) {
		return 0, tooLarge
	}
	if unary {
		var extra []byte
		switch err := stream.RecvMsg(&extra); err {
		case io.EOF:
		case nil:
			return 0, status.Error(codes.InvalidArgument, "multiple unary requests")
		default:
			return 0, err
		}
	}
	return copy(into, msg), nil
}
func main() {}
