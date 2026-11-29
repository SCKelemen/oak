// In-process requests for Oak application tests. The same dispatcher and
// handler operations serve both live requests and these recordings.
package main

import (
	"bytes"
	"context"
	"io"
	"net/http"
	"net/http/httptest"
	"net/url"
	"strings"
	"sync"

	"golang.org/x/net/http/httpguts"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/status"
)

type messageTape struct{ input, output [][]byte }

func (t *messageTape) RecvMsg(dst any) error {
	if len(t.input) == 0 {
		return io.EOF
	}
	*dst.(*[]byte) = t.input[0]
	t.input = t.input[1:]
	return nil
}
func (t *messageTape) SendMsg(src any) error {
	t.output = append(t.output, bytes.Clone(*src.(*[]byte)))
	return nil
}

type recording struct {
	mu     sync.Mutex
	req    *request
	cancel context.CancelFunc
	http   *httptest.ResponseRecorder
	rpc    *messageTape
	// done is nil before the call, open during dispatch, and closed after
	// the final status and all response bytes have been written.
	done chan struct{}
	err  error
}

var recordings handles[*recording]

func recordHTTP(method, target string, body []byte) (*recording, error) {
	if method == "" || !strings.HasPrefix(target, "/") {
		return nil, invalid
	}
	u, err := url.ParseRequestURI(target)
	if err != nil {
		return nil, invalid
	}
	req, err := http.NewRequest(method, "", bytes.NewReader(bytes.Clone(body)))
	if err != nil {
		return nil, invalid
	}
	req.URL = u
	req.RequestURI = target
	ctx, cancel := context.WithCancel(context.Background())
	w := httptest.NewRecorder()
	return &recording{req: &request{ctx: ctx, method: method, path: u.Path, http: req.WithContext(ctx), writer: w}, cancel: cancel, http: w}, nil
}
func recordRPC(method string) (*recording, error) {
	if !validMethod(method) {
		return nil, invalid
	}
	ctx, cancel := context.WithCancel(context.Background())
	tape := new(messageTape)
	return &recording{req: &request{ctx: ctx, path: method, stream: tape}, cancel: cancel, rpc: tape}, nil
}
func (f *recording) enqueue(data []byte) error {
	f.mu.Lock()
	defer f.mu.Unlock()
	if f.rpc == nil || f.done != nil || f.req.ctx.Err() != nil {
		return expired
	}
	if len(data) > messageLimit {
		return tooLarge
	}
	f.rpc.input = append(f.rpc.input, bytes.Clone(data))
	return nil
}
func (f *recording) setHeader(k, v string) error {
	f.mu.Lock()
	defer f.mu.Unlock()
	if f.http == nil || f.done != nil || f.req.ctx.Err() != nil {
		return expired
	}
	if !httpguts.ValidHeaderFieldName(k) || !httpguts.ValidHeaderFieldValue(v) {
		return invalid
	}
	if strings.EqualFold(k, "host") {
		f.req.http.Host = v
	} else {
		f.req.http.Header.Set(k, v)
	}
	return nil
}
func (f *recording) begin() (int64, error) {
	f.mu.Lock()
	defer f.mu.Unlock()
	if f.done != nil || f.req.ctx.Err() != nil {
		return 0, expired
	}
	s := &listener{incoming: make(chan int64)}
	f.done = make(chan struct{})
	go func() {
		f.err = s.dispatch(f.req)
		close(f.done)
	}()
	return <-s.incoming, nil
}
func (f *recording) close() {
	f.mu.Lock()
	defer f.mu.Unlock()
	f.cancel()
	if f.done != nil {
		<-f.done
	}
}
func (f *recording) completed() bool {
	select {
	case <-f.done:
		return true
	default:
		return false
	}
}

type responseMode uint32

const (
	httpBody responseMode = iota
	unaryReply
	streamMessage
)

func (f *recording) response(dst []byte, mode responseMode) (int, error) {
	f.mu.Lock()
	defer f.mu.Unlock()
	if !f.completed() {
		return 0, expired
	}
	if f.http != nil {
		if mode != httpBody {
			return 0, expired
		}
		if f.http.Body.Len() > len(dst) {
			return 0, tooLarge
		}
		return copy(dst, f.http.Body.Bytes()), nil
	}
	if mode != streamMessage && mode != unaryReply {
		return 0, expired
	}
	if mode == unaryReply {
		if f.err != nil {
			return 0, f.err
		}
		if len(f.rpc.output) != 1 {
			return 0, status.Error(codes.Internal, "expected one unary reply")
		}
	}
	if len(f.rpc.output) == 0 {
		if f.err != nil {
			return 0, f.err
		}
		return 0, io.EOF
	}
	body := f.rpc.output[0]
	f.rpc.output = f.rpc.output[1:]
	if len(body) > len(dst) {
		return 0, tooLarge
	}
	return copy(dst, body), nil
}
