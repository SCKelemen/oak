package main

/*
#include <stdint.h>
#include <stddef.h>
*/
import "C"

import (
	"golang.org/x/net/http/httpguts"
	"io"
	"math"
	"net"
	"net/http"
	"strings"
	"unsafe"

	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/status"
)

// Oak's c.span_of / c.span_mut_of pair guarantees the bounds for the
// duration of the call. A gRPC send can outlive the call, so it takes a copy.
func checkedBytesAt(p unsafe.Pointer, n C.size_t) ([]byte, bool) {
	if n == 0 {
		return nil, true
	}
	if p == nil || uint64(n) > uint64(math.MaxInt) {
		return nil, false
	}
	return unsafe.Slice((*byte)(p), int(n)), true
}

func checkedTextAt(p unsafe.Pointer, n C.size_t) (string, bool) {
	b, ok := checkedBytesAt(p, n)
	if !ok {
		return "", false
	}
	return string(b), true
}

func bytesAt(p unsafe.Pointer, n C.size_t) []byte {
	b, _ := checkedBytesAt(p, n)
	return b
}

func textAt(p unsafe.Pointer, n C.size_t) string {
	s, _ := checkedTextAt(p, n)
	return s
}

func result(n int64, err error) C.int64_t {
	if err != nil {
		return C.int64_t(wireCode(err))
	}
	return C.int64_t(n)
}

//export oak_rpc_listen
func oak_rpc_listen(a unsafe.Pointer, an C.size_t, c unsafe.Pointer, cn C.size_t, k unsafe.Pointer, kn C.size_t, h3 C.uint32_t) C.int64_t {
	addr, ok1 := checkedTextAt(a, an)
	cert, ok2 := checkedTextAt(c, cn)
	key, ok3 := checkedTextAt(k, kn)
	if !ok1 || !ok2 || !ok3 {
		return result(0, invalid)
	}
	s, err := startServer(addr, cert, key, h3 != 0)
	if err != nil {
		return result(0, err)
	}
	return result(servers.add(s), nil)
}

//export oak_rpc_port
func oak_rpc_port(id C.int64_t) C.int64_t {
	s, ok := servers.get(int64(id))
	if !ok {
		return result(0, expired)
	}
	return result(int64(s.ln.Addr().(*net.TCPAddr).Port), nil)
}

//export oak_rpc_accept
func oak_rpc_accept(id C.int64_t) C.int64_t {
	s, ok := servers.get(int64(id))
	if !ok {
		return result(0, expired)
	}
	return result(s.accept())
}

//export oak_rpc_stop
func oak_rpc_stop(id C.int64_t) {
	if s, ok := servers.take(int64(id)); ok {
		s.close()
	}
}

//export oak_rpc_match
func oak_rpc_match(id C.int64_t, m unsafe.Pointer, mn C.size_t, p unsafe.Pointer, pn C.size_t) C.int64_t {
	method, ok1 := checkedTextAt(m, mn)
	path, ok2 := checkedTextAt(p, pn)
	if !ok1 || !ok2 {
		return 0
	}
	r, ok := requests.get(int64(id))
	if ok && r.method == method && r.path == path {
		return 1
	}
	return 0
}

//export oak_rpc_is_grpc
func oak_rpc_is_grpc(id C.int64_t) C.int64_t {
	if r, ok := requests.get(int64(id)); ok && r.stream != nil {
		return 1
	}
	return 0
}

//export oak_rpc_http_body
func oak_rpc_http_body(id C.int64_t, out unsafe.Pointer, n C.size_t) C.int64_t {
	dst, ok := checkedBytesAt(out, n)
	if !ok {
		return result(0, invalid)
	}
	r, ok := requests.get(int64(id))
	if !ok || r.http == nil {
		return result(0, expired)
	}
	var count int
	err := r.apply(func() error {
		if r.bodyErr != nil {
			if r.bodyErr == io.EOF {
				return nil
			}
			return networkError(r.bodyErr)
		}
		var readErr error
		count, readErr = readBoundedHTTPBody(r.http.Body, dst)
		return readErr
	}, false, nil)
	return result(int64(count), err)
}

//export oak_http_read_body_chunk
func oak_http_read_body_chunk(id C.int64_t, out unsafe.Pointer, n C.size_t) C.int64_t {
	r, ok := requests.get(int64(id))
	if !ok || r.http == nil {
		return result(0, expired)
	}
	dst, ok := checkedBytesAt(out, n)
	if !ok || n == 0 {
		return result(0, invalid)
	}
	read := r.perform(operation{bodyChunk: dst})
	return result(int64(read.n), read.err)
}

//export oak_rpc_http_reply
func oak_rpc_http_reply(id C.int64_t, code C.uint32_t, ct unsafe.Pointer, cn C.size_t, p unsafe.Pointer, n C.size_t) C.int64_t {
	media, ok1 := checkedTextAt(ct, cn)
	body, ok2 := checkedBytesAt(p, n)
	if !ok1 || !ok2 {
		return result(0, invalid)
	}
	r, ok := requests.get(int64(id))
	if !ok || r.http == nil {
		return result(0, expired)
	}
	return result(0, r.respond(int(code), media, body))
}

//export oak_rpc_connect
func oak_rpc_connect(p unsafe.Pointer, n C.size_t, secure C.uint32_t, roots unsafe.Pointer, rn C.size_t) C.int64_t {
	addr, ok1 := checkedTextAt(p, n)
	rootPath, ok2 := checkedTextAt(roots, rn)
	if !ok1 || !ok2 {
		return result(0, invalid)
	}
	conn, err := connect(addr, secure != 0, rootPath)
	if err != nil {
		return result(0, err)
	}
	return result(channels.add(conn), nil)
}

//export oak_rpc_disconnect
func oak_rpc_disconnect(id C.int64_t) {
	if conn, ok := channels.take(int64(id)); ok {
		_ = conn.Close()
	}
}

//export oak_rpc_unary
func oak_rpc_unary(id C.int64_t, m unsafe.Pointer, mn C.size_t, p unsafe.Pointer, n C.size_t, out unsafe.Pointer, cap C.size_t, ms C.uint32_t) C.int64_t {
	conn, ok := channels.get(int64(id))
	if !ok {
		return result(0, expired)
	}
	path, ok1 := checkedTextAt(m, mn)
	in, ok2 := checkedBytesAt(p, n)
	dst, ok3 := checkedBytesAt(out, cap)
	if !ok1 || !ok2 || !ok3 || !validMethod(path) {
		return result(0, invalid)
	}
	if n > messageLimit {
		return result(0, tooLarge)
	}
	ctx, cancel := deadline(uint32(ms))
	defer cancel()
	body := append([]byte(nil), in...)
	var reply []byte
	err := conn.Invoke(ctx, path, &body, &reply)
	if err != nil {
		return result(0, err)
	}
	if len(reply) > len(dst) {
		return result(0, tooLarge)
	}
	return result(int64(copy(dst, reply)), nil)
}

//export oak_rpc_open_stream
func oak_rpc_open_stream(id C.int64_t, m unsafe.Pointer, mn C.size_t, ms C.uint32_t) C.int64_t {
	conn, ok := channels.get(int64(id))
	if !ok {
		return result(0, expired)
	}
	path, ok := checkedTextAt(m, mn)
	if !ok || !validMethod(path) {
		return result(0, invalid)
	}
	ctx, cancel := deadline(uint32(ms))
	stream, err := conn.NewStream(ctx, &grpc.StreamDesc{ClientStreams: true, ServerStreams: true}, path)
	if err != nil {
		cancel()
		return result(0, err)
	}
	return result(streams.add(&clientStream{stream, cancel}), nil)
}

//export oak_rpc_half_close
func oak_rpc_half_close(id C.int64_t) C.int64_t {
	stream, ok := streams.get(int64(id))
	if !ok {
		return result(0, expired)
	}
	return result(0, stream.CloseSend())
}

//export oak_rpc_release
func oak_rpc_release(id C.int64_t) {
	if stream, ok := streams.take(int64(id)); ok {
		stream.cancel()
	}
}

//export oak_rpc_recv
func oak_rpc_recv(id C.int64_t, out unsafe.Pointer, n C.size_t, unary C.uint32_t) C.int64_t {
	dst, ok := checkedBytesAt(out, n)
	if !ok {
		return result(0, invalid)
	}
	var count int
	var err error
	if r, ok := requests.get(int64(id)); ok && r.stream != nil {
		err = r.apply(func() error {
			var readErr error
			count, readErr = readMessage(r.stream, dst, unary != 0)
			return readErr
		}, false, nil)
	} else if s, ok := streams.get(int64(id)); ok {
		count, err = readMessage(s, dst, false)
	} else {
		err = expired
	}
	return result(int64(count), err)
}

//export oak_rpc_send
func oak_rpc_send(id C.int64_t, p unsafe.Pointer, n C.size_t) C.int64_t {
	if n > messageLimit {
		return result(0, tooLarge)
	}
	in, ok := checkedBytesAt(p, n)
	if !ok {
		return result(0, invalid)
	}
	data := append([]byte(nil), in...)
	if r, ok := requests.get(int64(id)); ok && r.stream != nil {
		return result(0, r.apply(func() error { return r.stream.SendMsg(&data) }, false, nil))
	}
	if s, ok := streams.get(int64(id)); ok {
		return result(0, s.SendMsg(&data))
	}
	return result(0, expired)
}

//export oak_rpc_finish
func oak_rpc_finish(id C.int64_t, code C.uint32_t, p unsafe.Pointer, n C.size_t) C.int64_t {
	r, ok := requests.get(int64(id))
	if !ok || r.stream == nil {
		return result(0, expired)
	}
	msg, ok := checkedTextAt(p, n)
	if !ok || code > 16 {
		return result(0, invalid)
	}
	return result(0, r.apply(func() error { return nil }, true, status.Error(codes.Code(code), msg)))
}

//export oak_http_client_header
func oak_http_client_header(id C.int64_t, k unsafe.Pointer, kn C.size_t, v unsafe.Pointer, vn C.size_t) C.int64_t {
	c, ok := webClients.get(int64(id))
	if !ok {
		return result(0, expired)
	}
	key, ok1 := checkedTextAt(k, kn)
	value, ok2 := checkedTextAt(v, vn)
	if !ok1 || !ok2 || !httpguts.ValidHeaderFieldName(key) || !httpguts.ValidHeaderFieldValue(value) {
		return result(0, invalid)
	}
	c.mu.Lock()
	c.headers.Set(key, value)
	c.mu.Unlock()
	return 0
}

//export oak_http_request_value
func oak_http_request_value(id C.int64_t, field C.uint32_t, k unsafe.Pointer, kn C.size_t, p unsafe.Pointer, n C.size_t) C.int64_t {
	r, ok := requests.get(int64(id))
	if !ok || r.http == nil {
		return result(0, expired)
	}
	dst, ok := checkedBytesAt(p, n)
	if !ok {
		return result(0, invalid)
	}
	var value string
	switch field {
	case 0:
		value = r.http.Method
	case 1:
		value = r.http.URL.RequestURI()
	case 2:
		key, ok := checkedTextAt(k, kn)
		if !ok || !httpguts.ValidHeaderFieldName(key) {
			return result(0, invalid)
		}
		if strings.EqualFold(key, "host") {
			value = r.http.Host
		} else {
			size, err := copyHTTPHeader(r.http.Header, key, 0, dst)
			return result(int64(size), err)
		}
	default:
		return result(0, invalid)
	}
	if len(value) > len(dst) {
		return result(0, tooLarge)
	}
	return result(int64(copy(dst, value)), nil)
}

//export oak_http_response_header
func oak_http_response_header(id C.int64_t, k unsafe.Pointer, kn C.size_t, v unsafe.Pointer, vn C.size_t) C.int64_t {
	return updateResponseHeader(id, k, kn, v, vn, false)
}

//export oak_http_add_response_header
func oak_http_add_response_header(id C.int64_t, k unsafe.Pointer, kn C.size_t, v unsafe.Pointer, vn C.size_t) C.int64_t {
	return updateResponseHeader(id, k, kn, v, vn, true)
}

func updateResponseHeader(id C.int64_t, k unsafe.Pointer, kn C.size_t, v unsafe.Pointer, vn C.size_t, add bool) C.int64_t {
	r, ok := requests.get(int64(id))
	if !ok || r.http == nil {
		return result(0, expired)
	}
	key, ok1 := checkedTextAt(k, kn)
	value, ok2 := checkedTextAt(v, vn)
	if !ok1 || !ok2 || !httpguts.ValidHeaderFieldName(key) || !httpguts.ValidHeaderFieldValue(value) {
		return result(0, invalid)
	}
	return result(0, r.apply(func() error {
		if add {
			r.writer.Header().Add(key, value)
		} else {
			r.writer.Header().Set(key, value)
		}
		return nil
	}, false, nil))
}

//export oak_http_handler_returned
func oak_http_handler_returned(id C.int64_t, code C.uint32_t) {
	r, ok := requests.get(int64(id))
	if !ok {
		return
	}
	if code == 0 || code > 16 {
		code = C.uint32_t(codes.Internal)
	}
	// A completed request has already left its operation loop. A handler
	// that returned early still owes its peer a terminal response.
	if r.http != nil {
		_ = r.apply(func() error {
			r.writer.Header().Del("Content-Length")
			r.writer.Header().Set("X-Content-Type-Options", "nosniff")
			return r.writeReply(http.StatusInternalServerError, "text/plain; charset=utf-8", []byte("handler returned without a response\n"))
		}, true, nil)
		return
	}
	_ = r.apply(func() error { return nil }, true, status.Error(codes.Code(code), "handler returned without a response"))
}

//export oak_rpc_client_reply
func oak_rpc_client_reply(id C.int64_t, out unsafe.Pointer, n C.size_t) C.int64_t {
	dst, ok := checkedBytesAt(out, n)
	if !ok {
		return result(0, invalid)
	}
	s, ok := streams.take(int64(id))
	if !ok {
		return result(0, expired)
	}
	defer s.cancel()
	if err := s.CloseSend(); err != nil {
		return result(0, err)
	}
	var reply []byte
	if err := s.RecvMsg(&reply); err != nil {
		if err == io.EOF {
			return result(0, status.Error(codes.Internal, "missing client-streaming reply"))
		}
		return result(0, err)
	}
	var extra []byte
	if err := s.RecvMsg(&extra); err != io.EOF {
		if err == nil {
			err = status.Error(codes.Internal, "multiple client-streaming replies")
		}
		return result(0, err)
	}
	if len(reply) > len(dst) {
		return result(0, tooLarge)
	}
	return result(int64(copy(dst, reply)), nil)
}
