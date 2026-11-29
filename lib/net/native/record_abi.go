package main

/*
#include <stdint.h>
#include <stddef.h>
*/
import "C"

import (
	"unsafe"

	"google.golang.org/grpc/codes"
)

//export oak_rpctest_http
func oak_rpctest_http(m unsafe.Pointer, mn C.size_t, path unsafe.Pointer, pn C.size_t, body unsafe.Pointer, n C.size_t) C.int64_t {
	if n > messageLimit {
		return result(0, tooLarge)
	}
	f, err := recordHTTP(textAt(m, mn), textAt(path, pn), bytesAt(body, n))
	return addHandle(&recordings, f, err)
}

//export oak_rpctest_rpc
func oak_rpctest_rpc(path unsafe.Pointer, n C.size_t) C.int64_t {
	f, err := recordRPC(textAt(path, n))
	return addHandle(&recordings, f, err)
}

//export oak_rpctest_enqueue
func oak_rpctest_enqueue(id C.int64_t, data unsafe.Pointer, n C.size_t) C.int64_t {
	f, ok := recordings.get(int64(id))
	if !ok {
		return result(0, expired)
	}
	return result(0, f.enqueue(bytesAt(data, n)))
}

//export oak_rpctest_set_header
func oak_rpctest_set_header(id C.int64_t, k unsafe.Pointer, kn C.size_t, v unsafe.Pointer, vn C.size_t) C.int64_t {
	f, ok := recordings.get(int64(id))
	if !ok {
		return result(0, expired)
	}
	return result(0, f.setHeader(textAt(k, kn), textAt(v, vn)))
}

//export oak_rpctest_begin
func oak_rpctest_begin(id C.int64_t) C.int64_t {
	f, ok := recordings.get(int64(id))
	if !ok {
		return result(0, expired)
	}
	return result(f.begin())
}

//export oak_rpctest_end
func oak_rpctest_end(id, req C.int64_t, code C.uint32_t) C.int64_t {
	f, ok := recordings.get(int64(id))
	if !ok {
		return result(0, expired)
	}
	oak_http_handler_returned(req, code)
	<-f.done
	return result(0, f.err)
}

//export oak_rpctest_response
func oak_rpctest_response(id C.int64_t, dst unsafe.Pointer, n C.size_t, mode C.uint32_t) C.int64_t {
	f, ok := recordings.get(int64(id))
	if !ok {
		return result(0, expired)
	}
	size, err := f.response(bytesAt(dst, n), responseMode(mode))
	return result(int64(size), err)
}

//export oak_rpctest_http_status
func oak_rpctest_http_status(id C.int64_t) C.int64_t {
	f, ok := recordings.get(int64(id))
	if !ok {
		return result(0, expired)
	}
	f.mu.Lock()
	defer f.mu.Unlock()
	if f.http == nil || !f.completed() {
		return result(0, expired)
	}
	return C.int64_t(f.http.Code)
}

//export oak_rpctest_response_header
func oak_rpctest_response_header(id C.int64_t, k unsafe.Pointer, kn C.size_t, dst unsafe.Pointer, n C.size_t) C.int64_t {
	return oak_rpctest_response_header_at(id, k, kn, 0, dst, n)
}

//export oak_rpctest_response_header_at
func oak_rpctest_response_header_at(id C.int64_t, k unsafe.Pointer, kn C.size_t, index C.uint32_t, dst unsafe.Pointer, n C.size_t) C.int64_t {
	f, ok := recordings.get(int64(id))
	if !ok {
		return result(0, expired)
	}
	f.mu.Lock()
	defer f.mu.Unlock()
	if f.http == nil || !f.completed() {
		return result(0, expired)
	}
	size, err := copyHTTPHeader(f.http.Result().Header, textAt(k, kn), uint32(index), bytesAt(dst, n))
	return result(int64(size), err)
}

//export oak_rpctest_close
func oak_rpctest_close(id C.int64_t) {
	if f, ok := recordings.get(int64(id)); ok {
		recordings.remove(int64(id))
		f.close()
	}
}

//export oak_rpctest_stub_unary
func oak_rpctest_stub_unary(path unsafe.Pointer, pn C.size_t, request unsafe.Pointer, rn C.size_t, reply unsafe.Pointer, n C.size_t, code C.uint32_t) C.int64_t {
	c, err := stubUnary(textAt(path, pn), bytesAt(request, rn), bytesAt(reply, n), codes.Code(code))
	return addHandle(&channels, c, err)
}
