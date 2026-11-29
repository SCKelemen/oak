package main

/*
#include <stdint.h>
#include <stddef.h>
*/
import "C"

import (
	"bytes"
	"context"
	"net/http"
	"net/textproto"
	"sync"
	"unsafe"

	"golang.org/x/net/http/httpguts"
)

type clientResponse struct {
	response *http.Response
	cancel   context.CancelFunc
	readMu   sync.Mutex
	readErr  error
}

var responseBodies handles[*clientResponse]

//export oak_http_open_response
func oak_http_open_response(id C.int64_t, m unsafe.Pointer, mn C.size_t, u unsafe.Pointer, un C.size_t, ct unsafe.Pointer, cn C.size_t, body unsafe.Pointer, n C.size_t, follow C.uint32_t, meta unsafe.Pointer, fields C.size_t, ms C.uint32_t) C.int64_t {
	c, ok := webClients.get(int64(id))
	if !ok {
		return result(0, expired)
	}
	if fields != 3 {
		return result(0, invalid)
	}
	ctx, cancel := deadline(uint32(ms))
	resp, err := c.open(ctx, textAt(m, mn), textAt(u, un), textAt(ct, cn), bytesAt(body, n), follow != 0)
	if err != nil {
		cancel()
		return result(0, err)
	}
	return registerResponse(resp, cancel, meta)
}

func registerResponse(resp *http.Response, cancel context.CancelFunc, meta unsafe.Pointer) C.int64_t {
	info := responseMetadata(resp)
	*(*[3]uint32)(meta) = [3]uint32{info.status, info.protocol, info.tls}
	return C.int64_t(responseBodies.add(&clientResponse{response: resp, cancel: cancel}))
}

//export oak_http_read_response
func oak_http_read_response(id C.int64_t, dst unsafe.Pointer, cap C.size_t) C.int64_t {
	r, ok := responseBodies.get(int64(id))
	if !ok {
		return result(0, expired)
	}
	if cap == 0 {
		return result(0, invalid)
	}
	n, err := r.read(bytesAt(dst, cap))
	return result(int64(n), err)
}

// An io.Reader can return data together with a terminal error. Deliver the
// bytes first, then surface that error on the next call.
func (r *clientResponse) read(dst []byte) (int, error) {
	r.readMu.Lock()
	defer r.readMu.Unlock()
	return readHTTPChunk(r.response.Body, dst, &r.readErr)
}

//export oak_http_read_response_header
func oak_http_read_response_header(id C.int64_t, k unsafe.Pointer, kn C.size_t, index C.uint32_t, dst unsafe.Pointer, n C.size_t) C.int64_t {
	r, ok := responseBodies.get(int64(id))
	if !ok {
		return result(0, expired)
	}
	size, err := copyHTTPHeader(r.response.Header, textAt(k, kn), uint32(index), bytesAt(dst, n))
	return result(int64(size), err)
}

//export oak_http_response_head
func oak_http_response_head(id C.int64_t, dst unsafe.Pointer, cap C.size_t) C.int64_t {
	r, ok := responseBodies.get(int64(id))
	if !ok {
		return result(0, expired)
	}
	n, err := r.copyHead(bytesAt(dst, cap))
	return result(int64(n), err)
}

func (r *clientResponse) copyHead(dst []byte) (int, error) {
	resp := r.response
	// Header.Write skips invalid names, turns CR/LF into single spaces,
	// and trims surrounding whitespace. Replacement preserves byte length.
	// Measure first so a short destination remains untouched.
	size := len(resp.Proto) + len(resp.Status) + len(" \r\n\r\n")
	if size > len(dst) {
		return 0, tooLarge
	}
	for name, values := range resp.Header {
		if !httpguts.ValidHeaderFieldName(name) {
			continue
		}
		for _, value := range values {
			size += len(name) + len(": \r\n") + len(textproto.TrimString(value))
			if size > len(dst) {
				return 0, tooLarge
			}
		}
	}
	head := bytes.NewBuffer(dst[:0:size])
	head.WriteString(resp.Proto)
	head.WriteByte(' ')
	head.WriteString(resp.Status)
	head.WriteString("\r\n")
	if err := resp.Header.Write(head); err != nil {
		return 0, networkError(err)
	}
	head.WriteString("\r\n")
	return head.Len(), nil
}

//export oak_http_close_response
func oak_http_close_response(id C.int64_t) {
	if r, ok := responseBodies.take(int64(id)); ok {
		r.cancel()
		_ = r.response.Body.Close()
	}
}
