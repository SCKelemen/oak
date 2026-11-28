package main

/*
#include <stdint.h>
#include <stddef.h>
*/
import "C"

import (
	"bytes"
	"context"
	"fmt"
	"io"
	"net/http"
	"sync"
	"unsafe"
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
	for r.readErr == nil {
		n, err := r.response.Body.Read(dst)
		r.readErr = err
		if n > 0 {
			return n, nil
		}
	}
	if r.readErr == io.EOF {
		return 0, nil
	}
	return 0, networkError(r.readErr)
}

//export oak_http_response_head
func oak_http_response_head(id C.int64_t, dst unsafe.Pointer, cap C.size_t) C.int64_t {
	r, ok := responseBodies.get(int64(id))
	if !ok {
		return result(0, expired)
	}
	var head bytes.Buffer
	fmt.Fprintf(&head, "%s %s\r\n", r.response.Proto, r.response.Status)
	if err := r.response.Header.Write(&head); err != nil {
		return result(0, networkError(err))
	}
	head.WriteString("\r\n")
	if head.Len() > int(cap) {
		return result(0, tooLarge)
	}
	return C.int64_t(copy(bytesAt(dst, cap), head.Bytes()))
}

//export oak_http_close_response
func oak_http_close_response(id C.int64_t) {
	if r, ok := responseBodies.get(int64(id)); ok {
		responseBodies.remove(int64(id))
		r.cancel()
		_ = r.response.Body.Close()
	}
}
