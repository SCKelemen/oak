package main

/*
#include <stdint.h>
#include <stddef.h>
*/
import "C"

import (
	"context"
	"io"
	"net/http"
	"unsafe"
)

// Pipe writes borrow the caller's chunk until the transport has copied it.
// No Oak pointer survives a write. The response shares the transfer deadline.
type httpUpload struct {
	ctx    context.Context
	cancel context.CancelFunc
	writer *io.PipeWriter
	done   chan struct{}
	resp   *http.Response
	err    error
}

var uploads handles[*httpUpload]

func (c *httpClient) startUpload(ctx context.Context, cancel context.CancelFunc, method, target, media string) (*httpUpload, error) {
	req, err := c.request(ctx, method, target, media)
	if err != nil {
		cancel()
		return nil, err
	}
	reader, writer := io.Pipe()
	req.Body, req.ContentLength = reader, -1
	u := &httpUpload{ctx: ctx, cancel: cancel, writer: writer, done: make(chan struct{})}
	stop := context.AfterFunc(ctx, func() { reader.CloseWithError(ctx.Err()) })
	go func() {
		defer stop()
		u.resp, u.err = c.send(req, false)
		// A final response or transport failure can arrive before the producer
		// finishes. Wake a blocked writer and let finish retrieve the result.
		reader.CloseWithError(u.err)
		close(u.done)
	}()
	return u, nil
}

func (u *httpUpload) write(p []byte) (int, error) {
	if len(p) == 0 {
		return 0, nil
	}
	n, err := u.writer.Write(p)
	if err != nil && u.ctx.Err() != nil {
		err = u.ctx.Err()
	}
	return n, networkError(err)
}

func (u *httpUpload) finish() (*http.Response, error) {
	u.writer.Close()
	<-u.done
	return u.resp, u.err
}
func (u *httpUpload) abort() {
	u.cancel()
	u.writer.CloseWithError(context.Canceled)
	<-u.done
	if u.resp != nil {
		u.resp.Body.Close()
	}
}

//export oak_http_start_upload
func oak_http_start_upload(id C.int64_t, m unsafe.Pointer, mn C.size_t, u unsafe.Pointer, un C.size_t, ct unsafe.Pointer, cn C.size_t, ms C.uint32_t) C.int64_t {
	c, ok := webClients.get(int64(id))
	if !ok {
		return result(0, expired)
	}
	ctx, cancel := deadline(uint32(ms))
	stream, err := c.startUpload(ctx, cancel, textAt(m, mn), textAt(u, un), textAt(ct, cn))
	return addHandle(&uploads, stream, err)
}

//export oak_http_write_upload
func oak_http_write_upload(id C.int64_t, p unsafe.Pointer, n C.size_t) C.int64_t {
	u, ok := uploads.get(int64(id))
	if !ok {
		return result(0, expired)
	}
	size, err := u.write(bytesAt(p, n))
	return result(int64(size), err)
}

//export oak_http_finish_upload
func oak_http_finish_upload(id C.int64_t, meta unsafe.Pointer, fields C.size_t) C.int64_t {
	if fields != 3 {
		return result(0, invalid)
	}
	u, ok := uploads.get(int64(id))
	if !ok {
		return result(0, expired)
	}
	resp, err := u.finish()
	// Keep the handle cancellable until response ownership changes hands.
	if _, won := uploads.take(int64(id)); !won {
		if u.ctx.Err() != nil {
			return result(0, u.ctx.Err())
		}
		return result(0, expired)
	}
	if err != nil {
		u.cancel()
		return result(0, err)
	}
	return registerResponse(resp, u.cancel, meta)
}

//export oak_http_cancel_upload
func oak_http_cancel_upload(id C.int64_t) {
	if u, ok := uploads.take(int64(id)); ok {
		u.abort()
	}
}
