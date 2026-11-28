package main

import (
	"errors"
	"io"
	"net/http"
	"testing"
)

type terminalReader struct{ err error }

func (r terminalReader) Read(dst []byte) (int, error) { return copy(dst, "abc"), r.err }

func TestStreamingReadFinalBytes(t *testing.T) {
	for _, end := range []error{io.EOF, io.ErrUnexpectedEOF} {
		r := clientResponse{response: &http.Response{Body: io.NopCloser(terminalReader{end})}}
		var dst [4]byte
		if n, err := r.read(dst[:]); n != 3 || err != nil || string(dst[:n]) != "abc" {
			t.Fatalf("final bytes: %d %v %x", n, err, dst)
		}
		n, err := r.read(dst[:])
		if n != 0 || (err == nil) != errors.Is(end, io.EOF) {
			t.Fatalf("terminal result for %v: %d %v", end, n, err)
		}
	}
}
