package main

import (
	"net/http"
	"strconv"
	"strings"

	"golang.org/x/net/http/httpguts"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/status"
)

func noResponseContent(code int) bool {
	return code == http.StatusNoContent || code == http.StatusResetContent || code == http.StatusNotModified
}

func (r *request) respond(code int, media string, body []byte) error {
	if code < 200 || code > 599 || !httpguts.ValidHeaderFieldValue(media) {
		return invalid
	}
	if len(body) != 0 && noResponseContent(code) {
		return invalid
	}
	if r.method != http.MethodHead && len(body) > messageLimit {
		return tooLarge
	}
	return r.apply(func() error { return r.writeReply(code, media, body) }, true, nil)
}

// Called on the dispatch goroutine, which owns the response writer.
func (r *request) writeReply(code int, media string, body []byte) error {
	h := r.writer.Header()
	h.Set("Content-Type", media)
	if r.method == http.MethodHead || code == http.StatusNoContent || code == http.StatusNotModified {
		// Backends differ on whether a declared trailer becomes an initial
		// field or a trailing field. These responses have no trailer section.
		for _, list := range h.Values("Trailer") {
			for name := range strings.SplitSeq(list, ",") {
				name = strings.TrimSpace(name)
				if httpguts.ValidTrailerHeader(name) {
					h.Del(name)
				}
			}
		}
		h.Del("Trailer")
	}
	switch {
	case code == http.StatusNoContent || (r.method == http.MethodConnect && code/100 == 2):
		// A present key with no values suppresses automatic length generation
		// (including quic-go's end-of-handler inference) and emits no field.
		h["Content-Length"] = nil
		h.Del("Transfer-Encoding")
	case h.Get("Transfer-Encoding") != "" || h.Get("Trailer") != "":
		h["Content-Length"] = nil
	case code == http.StatusNotModified || (r.method == http.MethodHead && len(body) == 0 && code != http.StatusResetContent):
		// Only an explicit length can describe the selected representation.
		if h.Get("Content-Length") == "" {
			h["Content-Length"] = nil
		}
	default:
		h.Set("Content-Length", strconv.Itoa(len(body)))
	}
	r.writer.WriteHeader(code)
	if r.method == http.MethodHead || len(body) == 0 {
		return nil
	}
	_, err := r.writer.Write(body)
	return err
}

var headerAbsent = status.Error(codes.NotFound, "header value absent")

func copyHTTPHeader(fields http.Header, name string, index uint32, dst []byte) (int, error) {
	if !httpguts.ValidHeaderFieldName(name) {
		return 0, invalid
	}
	values := fields.Values(name)
	if uint64(index) >= uint64(len(values)) {
		return 0, headerAbsent
	}
	value := values[index]
	if len(value) > len(dst) {
		return 0, tooLarge
	}
	return copy(dst, value), nil
}
