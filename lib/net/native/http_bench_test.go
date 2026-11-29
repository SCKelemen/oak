package main

import (
	"bytes"
	"fmt"
	"io"
	"net/http"
	"testing"
)

type roundTripFunc func(*http.Request) (*http.Response, error)

func (f roundTripFunc) RoundTrip(r *http.Request) (*http.Response, error) { return f(r) }

// Remove the socket and server from the measurement, keeping the production
// request setup, transport contract, response handling, and client reuse.
func BenchmarkHTTPFetch(b *testing.B)     { benchHTTPFetch(b, false) }
func BenchmarkHTTPFetchInto(b *testing.B) { benchHTTPFetch(b, true) }

func benchHTTPFetch(b *testing.B, direct bool) {
	for _, method := range []string{"GET", "POST"} {
		for _, size := range []int{256, 64 << 10, 1 << 20} {
			b.Run(fmt.Sprintf("%s/%d", method, size), func(b *testing.B) {
				payload := bytes.Repeat([]byte{'z'}, size)
				dst := make([]byte, size)
				c, err := newHTTPClient(1, 0, "")
				if err != nil {
					b.Fatal(err)
				}
				defer c.close()
				c.client.Transport = roundTripFunc(func(req *http.Request) (*http.Response, error) {
					if req.Body != nil {
						if _, err := io.Copy(io.Discard, req.Body); err != nil {
							return nil, err
						}
						req.Body.Close()
					}
					return &http.Response{StatusCode: 200, ProtoMajor: 1, ProtoMinor: 1, ContentLength: int64(size), Body: io.NopCloser(bytes.NewReader(payload))}, nil
				})
				var body []byte
				if method == "POST" {
					body = payload
				}
				b.ReportAllocs()
				b.SetBytes(int64(size))
				for b.Loop() {
					info, err := c.fetchBody(b.Context(), method, "http://localhost/bench", "", body, dst, direct)
					if err != nil || int(info.size) != size {
						b.Fatalf("response: %+v %v", info, err)
					}
				}
			})
		}
	}
}
