package main

import (
	"bytes"
	"errors"
	"io"
	"net/http"
	"net/url"
	"testing"
)

// Exercise short reads and a final read carrying both bytes and an error.
type fragmentBody struct {
	data  []byte
	chunk int
	end   error
}

func (r *fragmentBody) Read(dst []byte) (int, error) {
	n := copy(dst, r.data[:min(len(r.data), r.chunk)])
	r.data = r.data[n:]
	if len(r.data) == 0 {
		return n, r.end
	}
	return n, nil
}
func (*fragmentBody) Close() error { return nil }

func FuzzHTTPGetPost(f *testing.F) {
	f.Add([]byte{}, "", uint16(0), uint8(0), false, false)
	f.Add([]byte{0, 255, 13, 10}, "a+b/ö", uint16(4), uint8(0), true, false)
	f.Add([]byte("cut short"), "a=b", uint16(3), uint8(2), true, true)
	f.Add([]byte("short dest"), "?", uint16(4), uint8(1), false, false)
	f.Fuzz(func(t *testing.T, payload []byte, query string, capacity uint16, step uint8, post, broken bool) {
		if len(payload) > 65536 || len(query) > 1024 {
			return
		}
		chunk := int(step) + 1
		method, media := "GET", ""
		var upload []byte
		if post {
			method, media, upload = "POST", "application/octet-stream", payload
		}
		end := io.EOF
		if broken {
			end = io.ErrUnexpectedEOF
		}
		c, err := newHTTPClient(1, 0, "")
		if err != nil {
			t.Fatal(err)
		}
		defer c.close()
		c.client.Transport = roundTripFunc(func(req *http.Request) (*http.Response, error) {
			if req.Method != method || req.URL.Query().Get("q") != query || req.Header.Get("Content-Type") != media {
				t.Fatal("request metadata changed")
			}
			if req.Body != nil {
				sent, err := io.ReadAll(req.Body)
				req.Body.Close()
				if err != nil || !bytes.Equal(sent, upload) {
					t.Fatalf("upload: %v", err)
				}
			} else if len(upload) != 0 {
				t.Fatal("missing POST body")
			}
			return &http.Response{StatusCode: 201, ProtoMajor: 1, ProtoMinor: 1, ContentLength: -1,
				Body: &fragmentBody{payload, chunk, end}}, nil
		})
		target := "http://oak.test/path?q=" + url.QueryEscape(query)
		// Include exact fits and near misses independently of the fuzzer's capacity.
		limit := int(capacity)
		switch step % 4 {
		case 0:
			limit = len(payload)
		case 1:
			limit = max(0, len(payload)-1)
		case 2:
			limit = len(payload) + 1
		}
		dst := bytes.Repeat([]byte{0xa5}, limit+1)
		before := bytes.Clone(dst)
		info, err := c.fetch(t.Context(), method, target, media, upload, dst[:limit])
		if broken || len(payload) > limit {
			if err == nil || !bytes.Equal(dst, before) {
				t.Fatal("failed buffered read committed data")
			}
			if !broken && !errors.Is(err, tooLarge) {
				t.Fatalf("overflow: %v", err)
			}
		} else if err != nil || info.status != 201 || int(info.size) != len(payload) ||
			!bytes.Equal(dst[:len(payload)], payload) || !bytes.Equal(dst[len(payload):], before[len(payload):]) {
			t.Fatalf("bounded response: %+v %v", info, err)
		}
		direct := bytes.Clone(before)
		info, err = c.fetchBody(t.Context(), method, target, media, upload, direct[:limit], true)
		if broken || len(payload) > limit {
			if err == nil || direct[limit] != 0xa5 {
				t.Fatal("direct read crossed capacity or lost error")
			}
		} else if err != nil || int(info.size) != len(payload) || !bytes.Equal(direct[:len(payload)], payload) ||
			!bytes.Equal(direct[len(payload):], before[len(payload):]) {
			t.Fatal("direct response mismatch")
		}
		resp, err := c.open(t.Context(), method, target, media, upload, false)
		if err != nil {
			t.Fatal(err)
		}
		defer resp.Body.Close()
		stream := clientResponse{response: resp}
		var scratch [128]byte
		offset := 0
		for {
			n, err := stream.read(scratch[:1+int(step)%len(scratch)])
			if n == 0 {
				if (err != nil) != broken || offset != len(payload) {
					t.Fatalf("terminal at %d: %v", offset, err)
				}
				break
			}
			if err != nil || n > len(payload)-offset || !bytes.Equal(scratch[:n], payload[offset:offset+n]) {
				t.Fatal("stream corrupted")
			}
			offset += n
		}
	})
}

func TestBoundedHTTPBodyEdges(t *testing.T) {
	for _, size := range []int{0, 1, httpBlockSize - 1, httpBlockSize, httpBlockSize + 1, 2 * httpBlockSize, messageLimit, messageLimit + 1} {
		payload := bytes.Repeat([]byte{42}, size)
		for _, capacity := range []int{max(0, size-1), size, size + 1} {
			dst := make([]byte, capacity)
			n, err := readBoundedHTTPBody(bytes.NewReader(payload), dst)
			if size > min(capacity, messageLimit) {
				if err != tooLarge || n != 0 || !bytes.Equal(dst, make([]byte, capacity)) {
					t.Fatalf("overflow %d/%d: %d %v", size, capacity, n, err)
				}
			} else if err != nil || n != size || !bytes.Equal(dst[:n], payload) {
				t.Fatalf("read %d/%d: %d %v", size, capacity, n, err)
			}
			n, err = readHTTPInto(bytes.NewReader(payload), dst)
			if size > capacity {
				if err != tooLarge {
					t.Fatalf("direct overflow %d/%d: %v", size, capacity, err)
				}
			} else if err != nil || n != size || !bytes.Equal(dst[:n], payload) {
				t.Fatalf("direct read %d/%d: %d %v", size, capacity, n, err)
			}
		}
	}
}

func FuzzHTTPPostLifetime(f *testing.F) {
	f.Add([]byte("mutable POST body"), uint16(5))
	f.Add([]byte{0, 255}, uint16(2))
	f.Fuzz(func(t *testing.T, data []byte, split uint16) {
		if len(data) == 0 || len(data) > 65536 {
			return
		}
		src := bytes.Clone(data)
		body := &requestBytes{original: src, unread: src}
		retry, err := body.replay()
		if err != nil {
			t.Fatal(err)
		}
		defer retry.Close()
		offset := int(split) % (len(src) + 1)
		prefix := make([]byte, offset)
		if _, err := io.ReadFull(body, prefix); err != nil {
			t.Fatal(err)
		}
		body.detach()
		clear(src) // Oak may immediately reuse the caller's storage.
		tail, err := io.ReadAll(body)
		again, retryErr := io.ReadAll(retry)
		if err != nil || retryErr != nil || !bytes.Equal(append(prefix, tail...), data) || !bytes.Equal(again, data) {
			t.Fatal("body changed after transfer of ownership")
		}
	})
}
