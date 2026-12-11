package main

import (
	"bytes"
	"errors"
	"io"
	"math"
	"net/http"
	"net/http/httptest"
	"sync"
	"testing"
	"unsafe"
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

func TestHTTPStreamingBodyAllocations(t *testing.T) {
	data := make([]byte, 64<<10)
	var reader bytes.Reader
	r := clientResponse{response: &http.Response{Body: io.NopCloser(&reader)}}
	var chunk [4096]byte
	allocs := testing.AllocsPerRun(100, func() {
		reader.Reset(data)
		r.readErr = nil
		total := 0
		for {
			n, err := r.read(chunk[:])
			if err != nil {
				panic(err)
			}
			total += n
			if n == 0 {
				break
			}
		}
		if total != len(data) {
			panic("incomplete read")
		}
	})
	if allocs != 0 {
		t.Fatalf("streaming a body allocated %v times", allocs)
	}
}

func TestHTTPDirectBodyAllocations(t *testing.T) {
	var src, dst [65536]byte
	var reader bytes.Reader
	allocs := testing.AllocsPerRun(100, func() {
		reader.Reset(src[:])
		n, err := readHTTPInto(&reader, dst[:])
		if n != len(src) || err != nil {
			t.Fatal(n, err)
		}
	})
	if allocs != 0 {
		t.Fatalf("direct exact-fit read allocated %v times", allocs)
	}
}

type emptyHTTPReader struct{}

func (emptyHTTPReader) Read([]byte) (int, error) { return 0, nil }

func TestHTTPReaderNoProgress(t *testing.T) {
	var dst [4]byte
	var terminal error
	if _, err := readHTTPChunk(emptyHTTPReader{}, dst[:], &terminal); err == nil {
		t.Fatal("stalled stream succeeded")
	}
	if _, err := readBoundedHTTPBody(emptyHTTPReader{}, dst[:]); err != io.ErrNoProgress {
		t.Fatal(err)
	}
}

func TestPostAfterEarlyResponse(t *testing.T) {
	c, err := newHTTPClient(1, 0, "")
	if err != nil {
		t.Fatal(err)
	}
	defer c.close()
	var pending io.ReadCloser
	c.client.Transport = roundTripFunc(func(req *http.Request) (*http.Response, error) {
		var first [2]byte
		if _, err := io.ReadFull(req.Body, first[:]); err != nil || string(first[:]) != "ab" {
			t.Fatal("prefix", err)
		}
		pending = req.Body
		return uploadReply(), nil
	})
	data := []byte("abcdef")
	resp, err := c.open(t.Context(), "POST", "http://oak.test/", "", data, false)
	if err != nil {
		t.Fatal(err)
	}
	resp.Body.Close()
	clear(data)
	tail, err := io.ReadAll(pending)
	pending.Close()
	if err != nil || string(tail) != "cdef" {
		t.Fatal("suffix", string(tail), err)
	}
}

func TestPostRedirectReplay(t *testing.T) {
	data := []byte{0, 1, 255, 2}
	target := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		got, err := io.ReadAll(r.Body)
		if err != nil || r.Method != "POST" || !bytes.Equal(got, data) {
			t.Error("redirect changed POST", err)
		}
		if r.URL.Path == "/from" {
			http.Redirect(w, r, "/to", http.StatusTemporaryRedirect)
			return
		}
		w.WriteHeader(http.StatusCreated)
	}))
	defer target.Close()
	c, err := newHTTPClient(1, 0, "")
	if err != nil {
		t.Fatal(err)
	}
	defer c.close()
	resp, err := c.open(t.Context(), "POST", target.URL+"/from", "", data, true)
	if err != nil {
		t.Fatal(err)
	}
	defer resp.Body.Close()
	if resp.StatusCode != http.StatusCreated {
		t.Fatal(resp.StatusCode)
	}
}

func TestHTTPHandlerChunkAllocations(t *testing.T) {
	f, err := recordHTTP("POST", "/upload", make([]byte, 128*64))
	if err != nil {
		t.Fatal(err)
	}
	defer f.close()
	id, err := f.begin()
	if err != nil {
		t.Fatal(err)
	}
	r, ok := requests.get(id)
	if !ok {
		t.Fatal("missing request")
	}
	var chunk [64]byte
	allocs := testing.AllocsPerRun(100, func() {
		read := r.perform(operation{bodyChunk: chunk[:]})
		if read.err != nil || read.n != len(chunk) {
			t.Fatal(read)
		}
	})
	if allocs != 0 {
		t.Fatalf("handler allocated %v times per chunk", allocs)
	}

	// Concurrent submitters must always receive their own acknowledgement.
	var group sync.WaitGroup
	for i := 0; i < 16; i++ {
		group.Add(1)
		go func() {
			defer group.Done()
			want := errors.New("distinct acknowledgement")
			if got := r.apply(func() error { return want }, false, nil); got != want {
				t.Error("acknowledgement mixed up")
			}
		}()
	}
	group.Wait()
}

func TestHTTPClientDefaultsAndHTTPSDowngradeRefused(t *testing.T) {
	c, err := newHTTPClient(0, 0, "")
	if err != nil {
		t.Fatal(err)
	}
	defer c.close()
	tr, ok := c.client.Transport.(*http.Transport)
	if !ok {
		t.Fatalf("transport = %T, want *http.Transport", c.client.Transport)
	}
	if tr.TLSHandshakeTimeout == 0 || tr.ExpectContinueTimeout == 0 || tr.MaxIdleConns == 0 || tr.Proxy == nil {
		t.Fatalf("transport missing cloned defaults: tls=%v expect=%v idle=%d proxy=%v", tr.TLSHandshakeTimeout, tr.ExpectContinueTimeout, tr.MaxIdleConns, tr.Proxy != nil)
	}
	if c.requireTLS {
		t.Fatal("negotiate client should not have requireTLS set")
	}
	c.client.Transport = roundTripFunc(func(req *http.Request) (*http.Response, error) {
		if req.URL.Scheme == "https" {
			return &http.Response{
				StatusCode: http.StatusFound,
				Header:     http.Header{"Location": []string{"http://downgraded.example/secret"}},
				Body:       io.NopCloser(bytes.NewReader(nil)),
				Request:    req,
			}, nil
		}
		t.Fatalf("unexpected plaintext request after https redirect: %s", req.URL)
		return nil, errors.New("unexpected")
	})
	resp, err := c.open(t.Context(), "GET", "https://secure.example/start", "", nil, true)
	if resp != nil {
		resp.Body.Close()
	}
	if err == nil {
		t.Fatal("https -> http redirect downgrade must be refused even when requireTLS is false")
	}
}

func TestFFISpanGuards(t *testing.T) {
	if b, ok := checkedBytesAt(nil, 0); !ok || b != nil {
		t.Fatalf("nil len 0 should succeed: %v %v", b, ok)
	}
	if _, ok := checkedBytesAt(nil, 1); ok {
		t.Fatal("nil pointer with non-zero length must fail")
	}
	var x byte
	if _, ok := checkedBytesAt(unsafe.Pointer(&x), math.MaxUint64); ok {
		t.Fatal("length exceeding MaxInt must fail")
	}
	if _, ok := checkedBytesAt(unsafe.Pointer(&x), math.MaxInt+1); ok {
		t.Fatal("MaxInt+1 length must fail")
	}
	if b, ok := checkedBytesAt(unsafe.Pointer(&x), 1); !ok || len(b) != 1 {
		t.Fatalf("valid span failed: %d %v", len(b), ok)
	}
}
