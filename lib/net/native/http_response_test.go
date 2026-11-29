package main

import (
	"bytes"
	"fmt"
	"io"
	"net/http"
	"net/http/httptest"
	"strconv"
	"strings"
	"testing"
)

// Include the dispatch and recording used by an Oak handler test, and exclude
// constructing the representation (applications can share immutable content).
func BenchmarkHTTPRecordedHEAD(b *testing.B) {
	for _, size := range []int{256, 1 << 20} {
		b.Run(fmt.Sprint(size), func(b *testing.B) {
			body := make([]byte, size)
			b.ReportAllocs()
			for b.Loop() {
				f, err := recordHTTP("HEAD", "/item", nil)
				if err != nil {
					b.Fatal(err)
				}
				if _, err := f.begin(); err != nil {
					b.Fatal(err)
				}
				err = f.req.respond(200, "application/octet-stream", body)
				f.close()
				if err != nil {
					b.Fatal(err)
				}
			}
		})
	}
}

func BenchmarkHTTPResponseHead(b *testing.B) {
	for _, tc := range []struct {
		name            string
		value, capacity int
	}{
		{"small", 16, 512}, {"large", 16 << 10, 32 << 10}, {"short", 16 << 10, 64},
	} {
		b.Run(tc.name, func(b *testing.B) {
			r := clientResponse{response: &http.Response{Proto: "HTTP/1.1", Status: "200 OK",
				Header: http.Header{"Content-Type": {"text/plain"}, "Set-Cookie": {"id=x", "region=y"}, "X-Label": {strings.Repeat("a", tc.value)}}}}
			dst := make([]byte, tc.capacity)
			b.ReportAllocs()
			for b.Loop() {
				_, err := r.copyHead(dst)
				if (err != nil) != (tc.name == "short") {
					b.Fatal(err)
				}
			}
		})
	}
}

func TestHTTPReplyContent(t *testing.T) {
	content := "0123456789"
	for _, tc := range []struct {
		name, method                         string
		code                                 int
		body, declared, wantBody, wantLength string
	}{
		{"get", "GET", 200, content, "", content, "10"},
		{"head", "HEAD", 200, content, "", "", "10"},
		{"head_known_size", "HEAD", 200, "", "1234567", "", "1234567"},
		{"head_unknown_size", "HEAD", 200, "", "", "", ""},
		{"no_content", "GET", 204, "", "17", "", ""},
		{"reset", "GET", 205, "", "17", "", "0"},
		{"not_modified", "GET", 304, "", "", "", ""},
		{"head_not_modified", "HEAD", 304, "", "", "", ""},
	} {
		t.Run(tc.name, func(t *testing.T) {
			f, err := recordHTTP(tc.method, "/item", nil)
			if err != nil {
				t.Fatal(err)
			}
			defer f.close()
			if _, err = f.begin(); err != nil {
				t.Fatal(err)
			}
			if tc.declared != "" {
				if err = f.req.apply(func() error { f.req.writer.Header().Set("Content-Length", tc.declared); return nil }, false, nil); err != nil {
					t.Fatal(err)
				}
			}
			if err = f.req.respond(tc.code, "text/plain", []byte(tc.body)); err != nil {
				t.Fatal(err)
			}
			<-f.done
			if f.http.Code != tc.code || f.http.Body.String() != tc.wantBody || f.http.Result().Header.Get("Content-Length") != tc.wantLength {
				t.Fatalf("status=%d body=%q length=%q", f.http.Code, f.http.Body.String(), f.http.Result().Header.Get("Content-Length"))
			}
		})
	}
}

func TestHTTPReplyRejectsBodyBeforeCommit(t *testing.T) {
	for _, code := range []int{204, 205, 304} {
		t.Run(strconv.Itoa(code), func(t *testing.T) {
			f, err := recordHTTP("GET", "/item", nil)
			if err != nil {
				t.Fatal(err)
			}
			defer f.close()
			if _, err = f.begin(); err != nil {
				t.Fatal(err)
			}
			if err = f.req.respond(code, "text/plain", []byte("unexpected")); err != invalid {
				t.Fatal(err)
			}
			if err = f.req.respond(200, "text/plain", []byte("recovered")); err != nil {
				t.Fatal(err)
			}
			<-f.done
			if f.http.Code != 200 || f.http.Body.String() != "recovered" {
				t.Fatal(f.http)
			}
		})
	}
}

type countedHTTPBody struct {
	io.Reader
	reads  int
	closed bool
}

func (b *countedHTTPBody) Read(p []byte) (int, error) { b.reads++; return b.Reader.Read(p) }
func (b *countedHTTPBody) Close() error               { b.closed = true; return nil }

func TestHTTPFetchDeclaredLength(t *testing.T) {
	for _, direct := range []bool{false, true} {
		for _, tc := range []struct {
			name, method string
			code         int
			declared     int64
			data         string
			wantErr      error
			skipRead     bool
		}{
			{"oversize", "GET", 200, 65536, "", tooLarge, true},
			{"oversize_post_reply", "POST", 200, 65536, "", tooLarge, true},
			{"head_metadata", "HEAD", 200, 65536, "", nil, false},
			{"cached_metadata", "GET", 304, 65536, "", nil, false},
			{"short_length", "GET", 200, 1, "long", tooLarge, false},
			{"unknown_length", "GET", 200, -1, "long", tooLarge, false},
			{"exact", "GET", 200, 2, "ok", nil, false},
		} {
			t.Run(fmt.Sprintf("%s/direct_%t", tc.name, direct), func(t *testing.T) {
				body := &countedHTTPBody{Reader: strings.NewReader(tc.data)}
				var c httpClient
				c.client.Transport = roundTripFunc(func(*http.Request) (*http.Response, error) {
					return &http.Response{StatusCode: tc.code, ContentLength: tc.declared, Body: body}, nil
				})
				dst := []byte{0xaa, 0xbb}
				info, err := c.fetchBody(t.Context(), tc.method, "http://example.test/item", "", nil, dst, direct)
				if err != tc.wantErr || !body.closed || (body.reads == 0) != tc.skipRead {
					t.Fatalf("err=%v reads=%d closed=%t", err, body.reads, body.closed)
				}
				if err == nil && (int(info.size) != len(tc.data) || string(dst[:info.size]) != tc.data) {
					t.Fatal(info, dst)
				}
				if tc.skipRead && !bytes.Equal(dst, []byte{0xaa, 0xbb}) {
					t.Fatal("destination changed", dst)
				}
			})
		}
	}
}

func FuzzHTTPResponseHead(f *testing.F) {
	f.Add("Set-Cookie", "locale=en", "id=42", uint16(0))
	f.Add("X-Value", " \tfirst\r\nsecond ", "", uint16(7))
	f.Add("invalid field", "ignored", "too", uint16(23))
	f.Fuzz(func(t *testing.T, name, first, second string, offset uint16) {
		if len(name) > 512 || len(first)+len(second) > 65536 {
			return
		}
		r := clientResponse{response: &http.Response{Proto: "HTTP/2.0", Status: "200 OK", Header: http.Header{name: {first, second}, "X-Test-Id": {"789"}}}}
		var want bytes.Buffer
		want.WriteString("HTTP/2.0 200 OK\r\n")
		if err := r.response.Header.Write(&want); err != nil {
			t.Fatal(err)
		}
		want.WriteString("\r\n")
		for _, capacity := range []int{want.Len(), want.Len() + 1, int(offset) % want.Len()} {
			dst := bytes.Repeat([]byte{0xa5}, capacity+1)
			before := bytes.Clone(dst)
			n, err := r.copyHead(dst[:capacity])
			if capacity < want.Len() {
				if n != 0 || err != tooLarge || !bytes.Equal(dst, before) {
					t.Fatal("failed read changed output")
				}
			} else if err != nil || n != want.Len() || !bytes.Equal(dst[:n], want.Bytes()) || !bytes.Equal(dst[n:], before[n:]) {
				t.Fatalf("header block mismatch (%d, %v)", n, err)
			}
		}
	})
}

func TestHTTPHeaderValues(t *testing.T) {
	fields := http.Header{"Set-Cookie": {"id=a", "", "id=b"}}
	for _, tc := range []struct {
		name     string
		index    uint32
		capacity int
		want     string
		err      error
	}{
		{"set-cookie", 0, 4, "id=a", nil}, {"SET-COOKIE", 1, 0, "", nil}, {"Set-Cookie", 2, 5, "id=b", nil},
		{"Set-Cookie", 2, 2, "", tooLarge}, {"Set-Cookie", 3, 4, "", headerAbsent}, {"Other", 0, 4, "", headerAbsent},
		{"bad name", 0, 4, "", invalid},
	} {
		dst := bytes.Repeat([]byte{0xa5}, tc.capacity+1)
		before := bytes.Clone(dst)
		n, err := copyHTTPHeader(fields, tc.name, tc.index, dst[:tc.capacity])
		if err != tc.err || string(dst[:n]) != tc.want || !bytes.Equal(dst[n:], before[n:]) {
			t.Errorf("%q[%d] capacity %d: copied %d, %x, err=%v", tc.name, tc.index, tc.capacity, n, dst, err)
		}
	}
}

func TestHTTPHeadShortBufferAllocations(t *testing.T) {
	r := clientResponse{response: &http.Response{Proto: "HTTP/1.1", Status: "200 OK", Header: http.Header{"X-Label": {strings.Repeat("x", 16<<10)}}}}
	var dst [64]byte
	allocs := testing.AllocsPerRun(100, func() {
		if _, err := r.copyHead(dst[:]); err != tooLarge {
			t.Fatal(err)
		}
	})
	if allocs != 0 {
		t.Fatalf("short header read allocated %g times", allocs)
	}
}

func TestHTTPFallbackHEAD(t *testing.T) {
	f, err := recordHTTP("HEAD", "/item", nil)
	if err != nil {
		t.Fatal(err)
	}
	defer f.close()
	id, err := f.begin()
	if err != nil {
		t.Fatal(err)
	}
	oak_http_handler_returned(result(id, nil), 0)
	<-f.done
	h := f.http.Result().Header
	if f.http.Code != 500 || f.http.Body.Len() != 0 || h.Get("Content-Length") != strconv.Itoa(len("handler returned without a response\n")) || h.Get("X-Content-Type-Options") != "nosniff" {
		t.Fatalf("status=%d body=%q header=%v", f.http.Code, f.http.Body.String(), h)
	}
}

func TestHTTPRepresentationAboveBodyLimit(t *testing.T) {
	representation := make([]byte, messageLimit+1)
	for _, method := range []string{"GET", "HEAD"} {
		f, err := recordHTTP(method, "/asset", nil)
		if err != nil {
			t.Fatal(err)
		}
		if _, err = f.begin(); err != nil {
			t.Fatal(err)
		}
		err = f.req.respond(200, "text/plain", representation)
		f.close()
		if method == "GET" && err != tooLarge {
			t.Fatal("oversize GET", err)
		}
		if method == "HEAD" && (err != nil || f.http.Body.Len() != 0 || f.http.Result().Header.Get("Content-Length") != strconv.Itoa(len(representation))) {
			t.Fatal("metadata-only HEAD", err)
		}
	}
}

func TestBufferedResponseKeepsTrailers(t *testing.T) {
	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, in *http.Request) {
		w.Header().Set("Trailer", "X-Checksum")
		w.Header().Set("X-Checksum", "abc")
		r := request{method: in.Method, writer: w}
		if err := r.writeReply(200, "text/plain", []byte("reply")); err != nil {
			t.Error(err)
		}
	}))
	defer srv.Close()
	resp, err := srv.Client().Get(srv.URL)
	if err != nil {
		t.Fatal(err)
	}
	defer resp.Body.Close()
	body, err := io.ReadAll(resp.Body)
	if err != nil || string(body) != "reply" || resp.ContentLength != -1 || resp.Trailer.Get("X-Checksum") != "abc" {
		t.Fatalf("body=%q length=%d trailer=%v err=%v", body, resp.ContentLength, resp.Trailer, err)
	}
}
