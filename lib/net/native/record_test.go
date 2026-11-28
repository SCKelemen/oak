package main

import (
	"bytes"
	"context"
	"errors"
	"io"
	"testing"

	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/status"
)

func TestRecordedStreamLifecycle(t *testing.T) {
	f, err := recordRPC("/echo/Chat")
	if err != nil {
		t.Fatal(err)
	}
	defer f.close()
	data := []byte("abc")
	if err := f.enqueue(data); err != nil {
		t.Fatal(err)
	}
	data[0] = 'x'
	if _, err := f.response(nil, streamMessage); err != expired {
		t.Fatalf("read before dispatch: %v", err)
	}
	id, err := f.begin()
	if err != nil {
		t.Fatal(err)
	}
	if _, err := f.begin(); err != expired || f.enqueue(nil) != expired {
		t.Fatal("reused running exchange")
	}
	r, ok := requests.get(id)
	if !ok {
		t.Fatal("missing dispatched request")
	}
	reason := status.Error(codes.Aborted, "call failed after first reply")
	if err := r.apply(func() error {
		var b []byte
		if err := r.stream.RecvMsg(&b); err != nil || string(b) != "abc" {
			return errors.New("queued message changed")
		}
		if err := r.stream.SendMsg(&b); err != nil {
			return err
		}
		b[0] = 'z'
		return nil
	}, true, reason); err != nil {
		t.Fatal(err)
	}
	<-f.done
	if _, err := f.response(nil, httpBody); err != expired {
		t.Fatalf("read stream as HTTP: %v", err)
	}
	dst := make([]byte, 3)
	if n, err := f.response(dst, streamMessage); err != nil || string(dst[:n]) != "abc" {
		t.Fatalf("reply: %x, %v", dst, err)
	}
	if _, err := f.response(dst, streamMessage); status.Code(err) != codes.Aborted {
		t.Fatalf("terminal status: %v", err)
	}
	if _, ok := requests.get(id); ok {
		t.Fatal("stale request")
	}
}

func TestRecordingClose(t *testing.T) {
	for _, begin := range []bool{false, true} {
		f, err := recordRPC("/svc/Method")
		if err != nil {
			t.Fatal(err)
		}
		if begin {
			if _, err := f.begin(); err != nil {
				t.Fatal(err)
			}
		}
		f.close()
		f.close()
		if _, err := f.begin(); err != expired || f.enqueue(nil) != expired {
			t.Fatal("closed exchange accepted work")
		}
		if begin && status.Code(f.err) != codes.Canceled {
			t.Fatalf("in-flight status: %v", f.err)
		}
	}
}

func TestRecordingResponseBounds(t *testing.T) {
	for _, tc := range []struct {
		mode responseMode
		out  [][]byte
		err  error
	}{
		{unaryReply, nil, status.Error(codes.Internal, "")},
		{unaryReply, [][]byte{{}, {}}, status.Error(codes.Internal, "")},
		{unaryReply, [][]byte{{1, 2}}, tooLarge},
		{streamMessage, nil, io.EOF},
		{streamMessage, [][]byte{{}}, nil},
	} {
		f, err := recordRPC("/svc/Method")
		if err != nil {
			t.Fatal(err)
		}
		f.rpc.output = tc.out
		f.done = make(chan struct{})
		close(f.done)
		dst := []byte{0xaa}
		n, err := f.response(dst, tc.mode)
		f.close()
		if wireCode(err) != wireCode(tc.err) || n != 0 || dst[0] != 0xaa {
			t.Fatalf("mode %v, messages %d: %d %x %v", tc.mode, len(tc.out), n, dst, err)
		}
	}
}

func TestRecordedHTTPInputs(t *testing.T) {
	for _, target := range []string{"relative", "/bad%zz"} {
		if _, err := recordHTTP("GET", target, nil); err != invalid {
			t.Fatalf("accepted %q", target)
		}
	}
	body := []byte("original")
	f, err := recordHTTP("POST", "/path?q=x", body)
	if err != nil {
		t.Fatal(err)
	}
	defer f.close()
	body[0] = 'x'
	read, err := io.ReadAll(f.req.http.Body)
	if err != nil || !bytes.Equal(read, []byte("original")) {
		t.Fatalf("body = %q, %v", read, err)
	}
	if err := f.setHeader("Host", "oak.example"); err != nil || f.req.http.Host != "oak.example" {
		t.Fatal("missing Host")
	}
	if err := f.setHeader("bad key", "x"); err != invalid {
		t.Fatalf("bad field name: %v", err)
	}
	if err := f.setHeader("Key", "\r\n"); err != invalid {
		t.Fatalf("bad field value: %v", err)
	}
	if _, err := f.begin(); err != nil {
		t.Fatal(err)
	}
	if err := f.setHeader("Host", "late"); err != expired {
		t.Fatalf("late header: %v", err)
	}
	if err := f.req.apply(func() error { _, err := io.WriteString(f.http, "ok"); return err }, true, nil); err != nil {
		t.Fatal(err)
	}
	<-f.done
	if _, err := f.response(nil, streamMessage); err != expired {
		t.Fatalf("HTTP read as stream: %v", err)
	}
	buf := []byte{0xaa}
	if _, err := f.response(buf, httpBody); err != tooLarge || buf[0] != 0xaa {
		t.Fatalf("short buffer: %v %x", err, buf)
	}
}

func TestUnaryTestChannel(t *testing.T) {
	if _, err := stubUnary("wrong", nil, nil, codes.OK); err != invalid {
		t.Fatal("invalid method")
	}
	c, err := stubUnary("/svc/Method", nil, nil, codes.NotFound)
	if err != nil {
		t.Fatal(err)
	}
	defer c.Close()
	var request, response []byte
	if err := c.Invoke(t.Context(), "/svc/Other", &request, &response); status.Code(err) != codes.Unimplemented {
		t.Fatalf("wrong method: %v", err)
	}
	if _, err := c.NewStream(t.Context(), &grpc.StreamDesc{}, "/svc/Method"); status.Code(err) != codes.Unimplemented {
		t.Fatalf("stream: %v", err)
	}
	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	if err := c.Invoke(ctx, "/svc/Method", &request, &response); status.Code(err) != codes.Canceled {
		t.Fatalf("canceled call: %v", err)
	}
}
