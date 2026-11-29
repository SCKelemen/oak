package main

import (
	"bytes"
	"context"
	"errors"
	"io"
	"net/http"
	"testing"
	"time"
	"unsafe"

	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/status"
)

func uploadReply() *http.Response {
	return &http.Response{StatusCode: 201, ProtoMajor: 1, ProtoMinor: 1, Body: http.NoBody}
}

func FuzzHTTPUploadChunks(f *testing.F) {
	f.Add([]byte{}, uint16(1))
	f.Add([]byte{0, 42, 255}, uint16(0))
	f.Add([]byte("split upload"), uint16(4))
	f.Fuzz(func(t *testing.T, data []byte, width uint16) {
		if len(data) > 65536 {
			return
		}
		c, err := newHTTPClient(1, 0, "")
		if err != nil {
			t.Fatal(err)
		}
		defer c.close()
		c.client.Transport = roundTripFunc(func(req *http.Request) (*http.Response, error) {
			defer req.Body.Close()
			received, err := io.ReadAll(req.Body)
			if err != nil {
				return nil, err
			}
			if !bytes.Equal(received, data) {
				return nil, errors.New("upload changed after chunk reuse")
			}
			return uploadReply(), nil
		})
		ctx, cancel := context.WithTimeout(t.Context(), 5*time.Second)
		defer cancel()
		u, err := c.startUpload(ctx, cancel, "POST", "http://oak.test/stream", "application/octet-stream")
		if err != nil {
			t.Fatal(err)
		}
		var scratch [1024]byte
		step := 1 + int(width)%len(scratch)
		if n, err := u.write(nil); n != 0 || err != nil {
			t.Fatal("empty write")
		}
		for i := 0; i < len(data); {
			n := copy(scratch[:step], data[i:])
			if wrote, err := u.write(scratch[:n]); wrote != n || err != nil {
				t.Fatalf("wrote %d/%d: %v", wrote, n, err)
			}
			clear(scratch[:n])
			i += n
		}
		resp, err := u.finish()
		if err != nil {
			t.Fatal(err)
		}
		defer resp.Body.Close()
		if resp.StatusCode != 201 {
			t.Fatal("wrong status")
		}
	})
}

func TestUploadStops(t *testing.T) {
	for _, mode := range []string{"cancel", "deadline", "early_response"} {
		t.Run(mode, func(t *testing.T) {
			c, err := newHTTPClient(1, 0, "")
			if err != nil {
				t.Fatal(err)
			}
			defer c.close()
			started := make(chan struct{})
			c.client.Transport = roundTripFunc(func(req *http.Request) (*http.Response, error) {
				defer req.Body.Close()
				close(started)
				if mode == "early_response" {
					return uploadReply(), nil
				}
				<-req.Context().Done()
				return nil, req.Context().Err()
			})
			var ctx context.Context
			var cancel context.CancelFunc
			if mode == "deadline" {
				ctx, cancel = context.WithTimeout(t.Context(), 25*time.Millisecond)
			} else {
				ctx, cancel = context.WithCancel(t.Context())
			}
			defer cancel()
			u, err := c.startUpload(ctx, cancel, "POST", "http://oak.test/", "")
			if err != nil {
				t.Fatal(err)
			}
			<-started
			writeErr := make(chan error, 1)
			go func() { _, err := u.write([]byte("chunk")); writeErr <- err }()
			if mode == "cancel" {
				u.abort()
			}
			select {
			case err = <-writeErr:
				if err == nil {
					t.Fatal("write accepted after stop")
				}
			case <-time.After(2 * time.Second):
				t.Fatal("writer did not wake")
			}
			resp, err := u.finish()
			switch mode {
			case "cancel":
				if status.Code(err) != codes.Canceled {
					t.Fatal(err)
				}
			case "deadline":
				if status.Code(err) != codes.DeadlineExceeded {
					t.Fatal(err)
				}
			case "early_response":
				if err != nil || resp.StatusCode != 201 {
					t.Fatal(resp, err)
				}
				resp.Body.Close()
			}
		})
	}
}

func TestCancelUploadWhileFinishAwaitsHeaders(t *testing.T) {
	c, err := newHTTPClient(1, 0, "")
	if err != nil {
		t.Fatal(err)
	}
	defer c.close()
	finishedWriting := make(chan struct{})
	c.client.Transport = roundTripFunc(func(req *http.Request) (*http.Response, error) {
		defer req.Body.Close()
		_, err := io.Copy(io.Discard, req.Body)
		if err != nil {
			return nil, err
		}
		close(finishedWriting)
		<-req.Context().Done()
		return nil, req.Context().Err()
	})
	ctx, cancel := context.WithTimeout(t.Context(), 5*time.Second)
	defer cancel()
	u, err := c.startUpload(ctx, cancel, "POST", "http://oak.test/", "")
	if err != nil {
		t.Fatal(err)
	}
	id := result(uploads.add(u), nil)
	finished := make(chan int64, 1)
	go func() {
		var meta [3]uint32
		finished <- int64(oak_http_finish_upload(id, unsafe.Pointer(&meta), 3))
	}()
	<-finishedWriting
	oak_http_cancel_upload(id)
	if rc := <-finished; rc != wireCode(context.Canceled) {
		t.Fatalf("finish after cancel: %d", rc)
	}
}
