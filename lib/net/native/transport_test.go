package main

import (
	"bytes"
	"context"
	"errors"
	"io"
	"testing"
	"testing/synctest"
	"time"

	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/status"
)

type messages [][]byte

func (m *messages) RecvMsg(out any) error {
	if len(*m) == 0 {
		return io.EOF
	}
	*out.(*[]byte) = (*m)[0]
	*m = (*m)[1:]
	return nil
}

func TestUnaryCardinality(t *testing.T) {
	for _, tc := range []struct {
		name     string
		frames   messages
		capacity int
		code     codes.Code
	}{
		{"missing", nil, 4, codes.InvalidArgument}, {"empty", messages{{}}, 0, codes.OK},
		{"exact fit", messages{{1, 2}}, 2, codes.OK}, {"too large", messages{{1, 2}}, 1, codes.ResourceExhausted},
		{"second message", messages{{1}, {2}}, 1, codes.InvalidArgument},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dst := bytes.Repeat([]byte{0xab}, tc.capacity)
			before := bytes.Clone(dst)
			frames := tc.frames
			n, err := readMessage(&frames, dst, true)
			if status.Code(err) != tc.code {
				t.Fatalf("code = %v, want %v", err, tc.code)
			}
			if err != nil && (n != 0 || !bytes.Equal(before, dst)) {
				t.Fatal("failed read changed output")
			}
			if err == nil && !bytes.Equal(dst[:n], tc.frames[0]) {
				t.Fatalf("read %x", dst[:n])
			}
		})
	}
}
func FuzzUnaryRead(f *testing.F) {
	f.Add([]byte("Oak"), uint16(3), false)
	f.Add([]byte{}, uint16(0), true)
	f.Fuzz(func(t *testing.T, b []byte, capacity uint16, extra bool) {
		frames := messages{b}
		if extra {
			frames = append(frames, nil)
		}
		dst := bytes.Repeat([]byte{0xa5}, int(capacity))
		before := bytes.Clone(dst)
		n, err := readMessage(&frames, dst, true)
		switch {
		case len(b) > len(dst):
			if status.Code(err) != codes.ResourceExhausted {
				t.Fatalf("oversize: %v", err)
			}
		case extra:
			if status.Code(err) != codes.InvalidArgument {
				t.Fatalf("cardinality: %v", err)
			}
		default:
			if err != nil || !bytes.Equal(dst[:n], b) || !bytes.Equal(dst[n:], before[n:]) {
				t.Fatal("incorrect copy")
			}
		}
		if err != nil && !bytes.Equal(before, dst) {
			t.Fatal("error wrote output")
		}
	})
}

// Exercise the production handoff and its clock in an isolated virtual-time
// bubble. Every ordering is chosen by the test, with no socket or wall sleep.
func TestDispatchSimulation(t *testing.T) {
	for _, scenario := range []string{"deadline before accept", "deadline after accept", "cancel", "shutdown", "finish"} {
		t.Run(scenario, func(t *testing.T) {
			synctest.Test(t, func(t *testing.T) {
				s := &listener{incoming: make(chan int64), done: make(chan struct{})}
				ctx, cancel := deadline(10)
				defer cancel()
				r := &request{ctx: ctx}
				finished := make(chan error, 1)
				go func() { finished <- s.dispatch(r) }()
				synctest.Wait()
				if scenario == "deadline before accept" {
					time.Sleep(10 * time.Millisecond)
					if wireCode(<-finished) != -4 {
						t.Fatal("queued deadline lost")
					}
					return
				}
				id, err := s.accept()
				if err != nil {
					t.Fatal(err)
				}
				if _, ok := requests.get(id); !ok {
					t.Fatal("missing live request")
				}
				switch scenario {
				case "deadline after accept":
					time.Sleep(10 * time.Millisecond)
					if wireCode(<-finished) != -4 {
						t.Fatal("accepted deadline lost")
					}
				case "cancel":
					cancel()
					if wireCode(<-finished) != -1 {
						t.Fatal("cancellation lost")
					}
				case "shutdown":
					close(s.done)
					if wireCode(<-finished) != -14 {
						t.Fatal("shutdown lost")
					}
				case "finish":
					ran := 0
					reason := status.Error(codes.NotFound, "not here")
					if err := r.apply(func() error { ran++; return nil }, true, reason); err != nil {
						t.Fatal(err)
					}
					if err := <-finished; !errors.Is(err, reason) || ran != 1 {
						t.Fatalf("finish = %v, ran %d", err, ran)
					}
				}
				if _, ok := requests.get(id); ok {
					t.Fatal("completed handle still live")
				}
				if err := r.apply(func() error { t.Fatal("invoked stale request"); return nil }, false, nil); err == nil {
					t.Fatal("accepted stale request")
				}
			})
		})
	}
}

func TestProtocolConfiguration(t *testing.T) {
	if _, err := newHTTPClient(3, 12, ""); status.Code(err) != codes.InvalidArgument {
		t.Fatalf("HTTP/3 with TLS 1.2: %v", err)
	}
	if _, err := startServer("127.0.0.1:0", "", "", true); status.Code(err) != codes.InvalidArgument {
		t.Fatalf("HTTP/3 without certificate: %v", err)
	}
	for _, tc := range []struct {
		path  string
		valid bool
	}{{"svc/Method", false}, {"/svc/", false}, {"//Method", false}, {"/a/b/c", false}, {"/pkg.Service/Method", true}} {
		if validMethod(tc.path) != tc.valid {
			t.Errorf("validMethod(%q) != %v", tc.path, tc.valid)
		}
	}
}

func TestDispatchAcknowledgesAcceptedOperationDuringShutdown(t *testing.T) {
	for _, stop := range []string{"cancel", "listener"} {
		t.Run(stop, func(t *testing.T) {
			synctest.Test(t, func(t *testing.T) {
				s := &listener{incoming: make(chan int64), done: make(chan struct{})}
				ctx, cancel := context.WithCancel(context.Background())
				defer cancel()
				r := &request{ctx: ctx}
				finished := make(chan error, 1)
				go func() { finished <- s.dispatch(r) }()
				if _, err := s.accept(); err != nil {
					t.Fatal(err)
				}
				entered, release := make(chan struct{}), make(chan struct{})
				result := make(chan error, 1)
				want := errors.New("accepted operation result")
				go func() {
					result <- r.apply(func() error {
						close(entered)
						<-release
						return want
					}, true, nil)
				}()
				<-entered
				competing := make(chan error, 1)
				ran := false
				go func() {
					competing <- r.apply(func() error { ran = true; return nil }, true, nil)
				}()
				if stop == "cancel" {
					cancel()
				} else {
					close(s.done)
				}
				synctest.Wait()
				select {
				case err := <-result:
					t.Fatalf("borrow ended before the accepted operation returned: %v", err)
				default:
				}
				close(release)
				if err := <-result; err != want {
					t.Fatalf("accepted caller got %v, want %v", err, want)
				}
				if err := <-finished; err != want {
					t.Fatalf("dispatch returned %v, want %v", err, want)
				}
				if err := <-competing; err == nil || ran {
					t.Fatalf("competing terminal operation ran=%t, error=%v", ran, err)
				}
			})
		})
	}
}
