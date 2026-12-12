package main

import (
	"net"
	"os"
	"syscall"
	"testing"
	"time"

	"golang.org/x/sys/unix"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/status"
)

type udpReadProbe struct {
	syscall.RawConn
	after func()
}

func (p udpReadProbe) Read(f func(uintptr) bool) error {
	err := p.RawConn.Read(f)
	p.after() // The descriptor borrow has ended, before the fallback read.
	return err
}

func TestUDPConnectedReadHandoff(t *testing.T) {
	for _, action := range []string{"deliver", "close", "expire"} {
		t.Run(action, func(t *testing.T) {
			server, addr := loopbackUDPSocket(t)
			client := dialLoopbackUDP(t, addr)
			to := client.LocalAddr().(*net.UDPAddr).AddrPort()
			wait := &client.readWait
			raw := wait.raw
			probed := make(chan error, 1)
			resume := make(chan struct{})
			wait.raw = udpReadProbe{raw, func() {
				probed <- wait.err
				<-resume
			}}
			dst := [1]byte{'!'}
			done := make(chan error, 1)
			timeout := uint32(30_000)
			if action == "expire" {
				timeout = 100
			}
			go func() {
				_, err := client.receive(dst[:], nil, timeout)
				done <- err
			}()
			select {
			case e := <-probed:
				if e != unix.EAGAIN {
					close(resume)
					t.Fatalf("idle socket read returned %v", e)
				}
			case <-time.After(3 * time.Second):
				close(resume)
				t.Fatal("idle receive held the descriptor")
			}
			var err error
			want := codes.OK
			if action == "close" {
				err = client.Close()
				want = codes.Unavailable
			} else {
				_, err = server.WriteToUDPAddrPort([]byte{'x'}, to)
				if action == "expire" && err == nil {
					// Hold the handoff until the original receive budget expires.
					time.Sleep(time.Until(wait.until))
					want = codes.DeadlineExceeded
				}
			}
			close(resume)
			if err != nil {
				t.Fatal(err)
			}
			select {
			case got := <-done:
				if status.Code(got) != want {
					t.Fatalf("read returned %v, want %v", got, want)
				}
			case <-time.After(3 * time.Second):
				t.Fatal("fallback read stayed blocked")
			}
			wait.raw = raw
			if action == "expire" {
				if dst[0] != '!' {
					t.Fatal("expired read changed the buffer")
				}
				_, err = client.receive(dst[:], nil, 1000)
				if err != nil {
					t.Fatal(err)
				}
			}
			if action != "close" && dst[0] != 'x' {
				t.Fatal("expected the queued reply")
			}
		})
	}
}

func TestUDPConnectedReadExpiredHandoff(t *testing.T) {
	server, addr := loopbackUDPSocket(t)
	client := dialLoopbackUDP(t, addr)
	to := client.LocalAddr().(*net.UDPAddr).AddrPort()
	if _, err := server.WriteToUDPAddrPort([]byte{'x'}, to); err != nil {
		t.Fatal(err)
	}
	wait := &client.readWait
	// Queue the datagram before simulating an expired handoff so a fallback
	// that ignores the deadline would consume it.
	if err := wait.raw.Control(func(fd uintptr) {
		fds := [1]unix.PollFd{{Fd: int32(fd), Events: unix.POLLIN}}
		if n, err := unix.Poll(fds[:], 1000); err != nil || n != 1 {
			t.Fatalf("queue did not become readable: %d %v", n, err)
		}
	}); err != nil {
		t.Fatal(err)
	}
	wait.attempt = func(uintptr) bool {
		wait.n, wait.err = -1, unix.EAGAIN
		return true
	}
	dst := [1]byte{'!'}
	if _, err := client.readPayload(dst[:], time.Now().Add(-time.Second)); err != os.ErrDeadlineExceeded || dst[0] != '!' {
		t.Fatalf("expired handoff: %q %v", dst, err)
	}
	wait.attempt = wait.readOrPoll
	if n, err := client.receive(dst[:], nil, 1000); err != nil || n != 1 || dst[0] != 'x' {
		t.Fatalf("queued datagram after expired handoff: %d %q %v", n, err, dst)
	}
}

func TestUDPConnectedReadErrors(t *testing.T) {
	server, addr := loopbackUDPSocket(t)
	client := dialLoopbackUDP(t, addr)
	to := client.LocalAddr().(*net.UDPAddr).AddrPort()
	if _, err := server.WriteToUDPAddrPort([]byte{'x'}, to); err != nil {
		t.Fatal(err)
	}
	// Inject syscall outcomes before consuming the queued datagram. Surface
	// a socket error once; a signal interruption should resume the read.
	wait := &client.readWait
	outcome := unix.ECONNREFUSED
	wait.attempt = func(uintptr) bool {
		wait.n, wait.err = -1, outcome
		return true
	}
	dst := [1]byte{'!'}
	if _, err := client.receive(dst[:], nil, 1000); status.Code(err) != codes.Unavailable || dst[0] != '!' {
		t.Fatalf("read error: %q %v", dst, err)
	}
	outcome = unix.EINTR
	if n, err := client.receive(dst[:], nil, 1000); err != nil || n != 1 || dst[0] != 'x' {
		t.Fatalf("interrupted read: %d %q %v", n, dst, err)
	}
}

func TestUDPConnectedReadQueued(t *testing.T) {
	server, addr := loopbackUDPSocket(t)
	client := dialLoopbackUDP(t, addr)
	to := client.LocalAddr().(*net.UDPAddr).AddrPort()
	wait := &client.readWait
	calls := 0
	wait.raw = udpReadProbe{wait.raw, func() {
		calls++
		if wait.err != nil {
			t.Fatalf("queued datagram required fallback: %v", wait.err)
		}
	}}
	dst := [1]byte{'!'}
	for _, packet := range []string{"", "long", "x"} {
		if _, err := server.WriteToUDPAddrPort([]byte(packet), to); err != nil {
			t.Fatal(err)
		}
		// Confirm kernel readiness even for a datagram with zero payload.
		err := wait.raw.Control(func(fd uintptr) {
			fds := [1]unix.PollFd{{Fd: int32(fd), Events: unix.POLLIN}}
			if n, err := unix.Poll(fds[:], 1000); err != nil || n != 1 {
				t.Fatalf("queue did not become readable: %d %v", n, err)
			}
		})
		if err != nil {
			t.Fatal(err)
		}
		n, err := client.receive(dst[:], nil, 1000)
		switch packet {
		case "long":
			if n != 0 || err != tooLarge || dst[0] != '!' {
				t.Fatalf("short buffer: %d %q %v", n, dst, err)
			}
		default:
			if err != nil || n != int64(len(packet)) || string(dst[:n]) != packet {
				t.Fatalf("received %d %q %v, want %q", n, dst, err, packet)
			}
		}
	}
	if calls != 3 {
		t.Fatalf("expected three immediate reads, got %d", calls)
	}
}
