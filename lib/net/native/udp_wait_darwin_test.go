package main

import (
	"syscall"
	"testing"
	"testing/synctest"
	"time"

	"golang.org/x/sys/unix"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/status"
)

// Only Control is used. The real socket tests below retain the descriptor
// through the callback, exactly as syscall.RawConn requires.
type udpControlProbe struct {
	syscall.RawConn
	observed func()
}

func (p udpControlProbe) Control(f func(uintptr)) error {
	var err error
	if p.RawConn != nil {
		err = p.RawConn.Control(f)
	}
	p.observed()
	return err
}

func TestUDPReadWaitBudget(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		calls := 0
		wait := udpReadWait{raw: udpControlProbe{observed: func() { calls++ }}}
		now := time.Now()
		for _, remaining := range []time.Duration{-time.Second, 0, time.Millisecond - 1} {
			wait.beforeRead(now.Add(remaining))
		}
		if calls != 0 {
			t.Fatal("kernel wait exceeded remaining budget")
		}
		wait.beforeRead(now.Add(time.Millisecond))
		if calls != 1 {
			t.Fatal("expected one bounded kernel wait")
		}
	})
}

func TestUDPReadWaitDrainsQueue(t *testing.T) {
	s, addr := loopbackUDPSocket(t)
	packets := []string{"", "oversized", "x"}
	for _, data := range packets {
		if _, err := s.WriteToUDPAddrPort([]byte(data), addr); err != nil {
			t.Fatal(err)
		}
	}
	// Start the reads only after the loopback stack has queued all three.
	deadline := time.Now().Add(3 * time.Second)
	for {
		var n int
		var optErr error
		err := s.readWait.raw.Control(func(fd uintptr) {
			n, optErr = unix.GetsockoptInt(int(fd), unix.SOL_SOCKET, unix.SO_NUMRCVPKT)
		})
		if err != nil || optErr != nil || time.Now().After(deadline) {
			t.Fatalf("queued %d packets: control=%v getsockopt=%v", n, err, optErr)
		}
		if n == len(packets) {
			break
		}
		time.Sleep(time.Millisecond)
	}
	probes := 0
	s.readWait.raw = udpControlProbe{s.readWait.raw, func() { probes++ }}
	dst := [1]byte{'!'}
	var peer addrPortValue
	for _, data := range packets {
		n, err := s.receive(dst[:], &udpSource{peer: &peer}, 1000)
		if data == "oversized" {
			if err != tooLarge || dst[0] != '!' {
				t.Fatalf("short receive: data=%q err=%v", dst, err)
			}
		} else if err != nil || n != int64(len(data)) || string(dst[:n]) != data || peer.Port != addr.Port() {
			t.Fatalf("got data=%q n=%d peer=%v err=%v, want %q", dst, n, peer, err, data)
		}
	}
	if probes != 1 || s.readWait.queued != 0 {
		t.Fatalf("drained three packets with %d probes, %d remaining", probes, s.readWait.queued)
	}
}

func TestUDPReadAfterKernelWait(t *testing.T) {
	for _, action := range []string{"deliver", "close"} {
		t.Run(action, func(t *testing.T) {
			s, addr := loopbackUDPSocket(t)
			polled := make(chan struct{})
			s.readWait.raw = udpControlProbe{s.readWait.raw, func() { close(polled) }}
			var dst [1]byte
			var sender addrPortValue
			result := make(chan error, 1)
			go func() {
				_, err := s.receive(dst[:], &udpSource{peer: &sender}, 30_000)
				result <- err
			}()
			select {
			case <-polled:
			case <-time.After(3 * time.Second):
				t.Fatal("readiness wait did not finish on an idle socket")
			}
			if action == "close" {
				if err := s.Close(); err != nil {
					t.Fatal(err)
				}
			} else if _, err := s.WriteToUDPAddrPort([]byte{'x'}, addr); err != nil {
				t.Fatal(err)
			}
			select {
			case err := <-result:
				if action == "close" {
					if status.Code(err) != codes.Unavailable {
						t.Fatalf("closed read returned %v", err)
					}
				} else if err != nil || dst[0] != 'x' || sender.Port != addr.Port() {
					t.Fatalf("late packet: data=%q peer=%v err=%v", dst, sender, err)
				}
			case <-time.After(3 * time.Second):
				t.Fatal("read remained blocked")
			}
		})
	}
}
