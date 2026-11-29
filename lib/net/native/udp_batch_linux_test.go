package main

import (
	"net"
	"slices"
	"sync"
	"syscall"
	"testing"
	"time"

	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/status"
)

func TestUDPBatchLinuxQueued(t *testing.T) {
	for _, outcome := range []struct {
		name  string
		first syscall.Errno
		want  int
	}{
		{"ready", 0, 3},
		{"interrupted", syscall.EINTR, 3},
		{"portable", syscall.ENOSYS, 1},
	} {
		t.Run(outcome.name, func(t *testing.T) {
			server, addr := loopbackUDPSocket(t)
			client := dialLoopbackUDP(t, addr)
			to := client.LocalAddr().(*net.UDPAddr).AddrPort()
			for _, p := range []string{"xy", "", "z"} {
				if _, err := server.WriteToUDPAddrPort([]byte(p), to); err != nil {
					t.Fatal(err)
				}
			}
			b := &udpBatchCall{raw: client.readWait.raw}
			first := outcome.first
			b.attempt = func(fd uintptr) bool {
				if first != 0 {
					b.result = -int(first)
					first = 0
					return true
				}
				return b.try(fd)
			}
			client.batches.read = b
			dst := []byte("!!!")
			sizes := []uint32{99, 99, 99}
			for at := 0; at < len(sizes); {
				n, err := client.batch(false, dst[at:], 1, sizes[at:], 1000)
				if err != nil || n < 1 || (at == 0 && n != outcome.want) {
					t.Fatalf("receive at %d: %d %v", at, n, err)
				}
				if b.data != nil || b.sizes != nil {
					t.Fatal("completed call retained caller buffers")
				}
				at += n
			}
			if string(dst) != "x!z" || !slices.Equal(sizes, []uint32{2, 0, 1}) {
				t.Fatalf("received %q, sizes %v", dst, sizes)
			}
		})
	}
}

func TestUDPBatchLinuxClose(t *testing.T) {
	_, addr := loopbackUDPSocket(t)
	client := dialLoopbackUDP(t, addr)
	b := &udpBatchCall{raw: client.readWait.raw}
	idle := make(chan struct{})
	var once sync.Once
	b.attempt = func(fd uintptr) bool {
		ready := b.try(fd)
		if !ready {
			once.Do(func() { close(idle) })
		}
		return ready
	}
	client.batches.read = b
	dst, sizes := []byte("!"), []uint32{99}
	finished := make(chan error, 1)
	go func() {
		_, err := client.batch(false, dst, 1, sizes, 30_000)
		finished <- err
	}()
	select {
	case <-idle:
	case <-time.After(3 * time.Second):
		t.Fatal("idle read did not enter the network poller")
	}
	if err := client.Close(); err != nil {
		t.Fatal(err)
	}
	select {
	case err := <-finished:
		if status.Code(err) != codes.Unavailable || string(dst) != "!" || sizes[0] != 99 || b.data != nil || b.sizes != nil {
			t.Fatalf("closed receive: %q %v %v", dst, sizes, err)
		}
	case <-time.After(3 * time.Second):
		t.Fatal("close did not wake the batch reader")
	}
}
