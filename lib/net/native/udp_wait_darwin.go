package main

import (
	"net"
	"syscall"
	"time"

	"golang.org/x/sys/unix"
)

// All fields after init are used only by the socket's read gate owner.
type udpReadWait struct {
	raw    syscall.RawConn
	probe  func(uintptr)
	queued int
	until  time.Time
}

func (w *udpReadWait) init(conn *net.UDPConn) {
	w.raw, _ = conn.SyscallConn()
	w.probe = w.checkQueue // bind once to avoid allocating a callback per read
}

const udpPollWindow = time.Millisecond

// The Oak caller runs on a locked thread. For short waits, letting Darwin
// wake that thread directly avoids a park and handoff via Go's network poller.
// ReadFromUDPAddrPort owns the actual read, errors, and absolute deadline.
func (w *udpReadWait) beforeRead(until time.Time) {
	if w.queued == 0 && w.raw != nil && time.Until(until) >= udpPollWindow {
		w.until = until
		_ = w.raw.Control(w.probe)
	}
	if w.queued > 0 {
		w.queued--
	}
}

func (w *udpReadWait) checkQueue(fd uintptr) {
	// Count datagrams, including empty ones. A burst can then be drained
	// without an extra readiness syscall for every queued packet.
	n, err := unix.GetsockoptInt(int(fd), unix.SOL_SOCKET, unix.SO_NUMRCVPKT)
	if err == nil && n > 0 {
		w.queued = n
		return
	}
	// Bound the descriptor borrow so Close can promptly release it. Signals,
	// poll errors and longer waits are handled by the normal Go receive.
	if time.Until(w.until) >= udpPollWindow {
		fds := [1]unix.PollFd{{Fd: int32(fd), Events: unix.POLLIN}}
		_, _ = unix.Poll(fds[:], int(udpPollWindow/time.Millisecond))
	}
}
