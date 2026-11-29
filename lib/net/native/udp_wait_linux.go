package main

import (
	"net"
	"syscall"
	"time"

	"golang.org/x/sys/unix"
)

const udpPollWindow = time.Millisecond

// The read gate owns this state. Bind the callback once per connected socket.
type udpReadWait struct {
	raw     syscall.RawConn
	attempt func(uintptr) bool
	buf     []byte
	until   time.Time
	n       int
	err     error
}

func (w *udpReadWait) init(c *net.UDPConn) {
	if c.RemoteAddr() != nil {
		w.raw, _ = c.SyscallConn()
		w.attempt = w.readOrPoll
	}
}

func (*udpReadWait) beforeRead(time.Time) {}

func (s *udpSocket) readPayload(buf []byte, until time.Time) (int, error) {
	w := &s.readWait
	if w.raw == nil {
		return s.Read(buf)
	}
	w.buf, w.until = buf, until
	// RawConn.Read observes the socket deadline and holds the descriptor
	// through the nonblocking read and the optional, bounded readiness wait.
	err := w.raw.Read(w.attempt)
	w.buf = nil
	if err != nil {
		return 0, err
	}
	if w.err == unix.EAGAIN || w.err == unix.EINTR {
		return s.Read(buf)
	}
	return w.n, w.err
}

func (w *udpReadWait) readOrPoll(fd uintptr) bool {
	w.n, w.err = unix.Read(int(fd), w.buf)
	if w.err == unix.EAGAIN && time.Until(w.until) >= udpPollWindow {
		// A short wait can wake the calling Oak thread directly. A queued
		// packet, including an empty one, takes only the read syscall.
		fds := [1]unix.PollFd{{Fd: int32(fd), Events: unix.POLLIN}}
		_, _ = unix.Poll(fds[:], int(udpPollWindow/time.Millisecond))
	}
	// On EAGAIN or interruption UDPConn.Read resumes with the same deadline.
	return true
}
