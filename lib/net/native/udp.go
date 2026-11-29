package main

import (
	"context"
	"errors"
	"net"
	"net/netip"
	"time"

	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/status"
)

// Mirrors net.AddrPort. All fields use the same native alignment as Oak.
type addrPortValue struct {
	IP   ipValue
	Port uint16
}

func (v addrPortValue) addrPort(zone string) (netip.AddrPort, error) {
	ip := v.IP.addr()
	if !ip.IsValid() || (zone != "" && !ip.Is6()) {
		return netip.AddrPort{}, invalid
	}
	return netip.AddrPortFrom(ip.WithZone(zone), v.Port), nil
}

var udpSockets handles[*udpSocket]
var udpNeedsPeer = status.Error(codes.FailedPrecondition, "UDP send requires a dialed socket")
var udpBatchNeedsPeer = status.Error(codes.FailedPrecondition, "UDP batch requires a dialed socket")
var udpFixedPeer = status.Error(codes.FailedPrecondition, "dialed UDP socket already has a peer")

type udpSocket struct {
	*net.UDPConn
	read, write deadlineGate
	readWait    udpReadWait
	batches     udpBatchState
	scratch     []byte // held by the current reader, at most 64 KiB
}

func newUDPSocket(conn *net.UDPConn) *udpSocket {
	s := &udpSocket{UDPConn: conn, read: make(deadlineGate, 1), write: make(deadlineGate, 1)}
	s.readWait.init(conn)
	return s
}

func dialUDP(address string, ms uint32) (*udpSocket, error) {
	ctx, cancel := deadline(ms)
	defer cancel()
	conn, err := (&net.Dialer{}).DialContext(ctx, "udp", address)
	if err != nil {
		return nil, resolverError(err)
	}
	return newUDPSocket(conn.(*net.UDPConn)), nil
}

// Go deadlines belong to the socket. Only the owner may change its direction's
// deadline, and time spent waiting counts toward the caller's timeout.
type deadlineGate chan struct{}

func (g deadlineGate) enter(until time.Time) error {
	select {
	case g <- struct{}{}:
		return nil
	default:
	}
	timer := time.NewTimer(time.Until(until))
	defer timer.Stop()
	select {
	case g <- struct{}{}:
		if !time.Now().Before(until) {
			g.leave()
			return context.DeadlineExceeded
		}
		return nil
	case <-timer.C:
		return context.DeadlineExceeded
	}
}

func (g deadlineGate) leave() { <-g }

func (s *udpSocket) send(peer netip.AddrPort, data []byte, ms uint32) (int, error) {
	if len(data) > 65535 {
		return 0, tooLarge
	}
	until := time.Now().Add(time.Duration(ms) * time.Millisecond)
	if err := s.write.enter(until); err != nil {
		return 0, networkError(err)
	}
	defer s.write.leave()
	if err := s.SetWriteDeadline(until); err != nil {
		return 0, networkError(err)
	}
	// A zero AddrPort selects the default peer established by dialUDP.
	if !peer.IsValid() {
		if s.RemoteAddr() == nil {
			return 0, udpNeedsPeer
		}
		n, err := s.Write(data)
		return n, networkError(err)
	}
	n, err := s.WriteToUDPAddrPort(data, peer)
	if err != nil && errors.Is(err, net.ErrWriteToConnected) {
		return 0, udpFixedPeer
	}
	return n, networkError(err)
}

// With a typed peer, name receives its zone. Otherwise name receives the full
// sender address. A nil source requests just the payload.
type udpSource struct {
	name []byte
	peer *addrPortValue
}

func (s *udpSocket) receive(dst []byte, source *udpSource, ms uint32) (int64, error) {
	until := time.Now().Add(time.Duration(ms) * time.Millisecond)
	if err := s.read.enter(until); err != nil {
		return 0, networkError(err)
	}
	defer s.read.leave()
	if err := s.SetReadDeadline(until); err != nil {
		return 0, networkError(err)
	}
	// One spare byte distinguishes an exact fit from a truncated datagram.
	need := min(len(dst), 65535) + 1
	if need > len(s.scratch) {
		s.scratch = make([]byte, max(need, min(2*len(s.scratch), 65536)))
	}
	s.readWait.beforeRead(until)
	if source == nil {
		n, err := s.readPayload(s.scratch[:need], until)
		if err != nil {
			return 0, networkError(err)
		}
		if n > len(dst) {
			return 0, tooLarge
		}
		return int64(copy(dst, s.scratch[:n])), nil
	}
	n, addr, err := s.ReadFromUDPAddrPort(s.scratch[:need])
	if err != nil {
		return 0, networkError(err)
	}
	return deliverDatagram(addr, s.scratch[:n], dst, source.name, source.peer)
}

func deliverDatagram(addr netip.AddrPort, data, dst, name []byte, peer *addrPortValue) (int64, error) {
	if len(data) > len(dst) {
		return 0, tooLarge
	}
	var nameSize int
	if peer == nil {
		var local [64]byte
		text := addr.AppendTo(local[:0])
		if len(text) > len(name) {
			return 0, tooLarge
		}
		nameSize = copy(name, text)
	} else {
		zone := addr.Addr().Zone()
		if len(zone) > len(name) {
			return 0, tooLarge
		}
		nameSize = copy(name, zone)
		*peer = addrPortValue{IP: encodeIP(addr.Addr()), Port: addr.Port()}
	}
	copy(dst, data)
	return int64(nameSize)<<32 | int64(len(data)), nil
}
