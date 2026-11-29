package main

import (
	"bytes"
	"net"
	"net/netip"
	"testing"
	"testing/synctest"
	"time"

	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/status"
)

func TestUDPPeerDelivery(t *testing.T) {
	addr := netip.MustParseAddrPort("[fe80::1%en0]:49152")
	data := []byte("ping")
	for _, tc := range []struct {
		name       string
		data, zone int
	}{
		{"exact", 4, 3}, {"short data", 3, 3}, {"short zone", 4, 2},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dst := [4]byte{42, 42, 42, 42}
			zone := [3]byte{7, 7, 7}
			peer := addrPortValue{Port: 19}
			guardD, guardZ, guardP := dst, zone, peer
			n, err := deliverDatagram(addr, data, dst[:tc.data], zone[:tc.zone], &peer)
			if tc.data < len(data) || tc.zone < len(addr.Addr().Zone()) {
				if n != 0 || err != tooLarge || dst != guardD || zone != guardZ || peer != guardP {
					t.Fatalf("short result %v %v, outputs %v %v %v", n, err, dst, zone, peer)
				}
				return
			}
			got, convErr := peer.addrPort(string(zone[:]))
			if err != nil || convErr != nil || n != 3<<32|4 || got != addr || !bytes.Equal(dst[:], data) {
				t.Fatalf("received %v %v, peer %v %v, data %s", n, err, got, convErr, dst)
			}
		})
	}
	for _, raw := range []string{"127.0.0.1:123", "[::1]:0", "[::ffff:127.0.0.1]:65535"} {
		want := netip.MustParseAddrPort(raw)
		v := addrPortValue{encodeIP(want.Addr()), want.Port()}
		if got, err := v.addrPort(""); err != nil || got != want {
			t.Fatalf("%s decoded as %s, %v", raw, got, err)
		}
	}
}

// These conversions run for every datagram. Keep the empty-zone path and
// copying a received interface name into caller storage free of heap traffic.
func TestUDPPeerAllocations(t *testing.T) {
	for _, raw := range []string{"127.0.0.1:53", "[::1]:53", "[fe80::1%en0]:53"} {
		want := netip.MustParseAddrPort(raw)
		input := addrPortValue{encodeIP(want.Addr()), want.Port()}
		var peer addrPortValue
		var data, dst [4]byte
		var zone [16]byte
		allocs := testing.AllocsPerRun(100, func() {
			addr, err := input.addrPort(want.Addr().Zone())
			if err != nil || addr != want {
				t.Fatal("unexpected UDP endpoint")
			}
			if _, err := deliverDatagram(addr, data[:], dst[:], zone[:], &peer); err != nil || peer != input {
				t.Fatal("could not deliver typed peer")
			}
		})
		if allocs != 0 {
			t.Errorf("%s: %v allocations per conversion and delivery", raw, allocs)
		}
	}
}

func TestUDPQueuedDeadline(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		s := &udpSocket{read: make(deadlineGate, 1), write: make(deadlineGate, 1)}
		// Stand in for reads and writes which are both still running.
		s.read <- struct{}{}
		s.write <- struct{}{}
		readDone, writeDone := make(chan error, 1), make(chan error, 1)
		fromDone := make(chan error, 1)
		start := time.Now()
		go func() {
			_, err := s.receive(nil, nil, 5)
			readDone <- err
		}()
		go func() {
			var peer addrPortValue
			_, err := s.receive(nil, &udpSource{peer: &peer}, 7)
			fromDone <- err
		}()
		go func() {
			_, err := s.send(netip.AddrPort{}, nil, 9)
			writeDone <- err
		}()
		if err := <-readDone; status.Code(err) != codes.DeadlineExceeded || time.Since(start) != 5*time.Millisecond {
			t.Fatalf("read deadline at %v: %v", time.Since(start), err)
		}
		if err := <-fromDone; status.Code(err) != codes.DeadlineExceeded || time.Since(start) != 7*time.Millisecond {
			t.Fatalf("read-from deadline at %v: %v", time.Since(start), err)
		}
		if err := <-writeDone; status.Code(err) != codes.DeadlineExceeded || time.Since(start) != 9*time.Millisecond {
			t.Fatalf("write deadline at %v: %v", time.Since(start), err)
		}
		if len(s.read) != 1 || len(s.write) != 1 {
			t.Fatal("timed-out callers displaced the owners")
		}
	})
}

func loopbackUDPSocket(t testing.TB) (*udpSocket, netip.AddrPort) {
	t.Helper()
	conn, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1)})
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { conn.Close() })
	local := conn.LocalAddr().(*net.UDPAddr).AddrPort()
	return newUDPSocket(conn), netip.AddrPortFrom(local.Addr().Unmap(), local.Port())
}

func TestUDPExpiredReadKeepsDatagram(t *testing.T) {
	s, addr := loopbackUDPSocket(t)
	if _, err := s.WriteToUDPAddrPort([]byte("x"), addr); err != nil {
		t.Fatal(err)
	}
	dst, zone := [1]byte{'!'}, [1]byte{'?'}
	peer := addrPortValue{Port: 80}
	original := peer
	if _, err := s.receive(dst[:], &udpSource{name: zone[:], peer: &peer}, 0); status.Code(err) != codes.DeadlineExceeded ||
		dst[0] != '!' || zone[0] != '?' || peer != original {
		t.Fatalf("expired read: err=%v data=%q zone=%q peer=%v", err, dst, zone, peer)
	}
	if n, err := s.receive(dst[:], &udpSource{name: zone[:], peer: &peer}, 1000); err != nil || n != 1 ||
		dst[0] != 'x' || zone[0] != '?' || peer.Port != addr.Port() {
		t.Fatalf("retry: n=%d err=%v data=%q zone=%q peer=%v", n, err, dst, zone, peer)
	}
}

func TestUDPConnectedPeer(t *testing.T) {
	server, addr := loopbackUDPSocket(t)
	client, err := dialUDP(addr.String(), 1000)
	if err != nil {
		t.Fatal(err)
	}
	defer client.Close()
	other, _ := loopbackUDPSocket(t)
	to := client.LocalAddr().(*net.UDPAddr).AddrPort()
	if _, err := other.WriteToUDPAddrPort([]byte("x"), to); err != nil {
		t.Fatal(err)
	}
	if n, err := client.send(netip.AddrPort{}, nil, 1000); err != nil || n != 0 {
		t.Fatalf("send empty: %d %v", n, err)
	}
	var sender addrPortValue
	if n, err := server.receive(nil, &udpSource{peer: &sender}, 1000); err != nil || n != 0 || sender.Port != to.Port() {
		t.Fatalf("empty request: %d %v from %v", n, err, sender)
	}
	// Only the dialed peer can fill this socket's receive queue.
	if _, err := server.WriteToUDPAddrPort([]byte("y"), to); err != nil {
		t.Fatal(err)
	}
	dst := [1]byte{'!'}
	if _, err := client.receive(dst[:], nil, 0); status.Code(err) != codes.DeadlineExceeded || dst[0] != '!' {
		t.Fatalf("expired read: %q %v", dst, err)
	}
	if n, err := client.receive(dst[:], nil, 1000); err != nil || n != 1 || dst[0] != 'y' {
		t.Fatalf("expected configured peer, got %q %d %v", dst, n, err)
	}
	if _, err := client.receive(dst[:], nil, 10); status.Code(err) != codes.DeadlineExceeded || dst[0] != 'y' {
		t.Fatalf("unexpected second packet: %q %v", dst, err)
	}
	if n, err := client.send(netip.AddrPort{}, []byte{'z'}, 1000); err != nil || n != 1 {
		t.Fatalf("send to peer: %d %v", n, err)
	}
	if n, err := server.receive(dst[:], nil, 1000); err != nil || n != 1 || dst[0] != 'z' {
		t.Fatalf("payload-only read on bound socket: %q %d %v", dst, n, err)
	}
	if _, err := client.send(addr, nil, 1000); err != udpFixedPeer {
		t.Fatalf("addressed send on dialed socket: %v", err)
	}
	if _, err := server.send(netip.AddrPort{}, nil, 1000); err != udpNeedsPeer {
		t.Fatalf("send on bound socket: %v", err)
	}
}

func TestUDPDialErrors(t *testing.T) {
	for _, tc := range []struct {
		address string
		timeout uint32
		code    codes.Code
	}{
		{"127.0.0.1", 1000, codes.InvalidArgument},
		{"127.0.0.1:oak-missing", 1000, codes.NotFound},
		{"127.0.0.1:1", 0, codes.DeadlineExceeded},
	} {
		s, err := dialUDP(tc.address, tc.timeout)
		if s != nil {
			s.Close()
			t.Fatalf("unexpected socket for %q", tc.address)
		}
		if status.Code(err) != tc.code {
			t.Fatalf("%q: %v, want %v", tc.address, err, tc.code)
		}
	}
}

func FuzzUDPConnectedDelivery(f *testing.F) {
	f.Add([]byte{}, uint8(0))
	f.Add([]byte("a"), uint8(0))
	f.Add([]byte("ping"), uint8(4))
	f.Add([]byte("ping"), uint8(12))
	f.Fuzz(func(t *testing.T, data []byte, capacity uint8) {
		if len(data) > 512 {
			return
		}
		server, addr := loopbackUDPSocket(t)
		client, err := dialUDP(addr.String(), 1000)
		if err != nil {
			t.Fatal(err)
		}
		defer client.Close()
		to := client.LocalAddr().(*net.UDPAddr).AddrPort()
		for _, packet := range [][]byte{data, []byte("!")} {
			if _, err := server.WriteToUDPAddrPort(packet, to); err != nil {
				t.Fatal(err)
			}
		}
		dst := bytes.Repeat([]byte{0xa5}, int(capacity)+1)
		want := bytes.Clone(dst)
		n, err := client.receive(dst[:capacity], nil, 1000)
		if len(data) > int(capacity) {
			if err != tooLarge || n != 0 {
				t.Fatalf("short receive: %d %v", n, err)
			}
		} else {
			copy(want, data)
			if err != nil || n != int64(len(data)) {
				t.Fatalf("receive: %d %v", n, err)
			}
		}
		if !bytes.Equal(dst, want) {
			t.Fatalf("buffer %x, want %x", dst, want)
		}
		if n, err := client.receive(dst[:1], nil, 1000); err != nil || n != 1 || dst[0] != '!' {
			t.Fatalf("next datagram: %d %v %x", n, err, dst[:1])
		}
	})
}

func BenchmarkUDPTypedLoopback(b *testing.B) {
	s, addr := loopbackUDPSocket(b)
	peer := addrPortValue{encodeIP(addr.Addr()), addr.Port()}
	payload := []byte("ping")
	var buf [4]byte
	var sender addrPortValue
	b.ReportAllocs()
	for b.Loop() {
		target, err := peer.addrPort("")
		if err != nil {
			b.Fatal(err)
		}
		if _, err := s.send(target, payload, 1000); err != nil {
			b.Fatal(err)
		}
		n, err := s.receive(buf[:], &udpSource{peer: &sender}, 1000)
		if err != nil || n != 4 || sender != peer || !bytes.Equal(buf[:], payload) {
			b.Fatalf("received %d bytes from %v, %v", n, sender, err)
		}
	}
}

func connectedUDPEcho(t testing.TB) func() {
	t.Helper()
	server, addr := loopbackUDPSocket(t)
	client, err := dialUDP(addr.String(), 1000)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { client.Close() })
	var request, reply [5]byte
	payload := []byte("ping")
	return func() {
		if n, err := client.send(netip.AddrPort{}, payload, 1000); err != nil || n != len(payload) {
			t.Fatalf("send: %d %v", n, err)
		}
		if err := server.SetDeadline(time.Now().Add(time.Second)); err != nil {
			t.Fatal(err)
		}
		n, peer, err := server.ReadFromUDPAddrPort(request[:])
		if err != nil || n != len(payload) {
			t.Fatalf("server read: %d %v", n, err)
		}
		if _, err := server.WriteToUDPAddrPort(request[:n], peer); err != nil {
			t.Fatal(err)
		}
		if n, err := client.receive(reply[:], nil, 1000); err != nil || n != int64(len(payload)) || !bytes.Equal(reply[:n], payload) {
			t.Fatalf("client receive: %d %v", n, err)
		}
	}
}

func TestUDPConnectedAllocations(t *testing.T) {
	if n := testing.AllocsPerRun(100, connectedUDPEcho(t)); n != 0 {
		t.Fatalf("connected UDP echo used %v allocations per exchange", n)
	}
}

func BenchmarkUDPConnectedEcho(b *testing.B) {
	exchange := connectedUDPEcho(b)
	b.ReportAllocs()
	for b.Loop() {
		exchange()
	}
}
