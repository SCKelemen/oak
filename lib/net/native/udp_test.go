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
		s := newUDPSocket(nil)
		// Stand in for reads and writes which are both still running.
		s.read <- struct{}{}
		s.write <- struct{}{}
		readDone, writeDone := make(chan error, 1), make(chan error, 1)
		start := time.Now()
		go func() {
			_, err := s.receive(nil, nil, nil, 5)
			readDone <- err
		}()
		go func() {
			_, err := s.send(netip.AddrPort{}, nil, 9)
			writeDone <- err
		}()
		if err := <-readDone; status.Code(err) != codes.DeadlineExceeded || time.Since(start) != 5*time.Millisecond {
			t.Fatalf("read deadline at %v: %v", time.Since(start), err)
		}
		if err := <-writeDone; status.Code(err) != codes.DeadlineExceeded || time.Since(start) != 9*time.Millisecond {
			t.Fatalf("write deadline at %v: %v", time.Since(start), err)
		}
		if len(s.read) != 1 || len(s.write) != 1 {
			t.Fatal("timed-out callers displaced the owners")
		}
	})
}

func BenchmarkUDPTypedLoopback(b *testing.B) {
	conn, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1)})
	if err != nil {
		b.Fatal(err)
	}
	defer conn.Close()
	s := newUDPSocket(conn)
	addr := conn.LocalAddr().(*net.UDPAddr).AddrPort().Addr().Unmap()
	peer := addrPortValue{encodeIP(addr), uint16(conn.LocalAddr().(*net.UDPAddr).Port)}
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
		n, err := s.receive(buf[:], nil, &sender, 1000)
		if err != nil || n != 4 || sender != peer || !bytes.Equal(buf[:], payload) {
			b.Fatalf("received %d bytes from %v, %v", n, sender, err)
		}
	}
}
