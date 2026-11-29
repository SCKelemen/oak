package main

import (
	"bytes"
	"net"
	"slices"
	"testing"
	"testing/synctest"
	"time"

	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/status"
)

func TestUDPBatchWire(t *testing.T) {
	for _, network := range []string{"udp4", "udp6"} {
		t.Run(network, func(t *testing.T) {
			ip := net.IPv4(127, 0, 0, 1)
			if network == "udp6" {
				ip = net.IPv6loopback
			}
			server, err := net.ListenUDP(network, &net.UDPAddr{IP: ip})
			if err != nil {
				if network == "udp6" {
					t.Skipf("IPv6 loopback unavailable: %v", err)
				}
				t.Fatal(err)
			}
			defer server.Close()
			client := dialLoopbackUDP(t, server.LocalAddr().(*net.UDPAddr).AddrPort())
			data := []byte("----a---bc--defg")
			sizes := []uint32{0, 1, 2, 4}
			for at := 0; at < len(sizes); {
				n, err := client.batch(true, data[at*4:], 4, sizes[at:], 1000)
				if err != nil || n < 1 || n > len(sizes)-at {
					t.Fatalf("send at %d: %d %v", at, n, err)
				}
				at += n
			}
			if err := server.SetDeadline(time.Now().Add(time.Second)); err != nil {
				t.Fatal(err)
			}
			for i, size := range sizes {
				var buf [8]byte
				n, from, err := server.ReadFromUDPAddrPort(buf[:])
				if err != nil || n != int(size) || !bytes.Equal(buf[:n], data[i*4:i*4+n]) {
					t.Fatalf("packet %d: %d %q %v", i, n, buf, err)
				}
				if _, err := server.WriteToUDPAddrPort(buf[:n], from); err != nil {
					t.Fatal(err)
				}
			}
			dst := bytes.Repeat([]byte{'!'}, 13)
			report := []uint32{99, 99, 99, 99, 99}
			for at := 0; at < len(sizes); {
				n, err := client.batch(false, dst[at*3:], 3, report[at:4], 1000)
				if err != nil || n < 1 || n > len(sizes)-at {
					t.Fatalf("receive at %d: %d %v", at, n, err)
				}
				at += n
				if report[at] != 99 || dst[at*3] != '!' {
					t.Fatal("receive changed an unreported slot")
				}
			}
			if !slices.Equal(report[:4], sizes) || string(dst) != "!!!a!!bc!def!" {
				t.Fatalf("sizes %v, slots %q", report, dst)
			}
		})
	}
}

func TestUDPBatchValidation(t *testing.T) {
	server, addr := loopbackUDPSocket(t)
	client := dialLoopbackUDP(t, addr)
	if n, err := client.batch(true, nil, 0, nil, 0); n != 0 || err != nil {
		t.Fatalf("empty batch: %d %v", n, err)
	}
	if _, err := server.batch(false, nil, 0, []uint32{0}, 100); status.Code(err) != codes.FailedPrecondition {
		t.Fatal(err)
	}
	for _, tc := range []struct {
		write bool
		width uint32
		sizes []uint32
	}{
		{true, 1, []uint32{1, 2}}, // the invalid second slot must prevent the first send
		{false, 2, []uint32{91, 92}},
		{false, ^uint32(0), []uint32{93, 94}},
		{true, 0, make([]uint32, maxUDPBatch+1)},
	} {
		data := []byte("xy")
		guard := slices.Clone(tc.sizes)
		if n, err := client.batch(tc.write, data, tc.width, tc.sizes, 1000); n != 0 || err != invalid ||
			string(data) != "xy" || !slices.Equal(tc.sizes, guard) {
			t.Fatalf("invalid layout changed outputs: %d %v %q %v", n, err, data, tc.sizes)
		}
	}
	if n, err := client.batch(true, nil, 0, []uint32{0}, 1000); err != nil || n != 1 {
		t.Fatalf("send empty datagram: %d %v", n, err)
	}
	if err := server.SetDeadline(time.Now().Add(time.Second)); err != nil {
		t.Fatal(err)
	}
	var buf [1]byte
	n, from, err := server.ReadFromUDPAddrPort(buf[:])
	if err != nil || n != 0 {
		t.Fatalf("expected just the empty datagram, got %d %v", n, err)
	}
	if _, err := server.WriteToUDPAddrPort([]byte("body"), from); err != nil {
		t.Fatal(err)
	}
	report := []uint32{99}
	if n, err := client.batch(false, nil, 0, report, 0); n != 0 || status.Code(err) != codes.DeadlineExceeded || report[0] != 99 {
		t.Fatalf("expired receive: %d %v %v", n, err, report)
	}
	if n, err := client.batch(false, nil, 0, report, 1000); err != nil || n != 1 || report[0] != 4 {
		t.Fatalf("zero-width retry: %d %v %v", n, err, report)
	}
}

func TestUDPBatchQueuedDeadline(t *testing.T) {
	_, addr := loopbackUDPSocket(t)
	client := dialLoopbackUDP(t, addr)
	synctest.Test(t, func(t *testing.T) {
		client.read, client.write = make(deadlineGate, 1), make(deadlineGate, 1)
		client.read <- struct{}{}
		client.write <- struct{}{}
		defer client.read.leave()
		defer client.write.leave()
		for _, write := range []bool{false, true} {
			start := time.Now()
			n, err := client.batch(write, nil, 0, []uint32{0}, 7)
			if n != 0 || status.Code(err) != codes.DeadlineExceeded || time.Since(start) != 7*time.Millisecond {
				t.Fatalf("queued batch: %d %v after %v", n, err, time.Since(start))
			}
		}
	})
}

func TestUDPBatchPartialSend(t *testing.T) {
	server, addr := loopbackUDPSocket(t)
	client := dialLoopbackUDP(t, addr)
	// The second payload exceeds the IPv4 wire limit. Retry from the first
	// unsent slot, then verify that the first datagram was delivered only once.
	const width = 65535
	data := make([]byte, 2*width)
	data[0], data[width] = 'a', 'b'
	sizes := []uint32{1, width}
	n, err := client.batch(true, data, width, sizes, 1000)
	if n != 1 || err != nil {
		t.Fatalf("partial send: %d %v", n, err)
	}
	sizes[1] = 1
	if n, err := client.batch(true, data[width:], width, sizes[1:], 1000); n != 1 || err != nil {
		t.Fatalf("retry: %d %v", n, err)
	}
	var buf [2]byte
	for _, want := range []byte("ab") {
		n, err := server.receive(buf[:], nil, 1000)
		if err != nil || n != 1 || buf[0] != want {
			t.Fatalf("expected %c, got %q %d %v", want, buf, n, err)
		}
	}
}

func FuzzUDPBatchSlots(f *testing.F) {
	f.Add([]byte{0, 1, 4, 5}, uint8(4))
	f.Add([]byte{0, 23}, uint8(0))
	f.Add(bytes.Repeat([]byte{3}, maxUDPBatch), uint8(8))
	f.Fuzz(func(t *testing.T, input []byte, w uint8) {
		if len(input) == 0 || len(input) > maxUDPBatch {
			return
		}
		server, addr := loopbackUDPSocket(t)
		client := dialLoopbackUDP(t, addr)
		to := client.LocalAddr().(*net.UDPAddr).AddrPort()
		width := int(w % 32)
		dst := bytes.Repeat([]byte{0xfe}, len(input)*width+1)
		want := slices.Clone(dst)
		sizes := make([]uint32, len(input))
		wantSizes := make([]uint32, len(input))
		for i, b := range input {
			n := int(b % 33)
			data := bytes.Repeat([]byte{byte(i)}, n)
			if _, err := server.WriteToUDPAddrPort(data, to); err != nil {
				t.Fatal(err)
			}
			copy(want[i*width:(i+1)*width], data)
			wantSizes[i] = uint32(n)
		}
		for at := 0; at < len(sizes); {
			n, err := client.batch(false, dst[at*width:], uint32(width), sizes[at:], 1000)
			if err != nil || n < 1 || n > len(sizes)-at {
				t.Fatalf("batch at %d: %d %v", at, n, err)
			}
			at += n
		}
		if !bytes.Equal(dst, want) || !slices.Equal(sizes, wantSizes) {
			t.Fatalf("sizes %v, want %v; slots %x, want %x", sizes, wantSizes, dst, want)
		}
	})
}

func udpBatchEcho(t testing.TB) func() {
	t.Helper()
	server, addr := loopbackUDPSocket(t)
	client := dialLoopbackUDP(t, addr)
	var tx, rx [16]byte
	var lengths, received [16]uint32
	for i := range tx {
		tx[i], lengths[i] = byte(i+1), 1
	}
	return func() {
		for at := 0; at < len(tx); {
			n, err := client.batch(true, tx[at:], 1, lengths[at:], 1000)
			if err != nil || n <= 0 {
				t.Fatalf("send: %d %v", n, err)
			}
			at += n
		}
		if err := server.SetDeadline(time.Now().Add(time.Second)); err != nil {
			t.Fatal(err)
		}
		var buf [2]byte
		for range tx {
			n, from, err := server.ReadFromUDPAddrPort(buf[:])
			if err != nil || n != 1 {
				t.Fatalf("echo read: %d %v", n, err)
			}
			if _, err := server.WriteToUDPAddrPort(buf[:n], from); err != nil {
				t.Fatal(err)
			}
		}
		for at := 0; at < len(rx); {
			n, err := client.batch(false, rx[at:], 1, received[at:], 1000)
			if err != nil || n <= 0 {
				t.Fatalf("receive: %d %v", n, err)
			}
			at += n
		}
		if rx != tx || received != lengths {
			t.Fatalf("echo mismatch: %v %v", rx, received)
		}
	}
}

func TestUDPBatchAllocations(t *testing.T) {
	if n := testing.AllocsPerRun(30, udpBatchEcho(t)); n != 0 {
		t.Fatalf("16-packet echo allocated %v times per burst", n)
	}
}

func BenchmarkUDPBatchEcho16(b *testing.B) {
	exchange := udpBatchEcho(b)
	exchange() // initialize socket state before measuring the reusable buffers
	b.ReportAllocs()
	for b.Loop() {
		exchange()
	}
}
