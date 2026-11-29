// The same four-byte loopback exchange, with a deadline for each operation.
package main

import (
	"fmt"
	"net"
	"net/netip"
	"os"
	"time"

	"golang.org/x/net/ipv4"
)

// The independent echo peer serves each of the clients in the same way.
func echo(conn *net.UDPConn) error {
	fmt.Println(conn.LocalAddr())
	var buf [5]byte
	for {
		n, sender, err := conn.ReadFromUDPAddrPort(buf[:])
		if err != nil {
			return err
		}
		if _, err := conn.WriteToUDPAddrPort(buf[:n], sender); err != nil {
			return err
		}
	}
}

func batchEcho(conn *net.UDPConn) {
	c := ipv4.NewPacketConn(conn)
	var tx, rx [16]ipv4.Message
	var reply [16][5]byte
	for i := range tx {
		tx[i].Buffers = [][]byte{[]byte("ping")}
		rx[i].Buffers = [][]byte{reply[i][:]}
	}
	for i := 0; i < 20_000; i += len(tx) {
		for at := 0; at < len(tx); {
			if err := conn.SetWriteDeadline(time.Now().Add(time.Second)); err != nil {
				panic(err)
			}
			n, err := c.WriteBatch(tx[at:], 0)
			if err != nil || n <= 0 {
				panic("batch send failed")
			}
			at += n
		}
		for at := 0; at < len(rx); {
			if err := conn.SetReadDeadline(time.Now().Add(time.Second)); err != nil {
				panic(err)
			}
			n, err := c.ReadBatch(rx[at:], 0)
			if err != nil || n <= 0 {
				panic("batch receive failed")
			}
			at += n
		}
		for i := range rx {
			if rx[i].N != 4 || string(reply[i][:4]) != "ping" {
				panic("unexpected batch response")
			}
		}
	}
}

func main() {
	if len(os.Args) == 3 && (os.Args[1] == "--connected" || os.Args[1] == "--connected-burst" || os.Args[1] == "--batch") {
		peer := netip.MustParseAddrPort(os.Args[2])
		conn, err := net.DialUDP("udp4", nil, net.UDPAddrFromAddrPort(peer))
		if err != nil {
			panic(err)
		}
		defer conn.Close()
		if os.Args[1] == "--batch" {
			batchEcho(conn)
			return
		}
		var buf [5]byte
		burst := 1
		if os.Args[1] == "--connected-burst" {
			burst = 16
		}
		for i := 0; i < 20_000; i += burst {
			for range burst {
				if err := conn.SetWriteDeadline(time.Now().Add(time.Second)); err != nil {
					panic(err)
				}
				if n, err := conn.Write([]byte("ping")); err != nil || n != 4 {
					panic("send failed")
				}
			}
			for range burst {
				if err := conn.SetReadDeadline(time.Now().Add(time.Second)); err != nil {
					panic(err)
				}
				if n, err := conn.Read(buf[:]); err != nil || n != 4 || string(buf[:n]) != "ping" {
					panic("unexpected UDP response")
				}
			}
		}
		return
	}
	conn, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1)})
	if err != nil {
		panic(err)
	}
	defer conn.Close()
	peer := netip.AddrPortFrom(netip.MustParseAddr("127.0.0.1"), uint16(conn.LocalAddr().(*net.UDPAddr).Port))
	burst := 1
	if len(os.Args) == 2 {
		switch os.Args[1] {
		case "--echo":
			panic(echo(conn))
		case "--burst":
			burst = 16
		default:
			peer = netip.MustParseAddrPort(os.Args[1])
		}
	}
	payload := []byte("ping")
	var buf [5]byte // one spare byte to detect a truncated datagram
	for i := 0; i < 20_000; i += burst {
		for range burst {
			if err := conn.SetWriteDeadline(time.Now().Add(time.Second)); err != nil {
				panic(err)
			}
			n, err := conn.WriteToUDPAddrPort(payload, peer)
			if err != nil || n != 4 {
				panic("send failed")
			}
		}
		for range burst {
			if err := conn.SetReadDeadline(time.Now().Add(time.Second)); err != nil {
				panic(err)
			}
			n, sender, err := conn.ReadFromUDPAddrPort(buf[:])
			if err != nil || n != 4 || sender.Port() != peer.Port() || !sender.Addr().IsLoopback() || sender.Addr().Zone() != "" || string(buf[:n]) != "ping" {
				panic("unexpected UDP response")
			}
		}
	}
}
