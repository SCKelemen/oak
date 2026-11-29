// The same four-byte loopback exchange, with a deadline for each operation.
package main

import (
	"fmt"
	"net"
	"net/netip"
	"os"
	"time"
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

func main() {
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
