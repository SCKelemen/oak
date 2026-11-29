// The same four-byte loopback exchange, with a deadline for each operation.
package main

import (
	"net"
	"net/netip"
	"time"
)

func main() {
	conn, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1)})
	if err != nil {
		panic(err)
	}
	defer conn.Close()
	peer := netip.AddrPortFrom(netip.MustParseAddr("127.0.0.1"), uint16(conn.LocalAddr().(*net.UDPAddr).Port))
	payload := []byte("ping")
	var buf [5]byte // one spare byte to detect a truncated datagram
	for range 20_000 {
		if err := conn.SetWriteDeadline(time.Now().Add(time.Second)); err != nil {
			panic(err)
		}
		n, err := conn.WriteToUDPAddrPort(payload, peer)
		if err != nil || n != 4 {
			panic("send failed")
		}
		if err := conn.SetReadDeadline(time.Now().Add(time.Second)); err != nil {
			panic(err)
		}
		n, sender, err := conn.ReadFromUDPAddrPort(buf[:])
		if err != nil || n != 4 || sender.Port() != peer.Port() || !sender.Addr().IsLoopback() || sender.Addr().Zone() != "" || string(buf[:n]) != "ping" {
			panic("unexpected UDP response")
		}
	}
}
