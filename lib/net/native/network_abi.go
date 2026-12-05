package main

/*
#include <stdint.h>
#include <stddef.h>
*/
import "C"

import (
	"context"
	"crypto/tls"
	"net"
	"net/netip"
	"sync"
	"unsafe"

	"github.com/quic-go/quic-go"
)

func addHandle[T any](table *handles[T], value T, err error) C.int64_t {
	if err != nil {
		return result(0, networkError(err))
	}
	return result(table.add(value), nil)
}

//export oak_http_client
func oak_http_client(protocol, version C.uint32_t, roots unsafe.Pointer, n C.size_t) C.int64_t {
	rootPath, ok := checkedTextAt(roots, n)
	if !ok {
		return result(0, invalid)
	}
	c, err := newHTTPClient(uint32(protocol), uint32(version), rootPath)
	return addHandle(&webClients, c, err)
}

type fetchResult struct {
	info responseInfo
	err  error
}

var httpCompletions = sync.Pool{New: func() any { return make(chan fetchResult, 1) }}

// An exported C call runs on the Oak caller's locked OS thread. Let Go's
// network poller resume the exchange on any worker. Joining here also bounds
// every access to the caller's spans by the lifetime of this ABI call.
func fetchFromOak(c *httpClient, ctx context.Context, method, url, media string, body, dst []byte, direct bool) (responseInfo, error) {
	done := httpCompletions.Get().(chan fetchResult)
	go func() {
		info, err := c.fetchBody(ctx, method, url, media, body, dst, direct)
		done <- fetchResult{info, err}
	}()
	res := <-done
	httpCompletions.Put(done)
	return res.info, res.err
}

//export oak_http_fetch
func oak_http_fetch(id C.int64_t, m unsafe.Pointer, mn C.size_t, u unsafe.Pointer, un C.size_t, ct unsafe.Pointer, cn C.size_t, p unsafe.Pointer, n C.size_t, out unsafe.Pointer, cap C.size_t, meta unsafe.Pointer, count C.size_t, ms C.uint32_t) C.int64_t {
	return oak_http_fetch_mode(id, m, mn, u, un, ct, cn, p, n, out, cap, meta, count, ms, 0)
}

//export oak_http_fetch_mode
func oak_http_fetch_mode(id C.int64_t, m unsafe.Pointer, mn C.size_t, u unsafe.Pointer, un C.size_t, ct unsafe.Pointer, cn C.size_t, p unsafe.Pointer, n C.size_t, out unsafe.Pointer, cap C.size_t, meta unsafe.Pointer, count C.size_t, ms, direct C.uint32_t) C.int64_t {
	c, ok := webClients.get(int64(id))
	if !ok {
		return result(0, expired)
	}
	method, ok1 := checkedTextAt(m, mn)
	urlStr, ok2 := checkedTextAt(u, un)
	media, ok3 := checkedTextAt(ct, cn)
	body, ok4 := checkedBytesAt(p, n)
	dst, ok5 := checkedBytesAt(out, cap)
	if count != 4 || meta == nil || !ok1 || !ok2 || !ok3 || !ok4 || !ok5 {
		return result(0, invalid)
	}
	ctx, cancel := deadline(uint32(ms))
	defer cancel()
	info, err := fetchFromOak(c, ctx, method, urlStr, media, body, dst, direct != 0)
	if err != nil {
		return result(0, err)
	}
	*(*[4]uint32)(meta) = [4]uint32{info.status, info.size, info.protocol, info.tls}
	return 0
}

//export oak_http_client_close
func oak_http_client_close(id C.int64_t) {
	if c, ok := webClients.take(int64(id)); ok {
		c.close()
	}
}

//export oak_tcp_listen
func oak_tcp_listen(a unsafe.Pointer, an C.size_t, c unsafe.Pointer, cn C.size_t, k unsafe.Pointer, kn C.size_t) C.int64_t {
	addr, ok1 := checkedTextAt(a, an)
	cert, ok2 := checkedTextAt(c, cn)
	key, ok3 := checkedTextAt(k, kn)
	if !ok1 || !ok2 || !ok3 {
		return result(0, invalid)
	}
	var conf *tls.Config
	if cn != 0 || kn != 0 {
		var err error
		conf, err = serverTLS(cert, key, "")
		if err != nil {
			return result(0, err)
		}
	}
	ln, err := net.Listen("tcp", addr)
	if err == nil && conf != nil {
		ln = tls.NewListener(ln, conf)
	}
	return addHandle(&tcpListeners, ln, err)
}

//export oak_tcp_accept
func oak_tcp_accept(id C.int64_t) C.int64_t {
	ln, ok := tcpListeners.get(int64(id))
	if !ok {
		return result(0, expired)
	}
	conn, err := ln.Accept()
	return addHandle[byteStream](&byteStreams, conn, err)
}

//export oak_tcp_dial
func oak_tcp_dial(a unsafe.Pointer, an C.size_t, secure, version C.uint32_t, roots unsafe.Pointer, rn C.size_t, ms C.uint32_t) C.int64_t {
	addr, ok1 := checkedTextAt(a, an)
	rootPath, ok2 := checkedTextAt(roots, rn)
	if !ok1 || !ok2 {
		return result(0, invalid)
	}
	ctx, cancel := deadline(uint32(ms))
	defer cancel()
	var conn net.Conn
	var err error
	if secure != 0 {
		conf, e := clientTLS(uint32(version), rootPath)
		if e != nil {
			return result(0, e)
		}
		conn, err = (&tls.Dialer{Config: conf}).DialContext(ctx, "tcp", addr)
	} else {
		conn, err = (&net.Dialer{}).DialContext(ctx, "tcp", addr)
	}
	return addHandle[byteStream](&byteStreams, conn, err)
}

//export oak_tcp_stop
func oak_tcp_stop(id C.int64_t) {
	if ln, ok := tcpListeners.take(int64(id)); ok {
		_ = ln.Close()
	}
}

//export oak_net_stream_io
func oak_net_stream_io(id C.int64_t, p unsafe.Pointer, n C.size_t, write, ms C.uint32_t) C.int64_t {
	s, ok := byteStreams.get(int64(id))
	if !ok {
		return result(0, expired)
	}
	buf, ok := checkedBytesAt(p, n)
	if !ok {
		return result(0, invalid)
	}
	count, err := streamIO(s, buf, write != 0, uint32(ms))
	return result(int64(count), err)
}

//export oak_net_stream_finish
func oak_net_stream_finish(id C.int64_t) C.int64_t {
	s, ok := byteStreams.get(int64(id))
	if !ok {
		return result(0, expired)
	}
	if q, ok := s.(*quic.Stream); ok {
		return result(0, networkError(q.Close()))
	}
	if c, ok := s.(interface{ CloseWrite() error }); ok {
		return result(0, networkError(c.CloseWrite()))
	}
	return result(0, invalid)
}

//export oak_net_stream_close
func oak_net_stream_close(id C.int64_t) {
	if s, ok := byteStreams.take(int64(id)); ok {
		if q, ok := s.(*quic.Stream); ok {
			q.CancelRead(0)
		}
		_ = s.Close()
	}
}

//export oak_udp_bind
func oak_udp_bind(p unsafe.Pointer, n C.size_t) C.int64_t {
	addrStr, ok := checkedTextAt(p, n)
	if !ok {
		return result(0, invalid)
	}
	addr, err := net.ResolveUDPAddr("udp", addrStr)
	if err != nil {
		return result(0, invalid)
	}
	conn, err := net.ListenUDP("udp", addr)
	if err != nil {
		return result(0, networkError(err))
	}
	return result(udpSockets.add(newUDPSocket(conn)), nil)
}

//export oak_udp_send
func oak_udp_send(id C.int64_t, a unsafe.Pointer, an C.size_t, p unsafe.Pointer, n C.size_t, ms C.uint32_t) C.int64_t {
	s, ok := udpSockets.get(int64(id))
	if !ok {
		return result(0, expired)
	}
	addrStr, ok1 := checkedTextAt(a, an)
	payload, ok2 := checkedBytesAt(p, n)
	if !ok1 || !ok2 {
		return result(0, invalid)
	}
	addr, err := netip.ParseAddrPort(addrStr)
	if err != nil {
		return result(0, invalid)
	}
	sent, err := s.send(addr, payload, uint32(ms))
	return result(int64(sent), err)
}

//export oak_udp_dial
func oak_udp_dial(p unsafe.Pointer, n C.size_t, ms C.uint32_t) C.int64_t {
	addrStr, ok := checkedTextAt(p, n)
	if !ok {
		return result(0, invalid)
	}
	s, err := dialUDP(addrStr, uint32(ms))
	return addHandle(&udpSockets, s, err)
}

//export oak_udp_send_connected
func oak_udp_send_connected(id C.int64_t, p unsafe.Pointer, n C.size_t, ms C.uint32_t) C.int64_t {
	s, ok := udpSockets.get(int64(id))
	if !ok {
		return result(0, expired)
	}
	payload, ok := checkedBytesAt(p, n)
	if !ok {
		return result(0, invalid)
	}
	sent, err := s.send(netip.AddrPort{}, payload, uint32(ms))
	return result(int64(sent), err)
}

//export oak_udp_receive_payload
func oak_udp_receive_payload(id C.int64_t, p unsafe.Pointer, n C.size_t, ms C.uint32_t) C.int64_t {
	s, ok := udpSockets.get(int64(id))
	if !ok {
		return result(0, expired)
	}
	dst, ok := checkedBytesAt(p, n)
	if !ok {
		return result(0, invalid)
	}
	return result(s.receive(dst, nil, uint32(ms)))
}

//export oak_udp_batch
func oak_udp_batch(id C.int64_t, writing C.uint32_t, p unsafe.Pointer, n C.size_t, width C.uint32_t, sizes unsafe.Pointer, count C.size_t, ms C.uint32_t) C.int64_t {
	s, ok := udpSockets.get(int64(id))
	if !ok {
		return result(0, expired)
	}
	buf, ok := checkedBytesAt(p, n)
	if !ok || count > maxUDPBatch || (count > 0 && sizes == nil) {
		return result(0, invalid)
	}
	var sizeSlice []uint32
	if count > 0 {
		sizeSlice = unsafe.Slice((*uint32)(sizes), int(count))
	}
	done, err := s.batch(writing != 0, buf, uint32(width), sizeSlice, uint32(ms))
	return result(int64(done), err)
}

//export oak_udp_send_addr_port
func oak_udp_send_addr_port(id C.int64_t, peer unsafe.Pointer, count C.size_t, zone unsafe.Pointer, zn C.size_t, p unsafe.Pointer, n C.size_t, ms C.uint32_t) C.int64_t {
	s, ok := udpSockets.get(int64(id))
	if !ok {
		return result(0, expired)
	}
	zoneStr, ok1 := checkedTextAt(zone, zn)
	payload, ok2 := checkedBytesAt(p, n)
	if count != 1 || peer == nil || !ok1 || !ok2 {
		return result(0, invalid)
	}
	addr, err := (*addrPortValue)(peer).addrPort(zoneStr)
	if err != nil {
		return result(0, err)
	}
	sent, err := s.send(addr, payload, uint32(ms))
	return result(int64(sent), err)
}

//export oak_udp_receive
func oak_udp_receive(id C.int64_t, p unsafe.Pointer, n C.size_t, peer unsafe.Pointer, pn C.size_t, ms C.uint32_t) C.int64_t {
	s, ok := udpSockets.get(int64(id))
	if !ok {
		return result(0, expired)
	}
	dst, ok1 := checkedBytesAt(p, n)
	peerBuf, ok2 := checkedBytesAt(peer, pn)
	if !ok1 || !ok2 {
		return result(0, invalid)
	}
	return result(s.receive(dst, &udpSource{name: peerBuf}, uint32(ms)))
}

//export oak_udp_receive_addr_port
func oak_udp_receive_addr_port(id C.int64_t, p unsafe.Pointer, n C.size_t, peer unsafe.Pointer, count C.size_t, zone unsafe.Pointer, zn C.size_t, ms C.uint32_t) C.int64_t {
	s, ok := udpSockets.get(int64(id))
	if !ok {
		return result(0, expired)
	}
	dst, ok1 := checkedBytesAt(p, n)
	zoneBuf, ok2 := checkedBytesAt(zone, zn)
	if count != 1 || peer == nil || !ok1 || !ok2 {
		return result(0, invalid)
	}
	return result(s.receive(dst, &udpSource{name: zoneBuf, peer: (*addrPortValue)(peer)}, uint32(ms)))
}

//export oak_udp_close
func oak_udp_close(id C.int64_t) {
	if s, ok := udpSockets.take(int64(id)); ok {
		_ = s.Close()
	}
}

//export oak_net_port
func oak_net_port(id C.int64_t) C.int64_t {
	if s, ok := udpSockets.get(int64(id)); ok {
		return C.int64_t(s.LocalAddr().(*net.UDPAddr).Port)
	}
	if ln, ok := tcpListeners.get(int64(id)); ok {
		return C.int64_t(ln.Addr().(*net.TCPAddr).Port)
	}
	if ln, ok := quicListeners.get(int64(id)); ok {
		return C.int64_t(ln.Addr().(*net.UDPAddr).Port)
	}
	return result(0, expired)
}

//export oak_quic_listen
func oak_quic_listen(a unsafe.Pointer, an C.size_t, c unsafe.Pointer, cn C.size_t, k unsafe.Pointer, kn C.size_t, proto unsafe.Pointer, pn C.size_t) C.int64_t {
	addr, ok1 := checkedTextAt(a, an)
	cert, ok2 := checkedTextAt(c, cn)
	key, ok3 := checkedTextAt(k, kn)
	alpn, ok4 := checkedTextAt(proto, pn)
	if pn == 0 || pn > 255 || !ok1 || !ok2 || !ok3 || !ok4 {
		return result(0, invalid)
	}
	conf, err := serverTLS(cert, key, alpn)
	if err != nil {
		return result(0, err)
	}
	ln, err := quic.ListenAddr(addr, conf, nil)
	return addHandle(&quicListeners, ln, err)
}

//export oak_quic_accept
func oak_quic_accept(id C.int64_t, ms C.uint32_t) C.int64_t {
	ln, ok := quicListeners.get(int64(id))
	if !ok {
		return result(0, expired)
	}
	ctx, cancel := deadline(uint32(ms))
	defer cancel()
	conn, err := ln.Accept(ctx)
	return addHandle(&quicConns, conn, err)
}

//export oak_quic_dial
func oak_quic_dial(a unsafe.Pointer, an C.size_t, proto unsafe.Pointer, pn C.size_t, roots unsafe.Pointer, rn C.size_t, ms C.uint32_t) C.int64_t {
	addr, ok1 := checkedTextAt(a, an)
	alpn, ok2 := checkedTextAt(proto, pn)
	rootPath, ok3 := checkedTextAt(roots, rn)
	if pn == 0 || pn > 255 || !ok1 || !ok2 || !ok3 {
		return result(0, invalid)
	}
	conf, err := clientTLS(13, rootPath)
	if err != nil {
		return result(0, err)
	}
	conf.NextProtos = []string{alpn}
	ctx, cancel := deadline(uint32(ms))
	defer cancel()
	conn, err := quic.DialAddr(ctx, addr, conf, nil)
	return addHandle(&quicConns, conn, err)
}

//export oak_quic_stream
func oak_quic_stream(id C.int64_t, open, ms C.uint32_t) C.int64_t {
	conn, ok := quicConns.get(int64(id))
	if !ok {
		return result(0, expired)
	}
	ctx, cancel := deadline(uint32(ms))
	defer cancel()
	var stream *quic.Stream
	var err error
	if open != 0 {
		stream, err = conn.OpenStreamSync(ctx)
	} else {
		stream, err = conn.AcceptStream(ctx)
	}
	return addHandle[byteStream](&byteStreams, stream, err)
}

//export oak_quic_close
func oak_quic_close(id C.int64_t) {
	if c, ok := quicConns.take(int64(id)); ok {
		_ = c.CloseWithError(0, "")
	}
}

//export oak_quic_stop
func oak_quic_stop(id C.int64_t) {
	if ln, ok := quicListeners.take(int64(id)); ok {
		_ = ln.Close()
	}
}
