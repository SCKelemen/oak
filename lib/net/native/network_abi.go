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
	"time"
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
	c, err := newHTTPClient(uint32(protocol), uint32(version), textAt(roots, n))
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
	if count != 4 {
		return result(0, invalid)
	}
	ctx, cancel := deadline(uint32(ms))
	defer cancel()
	info, err := fetchFromOak(c, ctx, textAt(m, mn), textAt(u, un), textAt(ct, cn), bytesAt(p, n), bytesAt(out, cap), direct != 0)
	if err != nil {
		return result(0, err)
	}
	*(*[4]uint32)(meta) = [4]uint32{info.status, info.size, info.protocol, info.tls}
	return 0
}

//export oak_http_client_close
func oak_http_client_close(id C.int64_t) {
	if c, ok := webClients.get(int64(id)); ok {
		webClients.remove(int64(id))
		c.close()
	}
}

//export oak_tcp_listen
func oak_tcp_listen(a unsafe.Pointer, an C.size_t, c unsafe.Pointer, cn C.size_t, k unsafe.Pointer, kn C.size_t) C.int64_t {
	var conf *tls.Config
	if cn != 0 || kn != 0 {
		var err error
		conf, err = serverTLS(textAt(c, cn), textAt(k, kn), "")
		if err != nil {
			return result(0, err)
		}
	}
	ln, err := net.Listen("tcp", textAt(a, an))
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
	ctx, cancel := deadline(uint32(ms))
	defer cancel()
	addr := textAt(a, an)
	var conn net.Conn
	var err error
	if secure != 0 {
		conf, e := clientTLS(uint32(version), textAt(roots, rn))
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
	if ln, ok := tcpListeners.get(int64(id)); ok {
		tcpListeners.remove(int64(id))
		_ = ln.Close()
	}
}

//export oak_net_stream_io
func oak_net_stream_io(id C.int64_t, p unsafe.Pointer, n C.size_t, write, ms C.uint32_t) C.int64_t {
	s, ok := byteStreams.get(int64(id))
	if !ok {
		return result(0, expired)
	}
	count, err := streamIO(s, bytesAt(p, n), write != 0, uint32(ms))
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
	if s, ok := byteStreams.get(int64(id)); ok {
		byteStreams.remove(int64(id))
		if q, ok := s.(*quic.Stream); ok {
			q.CancelRead(0)
		}
		_ = s.Close()
	}
}

//export oak_udp_bind
func oak_udp_bind(p unsafe.Pointer, n C.size_t) C.int64_t {
	addr, err := net.ResolveUDPAddr("udp", textAt(p, n))
	if err != nil {
		return result(0, invalid)
	}
	conn, err := net.ListenUDP("udp", addr)
	return addHandle(&udpSockets, conn, err)
}

//export oak_udp_send
func oak_udp_send(id C.int64_t, a unsafe.Pointer, an C.size_t, p unsafe.Pointer, n C.size_t, ms C.uint32_t) C.int64_t {
	s, ok := udpSockets.get(int64(id))
	if !ok {
		return result(0, expired)
	}
	addr, err := netip.ParseAddrPort(textAt(a, an))
	if err != nil {
		return result(0, invalid)
	}
	if n > 65535 {
		return result(0, tooLarge)
	}
	if err = s.SetWriteDeadline(time.Now().Add(time.Duration(ms) * time.Millisecond)); err != nil {
		return result(0, networkError(err))
	}
	sent, err := s.WriteToUDPAddrPort(bytesAt(p, n), addr)
	return result(int64(sent), networkError(err))
}

//export oak_udp_receive
func oak_udp_receive(id C.int64_t, p unsafe.Pointer, n C.size_t, peer unsafe.Pointer, pn C.size_t, ms C.uint32_t) C.int64_t {
	s, ok := udpSockets.get(int64(id))
	if !ok {
		return result(0, expired)
	}
	if err := s.SetReadDeadline(time.Now().Add(time.Duration(ms) * time.Millisecond)); err != nil {
		return result(0, networkError(err))
	}
	// One spare byte distinguishes a full buffer from a truncated datagram.
	data := make([]byte, min(int(n)+1, 65536))
	size, addr, err := s.ReadFromUDPAddrPort(data)
	if err != nil {
		return result(0, networkError(err))
	}
	address := addr.String()
	if size > int(n) || len(address) > int(pn) {
		return result(0, tooLarge)
	}
	copy(bytesAt(p, n), data[:size])
	copy(bytesAt(peer, pn), address)
	return result(int64(len(address))<<32|int64(size), nil)
}

//export oak_udp_close
func oak_udp_close(id C.int64_t) {
	if s, ok := udpSockets.get(int64(id)); ok {
		udpSockets.remove(int64(id))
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
	if pn == 0 || pn > 255 {
		return result(0, invalid)
	}
	conf, err := serverTLS(textAt(c, cn), textAt(k, kn), textAt(proto, pn))
	if err != nil {
		return result(0, err)
	}
	ln, err := quic.ListenAddr(textAt(a, an), conf, nil)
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
	if pn == 0 || pn > 255 {
		return result(0, invalid)
	}
	conf, err := clientTLS(13, textAt(roots, rn))
	if err != nil {
		return result(0, err)
	}
	conf.NextProtos = []string{textAt(proto, pn)}
	ctx, cancel := deadline(uint32(ms))
	defer cancel()
	conn, err := quic.DialAddr(ctx, textAt(a, an), conf, nil)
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
	if c, ok := quicConns.get(int64(id)); ok {
		quicConns.remove(int64(id))
		_ = c.CloseWithError(0, "")
	}
}

//export oak_quic_stop
func oak_quic_stop(id C.int64_t) {
	if ln, ok := quicListeners.get(int64(id)); ok {
		quicListeners.remove(int64(id))
		_ = ln.Close()
	}
}
