package main

/*
#include <stdint.h>
#include <stddef.h>
*/
import "C"

import (
	"net"
	"unsafe"
)

// Address parsing only borrows the input during the call. lookupIP copies
// hostnames before passing them to the resolver.
func addressText(p unsafe.Pointer, n C.size_t) string {
	return unsafe.String((*byte)(p), int(n))
}

//export oak_net_parse_ip
func oak_net_parse_ip(p unsafe.Pointer, n C.size_t, out unsafe.Pointer, count C.size_t) C.int64_t {
	if count != 1 {
		return result(0, invalid)
	}
	ip, err := parseIP(addressText(p, n))
	if err == nil {
		*(*ipValue)(out) = ip
	}
	return result(0, err)
}

//export oak_net_format_ip
func oak_net_format_ip(p unsafe.Pointer, count C.size_t, out unsafe.Pointer, capacity C.size_t) C.int64_t {
	if count != 1 {
		return result(0, invalid)
	}
	n, err := (*ipValue)(p).format(bytesAt(out, capacity))
	return result(int64(n), err)
}

//export oak_net_split_host_port
func oak_net_split_host_port(p unsafe.Pointer, n C.size_t, h unsafe.Pointer, hn C.size_t, s unsafe.Pointer, sn C.size_t, sizes unsafe.Pointer, count C.size_t) C.int64_t {
	if count != 2 {
		return result(0, invalid)
	}
	host, port, err := splitHostPort(addressText(p, n), bytesAt(h, hn), bytesAt(s, sn))
	if err == nil {
		*(*[2]uint32)(sizes) = [2]uint32{uint32(host), uint32(port)}
	}
	return result(0, err)
}

//export oak_net_lookup_ip
func oak_net_lookup_ip(p unsafe.Pointer, n C.size_t, family C.uint32_t, out unsafe.Pointer, count C.size_t, ms C.uint32_t) C.int64_t {
	size, err := lookupIP(net.DefaultResolver, addressText(p, n), uint32(family), unsafe.Slice((*ipValue)(out), int(count)), uint32(ms))
	return result(int64(size), err)
}

//export oak_net_lookup_port
func oak_net_lookup_port(udp C.uint32_t, p unsafe.Pointer, n C.size_t, ms C.uint32_t) C.int64_t {
	network := "tcp"
	if udp != 0 {
		network = "udp"
	}
	ctx, cancel := deadline(uint32(ms))
	defer cancel()
	if err := ctx.Err(); err != nil {
		return result(0, err)
	}
	port, err := net.DefaultResolver.LookupPort(ctx, network, textAt(p, n))
	return result(int64(port), resolverError(err))
}
