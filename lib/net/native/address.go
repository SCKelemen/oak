package main

import (
	"context"
	"encoding/binary"
	"errors"
	"net"
	"net/netip"
	"strings"

	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/status"
)

// Mirrors Oak's IP struct: IP version, followed by four big-endian words
// expressed as native u32 values. IPv4 occupies the last word.
type ipValue [5]uint32

func encodeIP(a netip.Addr) ipValue {
	if a.Is4() {
		b := a.As4()
		return ipValue{4, 0, 0, 0, binary.BigEndian.Uint32(b[:])}
	}
	b := a.As16()
	return ipValue{6, binary.BigEndian.Uint32(b[0:4]), binary.BigEndian.Uint32(b[4:8]),
		binary.BigEndian.Uint32(b[8:12]), binary.BigEndian.Uint32(b[12:16])}
}

func parseIP(host string) (ipValue, error) {
	// A scope belongs to a socket endpoint. DNS A/AAAA address values carry
	// only the address bits. Check before ParseAddr can intern a zone name.
	if strings.Contains(host, "%") {
		return ipValue{}, invalid
	}
	a, err := netip.ParseAddr(host)
	if err != nil {
		return ipValue{}, invalid
	}
	return encodeIP(a), nil
}

func (ip ipValue) addr() netip.Addr {
	switch ip[0] {
	case 4:
		var b [4]byte
		binary.BigEndian.PutUint32(b[:], ip[4])
		return netip.AddrFrom4(b)
	case 6:
		var b [16]byte
		for i, word := range ip[1:] {
			binary.BigEndian.PutUint32(b[i*4:], word)
		}
		return netip.AddrFrom16(b)
	default:
		return netip.Addr{}
	}
}

func (ip ipValue) format(dst []byte) (int, error) {
	a := ip.addr()
	if !a.IsValid() {
		return 0, invalid
	}
	var storage [39]byte // longest unscoped IPv6 presentation
	value := a.AppendTo(storage[:0])
	if len(value) > len(dst) {
		return 0, tooLarge
	}
	return copy(dst, value), nil
}

func splitHostPort(address string, host, port []byte) (int, int, error) {
	h, p, err := net.SplitHostPort(address)
	if err != nil {
		return 0, 0, invalid
	}
	if len(h) > len(host) || len(p) > len(port) {
		return 0, 0, tooLarge
	}
	return copy(host, h), copy(port, p), nil
}

var noAddress = status.Error(codes.NotFound, "no matching address")

func resolverError(err error) error {
	if err == nil {
		return nil
	}
	var dns *net.DNSError
	if errors.As(err, &dns) && dns.IsNotFound {
		return noAddress
	}
	var bad *net.AddrError
	if errors.As(err, &bad) {
		return invalid
	}
	return networkError(err)
}

type ipResolver interface {
	LookupNetIP(context.Context, string, string) ([]netip.Addr, error)
}

func lookupIP(resolver ipResolver, host string, family uint32, dst []ipValue, timeoutMS uint32) (int, error) {
	var network string
	switch family {
	case 0:
		network = "ip"
	case 4:
		network = "ip4"
	case 6:
		network = "ip6"
	default:
		return 0, invalid
	}
	if host == "" || strings.ContainsAny(host, "%\x00") {
		return 0, invalid
	}
	if timeoutMS == 0 {
		return 0, context.DeadlineExceeded
	}
	if a, err := netip.ParseAddr(host); err == nil {
		ip := encodeIP(a.Unmap())
		if family != 0 && ip[0] != family {
			return 0, noAddress
		}
		if len(dst) == 0 {
			return 0, tooLarge
		}
		dst[0] = ip
		return 1, nil
	}
	// A resolver may finish work after its deadline. Only the DNS path
	// requires an owned name and timer. Numeric lookups use caller storage.
	ctx, cancel := deadline(timeoutMS)
	defer cancel()
	addrs, err := resolver.LookupNetIP(ctx, network, strings.Clone(host))
	if err != nil {
		return 0, resolverError(err)
	}
	// A mapped AAAA record has the same family as its numeric spelling after
	// unmapping. Check capacity before publishing any matching addresses.
	matches := func(a netip.Addr) bool {
		a = a.Unmap()
		return family == 0 || family == 4 && a.Is4() || family == 6 && a.Is6()
	}
	if len(addrs) > len(dst) {
		count := 0
		for _, a := range addrs {
			if matches(a) {
				count++
				if count > len(dst) {
					return 0, tooLarge
				}
			}
		}
	}
	i := 0
	for _, a := range addrs {
		if matches(a) {
			dst[i] = encodeIP(a.Unmap())
			i++
		}
	}
	if i == 0 {
		return 0, noAddress
	}
	return i, nil
}
