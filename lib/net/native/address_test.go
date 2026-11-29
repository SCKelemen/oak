package main

import (
	"bytes"
	"context"
	"net"
	"net/netip"
	"slices"
	"strings"
	"testing"
	"testing/synctest"
	"time"

	"golang.org/x/net/dns/dnsmessage"
)

func FuzzNetAddress(f *testing.F) {
	for _, tc := range [][2]string{{"127.0.0.1", "80"}, {"example.test", "https"}, {"", ""}, {"fe80::1%en0", "53"},
		{"2001:db8::1", ""}, {"::ffff:192.0.2.1", "65535"}, {"[::1]:443", "x"}, {"bad]:name", "x:y"}} {
		f.Add(tc[0], tc[1], uint8(2))
	}
	f.Fuzz(func(t *testing.T, host, port string, capacity uint8) {
		if len(host)+len(port) > 8192 {
			return
		}
		want := net.JoinHostPort(host, port)
		for _, address := range []string{host, want} {
			h, p, refErr := net.SplitHostPort(address)
			for _, limits := range [][2]int{{len(h), len(p)}, {int(capacity), int(capacity)}, {max(0, len(h)-1), len(p)}, {len(h), max(0, len(p)-1)}} {
				hd, pd := bytes.Repeat([]byte{0xa5}, limits[0]+1), bytes.Repeat([]byte{0xa5}, limits[1]+1)
				hn, pn, err := splitHostPort(address, hd[:limits[0]], pd[:limits[1]])
				switch {
				case refErr != nil:
					if err != invalid {
						t.Fatal("invalid split accepted")
					}
				case len(h) > limits[0] || len(p) > limits[1]:
					if err != tooLarge {
						t.Fatal("undersized split accepted")
					}
				default:
					if err != nil || string(hd[:hn]) != h || string(pd[:pn]) != p {
						t.Fatal("split differs from Go")
					}
				}
				if err != nil && (hn != 0 || pn != 0) {
					t.Fatal("partial split on error")
				}
				if !bytes.Equal(hd[hn:], bytes.Repeat([]byte{0xa5}, len(hd)-hn)) || !bytes.Equal(pd[pn:], bytes.Repeat([]byte{0xa5}, len(pd)-pn)) {
					t.Fatal("split overwrote destination")
				}
			}
		}
		ref, parseErr := netip.ParseAddr(host)
		ip, err := parseIP(host)
		if parseErr != nil || ref.Zone() != "" {
			if err != invalid {
				t.Fatal("invalid IP accepted")
			}
			return
		}
		if err != nil || (ip[0] == 4) != ref.Is4() {
			t.Fatal("wrong family", ip, err)
		}
		form := ref.String()
		for _, limit := range []int{len(form), len(form) - 1} {
			buf := bytes.Repeat([]byte{0xa5}, limit+1)
			n, err := ip.format(buf[:limit])
			if limit < len(form) {
				if n != 0 || err != tooLarge || !bytes.Equal(buf, bytes.Repeat([]byte{0xa5}, len(buf))) {
					t.Fatal("partial IP on error")
				}
			} else if err != nil || string(buf[:n]) != form || buf[limit] != 0xa5 {
				t.Fatal("format differs from Go")
			}
		}
	})
}

type lookupFunc func(context.Context, string, string) ([]netip.Addr, error)

func (fn lookupFunc) LookupNetIP(ctx context.Context, family, host string) ([]netip.Addr, error) {
	return fn(ctx, family, host)
}

func TestNetLookup(t *testing.T) {
	answers := []netip.Addr{netip.MustParseAddr("::ffff:192.0.2.9"), netip.MustParseAddr("2001:db8::1")}
	lookup := lookupFunc(func(_ context.Context, network, host string) ([]netip.Addr, error) {
		if host != "example.test" || network != "ip" {
			t.Fatal(host, network)
		}
		return answers, nil
	})
	dst := [3]ipValue{{1}, {2}, {3}}
	initial := dst
	if n, err := lookupIP(lookup, "example.test", 0, dst[:1], 1000); n != 0 || err != tooLarge || dst != initial {
		t.Fatal(n, err, dst)
	}
	n, err := lookupIP(lookup, "example.test", 0, dst[:], 1000)
	if n != 2 || err != nil || dst[0] != encodeIP(answers[0].Unmap()) || dst[1] != encodeIP(answers[1]) || dst[2] != initial[2] {
		t.Fatal(n, err, dst)
	}
	for _, tc := range []struct {
		host   string
		family uint32
		want   error
	}{
		{"127.0.0.1", 6, noAddress}, {"::1", 4, noAddress}, {"fe80::1%en0", 6, invalid}, {"", 0, invalid}, {"a\x00b", 0, invalid}, {"::1", 8, invalid},
	} {
		before := dst
		if n, err := lookupIP(nil, tc.host, tc.family, dst[:], 1000); n != 0 || err != tc.want || dst != before {
			t.Fatal(tc, n, err)
		}
	}
}

// Match DNS results to the same family a numeric lookup would return.
func TestNetLookupLocalFamilies(t *testing.T) {
	mapped := netip.MustParseAddr("::ffff:127.0.0.1")
	local := netip.MustParseAddr("::1")
	unique := netip.MustParseAddr("fd00::1")
	mixed := []netip.Addr{mapped, local, unique}
	for _, tc := range []struct {
		name     string
		answers  []netip.Addr
		family   uint32
		network  string
		capacity int
		want     []netip.Addr
		err      error
	}{
		{"all", mixed, 0, "ip", 3, []netip.Addr{mapped.Unmap(), local, unique}, nil},
		{"mapped_as_ipv4", mixed, 4, "ip4", 1, []netip.Addr{mapped.Unmap()}, nil},
		{"ipv6_exact_fit", mixed, 6, "ip6", 2, []netip.Addr{local, unique}, nil},
		{"ipv6_short", mixed, 6, "ip6", 1, nil, tooLarge},
		{"mapped_only_ipv6", mixed[:1], 6, "ip6", 0, nil, noAddress},
	} {
		t.Run(tc.name, func(t *testing.T) {
			lookup := lookupFunc(func(_ context.Context, network, host string) ([]netip.Addr, error) {
				if network != tc.network || host != "local.test" {
					t.Fatal(network, host)
				}
				return tc.answers, nil
			})
			dst := [3]ipValue{{1}, {2}, {3}}
			want := dst
			for i, a := range tc.want {
				want[i] = encodeIP(a)
			}
			n, err := lookupIP(lookup, "local.test", tc.family, dst[:tc.capacity], 1000)
			if err != tc.err || n != len(tc.want) || dst != want {
				t.Errorf("got %d, %v, %v; want %d, %v, %v", n, err, dst, len(tc.want), tc.err, want)
			}
		})
	}
}

func TestNetResolverDeadline(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		start := time.Now()
		lookup := lookupFunc(func(ctx context.Context, network, host string) ([]netip.Addr, error) {
			<-ctx.Done()
			return nil, ctx.Err()
		})
		guard := [1]ipValue{{99}}
		n, err := lookupIP(lookup, "delay.test", 0, guard[:], 60000)
		if wireCode(err) != -4 || n != 0 || guard[0][0] != 99 || time.Since(start) != time.Minute {
			t.Fatal(n, err, guard)
		}
	})
}

// Use the real Go resolver with a local DNS peer. The endpoint is selected
// by the test, so neither the host's search domains nor public DNS supplies answers.
func TestNetDNS(t *testing.T) {
	peer, err := net.ListenPacket("udp4", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	defer peer.Close()
	go func() {
		var buf [1500]byte
		for {
			n, addr, err := peer.ReadFrom(buf[:])
			if err != nil {
				return
			}
			var msg dnsmessage.Message
			if err := msg.Unpack(buf[:n]); err != nil || len(msg.Questions) != 1 {
				t.Error("DNS question", err)
				return
			}
			q := msg.Questions[0]
			answer := dnsmessage.Message{Header: dnsmessage.Header{ID: msg.ID, Response: true, Authoritative: true, RecursionAvailable: true}, Questions: msg.Questions}
			h := dnsmessage.ResourceHeader{Name: q.Name, Class: dnsmessage.ClassINET, TTL: 60}
			switch {
			case q.Name.String() != "oak-address.test.":
				answer.RCode = dnsmessage.RCodeNameError
			case q.Type == dnsmessage.TypeA:
				answer.Answers = []dnsmessage.Resource{{Header: h, Body: &dnsmessage.AResource{A: [4]byte{192, 0, 2, 9}}}}
			case q.Type == dnsmessage.TypeAAAA:
				answer.Answers = []dnsmessage.Resource{{Header: h, Body: &dnsmessage.AAAAResource{AAAA: netip.MustParseAddr("2001:db8::9").As16()}}}
			}
			wire, err := answer.Pack()
			if err != nil {
				t.Error(err)
				return
			}
			if _, err = peer.WriteTo(wire, addr); err != nil {
				return
			}
		}
	}()
	resolver := &net.Resolver{PreferGo: true, Dial: func(ctx context.Context, network, addr string) (net.Conn, error) {
		return (&net.Dialer{}).DialContext(ctx, "udp4", peer.LocalAddr().String())
	}}
	for _, tc := range []struct {
		family uint32
		name   string
		want   []string
	}{
		{4, "oak-address.test.", []string{"192.0.2.9"}}, {6, "oak-address.test.", []string{"2001:db8::9"}}, {0, "oak-address.test.", []string{"192.0.2.9", "2001:db8::9"}}, {0, "absent.oak-address.test.", nil},
	} {
		var values [3]ipValue
		n, err := lookupIP(resolver, tc.name, tc.family, values[:], 5000)
		if tc.want == nil {
			if err != noAddress || n != 0 {
				t.Fatal(n, err)
			}
			continue
		}
		if err != nil || n != len(tc.want) {
			t.Fatal(tc, n, err)
		}
		var got []string
		for _, ip := range values[:n] {
			var text [39]byte
			size, err := ip.format(text[:])
			if err != nil {
				t.Fatal(err)
			}
			got = append(got, string(text[:size]))
		}
		slices.Sort(got)
		if !slices.Equal(got, tc.want) {
			t.Fatalf("family %d: %v", tc.family, got)
		}
	}
}

func BenchmarkNetAddress(b *testing.B) {
	var dst, service [64]byte
	ip := encodeIP(netip.MustParseAddr("2001:db8::ff00:42:8329"))
	for _, tc := range []struct {
		name string
		run  func() error
	}{
		{"split", func() error { _, _, err := splitHostPort("[fe80::1%en0]:https", dst[:], service[:]); return err }},
		{"parse_ipv6", func() error { _, err := parseIP("2001:db8::ff00:42:8329"); return err }},
		{"format_ipv6", func() error { _, err := ip.format(dst[:]); return err }},
	} {
		b.Run(tc.name, func(b *testing.B) {
			b.ReportAllocs()
			for b.Loop() {
				if err := tc.run(); err != nil {
					b.Fatal(err)
				}
			}
		})
	}
}

func TestNetAddressAllocations(t *testing.T) {
	var host, port [128]byte
	var ipDst [1]ipValue
	long := strings.Repeat("h", 65) + ":https"
	if n := testing.AllocsPerRun(100, func() {
		ip, err := parseIP("2001:db8::ff00:42:8329")
		if err != nil {
			panic(err)
		}
		if _, err = ip.format(host[:]); err != nil {
			panic(err)
		}
		if _, _, err = splitHostPort(long, host[:], port[:]); err != nil {
			panic(err)
		}
		if _, err = lookupIP(nil, "2001:db8::1", 6, ipDst[:], 1000); err != nil {
			panic(err)
		}
	}); n != 0 {
		t.Fatalf("address operations allocated %v times", n)
	}
}
