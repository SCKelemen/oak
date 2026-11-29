// Reference workload for the Oak CIDR membership benchmark.
package main

import "net/netip"

func main() {
	routes := [...]netip.Prefix{
		netip.MustParsePrefix("10.0.0.0/8"), netip.MustParsePrefix("10.42.0.0/16"),
		netip.MustParsePrefix("2001:db8::/32"), netip.MustParsePrefix("::ffff:10.42.0.0/120"),
	}
	ips := [...]netip.Addr{
		netip.MustParseAddr("10.42.0.17"), netip.MustParseAddr("10.43.0.9"),
		netip.MustParseAddr("2001:db8::1"), netip.MustParseAddr("::ffff:10.42.0.17"),
	}
	var count uint32
	for i := uint32(0); i < 16_000_000; i++ {
		if routes[(i>>2)&3].Contains(ips[i&3]) {
			count++
		}
	}
	if count != 5_000_000 {
		panic("unexpected membership count")
	}
}
