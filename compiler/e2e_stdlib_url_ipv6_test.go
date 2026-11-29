package compiler

import (
	"fmt"
	"math/rand"
	"net/netip"
	"strings"
	"testing"
)

// IPv6 literals as hosts of url_parse, beside TestE2EStdlibUrlIPLiteral
// (e2e_stdlib_url_test.go), which places "::" and a dotted tail at every
// group boundary. The tests here pin the text forms of RFC 4291 section 2.2
// and the malformed literals of the v1 review, and compare thousands of
// valid and damaged spellings with Go's net/netip.

// urlIPv6Accepted are the bytes between "[" and "]" that are an IPv6address.
// https://datatracker.ietf.org/doc/html/rfc4291#section-2.2
// https://datatracker.ietf.org/doc/html/rfc3986#section-3.2.2
var urlIPv6Accepted = []string{
	// RFC 4291 section 2.2, form 1: eight groups of one to four digits.
	"ABCD:EF01:2345:6789:ABCD:EF01:2345:6789", "2001:DB8:0:0:8:800:200C:417A",
	"FF01:0:0:0:0:0:0:101", "0:0:0:0:0:0:0:1", "0:0:0:0:0:0:0:0",
	"0000:0000:0000:0000:0000:0000:0000:0000", "abcd:ef01:2345:6789:AbCd:eF01:2345:6789",
	// Form 2: one "::" for one or more groups of zeros, at either end or
	// between groups.
	"2001:DB8::8:800:200C:417A", "FF01::101", "::1", "::", "1::", "1::8", "fe80::1", "2001:db8::7",
	"1:2:3:4:5:6:7::", "::2:3:4:5:6:7:8", "1::3:4:5:6:7:8", "1:2:3:4::6:7:8", "1:2:3:4:5:6::8",
	// Form 3: the last two groups as an IPv4 address.
	"0:0:0:0:0:0:13.1.68.3", "0:0:0:0:0:FFFF:129.144.52.38", "::13.1.68.3", "::FFFF:129.144.52.38",
	"1:2:3:4:5:6:1.2.3.4", "1:2:3:4:5::1.2.3.4", "1::1.2.3.4", "::0.0.0.0", "::255.255.255.255",
	"::ffff:192.168.100.10", "64:ff9b::192.0.2.33",
}

// urlIPv6Rejected are the bytes that are not: each is InvalidHost.
var urlIPv6Rejected = []string{
	// Finding 11 of docs/notes/v1-review-2026-11/stdlib-text.md: all six
	// parsed while a literal was checked by character class only.
	"1::2::3:99999", "::::::::::", "12345::1", "::ffff:999.999.999.999", "1:2:3:4:5:6:7:8:9:10:11", ".::",
	// Too few groups, too many, or a "::" that stands for none.
	"", ":", "1", "1:2", "1:2:3:4:5:6:7", "1:2:3:4:5:6:7:8:9", "1:2:3:4:5:6:7:8::", "::1:2:3:4:5:6:7:8",
	"1:2:3:4::5:6:7:8", "1::2:3:4:5:6:7:8",
	// A ":" with no group on one side, more than one "::", a group that is
	// empty, too long, or not hexadecimal.
	":1:2:3:4:5:6:7", "1:2:3:4:5:6:7:", ":1:2:3:4:5:6:7:8", "1:2:3:4:5:6:7:8:", ":::", "::1::", "1::2::3",
	"1:::2", "00000::", "::00000", "::12345", "g::1", "1::g", "::1g", "::-1", "1:2:3:4:5:6:7:x",
	// An IPv4 address anywhere but last, alone, with three or five
	// octets, an octet above 255, with a leading zero, or not decimal;
	// one that would be a ninth group, or would leave "::" no group.
	"1.2.3.4", "1.2.3.4::", "::1.2.3.4:5", "::1.2.3", "::1.2.3.4.5", "::1.2.3.256", "::256.2.3.4",
	"::01.2.3.4", "::1.2.3.04", "::1.2.3.00", "::1..2.3", "::1.2.3.", "::.1.2.3", "::1.2.3.4.", "::a.b.c.d",
	"::0x1.2.3.4", "::1111.2.3.4", "::1.2.3.4x", "1:2:3:4:5:6:7:1.2.3.4", "1:2:3:4:5:6::1.2.3.4",
	"1:2:3:4:5:1.2.3.4", "::1.2.3.4::",
	// A zone identifier (RFC 6874) and other bytes are not part of an
	// IPv6address.
	"fe80::1%25eth0", "fe80::1%eth0", "::1%", " ::1", "::1 ", ":: 1", "::1,", "::1;2", "::+1",
}

const urlHostCodeHelpers = `
putchar: (ch: c.Int): c.Int = c.extern("putchar")

// host_code prints one digit for a reference whose host is a bracketed
// literal ending at host_end, with the port 8042: the failure code of
// url_parse, 0 when it parses with exactly that host and port, 9 when it
// parses to something else.
host_code: (src: []u8, host_end: u32): () {
  result: Result[Url, UrlError] = url_parse(src)
  parsed: Url = url_value(result)
  code: u32 = url_failure(result)
  exact: Bool = parsed.has_authority && parsed.host.present && parsed.host.start == u32(7) && parsed.host.end == host_end && port_or(url_port_number(src, parsed)) == u32(8042)
  digit: u32 = code != u32(0) ? code | exact ? u32(0) | u32(9)
  _ = putchar(c.Int(i32_bits_u32(u32(48) + digit)))
}
`

// urlHostCodes parses "http://[" + host + "]:8042/x" for each host in one
// compiled program and returns one digit per host: 0 when the reference
// parses with the bracketed literal as its host and 8042 as its port,
// otherwise the UrlError code (2 is InvalidHost).
func urlHostCodes(t *testing.T, name string, hosts []string) string {
	t.Helper()
	var src strings.Builder
	src.WriteString("import(std)\n")
	src.WriteString(urlTestHelpers)
	src.WriteString(urlHostCodeHelpers)
	src.WriteString("\nmain: (): i32 {\n")
	for i, host := range hosts {
		text := "http://[" + host + "]:8042/x"
		fmt.Fprintf(&src, "  h%d: [%d]u8 = %s\n", i, len(text), oakByteArrayLiteral([]byte(text)))
		fmt.Fprintf(&src, "  host_code(view(&h%d), u32(%d))\n", i, len("http://[")+len(host)+1)
	}
	src.WriteString("  0\n}\n")
	stdout, code, abnormal := buildAndRunOutput(t, name, src.String())
	if abnormal || code != 0 {
		t.Fatalf("%s: compiled program exited (%d, abnormal=%v)", name, code, abnormal)
	}
	if len(stdout) != len(hosts) {
		t.Fatalf("%s: %d results printed for %d hosts", name, len(stdout), len(hosts))
	}
	return stdout
}

// ipv6Reference reports whether text is an IPv6address by Go's parser. It
// reads the same grammar: at most one "::" standing for at least one group,
// groups of at most four digits, and an IPv4 address without leading zeros
// only as the last two groups. It also takes a zone after "%", which an
// IP-literal does not have.
func ipv6Reference(text string) bool {
	if strings.Contains(text, "%") {
		return false
	}
	addr, err := netip.ParseAddr(text)
	return err == nil && addr.Is6()
}

// TestE2EStdlibUrlIPv6Literals: url_parse accepts every text form of an
// IPv6 address in RFC 4291 section 2.2 as a host and rejects what is not
// one as InvalidHost, the six literals of the review's finding first.
func TestE2EStdlibUrlIPv6Literals(t *testing.T) {
	hosts := append(append([]string(nil), urlIPv6Accepted...), urlIPv6Rejected...)
	for i, host := range hosts {
		if accepted := i < len(urlIPv6Accepted); ipv6Reference(host) != accepted {
			t.Fatalf("[%s] is listed as accepted=%v, and net/netip says otherwise", host, accepted)
		}
	}
	codes := urlHostCodes(t, "stdlib_url_ipv6", hosts)
	for i, host := range hosts {
		want := byte('2')
		if i < len(urlIPv6Accepted) {
			want = '0'
		}
		if codes[i] != want {
			t.Errorf("http://[%s]:8042/x: code %c, want %c", host, codes[i], want)
		}
	}
}

// randomIPv6Text spells an address in one of the three forms of RFC 4291
// section 2.2 and, half the time, damages the spelling: a byte inserted,
// removed or replaced, a group or an octet lengthened, a second "::".
func randomIPv6Text(rng *rand.Rand) string {
	const hex = "0123456789abcdefABCDEF"
	group := func() string {
		var sb strings.Builder
		for n := 1 + rng.Intn(4); n > 0; n-- {
			sb.WriteByte(hex[rng.Intn(len(hex))])
		}
		return sb.String()
	}
	octet := func() string { return fmt.Sprint(rng.Intn(256)) }
	groups := 8
	tail := ""
	if rng.Intn(3) == 0 {
		groups = 6
		tail = octet() + "." + octet() + "." + octet() + "." + octet()
	}
	parts := make([]string, groups)
	for i := range parts {
		parts[i] = group()
	}
	text := strings.Join(parts, ":")
	if rng.Intn(2) == 0 {
		// "::" in place of the groups [start, start+length).
		start := rng.Intn(groups)
		length := 1 + rng.Intn(groups-start)
		text = strings.Join(parts[:start], ":") + "::" + strings.Join(parts[start+length:], ":")
	}
	if tail != "" {
		if !strings.HasSuffix(text, ":") {
			text += ":"
		}
		text += tail
	}
	if rng.Intn(2) == 0 {
		return text
	}
	const alphabet = "0123456789abcdefABCDEF::::....gGxz%"
	at := rng.Intn(len(text) + 1)
	switch rng.Intn(7) {
	case 0: // insert a byte
		return text[:at] + string(alphabet[rng.Intn(len(alphabet))]) + text[at:]
	case 1: // remove a byte
		if at == len(text) {
			at--
		}
		return text[:at] + text[at+1:]
	case 2: // replace a byte
		if at == len(text) {
			at--
		}
		return text[:at] + string(alphabet[rng.Intn(len(alphabet))]) + text[at+1:]
	case 3: // one more group
		return text + ":" + group()
	case 4: // a second "::", or one where the address is already whole
		return text[:at] + "::" + text[at:]
	case 5: // a group of five digits
		return "1" + group() + group() + ":" + text
	default: // an octet too many, too large, or with a leading zero
		return text + []string{".7", "00", "9", ".256"}[rng.Intn(4)]
	}
}

// TestE2EStdlibUrlIPv6Differential: thousands of spellings, valid and
// damaged, are hosts to url_parse exactly when Go's net/netip reads them
// as IPv6 addresses.
func TestE2EStdlibUrlIPv6Differential(t *testing.T) {
	skipInShort(t)
	rng := rand.New(rand.NewSource(20261129))
	const perProgram = 1500
	accepted, rejected := 0, 0
	for chunk := 0; chunk < 2; chunk++ {
		hosts := make([]string, perProgram)
		for i := range hosts {
			hosts[i] = randomIPv6Text(rng)
		}
		name := fmt.Sprintf("stdlib_url_ipv6_diff_%d", chunk)
		codes := urlHostCodes(t, name, hosts)
		mismatches := 0
		for i, host := range hosts {
			want := byte('2')
			if ipv6Reference(host) {
				want = '0'
				accepted++
			} else {
				rejected++
			}
			if codes[i] != want {
				mismatches++
				if mismatches <= 10 {
					t.Errorf("%s: http://[%s]:8042/x: code %c, want %c", name, host, codes[i], want)
				}
			}
		}
		if mismatches > 0 {
			t.Fatalf("%s: %d of %d hosts differ from net/netip", name, mismatches, len(hosts))
		}
	}
	if accepted < 1000 || rejected < 1000 {
		t.Fatalf("%d spellings accepted and %d rejected: the generator leans too far one way", accepted, rejected)
	}
	t.Logf("%d spellings accepted and %d rejected, as net/netip reads them", accepted, rejected)
}
