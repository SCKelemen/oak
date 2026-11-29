package compiler

import (
	"fmt"
	"math/rand"
	"net/netip"
	"strings"
	"testing"
)

// RFC 3986 Appendix C: reference resolution against the base
// "http://a/b/c/d;p?q". Normal examples (§5.4.1) then abnormal ones (§5.4.2),
// with the strict-parser reading of "http:g".
// https://datatracker.ietf.org/doc/html/rfc3986#section-5.4
var urlResolutionCases = [][2]string{
	{"g:h", "g:h"},
	{"g", "http://a/b/c/g"},
	{"./g", "http://a/b/c/g"},
	{"g/", "http://a/b/c/g/"},
	{"/g", "http://a/g"},
	{"//g", "http://g"},
	{"?y", "http://a/b/c/d;p?y"},
	{"g?y", "http://a/b/c/g?y"},
	{"#s", "http://a/b/c/d;p?q#s"},
	{"g#s", "http://a/b/c/g#s"},
	{"g?y#s", "http://a/b/c/g?y#s"},
	{";x", "http://a/b/c/;x"},
	{"g;x", "http://a/b/c/g;x"},
	{"g;x?y#s", "http://a/b/c/g;x?y#s"},
	{"", "http://a/b/c/d;p?q"},
	{".", "http://a/b/c/"},
	{"./", "http://a/b/c/"},
	{"..", "http://a/b/"},
	{"../", "http://a/b/"},
	{"../g", "http://a/b/g"},
	{"../..", "http://a/"},
	{"../../", "http://a/"},
	{"../../g", "http://a/g"},
	{"../../../g", "http://a/g"},
	{"../../../../g", "http://a/g"},
	{"/./g", "http://a/g"},
	{"/../g", "http://a/g"},
	{"g.", "http://a/b/c/g."},
	{".g", "http://a/b/c/.g"},
	{"g..", "http://a/b/c/g.."},
	{"..g", "http://a/b/c/..g"},
	{"./../g", "http://a/b/g"},
	{"./g/.", "http://a/b/c/g/"},
	{"g/./h", "http://a/b/c/g/h"},
	{"g/../h", "http://a/b/c/h"},
	{"g;x=1/./y", "http://a/b/c/g;x=1/y"},
	{"g;x=1/../y", "http://a/b/c/y"},
	{"g?y/./x", "http://a/b/c/g?y/./x"},
	{"g?y/../x", "http://a/b/c/g?y/../x"},
	{"g#s/./x", "http://a/b/c/g#s/./x"},
	{"g#s/../x", "http://a/b/c/g#s/../x"},
	{"http:g", "http:g"},
}

const urlTestHelpers = `
check_resolve: (base: []u8, reference: []u8, want: []u8): Bool {
  buffer: [96]u8
  n: u32 = u32(0)
  true ? {
    dst: [*]u8 = span(&buffer)
    n = url_written(url_resolve(dst, base, reference))
  }
  got: []u8 = view(&buffer)
  n == len(want) && bytes_equal(got[u32(0):n], want)
}

check_dots: (path: []u8, want: []u8): Bool {
  buffer: [64]u8
  n: u32 = u32(0)
  true ? {
    dst: [*]u8 = span(&buffer)
    n = url_written(url_remove_dot_segments(dst, path))
  }
  got: []u8 = view(&buffer)
  n == len(want) && bytes_equal(got[u32(0):n], want)
}

range_is: (src: []u8, range: UrlRange, want: []u8): Bool = range.present && bytes_equal(src[range.start:range.end], want)

port_or: (item: Option[u32]): u32 = option_or[u32](item, u32(99999))
`

func TestE2EStdlibUrlParse(t *testing.T) {
	src := `import(std)
` + urlTestHelpers + `
main: (): i32 {
  // The example of §3, with every component.
  example: []u8 = text_literal("foo://example.com:8042/over/there?name=ferret#nose")
  assert(url_ok(url_parse(example)))
  parsed: Url = url_value(url_parse(example))
  want_scheme: []u8 = text_literal("foo")
  want_host: []u8 = text_literal("example.com")
  want_port: []u8 = text_literal("8042")
  want_path: []u8 = text_literal("/over/there")
  want_query: []u8 = text_literal("name=ferret")
  want_fragment: []u8 = text_literal("nose")
  assert(range_is(example, parsed.scheme, want_scheme))
  assert(parsed.has_authority && !parsed.userinfo.present)
  assert(range_is(example, parsed.host, want_host))
  assert(range_is(example, parsed.port, want_port))
  assert(port_or(url_port_number(example, parsed)) == u32(8042))
  assert(range_is(example, parsed.path, want_path))
  assert(range_is(example, parsed.query, want_query))
  assert(range_is(example, parsed.fragment, want_fragment))
  assert(!url_is_absolute(parsed) && !url_is_relative(parsed))
  // Query pairs.
  query: []u8 = example[parsed.query.start:parsed.query.end]
  fallback: UrlPair = UrlPair { key: url_absent(), value: url_absent(), next: u32(0) }
  pair: UrlPair = url_pair_or(url_query_next(query, u32(0)), fallback)
  want_key: []u8 = text_literal("name")
  want_value: []u8 = text_literal("ferret")
  assert(range_is(query, pair.key, want_key) && range_is(query, pair.value, want_value))
  assert(!url_pair_present(url_query_next(query, pair.next)))
  form: []u8 = text_literal("a=1&&flag&b=x%20y=z")
  first: UrlPair = url_pair_or(url_query_next(form, u32(0)), fallback)
  second: UrlPair = url_pair_or(url_query_next(form, first.next), fallback)
  third: UrlPair = url_pair_or(url_query_next(form, second.next), fallback)
  want_flag: []u8 = text_literal("flag")
  want_z: []u8 = text_literal("x%20y=z")
  assert(url_range_len(first.key) == u32(1) && url_range_len(first.value) == u32(1))
  assert(range_is(form, second.key, want_flag) && !second.value.present)
  assert(range_is(form, third.value, want_z) && !url_pair_present(url_query_next(form, third.next)))
  // Userinfo, an IPv6 literal, an IPvFuture literal, an empty port.
  user: []u8 = text_literal("https://user:pw@host.example/p")
  with_user: Url = url_value(url_parse(user))
  want_user: []u8 = text_literal("user:pw")
  want_user_host: []u8 = text_literal("host.example")
  assert(range_is(user, with_user.userinfo, want_user) && range_is(user, with_user.host, want_user_host) && !with_user.port.present)
  six: []u8 = text_literal("http://[2001:db8::1]:8080/x")
  with_six: Url = url_value(url_parse(six))
  want_six: []u8 = text_literal("[2001:db8::1]")
  assert(range_is(six, with_six.host, want_six) && port_or(url_port_number(six, with_six)) == u32(8080))
  future: []u8 = text_literal("http://[v1.fe80::a+en1]/")
  assert(url_ok(url_parse(future)))
  empty_port: []u8 = text_literal("http://a:/")
  with_empty: Url = url_value(url_parse(empty_port))
  assert(with_empty.port.present && url_range_len(with_empty.port) == u32(0) && port_or(url_port_number(empty_port, with_empty)) == u32(99999))
  big_port: []u8 = text_literal("http://a:70000/")
  assert(url_ok(url_parse(big_port)) && port_or(url_port_number(big_port, url_value(url_parse(big_port)))) == u32(99999))
  // No authority: mailto and urn keep everything after the scheme in the path.
  mail: []u8 = text_literal("mailto:John.Doe@example.com")
  with_mail: Url = url_value(url_parse(mail))
  want_mail_path: []u8 = text_literal("John.Doe@example.com")
  assert(!with_mail.has_authority && range_is(mail, with_mail.path, want_mail_path) && url_is_absolute(with_mail))
  urn: []u8 = text_literal("urn:example:animal:ferret:nose")
  with_urn: Url = url_value(url_parse(urn))
  want_urn_path: []u8 = text_literal("example:animal:ferret:nose")
  assert(range_is(urn, with_urn.path, want_urn_path) && !with_urn.query.present)
  // file:///x has an empty host but an authority.
  file: []u8 = text_literal("file:///etc/hosts")
  with_file: Url = url_value(url_parse(file))
  assert(with_file.has_authority && with_file.host.present && url_range_len(with_file.host) == u32(0))
  // Relative references.
  relative: []u8 = text_literal("../g?x#y")
  with_rel: Url = url_value(url_parse(relative))
  want_rel_path: []u8 = text_literal("../g")
  assert(url_is_relative(with_rel) && !with_rel.has_authority && range_is(relative, with_rel.path, want_rel_path))
  assert(url_range_len(with_rel.query) == u32(1) && url_range_len(with_rel.fragment) == u32(1))
  nothing: []u8 = text_literal("")
  assert(url_ok(url_parse(nothing)) && url_range_len(url_value(url_parse(nothing)).path) == u32(0))
  only_fragment: []u8 = text_literal("#top")
  assert(url_ok(url_parse(only_fragment)) && url_value(url_parse(only_fragment)).fragment.present)
  empty_query: []u8 = text_literal("http://a/p?")
  with_empty_query: Url = url_value(url_parse(empty_query))
  assert(with_empty_query.query.present && url_range_len(with_empty_query.query) == u32(0))
  // Rejections: each names its cause.
  bad_scheme: []u8 = text_literal("ht~tp://a/")
  assert(url_failure(url_parse(bad_scheme)) == u32(4))
  digit_scheme: []u8 = text_literal("1http://a/")
  assert(url_failure(url_parse(digit_scheme)) == u32(4))
  space: []u8 = text_literal("http://a/b c")
  assert(url_failure(url_parse(space)) == u32(4))
  bad_escape: []u8 = text_literal("http://a/%G1")
  assert(url_failure(url_parse(bad_escape)) == u32(5))
  short_escape: []u8 = text_literal("http://a/x?q=%4")
  assert(url_failure(url_parse(short_escape)) == u32(5))
  letters_port: []u8 = text_literal("http://a:8o80/")
  assert(url_failure(url_parse(letters_port)) == u32(3))
  unbalanced: []u8 = text_literal("http://[::1/")
  assert(url_failure(url_parse(unbalanced)) == u32(2))
  trailing: []u8 = text_literal("http://[::1]x/")
  assert(url_failure(url_parse(trailing)) == u32(2))
  bad_host: []u8 = text_literal("http://a%/")
  assert(url_failure(url_parse(bad_host)) == u32(2))
  fragment_hash: []u8 = text_literal("http://a/#a#b")
  assert(url_failure(url_parse(fragment_hash)) == u32(4))
  good_escape: []u8 = text_literal("http://a/%7Ex?%20#%2F")
  assert(url_ok(url_parse(good_escape)))
  // Dot segments (§5.2.4 examples).
  dots_a: []u8 = text_literal("/a/b/c/./../../g")
  dots_a_want: []u8 = text_literal("/a/g")
  assert(check_dots(dots_a, dots_a_want))
  dots_b: []u8 = text_literal("mid/content=5/../6")
  dots_b_want: []u8 = text_literal("mid/6")
  assert(check_dots(dots_b, dots_b_want))
  dots_c: []u8 = text_literal("/../../x/./y/..")
  dots_c_want: []u8 = text_literal("/x/")
  assert(check_dots(dots_c, dots_c_want))
  // A short destination is reported before anything is written.
  small: [3]u8
  true ? {
    s: [*]u8 = span(&small)
    assert(url_write_failure(url_remove_dot_segments(s, dots_a)) == u32(6))
    assert(url_write_failure(url_resolve(s, example, dots_a)) == u32(6))
  }
  assert(small[0] == u8(0) && small[1] == u8(0) && small[2] == u8(0))
  // Resolution needs an absolute base.
  resolve_buffer: [64]u8
  true ? {
    r: [*]u8 = span(&resolve_buffer)
    assert(url_write_failure(url_resolve(r, relative, dots_a)) == u32(1))
    assert(url_write_failure(url_resolve(r, example, space)) == u32(4))
  }
  42
}
`
	code, abnormal := buildAndRun(t, "stdlib_url_parse", src)
	if abnormal || code != 42 {
		t.Fatalf("exit=(%d,%v)", code, abnormal)
	}
}

func TestE2EStdlibUrlResolve(t *testing.T) {
	var src strings.Builder
	src.WriteString("import(std)\n")
	src.WriteString(urlTestHelpers)
	src.WriteString("\nmain: (): i32 {\n")
	src.WriteString("  base: []u8 = text_literal(\"http://a/b/c/d;p?q\")\n")
	for i, c := range urlResolutionCases {
		fmt.Fprintf(&src, "  r%d: []u8 = text_literal(%q)\n", i, c[0])
		fmt.Fprintf(&src, "  w%d: []u8 = text_literal(%q)\n", i, c[1])
		fmt.Fprintf(&src, "  assert(check_resolve(base, r%d, w%d))\n", i, i)
	}
	// Merging onto an authority-bearing base with an empty path inserts "/".
	src.WriteString("  bare: []u8 = text_literal(\"http://h\")\n")
	src.WriteString("  bare_ref: []u8 = text_literal(\"x/../y?q\")\n")
	src.WriteString("  bare_want: []u8 = text_literal(\"http://h/y?q\")\n")
	src.WriteString("  assert(check_resolve(bare, bare_ref, bare_want))\n")
	// A base without a "/" in its path: the reference replaces the path.
	src.WriteString("  flat: []u8 = text_literal(\"urn:x\")\n")
	src.WriteString("  flat_ref: []u8 = text_literal(\"y\")\n")
	src.WriteString("  flat_want: []u8 = text_literal(\"urn:y\")\n")
	src.WriteString("  assert(check_resolve(flat, flat_ref, flat_want))\n")
	src.WriteString("  42\n}\n")
	code, abnormal := buildAndRun(t, "stdlib_url_resolve", src.String())
	if abnormal || code != 42 {
		t.Fatalf("exit=(%d,%v)", code, abnormal)
	}
}

// The package view: `import("url")` exposes the declarations qualified.
func TestE2EStdlibUrlQualified(t *testing.T) {
	root := writeModule(t, map[string]string{
		"oak.mod": helloManifest,
		"main.oak": `package main

import("url")

main: (): i32 = {
  data: [9]u8
  data[0] = u8(104); data[1] = u8(116); data[2] = u8(116); data[3] = u8(112)
  data[4] = u8(58); data[5] = u8(47); data[6] = u8(47); data[7] = u8(97); data[8] = u8(47)
  src: []u8 = view(&data)
  result: Result[url.Url, url.UrlError] = url.url_parse(src)
  parsed: url.Url = url.url_value(result)
  url.url_ok(result) && parsed.has_authority && parsed.host.start == u32(7) && parsed.host.end == u32(8) && url.url_range_len(parsed.path) == u32(1) ? 42 | 1
}
`,
	})
	code, abnormal := buildPackageAndRun(t, New().WithPackageDir(root))
	if abnormal || code != 42 {
		t.Fatalf("exit=(%d,%v)", code, abnormal)
	}
}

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
	// passed the character class the package checked before.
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
