package main

import (
	"bytes"
	"net/mail"
	"net/url"
	"strings"
	"testing"
	"unicode/utf8"
)

func TestMailRecipientLists(t *testing.T) {
	for _, tc := range []struct {
		text string
		want []mail.Address
	}{
		{"Team: \"West, Jo\" <jo+work@localhost>, b@[127.0.0.1];, folded\r\n <c@example.org>", []mail.Address{{Name: "West, Jo", Address: "jo+work@localhost"}, {Address: "b@[127.0.0.1]"}, {Name: "folded", Address: "c@example.org"}}},
		{"Friends:;, other:;, last@example.org", []mail.Address{{Address: "last@example.org"}}},
		{"Undisclosed recipients:;", nil},
		{" \to'neil+test@localhost, \tδοκιμή@παράδειγμα.δοκιμή ", []mail.Address{{Address: "o'neil+test@localhost"}, {Address: "δοκιμή@παράδειγμα.δοκιμή"}}},
		{"first@host, Name <last@localhost>", []mail.Address{{Address: "first@host"}, {Name: "Name", Address: "last@localhost"}}},
		{"\"text @[ipv6:::7]\" <x@[iPv6:::1]>", []mail.Address{{Name: "text @[ipv6:::7]", Address: "x@[IPv6:::1]"}}},
		{"=?UTF-8?Q?Ren=C3=A9?= <r@example.org>, \"a,b\"@example.org", []mail.Address{{Name: "René", Address: "r@example.org"}, {Address: "a,b@example.org"}}},
		{"δοκιμή@παράδειγμα.δοκιμή, user@[IPv6:::1]", []mail.Address{{Address: "δοκιμή@παράδειγμα.δοκιμή"}, {Address: "user@[IPv6:::1]"}}},
	} {
		size := 0
		for _, a := range tc.want {
			size += len(a.Name) + len(a.Address)
		}
		for _, short := range []string{"neither", "rows", "bytes"} {
			nrows, nbytes := len(tc.want), size
			if short == "rows" {
				if nrows == 0 {
					continue
				}
				nrows--
			}
			if short == "bytes" {
				if nbytes == 0 {
					continue
				}
				nbytes--
			}
			rows := make([]mailRow, len(tc.want)+1)
			for i := range rows {
				rows[i] = mailRow{91, 92, 93, 94}
			}
			dst := bytes.Repeat([]byte{0xa5}, size+1)
			n, err := writeMailAddresses(tc.text, false, rows[:nrows], dst[:nbytes])
			if short != "neither" {
				if n != 0 || err != tooLarge || !bytes.Equal(dst, bytes.Repeat([]byte{0xa5}, size+1)) {
					t.Fatalf("short %s: %q: %d, %v %x", short, tc.text, n, err, dst)
				}
				for _, row := range rows {
					if row != (mailRow{91, 92, 93, 94}) {
						t.Fatal("short write changed a row")
					}
				}
				continue
			}
			if n != len(tc.want) || err != nil {
				t.Fatalf("%q: %d, %v", tc.text, n, err)
			}
			for i, a := range tc.want {
				r := rows[i]
				if string(dst[r[0]:r[1]]) != a.Name || string(dst[r[2]:r[3]]) != a.Address {
					t.Fatalf("%q: row %d: %v, %q", tc.text, i, r, dst)
				}
			}
			if rows[n] != (mailRow{91, 92, 93, 94}) || dst[size] != 0xa5 {
				t.Fatal("overwrote guard")
			}
		}
	}
	for _, text := range []string{"bad", "a@host, <bad", "a@host\r\nBcc: b@host", "a@ho\x00st", "a@host\n x", "a..b@host", "u@[IPv6:127.0.0.1]", "u@[::ffff:127.0.0.1]", "=?utf-8?q?=0D=0A?= <u@h>", "=?utf-8?B?/w==?= <u@h>"} {
		rows := []mailRow{{91, 92, 93, 94}}
		dst := []byte{17, 18}
		if n, err := writeMailAddresses(text, false, rows, dst); n != 0 || err != invalid || rows[0] != (mailRow{91, 92, 93, 94}) || !bytes.Equal(dst, []byte{17, 18}) {
			t.Errorf("invalid %q: %d, %v", text, n, err)
		}
	}
}

func TestMailto(t *testing.T) {
	valid := map[string]int{
		"mailto:": 0, "MAILTO:?subject=": 0, "mailto:a@localhost": 1,
		"mailto:x+y@h,x%2By@h?to=c@h&cc=d@h,e@h&bcc=f@h":        6,
		"mailto:?to=%22West%2C%20Jo%22%20%3Cx@host%3E%2Cy@host": 2,
		"mailto:?bcc=": 0, "mailto:a@host?to=Team:a@host,b@host%3B": 3,
		"mailto:?bcc=%20(hidden(nested)%5C))%09":                                0,
		"mailto:%22not%40me%22@example.org":                                     1,
		"mailto:%22oh%5C%5Cno%22@example.org":                                   1,
		"mailto:%22a,b%22@host,%22c%2Cd%22@host":                                2,
		"mailto:%22joe%3Btag%26tag%3D%3F%22@localhost":                          1,
		"mailto:joe%25x@domain?body=One%0D%0ATwo%2B%20%26%23&subject=caf%C3%A9": 1,
		"mailto:joe@%5BIPv6:::1%5D":                                             1, "mailto:%C3%A9@%E7%B4%8D%E8%B1%86.example": 1,
		"mailto:u@x?x-tag=one&x-tag=two":                              1,
		"mailto:a@%5Btag:abc%5D?to=b%40%5Btag:abc%5D%2Cc%40localhost": 3,
	}
	for uri, want := range valid {
		if got, ok := validateMailto(uri); !ok || got != want {
			t.Errorf("valid %q: %d,%v; want %d", uri, got, ok, want)
		}
	}
	for _, uri := range []string{
		"a@host", "http://a@host", "mailto://a@host", "mailto:a", "mailto:a@", "mailto:@host",
		"mailto:a@host,", "mailto:,a@host", "mailto:a@host,,b@host", "mailto:a%40host",
		"mailto:%22a@b%22%40host", "mailto:a@host%2Cb@host", "mailto:a..b@host", "mailto:a@.host",
		"mailto:a@host.", "mailto:Ann%20%3Ca@h%3E", "mailto:a(comment)@host", "mailto:a@ho(st)",
		"mailto:a;b@host", "mailto:a%3Bb@host", "mailto:a@h/b", "mailto:a@[::1]", "mailto:x@h#frag",
		"mailto:%zz@h", "mailto:%FF@h", "mailto:a@host?", "mailto:?no-equals", "mailto:?=x",
		"mailto:?subject=one&", "mailto:?x=y=z", "mailto:?x=y?z", "mailto:?x:y=z", "mailto:?x%3Ay=z",
		"mailto:?cc=bad", "mailto:?to=a@h,broken", "mailto:?subject=%0D%0ABcc%3Afoo@h",
		"mailto:?subject=%00", "mailto:?body=x%0Ay", "mailto:?body=%0Dx",
		"mailto:?subject=one&SUBJECT=two", "mailto:?cc=Team:a@host,b@host;", "mailto:?bcc=(unterminated",
		"mailto:?bcc=%C2%A0",
	} {
		if n, ok := validateMailto(uri); ok {
			t.Errorf("accepted %q (%d recipients)", uri, n)
		}
	}
}

func FuzzMailParsing(f *testing.F) {
	for _, s := range []string{"", "mailto:", "a+b@localhost", "A <x@h>, B <y@h>", "mailto:%22x%2Cy%22@host", "mailto:x@y?body=a%0D%0Ab", "=?UTF-8?q?Ren=C3=A9?=", "=?utf-8?q?=0D=0A?="} {
		f.Add(s)
	}
	f.Fuzz(func(t *testing.T, s string) {
		if len(s) > 8192 {
			return
		}
		// Compare every input recognized by the direct-copy path with the
		// header parser, including malformed UTF-8 and mailbox boundaries.
		bareRows := make([]mailRow, strings.Count(s, ",")+1)
		buf := make([]byte, len(s))
		if n, err, handled := writeBareMailboxes(s, false, bareRows, buf); handled {
			want, refErr := parseMailAddresses(s, false)
			if (err != nil) != (refErr != nil) || n != len(want) {
				t.Fatalf("bare list %q: %d %v vs %v %v", s, n, err, want, refErr)
			}
			for i, a := range want {
				r := bareRows[i]
				if r[0] != r[1] || a.Name != "" || string(buf[r[2]:r[3]]) != a.Address {
					t.Fatalf("bare list %q: row %d: %v vs %v", s, i, r, a)
				}
			}
		}
		n, ok := validateMailto(s)
		if ok && (n < 0 || n > len(s) || !strings.EqualFold(s[:7], "mailto:")) {
			t.Fatalf("invalid result %q: %d", s, n)
		}
		// Encoding arbitrary UTF-8 as a body never changes the path recipient.
		if utf8.ValidString(s) && mailtoFieldText(s, true) {
			encoded := strings.ReplaceAll(url.QueryEscape(s), "+", "%20")
			if n, ok := validateMailto("mailto:a@localhost?body=" + encoded); !ok || n != 1 {
				t.Fatalf("encoded body %q: %d %v", s, n, ok)
			}
		}
		// A generated header must yield the same names, order, and addresses
		// even when the display name contains list punctuation or UTF-8.
		if !utf8.ValidString(s) || !mailtoFieldText(s, false) {
			return
		}
		name := strings.TrimSpace(s)
		a := mail.Address{Name: name, Address: "first+tag@localhost"}
		header := a.String() + ", second@example.org"
		want, parseErr := mail.ParseAddressList(header)
		rows := make([]mailRow, 2)
		dst := make([]byte, len(header))
		count, err := writeMailAddresses(header, false, rows, dst)
		if parseErr != nil || !utf8.ValidString(want[0].Name) || !mailtoFieldText(want[0].Name, false) {
			if err != invalid {
				t.Fatalf("invalid generated header %q: %d %v", header, count, err)
			}
			return
		}
		if err != nil || count != 2 {
			t.Fatalf("generated list %q: %d %v", header, count, err)
		}
		first, second := rows[0], rows[1]
		if string(dst[first[0]:first[1]]) != want[0].Name || string(dst[first[2]:first[3]]) != a.Address ||
			string(dst[second[2]:second[3]]) != "second@example.org" {
			t.Fatalf("generated list %q: %v %q", header, rows, dst)
		}
	})
}

func TestMailBareAllocations(t *testing.T) {
	var rows [2]mailRow
	var dst [64]byte
	if allocs := testing.AllocsPerRun(100, func() {
		n, err := writeMailAddresses("one+tag@localhost, two@example.org", false, rows[:], dst[:])
		if n != 2 || err != nil {
			t.Fatal(n, err)
		}
	}); allocs != 0 {
		t.Fatalf("bare address list allocated %v times", allocs)
	}
}

func BenchmarkMail(b *testing.B) {
	b.Run("mailto", func(b *testing.B) {
		const uri = "mailto:one+tag@localhost,two@example.org?cc=three@localhost&subject=hello"
		b.ReportAllocs()
		for b.Loop() {
			if n, ok := validateMailto(uri); !ok || n != 3 {
				b.Fatal(n, ok)
			}
		}
	})
	for name, list := range map[string]string{
		"bare_list": "one+tag@localhost, two@example.org",
		"group":     "Team: Jo <one+tag@localhost>, two@example.org;",
	} {
		b.Run(name, func(b *testing.B) {
			var rows [2]mailRow
			var dst [64]byte
			b.ReportAllocs()
			for b.Loop() {
				if n, err := writeMailAddresses(list, false, rows[:], dst[:]); err != nil || n != 2 {
					b.Fatal(n, err)
				}
			}
		})
	}
}
