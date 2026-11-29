package compiler

import (
	"strings"
	"testing"
)

func TestTemporaryRegionArgumentReleasesEveryBackingLoan(t *testing.T) {
	const prelude = `Pair[R]: type = struct { first: Span[u8,R], second: Span[u8,R] }
right[R]: (p: Pair[R]): Span[u8,R] = p.second
id[R]: (s: Span[u8,R]): Span[u8,R] = s
inspect: (s: [*]u8): u32 = len(s)
both: (a: [*]u8, b: [*]u8): u32 = len(a) + len(b)
`
	for _, test := range []struct {
		name, body string
		valid      bool
	}{
		{"call", "n := inspect(right(p)); p.second[0] = 41; n", true},
		{"nested transfer", "n := inspect(id(right(p))); p.second[0] = 41; n", true},
		{"conditional transfer", "n := inspect(id(flag ? p.first | p.second)); p.second[0] = 41; n", true},
		{"nested selections", "n := inspect(id(flag ? (flag ? p.first | p.second) | p.first)); p.first[0] = 41; n", true},
		{"live first argument", "both(right(p), p.second)", false},
		{"named result stays live", "s := id(right(p)); p.second[0] = 41; len(s)", false},
	} {
		t.Run(test.name, func(t *testing.T) {
			source := prelude + "probe[R]: (p: Pair[R], flag: Bool): u32 { " + test.body + " }"
			_, err := New().WithSource("temporary.oak", source).Check().Get()
			if test.valid && err != nil {
				t.Fatal(err)
			}
			if !test.valid && (err == nil || !strings.Contains(err.Error(), "suspended")) {
				t.Fatalf("expected use of a suspended span to be rejected, got %v", err)
			}
		})
	}
}
