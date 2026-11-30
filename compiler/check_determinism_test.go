package compiler

import (
	"strings"
	"testing"
)

// TestCheckDiagnosticsAreDeterministic pins what FuzzCheck found: diagnostics
// that followed Go's map iteration order (rendering a record type, checking a
// record literal's fields, reporting definition-less declarations) now come
// out in source or name order, the same on every run
// (docs/spec/15-diagnostics.md section 11, Determinism).
func TestCheckDiagnosticsAreDeterministic(t *testing.T) {
	cases := []struct {
		name, source string
		want         []string // in this order
	}{
		{
			name:   "record type rendering",
			source: "f: (p: { y: i32, x: i32, z: i32 }): i32 = p.w\n",
			want:   []string{"field w not found in record type struct{ x: i32, y: i32, z: i32 }"},
		},
		{
			name:   "record literal fields",
			source: "main: (): i32 {\n  r := { b: missing_b, a: missing_a, c: missing_c }\n  0\n}\n",
			want: []string{
				"2:13: [type error] undefined variable: missing_b",
				"2:27: [type error] undefined variable: missing_a",
				"2:41: [type error] undefined variable: missing_c",
			},
		},
		{
			name:   "definition-less declarations",
			source: "zeta: (x: u32): u32\nalpha: (x: u32): u32\nmain: (): i32 = 0\n",
			// In name order, each at its declaration.
			want: []string{"2:1: function alpha is declared without a definition", "1:1: function zeta is declared without a definition"},
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			// Go randomizes each map iteration, so an order-dependent
			// rendering would differ across these runs.
			for run := 0; run < 16; run++ {
				_, err := New().WithSource("determinism.oak", tc.source).Check().Get()
				if err == nil {
					t.Fatal("the program was accepted")
				}
				text, at := err.Error(), 0
				for _, want := range tc.want {
					i := strings.Index(text[at:], want)
					if i < 0 {
						t.Fatalf("run %d: want %q after byte %d of:\n%s", run, want, at, text)
					}
					at += i + len(want)
				}
			}
		})
	}
}
