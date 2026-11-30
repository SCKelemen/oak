package borrowchecker

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
)

// A borrow written directly as an argument has no name in the program, and
// the checker keeps its loan under one of its own: `$argument:1:0x14000a2c0`,
// the index of the argument and the address of the call. A conflict with
// that loan printed the name, so the message named nothing a reader could
// find and differed from one run to the next. It reads "(argument 2)" now
// (docs/spec/15-diagnostics.md sections 4 and 11).
func TestALoanOfAnArgumentIsNamedByItsPosition(t *testing.T) {
	for _, tt := range []struct {
		name, source string
		code         diagnostic.Code
		want         string
	}{
		{
			name: "a span after a view of the same owner",
			source: `frame: (buf: []u8, at: u32): []u8 = subslice(buf, at, 2)
both: (v: []u8, s: [*]u8): u32 {
  before: u32 = u32(v[0])
  s[0] = 99
  before + u32(v[0])
}
main: (): i32 {
  data: [4]u8 = [4]u8{ 10, 20, 30, 40 }
  i32_bits_u32(both(frame(view(&data), 0), span(&data)))
}
`,
			code: CodeSpanConflictsWithView,
			want: `writable span "(argument 2)" cannot be created while "data" has read-only views`,
		},
		{
			name: "two spans of one owner",
			source: `both: (a: [*]u32, b: [*]u32): u32 {
  a[0] = u32(1)
  b[0] = u32(2)
  a[0]
}
main: (): i32 {
  x: [4]u32 = [0, 0, 0, 0]
  i32_bits_u32(both(span(&x), span(&x)))
}
`,
			code: CodeSpanOverlap,
			want: `writable span "(argument 2)" may overlap existing writable access to "x"`,
		},
		{
			name: "the span of a deferred call",
			source: `zero: (s: [*]u8): () { s[0] = 0 }
main: (): i32 {
  data: [4]u8 = [4]u8{ 10, 20, 30, 40 }
  defer zero(span(&data))
  v: []u8 = view(&data)
  i32(v[1])
}
`,
			code: CodeSpanConflictsWithView,
			want: `writable span "(argument 1)" cannot be created while "data" has read-only views`,
		},
	} {
		t.Run(tt.name, func(t *testing.T) {
			bc := checkSource(t, tt.source)
			d := findBorrowDiagnostic(t, bc, tt.code)
			if d.Title != tt.want {
				t.Errorf("the conflict reads %q, want %q", d.Title, tt.want)
			}
			// Both ways out of the checker, and every text of a diagnostic.
			for _, text := range append([]string{diagText(bc)}, bc.Errors()...) {
				if strings.Contains(text, "$") || strings.Contains(text, "0x") {
					t.Errorf("the checker's name for a loan is printed:\n%s", text)
				}
			}
		})
	}
}

// The rewrite is of the checker's own names and nothing else: a name the
// program could have written, and an address that is not part of a loan's
// name, are left as they are.
func TestDisplayLoanNames(t *testing.T) {
	for _, tt := range []struct{ text, want string }{
		{`writable span "$argument:0:0x14000a2c0" cannot be created`, `writable span "(argument 1)" cannot be created`},
		{`$argument:11:0xc0001 covers [0, 4) of owner "data"`, `(argument 12) covers [0, 4) of owner "data"`},
		{`"$argument:0:0x1f" and "$argument:1:0x1f"`, `"(argument 1)" and "(argument 2)"`},
		{`view "v" cannot be created while "data" has writable access`, `view "v" cannot be created while "data" has writable access`},
		{`argument 0x10 of "f"`, `argument 0x10 of "f"`},
		{"", ""},
	} {
		if got := displayLoanNames(tt.text); got != tt.want {
			t.Errorf("displayLoanNames(%q) = %q, want %q", tt.text, got, tt.want)
		}
	}
}
