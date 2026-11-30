package typechecker

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
)

// One cause is one diagnostic (docs/spec/15-diagnostics.md section 9). An
// expression that did not check has said why and has no type; what depends
// on it does not report the cause again in its own words (failed.go).

// errorsOf checks a program and returns the title of each error, without
// the checker's "[type error] " mark.
func errorsOf(t *testing.T, source string) []string {
	t.Helper()
	tc := setupTypeChecker(source)
	tc.CheckProgram(parseProgram(source))
	var titles []string
	for _, d := range tc.Diagnostics() {
		if d.Severity == diagnostic.SeverityError {
			titles = append(titles, strings.TrimPrefix(d.Title, "[type error] "))
		}
	}
	return titles
}

// The review's re-run found three lines for one mistake: the conversion
// `i32(s.n)` of a u32 is "cannot widen u32 to i32", and it was followed by
// "undefined variable: i32", because the call the conversion form had
// refused was looked up as a function, and by "function main: expected
// return type i32, got ()", because the body, left without a value, read
// as the unit value. Each program here makes one mistake.
func TestAFailedExpressionIsReportedOnce(t *testing.T) {
	for _, tt := range []struct {
		name, source string
		want         string // the one error begins with this
	}{
		{
			name:   "a conversion the widening rule refuses, as a block's value",
			source: "S: type = struct { n: u32 }\n\nmain: (): i32 {\n  s: S = S { n: 7 }\n  i32(s.n)\n}\n",
			want:   "cannot widen u32 to i32",
		},
		{
			name:   "the same conversion as the whole body",
			source: "widen: (n: u32): i32 = i32(n)\n\nmain: (): i32 = 0\n",
			want:   "cannot widen u32 to i32",
		},
		{
			name:   "a conversion of a name that is not bound",
			source: "main: (): i32 = i32(missing)\n",
			want:   "undefined variable: missing",
		},
		{
			name:   "a conversion with no argument",
			source: "main: (): i32 = i32()\n",
			want:   "primitive constructor i32 expects 1 argument, got 0",
		},
		{
			name:   "a narrowing of a name that is not bound",
			source: "main: (): i32 {\n  b: u8 = u8_trunc_u32(missing)\n  0\n}\n",
			want:   "undefined variable: missing",
		},
		{
			name:   "a literal that does not fit the constructed type",
			source: "main: (): i32 {\n  b: u8 = u8(300)\n  0\n}\n",
			want:   "literal 300 does not fit in type u8",
		},
		{
			name:   "a failed operand inside the body's value",
			source: "main: (): i32 {\n  x: i32 = 1\n  x + i32(missing)\n}\n",
			want:   "undefined variable: missing",
		},
		{
			name:   "a failed value in a function literal",
			source: "main: (): i32 {\n  f: (u32) -> i32 = fn(n: u32): i32 { i32(n) }\n  0\n}\n",
			want:   "cannot widen u32 to i32",
		},
		{
			name:   "a declaration that is refused, used afterwards",
			source: "Pos: type = u32 where value >= u32(1)\n\nmain: (): i32 {\n  p: Pos\n  q: u32 = u32(p) + u32(p)\n  0\n}\n",
			want:   "variable p: the zero value of Pos",
		},
		{
			name:   "a declaration whose initializer is refused, used afterwards",
			source: "main: (): i32 {\n  n: u8 = u8(300)\n  m: u8 = n\n  0\n}\n",
			want:   "literal 300 does not fit in type u8",
		},
	} {
		t.Run(tt.name, func(t *testing.T) {
			got := errorsOf(t, tt.source)
			if len(got) != 1 || !strings.HasPrefix(got[0], tt.want) {
				t.Fatalf("want the one error %q, got %d:\n  %s", tt.want, len(got), strings.Join(got, "\n  "))
			}
		})
	}
}

// What is still an error of its own is still reported: a body that has no
// value at all, a value of the wrong type beside an unrelated mistake, and
// a use of a name that no declaration introduced.
func TestAnIndependentErrorIsStillReported(t *testing.T) {
	for _, tt := range []struct {
		name, source string
		want         []string // each error begins with one of these, in order
	}{
		{
			name:   "a body without a value",
			source: "main: (): i32 {\n  x: i32 = 1\n}\n",
			want:   []string{"function main: expected return type i32, got ()"},
		},
		{
			name:   "a value of the wrong type after an unrelated mistake",
			source: "main: (): i32 {\n  y: i32 = i32(missing)\n  true\n}\n",
			want:   []string{"undefined variable: missing", "function main: expected return type i32, got Bool"},
		},
		{
			name:   "a body without a value after an unrelated mistake",
			source: "main: (): i32 {\n  y: i32 = i32(missing)\n  z: i32 = 2\n}\n",
			want:   []string{"undefined variable: missing", "function main: expected return type i32, got ()"},
		},
		{
			name:   "a name that nothing declares, twice",
			source: "main: (): i32 {\n  a: i32 = missing\n  b: i32 = missing\n  0\n}\n",
			want:   []string{"undefined variable: missing", "undefined variable: missing"},
		},
		{
			name:   "a function called under the name of nothing",
			source: "main: (): i32 = convert(1)\n",
			want:   []string{"undefined variable: convert"},
		},
	} {
		t.Run(tt.name, func(t *testing.T) {
			got := errorsOf(t, tt.source)
			if len(got) != len(tt.want) {
				t.Fatalf("want %d errors, got %d:\n  %s", len(tt.want), len(got), strings.Join(got, "\n  "))
			}
			for i, want := range tt.want {
				if !strings.HasPrefix(got[i], want) {
					t.Errorf("error %d is %q, want it to begin %q", i+1, got[i], want)
				}
			}
		})
	}
}
