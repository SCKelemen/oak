package compiler

import (
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/target"
)

// The length of an array in a compiled lane (docs/spec/90-backend.md
// section 6d). An owned array of 2^32 or more elements is laid out, zeroed,
// indexed and copied by the compiled lanes of a 64-bit target, and its
// length is not a u32. Two things went wrong with one (found after #1104):
//
//   - `big: [4294967296]u8` as a global or a local passed `oak vet` and was
//     clang's "initializer for aggregate with no elements requires explicit
//     braces": the C compiler counts the elements of an initializer in 32
//     bits. The emitter writes the empty braces for such an array now
//     (codegen/arrays.go, zeroArrayInitializer), and the program builds.
//   - `len(a)`, `view(&a)`, `span(&a)` and `a[:]` built, with the count
//     modulo 2^32 as the length: 1 for an array of 4294967297 elements.
//     They are refused where code is generated, under OAK-R0307
//     (compiler/array_lengths.go).

// refusedArrayLengths returns the stage's rejection by the length check,
// failing the test for anything else.
func refusedArrayLengths(t *testing.T, name string, err error) *DiagnosticError {
	t.Helper()
	var refused *DiagnosticError
	if !errors.As(err, &refused) || refused.Phase != "layout" {
		t.Fatalf("%s = %v, want a rejection by the layout phase", name, err)
	}
	for _, d := range refused.Diagnostics {
		if err := d.Validate(); err != nil || d.Severity != diagnostic.SeverityError || d.Code != CodeArrayLength || !d.HasPosition() {
			t.Fatalf("%s: want %s as an error with a position, got (%v) %s", name, CodeArrayLength, err, d.PlainText())
		}
	}
	return refused
}

const (
	// longArray has one element more than a u32 counts, and longerArray
	// two: its zero value is one the C compiler always initialized, so a
	// program can make a value of it and run.
	longArray   = "[4294967296]u8"
	longerArray = "[4294967297]u8"
	inAU32      = ", which holds at most 4294967295"
)

// unheldLengths are programs that take a length the compiled lanes cannot
// hold: the declarations, and each diagnostic's position and title.
var unheldLengths = []struct {
	name, declarations string
	want               []string
}{
	{
		name:         "len of a parameter",
		declarations: "count: (a: " + longArray + "): u32 = len(a)\n",
		want:         []string{"1:38 len of " + longArray + " is 4294967296, and a compiled lane returns it as a u32" + inAU32},
	},
	{
		// The program that ran: its exit status was 1.
		name:         "len of a local",
		declarations: "count: (): u32 {\n  a: " + longerArray + "\n  len(a)\n}\n",
		want:         []string{"3:6 len of " + longerArray + " is 4294967297, and a compiled lane returns it as a u32" + inAU32},
	},
	{
		name:         "len of a global",
		declarations: "big: " + longArray + "\ncount: (): u32 = len(big)\n",
		want:         []string{"2:21 len of " + longArray + " is 4294967296, and a compiled lane returns it as a u32" + inAU32},
	},
	{
		// The outer array has two elements; the one measured is a row.
		name:         "len of an element",
		declarations: "count: (a: [2]" + longArray + "): u32 = len(a[0])\n",
		want:         []string{"1:41 len of " + longArray + " is 4294967296, and a compiled lane returns it as a u32" + inAU32},
	},
	{
		name:         "a view",
		declarations: "count: (a: " + longArray + "): u32 = len(view(&a))\n",
		want:         []string{"1:43 a view of " + longArray + " has 4294967296 elements, and a compiled lane holds its length in a u32" + inAU32},
	},
	{
		name:         "a view passed on",
		declarations: "total: (v: []u8): u32 = len(v)\ncount: (a: " + longArray + "): u32 = total(view(&a))\n",
		want:         []string{"2:45 a view of " + longArray + " has 4294967296 elements, and a compiled lane holds its length in a u32" + inAU32},
	},
	{
		name:         "a span",
		declarations: "count: (a: " + longArray + "): u32 {\n  b: " + longArray + " = a\n  len(span(&b))\n}\n",
		want:         []string{"3:11 a span of " + longArray + " has 4294967296 elements, and a compiled lane holds its length in a u32" + inAU32},
	},
	{
		// The slice that built without a word from the C compiler.
		name:         "the whole array as a slice",
		declarations: "part: (a: " + longerArray + "): u32 = len(a[:])\n",
		want:         []string{"1:39 this slice of " + longerArray + " has 4294967297 elements, and a compiled lane holds a view's length in a u32" + inAU32},
	},
	{
		name:         "a slice from a literal bound",
		declarations: "part: (a: " + longerArray + "): u32 = len(a[1:])\n",
		want:         []string{"1:39 this slice of " + longerArray + " has 4294967296 elements, and a compiled lane holds a view's length in a u32" + inAU32},
	},
	{
		name:         "a slice from a converted literal",
		declarations: "part: (a: " + longerArray + "): u32 = len(a[u32(0):])\n",
		want:         []string{"1:39 this slice of " + longerArray + " has 4294967297 elements, and a compiled lane holds a view's length in a u32" + inAU32},
	},
	{
		// The template is written once; the report names the instance
		// (docs/spec/15-diagnostics.md section 4).
		name:         "an instance of a generic function",
		declarations: "pick[T]: (a: [4294967296]T): u32 = len(a)\ncount: (a: " + longArray + "): u32 = pick(a)\n",
		want:         []string{"1:39 len of " + longArray + " in pick[u8] is 4294967296, and a compiled lane returns it as a u32" + inAU32},
	},
	{
		name:         "two in one function",
		declarations: "count: (a: " + longArray + "): u32 = len(a) + len(view(&a))\n",
		want: []string{
			"1:38 len of " + longArray + " is 4294967296, and a compiled lane returns it as a u32" + inAU32,
			"1:52 a view of " + longArray + " has 4294967296 elements, and a compiled lane holds its length in a u32" + inAU32,
		},
	},
}

func TestLengthOverAU32IsRefusedBeforeAnyBackend(t *testing.T) {
	for _, tt := range unheldLengths {
		t.Run(tt.name, func(t *testing.T) {
			comp := New().WithSource("length.oak", tt.declarations+"main: (): i32 = 0\n").WithTarget(wideTarget)
			// What the checker alone is asked: `oak prove` and the REPL are
			// not held to the compiled lanes' u32.
			if _, err := comp.Check().Get(); err != nil {
				t.Fatalf("Check = %v, want the program accepted", err)
			}
			_, emitErr := comp.EmitC().Get()
			_, nativeErr := comp.EmitNative(ObjectFormat(wideTarget)).Get()
			_, vetErr := comp.WithCodegenChecks().Check().Get()
			built := refusedArrayLengths(t, "EmitC", emitErr)
			for name, err := range map[string]error{"EmitNative": nativeErr, "WithCodegenChecks().Check": vetErr} {
				if other := refusedArrayLengths(t, name, err); other.Error() != built.Error() {
					t.Fatalf("EmitC and %s disagree:\n%v\n%v", name, built, other)
				}
			}
			if got := placed(built); strings.Join(got, "\n") != strings.Join(tt.want, "\n") {
				t.Fatalf("diagnostics:\n%s\nwant:\n%s", strings.Join(got, "\n"), strings.Join(tt.want, "\n"))
			}
			for _, d := range built.Diagnostics {
				if len(d.Advice) != 2 || d.Advice[0].Kind != diagnostic.AdviceNote || !strings.Contains(d.Advice[0].Message, "its length, which is a u32") || d.Advice[1].Kind != diagnostic.AdviceHelp {
					t.Fatalf("the diagnostic must say what the lanes do with the array and what to write: %v", d.Advice)
				}
			}
		})
	}
}

// heldLengths are programs the check keeps: everything the compiled lanes
// do right with an array of 2^32 or more elements, and every length that
// fits.
var heldLengths = map[string]string{
	"a global, zeroed":              "big: " + longArray + "\n",
	"a local, zeroed":               "probe: (): i32 {\n  a: " + longArray + "\n  7\n}\n",
	"a parameter":                   "first: (a: " + longArray + "): u8 = 3\n",
	"a payload":                     "Big: type =\n  | Has: " + longArray + "\n  | Not\n",
	"an index of a u64":             "at: (a: " + longArray + ", i: u64): u8 = a[i]\n",
	"an index of a u32":             "at: (a: " + longArray + ", i: u32): u8 = a[i]\n",
	"the last index a literal has":  "at: (a: " + longArray + "): u8 = a[4294967295]\n",
	"a store":                       "put: (a: " + longArray + ", i: u64): u8 {\n  b: " + longArray + " = a\n  b[i] = 7\n  b[i]\n}\n",
	"a copy":                        "keep: (a: " + longArray + "): u8 {\n  b: " + longArray + " = a\n  b[0]\n}\n",
	"an equality":                   "same: (a: " + longArray + ", b: " + longArray + "): Bool = a == b\n",
	"a slice between literals":      "part: (a: " + longArray + "): u32 = len(a[0:42])\n",
	"a slice that fits, to the end": "part: (a: " + longerArray + "): u32 = len(a[2:])\n",
	"a slice that fits, from 0":     "part: (a: " + longerArray + "): u32 = len(a[:4294967295])\n",
	// Not known when the program is compiled: the slice helper computes
	// the length at run time.
	"a slice between run-time bounds":  "part: (a: " + longerArray + ", low: u64, high: u64): u32 = len(a[low:high])\n",
	"len of the outer array":           "count: (a: [2]" + longArray + "): u32 = len(a)\n",
	"the element of a view":            "count: (v: []" + longArray + "): u32 = len(v)\n",
	"len at the largest u32":           "count: (a: [4294967295]u8): u32 = len(a)\n",
	"a view at the largest u32":        "count: (a: [4294967295]u8): u32 = len(view(&a))\n",
	"the whole slice at the largest":   "part: (a: [4294967295]u8): u32 = len(a[:])\n",
	"len of a view":                    "count: (v: []u8): u32 = len(v)\n",
	"a function called len on a value": "count: (a: [4]u8): u32 = len(a) + len(view(&a)) + len(a[:])\n",
}

func TestLengthTheLanesHoldIsKept(t *testing.T) {
	for name, declarations := range heldLengths {
		t.Run(name, func(t *testing.T) {
			comp := New().WithSource("length.oak", declarations+"main: (): i32 = 0\n").WithTarget(wideTarget)
			if _, err := comp.WithCodegenChecks().Check().Get(); err != nil {
				t.Fatalf("WithCodegenChecks().Check = %v, want the program accepted", err)
			}
			if _, err := comp.EmitC().Get(); err != nil {
				t.Fatalf("EmitC = %v, want C", err)
			}
		})
	}
}

// On a 32-bit target an array of 2^32 elements is over the size limit, and
// that rule reports it where it is declared (OAK-R0306): the length is not
// reported beside it.
func TestLengthOnA32BitTargetIsTheSizeLimits(t *testing.T) {
	src := "count: (a: " + longArray + "): u32 = len(a) + len(view(&a))\nmain: (): i32 = 0\n"
	_, err := New().WithSource("length.oak", src).WithTarget(narrowTarget).EmitC().Get()
	refused := refusedTypeSizes(t, "EmitC", err)
	want := "1:9 the type " + longArray + " is 4294967296 bytes, and a type built for freestanding/arm is at most 4294967295 bytes"
	if got := placed(refused); len(got) != 1 || got[0] != want {
		t.Fatalf("diagnostics:\n%s\nwant:\n%s", strings.Join(got, "\n"), want)
	}
}

// The zero value of an array of 2^32 or more elements is written with the
// empty braces, which the C compiler takes for any count, and `{0}` stays
// for every other array that has a first element of its first element.
// The C compiles: before, a count that is a multiple of 2^32 was "an
// aggregate with no elements" to `{0}`, and so was `rows: [2][0]u8`, whose
// first dimension is not the one of no elements (D101,
// compiler/zero_storage_test.go).
func TestZeroValueOfALongArrayIsInitialized(t *testing.T) {
	if _, pointerBits := target.Host().DataModel(); pointerBits != 64 {
		t.Skip("an array of 2^32 elements is over the size limit of a 32-bit host")
	}
	cc, ccErr := exec.LookPath("cc")
	for name, tt := range map[string]struct{ declarations, zeroed, initializer string }{
		"a global of 2^32":            {"big: " + longArray + "\n", "big", " = { { } };"},
		"a global of 2^32 + 1":        {"big: " + longerArray + "\n", "big", " = { { } };"},
		"a global of 2^33":            {"big: [8589934592]u8\n", "big", " = { { } };"},
		"a global of rows of 2^32":    {"big: [2]" + longArray + "\n", "big", " = { { } };"},
		"a global of 2^32 pairs":      {"big: [4294967296][2]u8\n", "big", " = { { } };"},
		"a local of 2^32":             {"probe: (): i32 {\n  a: " + longArray + "\n  7\n}\n", "a", " = { { } };"},
		"a local of rows of 2^32":     {"probe: (): i32 {\n  a: [3]" + longArray + "\n  7\n}\n", "a", " = { { } };"},
		"a global of the largest u32": {"big: [4294967295]u8\n", "big", " = {0};"},
		"a local of four":             {"probe: (): i32 {\n  a: [4]u8\n  7\n}\n", "a", " = {0};"},
		"a local of a grid":           {"probe: (): i32 {\n  a: [4][8]u8\n  7\n}\n", "a", " = {0};"},
		// A dimension of no elements that is not the first: `{0}` names the
		// first element of the first element, and there is none (D101).
		"a global of rows of none":       {"rows: [2][0]u8\n", "rows", " = { { } };"},
		"a local of rows of none":        {"probe: (): i32 {\n  a: [2][0]u8\n  7\n}\n", "a", " = { { } };"},
		"a global of grids of none":      {"rows: [3][2][0]u8\n", "rows", " = { { } };"},
		"a global of rows of no triples": {"rows: [2][0][3]u8\n", "rows", " = { { } };"},
		"a global of no rows":            {"rows: [0][2]u8\n", "rows", " = { { } };"},
	} {
		t.Run(name, func(t *testing.T) {
			code, err := New().WithSource("zero.oak", tt.declarations+"main: (): i32 = 0\n").EmitC().Get()
			if err != nil {
				t.Fatalf("EmitC = %v, want C", err)
			}
			declared := ""
			for _, line := range strings.Split(code, "\n") {
				if strings.HasSuffix(line, " "+tt.zeroed+tt.initializer) {
					declared = line
				}
			}
			if declared == "" {
				t.Fatalf("no declaration of %s ends in %q:\n%s", tt.zeroed, tt.initializer, code)
			}
			if ccErr != nil {
				t.Skip("no C compiler on PATH")
			}
			file := filepath.Join(t.TempDir(), "zero.c")
			if err := os.WriteFile(file, []byte(code), 0o644); err != nil {
				t.Fatal(err)
			}
			if out, err := exec.Command(cc, append(append([]string{}, testCFlags...), "-fsyntax-only", file)...).CombinedOutput(); err != nil || len(out) != 0 {
				t.Fatalf("the C compiler on %s: %v\n%s", strings.TrimSpace(declared), err, out)
			}
		})
	}
}
