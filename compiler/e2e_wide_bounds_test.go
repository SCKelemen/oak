package compiler

import (
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

const wideBoundsProgram = `
next: (calls: [*]u32, digit: u32): u128 {
  calls[0] = calls[0] * u32(10) + digit
  u128(digit)
}
read: (buf: []i32, idx: u128): i32 = buf[idx]
main: (): i32 {
  a: [4]i32 = [4]i32{ 0, 10, 20, 30 }
  idx: u128 = u128(1)
  a[idx] = a[idx] + 1
  calls: [1]u32
  part: []i32 = a[next(span(&calls), u32(1)):next(span(&calls), u32(3))]
  assert(calls[0] == u32(13))
  assert(read(part, idx) == i32(20))
  assert(part[i32(1)] == i32(20))
  assert(len(part[u128(2):]) == u32(0))
  dest: [4]i32
  s: [*]i32 = span(&dest)
  w: [*]i32 = s[idx:u128(4)]
  w[idx] = read(part, u128(0))
  tail: [*]i32 = subslice(w, idx, u128(2))
  assert(tail[u128(0)] == i32(11))
  empty: []i32 = subslice(part, u128(2), u128(0))
  assert(len(empty) == u32(0))
  assert(len(subslice(part, u128(2), u128(0))) == u32(0))
  assert(len(subslice(tail, u32(1), u32(1))) == u32(1))
  assert(subslice(part, 1, 1)[0] == i32(20))
  assert(len(subslice(part, 0, next(span(&calls), u32(2)))) == u32(2))
  assert(calls[0] == u32(132))
  42
}`

func TestE2EWideSequenceBoundsInRange(t *testing.T) {
	const source = wideBoundsProgram
	t.Run("mixed", func(t *testing.T) {
		requireArm64Host(t)
		comp := New().WithSource("wide.oak", source).WithNativeBodies().WithNativeAsm()
		if _, code, abnormal := buildAndRunFrom(t, "wide_mixed", comp); abnormal || code != 42 {
			t.Fatalf("exit=(%d, %t), want 42", code, abnormal)
		}
	})
	t.Run("C", func(t *testing.T) {
		if code, abnormal := buildAndRun(t, "wide_bounds", source); abnormal || code != 42 {
			t.Fatalf("exit=(%d, %t), want 42", code, abnormal)
		}
	})
	t.Run("interpreter", func(t *testing.T) {
		if got := interpretChecked(t, source); got != 42 {
			t.Fatalf("got %d, want 42", got)
		}
	})
}

func wideBoundInterpreterError(t *testing.T, source string) string {
	t.Helper()
	model, err := New().WithSource("bounds.oak", source).Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	if result := evaluator.Eval(model.Tree.Root, env); isEvalError(result) {
		t.Fatalf("program definition: %v", result)
	}
	call := parser.New(layout.New(scanner.New("main()"))).ParseProgram()
	result := evaluator.Eval(call, env)
	failure, failed := result.(*object.Error)
	if !failed {
		t.Fatalf("main returned %v, want an error", result)
	}
	return failure.Message
}

func TestE2ESequenceBoundsRangeChecks(t *testing.T) {
	const wide = "(u128(1) << u128(64)) + u128(1)"
	for _, test := range []struct{ name, typ, value, operation string }{
		{"owned-read", "u128", wide, "_ = a[i]"},
		{"owned-store", "u128", wide, "a[i] = 42"},
		{"view-read", "u128", wide, "v: []i32 = view(&a)\n _ = v[i]"},
		{"span-store", "u128", wide, "s: [*]i32 = span(&a)\n s[i] = 42"},
		{"nested-place", "u128", wide, "rows: [3][1]i32\n rows[i][0] = 42"},
		{"owned-low", "u128", wide, "v: []i32 = a[i:]\n _ = len(v)"},
		{"view-high", "u128", wide, "v: []i32 = view(&a)\n w: []i32 = v[:i]\n _ = len(w)"},
		{"subslice-start", "u128", wide, "v: []i32 = view(&a)\n w: []i32 = subslice(v, i, 1)\n _ = len(w)"},
		{"subslice-count", "u128", wide, "v: []i32 = view(&a)\n w: []i32 = subslice(v, 1, i)\n _ = len(w)"},
		{"direct-subslice-count", "u128", wide, "v: []i32 = view(&a)\n _ = len(subslice(v, u32(0), i))"},
		{"wide-low-word", "u128", "u128(18446744073709551615)", "_ = a[i]"},
		{"negative-low", "i32", "i32(-1)", "v: []i32 = a[i:]\n _ = len(v)"},
		{"negative-high", "i32", "i32(-1)", "v: []i32 = a[:i]\n _ = len(v)"},
	} {
		t.Run(test.name, func(t *testing.T) {
			src := fmt.Sprintf("main: (): i32 {\n a: [3]i32\n i: %s = %s\n %s\n 42\n}", test.typ, test.value, test.operation)
			t.Run("C", func(t *testing.T) {
				if code, abnormal := buildAndRun(t, "bounds", src); !abnormal {
					t.Fatalf("exit=%d, want bounds trap", code)
				}
			})
			t.Run("interpreter", func(t *testing.T) {
				message := wideBoundInterpreterError(t, src)
				if !strings.Contains(message, "out of bounds") && !strings.Contains(message, "out of range") {
					t.Fatalf("got %q, want range error", message)
				}
			})
		})
	}
}

func TestSequenceBoundsRequireIntegers(t *testing.T) {
	for _, typ := range []string{"f32", "f64"} {
		for _, test := range []struct{ statement, message string }{
			{"_ = v[x]", "array index"}, {"v[x] = 42", "index must be an integer"},
			{"_ = v[x:]", "slice low bound"}, {"_ = v[:x]", "slice high bound"},
			{"_ = subslice(v, x, 1)", "subslice bounds"}, {"_ = subslice(v, 1, x)", "subslice bounds"},
		} {
			t.Run(typ+"/"+test.statement, func(t *testing.T) {
				src := fmt.Sprintf("invalid: (v: [*]i32, x: %s): () { %s }", typ, test.statement)
				if _, err := New().WithSource("invalid.oak", src).Check().Get(); err == nil || !strings.Contains(err.Error(), test.message) {
					t.Fatalf("got %v, want %s", err, test.message)
				}
			})
		}
	}
}

func TestE2EWideBoundsPreserveTrapOrder(t *testing.T) {
	const prefix = `
later: (): i32 { assert_eq(i32(12), i32(34)); 0 }
main: (): i32 {
  a: [3]i32
  i: u128 = u128(1) << u128(64)
`
	for _, body := range []string{
		"a[i] = later()",
		"w: []i32 = a[i:later()]",
		"v: []i32 = view(&a)\n  w: []i32 = subslice(v, i, later())",
	} {
		t.Run(body, func(t *testing.T) {
			source := prefix + body + "\n  42\n}"
			const want = "got 12, want 34"
			if message := wideBoundInterpreterError(t, source); !strings.Contains(message, want) {
				t.Fatalf("interpreter = %q, want later operand's error", message)
			}
			message, trapped, _ := buildAndRunStderr(t, "bound_order", source)
			if !trapped || !strings.Contains(message, want) {
				t.Fatalf("compiled stderr=%q trap=%t, want later operand's error", message, trapped)
			}
		})
	}
}

func TestSequenceBoundsLoweringWidths(t *testing.T) {
	const template = `
pub read: (a: []u32, i: TYPE): u32 = a[i]
pub tail: (a: []u32, i: TYPE): []u32 = a[i:]
pub set: (a: [*]u32, i: TYPE): () { a[i] = 42 }
pub cut: (a: []u32, i: TYPE): []u32 = subslice(a, i, i)
main: (): i32 = 0`
	for _, typ := range []string{"u32", "i32", "u64", "u128"} {
		t.Run(typ, func(t *testing.T) {
			source := strings.ReplaceAll(template, "TYPE", typ)
			output, err := New().WithSource("widths.oak", source).EmitC().Get()
			if err != nil {
				t.Fatal(err)
			}
			want := 0
			if typ == "u128" {
				want = 5 // read, store, suffix start, subslice start and count
				const body = "return x > (u128)18446744073709551615u ? (u64)18446744073709551615u : (u64)x;"
				if !strings.Contains(output, body) {
					t.Fatal("wide bounds lack the full-width saturation comparison")
				}
			}
			if got := strings.Count(output, "oak_conv_u64_saturating_u128( i )"); got != want {
				t.Fatalf("emitted %d wide bound conversions, want %d", got, want)
			}
		})
	}
}

func TestE2EWideIndexStaticProof(t *testing.T) {
	const source = `
pub bounded: (idx: u128): i32 {
  a: [4]i32 = [4]i32{ 39, 40, 41, 42 }
  a[idx & u128(3)] = a[idx & u128(3)] + i32(2)
  a[1]
}
main: (): i32 = bounded((u128(1) << u128(64)) + u128(1))`
	output, err := New().WithSource("bounded.oak", source).EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	body := cFunctionBody(t, output, "oak_bounded")
	if strings.Contains(body, "oak_0index(") || strings.Contains(body, "oak_store(") || strings.Contains(body, "oak_lv_idx(") {
		t.Fatalf("mask-derived bound lost its direct access:\n%s", body)
	}
	if got := interpretChecked(t, source); got != 42 {
		t.Fatalf("interpreter returned %d, want 42", got)
	}
	if code, abnormal := runAggregateGeneratedC(t, "wide_mask", output); abnormal || code != 42 {
		t.Fatalf("compiled exit=(%d,%t), want 42", code, abnormal)
	}
}
