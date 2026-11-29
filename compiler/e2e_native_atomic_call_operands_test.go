package compiler

import (
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
)

// A call in an operand of an atomic builtin on the native lane
// (docs/spec/65-machine-memory.md section 7a). The lowering formed the
// cell's address first and held it in a scratch register across the
// operand's `bl`; the checker refused every access through the register the
// call spill reloaded, and the build stopped. The address is formed again
// after the last call (nativegen/atomics.go, atomicOperandsCall).

// nativeAtomicCallOperandsProgram is one function per carrier and cell
// form — an element of a span of cells, an atomic field of a span element —
// with a call in every operand position of every operation: the stored
// value, the exchanged value, each fetch operand, compare-exchange's
// expected and desired operands alone and together, and the cell's index.
// The helpers are `pub`, which the source inliner leaves as calls.
func nativeAtomicCallOperandsProgram() (source string, functions []string) {
	var b strings.Builder
	var checks []string
	for _, carrier := range []struct {
		name  string
		v     int
		total int
	}{
		// v = 5:  6 + 7 + 13 + 7 + 15 + 6 + 1 + 6 + 6 + 3 + 3 = 73
		// v = -9: -8 - 7 - 15 - 7 - 7 - 8 + 1 - 8 - 8 + 3 + 3 = -61
		{"u8", 5, 73}, {"i16", -9, -61}, {"u32", 5, 73}, {"i32", -9, -61}, {"u64", 5, 73}, {"i64", -9, -61},
	} {
		t := carrier.name
		fmt.Fprintf(&b, "Cursor_%[1]s: type = struct { head: u64, tail: Atomic[%[1]s] }\n\n", t)
		fmt.Fprintf(&b, "pub step_%[1]s: (x: %[1]s): %[1]s {\n  x + 1\n}\n\n", t)
		for _, form := range []struct{ name, param, cell, picked, storage, argument string }{
			{"cell", "[*]Atomic[" + t + "]", "cells[i]", "cells[pick(i)]", "[3]Atomic[" + t + "]", "span(&%s)"},
			{"field", "[*]Cursor_" + t, "cells[i].tail", "cells[pick(i)].tail", "[3]Cursor_" + t, "span(&%s)"},
		} {
			fn := "ops_" + t + "_" + form.name
			functions = append(functions, fn)
			body := `%[1]s: (cells: %[2]s, i: u32, v: %[3]s): %[3]s {
  atomic_store_release(%[4]s, step_%[3]s(v))
  a: %[3]s = atomic_exchange_acq_rel(%[4]s, step_%[3]s(step_%[3]s(v)))
  b: %[3]s = atomic_fetch_add_seq_cst(%[4]s, step_%[3]s(v))
  c: %[3]s = atomic_fetch_sub_relaxed(%[4]s, step_%[3]s(v))
  d: %[3]s = atomic_fetch_or_release(%[4]s, step_%[3]s(v) + step_%[3]s(v))
  e: %[3]s = atomic_fetch_and_acquire(%[4]s, step_%[3]s(v))
  f: %[3]s = atomic_fetch_xor_acq_rel(%[4]s, step_%[3]s(step_%[3]s(v)))
  now: %[3]s = atomic_load_relaxed(%[4]s)
  g: %[3]s = atomic_compare_exchange_seq_cst_seq_cst(%[4]s, step_%[3]s(now) - 1, step_%[3]s(v))
  h: %[3]s = atomic_compare_exchange_acq_rel_acquire(%[4]s, v, step_%[3]s(g))
  k: %[3]s = atomic_compare_exchange_relaxed_relaxed(%[4]s, step_%[3]s(v), step_%[3]s(step_%[3]s(g)))
  l: %[3]s = atomic_load_acquire(%[4]s)
  m: %[3]s = atomic_fetch_add_relaxed(%[5]s, v)
  a + b + c + d + e + f + g + h + k + l + m
}

`
			fmt.Fprintf(&b, body, fn, form.param, t, form.cell, form.picked)
			storage := "s_" + t + "_" + form.name
			checks = append(checks, fmt.Sprintf("  %[1]s: %[2]s\n  passed = passed + (%[3]s(%[4]s, u32(1), %[5]d) == %[6]d ? 1 | 0)\n",
				storage, form.storage, fn, fmt.Sprintf(form.argument, storage), carrier.v, carrier.total))
		}
	}
	b.WriteString("pub pick: (x: u32): u32 {\n  x\n}\n\n")
	b.WriteString("main: (): i32 {\n  passed: i32 = 0\n" + strings.Join(checks, "") + "  passed\n}\n")
	return b.String(), functions
}

// nativeLowered builds src with the native lane and returns its exit code
// with the lane's diagnostics.
func nativeLowered(t *testing.T, name, src string) (int, string) {
	t.Helper()
	var infos []string
	comp := New().WithSource(name+".oak", src).WithNativeBodies().WithNativeAsm().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
		if d.Source == "native" {
			infos = append(infos, d.Message)
		}
	})
	_, code, abnormal := buildAndRunFrom(t, name+"_native", comp)
	joined := strings.Join(infos, "\n")
	if abnormal {
		t.Fatalf("native: abnormal exit %d\n%s", code, joined)
	}
	return code, joined
}

func TestE2ENativeAtomicCallOperands(t *testing.T) {
	requireArm64Host(t)
	src, functions := nativeAtomicCallOperandsProgram()
	want := len(functions)
	if got := interpretChecked(t, src); got != int64(want) {
		t.Fatalf("interpreter: %d of %d functions computed their total", got, want)
	}
	if code, abnormal := buildAndRun(t, "atomic_call_operands_c", src); abnormal || code != want {
		t.Fatalf("C backend: exit = (%d, abnormal=%v), want %d", code, abnormal, want)
	}
	code, infos := nativeLowered(t, "atomic_call_operands", src)
	if code != want {
		t.Fatalf("native: exit = %d, want %d\n%s", code, want, infos)
	}
	for _, fn := range functions {
		if !strings.Contains(infos, "asm unit "+fn+":") {
			t.Errorf("%s must lower natively; diagnostics:\n%s", fn, infos)
		}
	}
}

// The reported program: a fetch-max written as a compare-exchange loop whose
// desired operand is the call, the shape stdlib/atomic.oak's acq_rel and
// seq_cst compositions take.
func TestE2ENativeAtomicCompareExchangeDesiredCall(t *testing.T) {
	requireArm64Host(t)
	const src = `
umax32: (a: u32, b: u32): u32 = a < b ? b | a

fetch_max: (cells: [*]Atomic[u32], index: u32, value: u32): u32 {
  seen: u32 = atomic_load_relaxed(cells[index])
  done: Bool = false
  while !done {
    prior: u32 = atomic_compare_exchange_acq_rel_acquire(cells[index], seen, umax32(seen, value))
    done = prior == seen
    seen = prior
  }
  seen
}

main: (): i32 {
  cells: [2]Atomic[u32]
  atomic_store_relaxed(cells[1], u32(5))
  // 5 -> 9 returns 5; 9 stays 9 and returns 9; the cell holds 9: 5 + 9 + 9
  a: u32 = fetch_max(span(&cells), u32(1), u32(9))
  b: u32 = fetch_max(span(&cells), u32(1), u32(3))
  i32_bits_u32(a + b + atomic_load_relaxed(cells[1]))
}
`
	if got := interpretChecked(t, src); got != 23 {
		t.Fatalf("interpreter: %d, want 23", got)
	}
	if code, abnormal := buildAndRun(t, "atomic_cas_call_c", src); abnormal || code != 23 {
		t.Fatalf("C backend: exit = (%d, abnormal=%v), want 23", code, abnormal)
	}
	code, infos := nativeLowered(t, "atomic_cas_call", src)
	if code != 23 {
		t.Fatalf("native: exit = %d, want 23\n%s", code, infos)
	}
	if !strings.Contains(infos, "asm unit fetch_max:") {
		t.Errorf("fetch_max must lower natively; diagnostics:\n%s", infos)
	}
}
