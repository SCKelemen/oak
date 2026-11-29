package compiler

import (
	"fmt"
	"runtime"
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

// An index the operand's call could change is evaluated exactly once, before
// the operands, and the cell is the one it named then: `bump` and `nudge`
// move the slot the index was read from while they compute the operand.
const nativeAtomicCapturedIndexProgram = `
Cursor: type = struct { head: u64, tail: Atomic[i16] }

pub step: (x: u32): u32 {
  x + 1
}

pub bump: (slots: [*]u32, v: u32): u32 {
  slots[0] = 2
  v + 1
}

pub nudge: (slots: [*]u32, w: i16): i16 {
  slots[0] = 0
  w - 1
}

moved: (cells: [*]Atomic[u32], slots: [*]u32, v: u32): u32 {
  // slots[0] is 1 when the index is read and 2 after the operand:
  // cells[1]: 0 -> v + 1
  a: u32 = atomic_fetch_add_relaxed(cells[slots[0]], bump(slots, v))
  slots[0] = 1
  // cells[1]: expects v + 1, -> v + 2; cells[2] is never written
  b: u32 = atomic_compare_exchange_acq_rel_acquire(cells[slots[0]], step(v), bump(slots, step(v)))
  a + b + atomic_load_relaxed(cells[1]) + atomic_load_relaxed(cells[2])
}

moved_field: (cursors: [*]Cursor, slots: [*]u32, w: i16): i16 {
  // slots[0] is 1 when the index is read and 0 after the operand:
  // cursors[1].tail: 0 -> w - 1; cursors[0].tail is never written
  c: i16 = atomic_exchange_seq_cst(cursors[slots[0]].tail, nudge(slots, w))
  c + atomic_load_relaxed(cursors[1].tail) + atomic_load_relaxed(cursors[0].tail)
}

main: (): i32 {
  passed: i32 = 0
  moving: [4]Atomic[u32]
  slots: [1]u32
  slots[0] = u32(1)
  // 0 + 6 + 7 + 0
  passed = passed + (moved(span(&moving), span(&slots), u32(5)) == u32(13) ? 1 | 0)
  passed = passed + (slots[0] == u32(2) ? 1 | 0)
  cursors: [2]Cursor
  slots[0] = u32(1)
  // 0 + -4 + 0
  passed = passed + (moved_field(span(&cursors), span(&slots), i16(-3)) == i16(-4) ? 1 | 0)
  passed = passed + (slots[0] == u32(0) ? 1 | 0)
  passed
}
`

func TestE2ENativeAtomicCapturedIndex(t *testing.T) {
	requireArm64Host(t)
	const src, want = nativeAtomicCapturedIndexProgram, 4
	if got := interpretChecked(t, src); got != want {
		t.Fatalf("interpreter: %d of %d checks passed", got, want)
	}
	if code, abnormal := buildAndRun(t, "atomic_captured_index_c", src); abnormal || code != want {
		t.Fatalf("C backend: exit = (%d, abnormal=%v), want %d", code, abnormal, want)
	}
	code, infos := nativeLowered(t, "atomic_captured_index", src)
	if code != want {
		t.Fatalf("native: exit = %d, want %d\n%s", code, want, infos)
	}
	for _, fn := range []string{"moved", "moved_field"} {
		if !strings.Contains(infos, "asm unit "+fn+":") {
			t.Errorf("%s must lower natively; diagnostics:\n%s", fn, infos)
		}
	}
}

// The index is a call that counts itself: every operation evaluates it
// exactly once, so four operations reach four successive cells and leave the
// count at four, in the interpreter, the C backend and the native lane. The
// verifier's Oak-side model of a read-modify-write once lowered the cell
// path twice, counted the index's effect twice, and reported the native
// lowering — which counts it once — as a disagreement (asm/atomics.go,
// lowerAtomic).
const atomicCountedIndexProgram = `
pub step: (x: u32): u32 {
  x + 1
}

pub next: (count: [*]u32): u32 {
  count[0] = count[0] + 1
  count[0] - 1
}

` + `counted: (cells: [*]Atomic[u32], count: [*]u32, v: u32): u32 {
  // cells[0] = v + 1
  atomic_store_release(cells[next(count)], step(v))
  // cells[1]: 0 -> v + 1
  a: u32 = atomic_fetch_add_seq_cst(cells[next(count)], step(v))
  // cells[2]: 0 -> 1
  b: u32 = atomic_exchange_acq_rel(cells[next(count)], step(a))
  // cells[3]: expects 0, 0 -> v + 1
  c: u32 = atomic_compare_exchange_seq_cst_seq_cst(cells[next(count)], step(b) - 1, step(v))
  a + b + c + atomic_load_relaxed(cells[0]) + atomic_load_relaxed(cells[1]) + atomic_load_relaxed(cells[2]) + atomic_load_relaxed(cells[3])
}

main: (): i32 {
  cells: [4]Atomic[u32]
  count: [1]u32
  // 0 + 0 + 0 + 6 + 6 + 1 + 6
  total: u32 = counted(span(&cells), span(&count), u32(5))
  total == u32(19) && count[0] == u32(4) ? 42 | 7
}
`

func TestE2EAtomicCountedIndexEvaluatedOnce(t *testing.T) {
	if got := interpretChecked(t, atomicCountedIndexProgram); got != 42 {
		t.Fatalf("interpreter: %d, want 42", got)
	}
	if code, abnormal := buildAndRun(t, "atomic_counted_index_c", atomicCountedIndexProgram); abnormal || code != 42 {
		t.Fatalf("C backend: exit = (%d, abnormal=%v), want 42", code, abnormal)
	}
	if runtime.GOARCH != "arm64" {
		return
	}
	code, infos := nativeLowered(t, "atomic_counted_index", atomicCountedIndexProgram)
	if code != 42 {
		t.Fatalf("native: exit = %d, want 42\n%s", code, infos)
	}
	if !strings.Contains(infos, "asm unit counted:") {
		t.Errorf("counted must lower natively; diagnostics:\n%s", infos)
	}
}

// A store is the only use of its cell path: `atomic_store_relaxed(cells[v],
// v)` and then `v`. Within the span it stores; past it — the span of no
// cells here — it traps, in every lane. The verifier's Oak-side model of a
// store once carried no bounds trap, so the native lowering's trap was
// reported as a disagreement and the native build stopped.
const atomicStoreOnlyProgram = `
store_only: (cells: [*]Atomic[u32], v: u32): u32 {
  atomic_store_relaxed(cells[v], v)
  v
}

main: (): i32 {
  cells: [4]Atomic[u32]
  none: [0]Atomic[u32]
  kept: u32 = store_only(span(&cells), u32(3))
  seen: u32 = atomic_load_relaxed(cells[3])
  %s
  i32_bits_u32(kept * u32(10) + seen)
}
`

func TestE2EAtomicStoreAloneTrapsPastItsSpan(t *testing.T) {
	inside := fmt.Sprintf(atomicStoreOnlyProgram, "")
	outside := fmt.Sprintf(atomicStoreOnlyProgram, "kept = store_only(span(&none), u32(0))")
	if got := interpretChecked(t, inside); got != 33 {
		t.Fatalf("interpreter: %d, want 33", got)
	}
	if code, abnormal := buildAndRun(t, "atomic_store_only_c", inside); abnormal || code != 33 {
		t.Fatalf("C backend: exit = (%d, abnormal=%v), want 33", code, abnormal)
	}
	if _, abnormal := buildAndRun(t, "atomic_store_only_trap_c", outside); !abnormal {
		t.Fatalf("C backend: a store past the span must trap")
	}
	if runtime.GOARCH != "arm64" {
		return
	}
	code, infos := nativeLowered(t, "atomic_store_only", inside)
	if code != 33 {
		t.Fatalf("native: exit = %d, want 33\n%s", code, infos)
	}
	if !strings.Contains(infos, "asm unit store_only: proven") {
		t.Errorf("store_only must lower natively and be proven; diagnostics:\n%s", infos)
	}
	comp := New().WithSource("atomic_store_only_trap.oak", outside).WithNativeBodies().WithNativeAsm()
	if _, _, abnormal := buildAndRunFrom(t, "atomic_store_only_trap_native", comp); !abnormal {
		t.Fatalf("native: a store past the span must trap")
	}
}
