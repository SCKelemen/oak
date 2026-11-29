package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
)

// TestE2ENativeSignedAtomicCells checks atomic cells of a signed narrow
// type on the native lane (docs/spec/65-machine-memory.md section 7a). The
// byte and halfword loads zero-extend, and a narrow signed value sits in
// its register sign-extended, so `Atomic[i16]` holding -16 compared as
// 65520 against zero. The validator agreed, because its span contract read
// the element's signedness from the spelling `Atomic[i16]`, and reported
// the wrong body `proven`. A compare-exchange with a negative expected
// value never matched the cell holding it. Each program exits 42 on the C
// lane and natively.
func TestE2ENativeSignedAtomicCells(t *testing.T) {
	requireArm64Host(t)
	cases := map[string]string{
		"ordering": "below: (cells: [*]Atomic[i16]): Bool {\n  atomic_load_relaxed(cells[0]) < 0\n}\n\n" +
			"main: (): i32 {\n  cells: [1]Atomic[i16]\n  atomic_store_relaxed(cells[0], -16)\n  below(span(&cells)) ? 42 | 7\n}\n",
		"division": "eighth: (cells: [*]Atomic[i16]): Bool {\n  atomic_load_acquire(cells[0]) / 8 == -2\n}\n\n" +
			"main: (): i32 {\n  cells: [1]Atomic[i16]\n  atomic_store_relaxed(cells[0], -16)\n  eighth(span(&cells)) ? 42 | 7\n}\n",
		"widening": "wide: (cells: [*]Atomic[i8]): Bool {\n  i32(atomic_load_relaxed(cells[0])) == -16\n}\n\n" +
			"main: (): i32 {\n  cells: [1]Atomic[i8]\n  atomic_store_relaxed(cells[0], i8(-16))\n  wide(span(&cells)) ? 42 | 7\n}\n",
		"compare-exchange": "swap: (cells: [*]Atomic[i16]): i16 {\n  atomic_compare_exchange_seq_cst_seq_cst(cells[0], i16(-16), i16(5))\n}\n\n" +
			"main: (): i32 {\n  cells: [1]Atomic[i16]\n  atomic_store_relaxed(cells[0], -16)\n  old: i16 = swap(span(&cells))\n  old == i16(-16) && atomic_load_relaxed(cells[0]) == i16(5) ? 42 | 7\n}\n",
	}
	for name, src := range cases {
		t.Run(name, func(t *testing.T) {
			if code, abnormal := buildAndRun(t, "atomic_c", src); abnormal || code != 42 {
				t.Fatalf("C lane: exit = (%d, abnormal=%v), want 42", code, abnormal)
			}
			var infos []string
			comp := New().WithSource("atomic.oak", src).WithNativeBodies().WithNativeAsm().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
				if d.Source == "native" {
					infos = append(infos, d.Message)
				}
			})
			if _, code, abnormal := buildAndRunFrom(t, "atomic_native", comp); abnormal || code != 42 {
				t.Fatalf("native: exit = (%d, abnormal=%v), want 42\n%s", code, abnormal, strings.Join(infos, "\n"))
			}
		})
	}
}
