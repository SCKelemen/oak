package prove

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/compiler"
)

func TestProofInputsExcludeHiddenPackageState(t *testing.T) {
	const src = `
import(std)
counter: u8 = 0
TILE: u8 (measured: 2, 8) = 4
stable: [1]u8 = [1]u8{ u8(7) }
changing: [1]u8 = [1]u8{ u8(1) }
up: (): u8 { counter = counter + u8(1); counter }
touch: (): u8 { s: [*]u8 = span(&changing); s[0] = u8(2); s[0] }
law: theorem (b: Bool) = b == (up() == u8(2))
other: theorem () = up() == u8(2)
start_only: theorem () = counter == u8(0)
read_mutable_array: theorem () = changing[0] == u8(1)
pinned_measurement: theorem () = TILE == u8(4)
wide_measurement: theorem (x: u32) = x == x && TILE == u8(4)
read_constant: theorem () { xs: []u8 = view(&stable); xs[0] == u8(7) }
local_writes: theorem (b: Bool) { v: u8 = 1; v = v+u8(1); v == u8(2) }
main: (): i32 = 0
`
	model := check(t, src)
	for _, measurement := range []string{"4", "8"} {
		t.Setenv("OAK_MEASURED_TILE", measurement)
		rows, err := Theorems(model, DefaultCases)
		if err != nil {
			t.Fatal(err)
		}
		if len(rows) != 8 {
			t.Fatalf("rows: %+v", rows)
		}
		for _, r := range rows {
			want := Open
			if r.Name == "local_writes" || r.Name == "read_constant" {
				want = Decided
			}
			if r.Status != want {
				t.Errorf("measurement %s, %s: %s (%s), want %s", measurement, r.Name, r.Status, r.Detail, want)
			}
		}
		if _, fixed := compiler.ConstantGlobals(model.Tree.Root, model.TypeChecker)["TILE"]; fixed {
			t.Fatal("host measurement authorized a constant fold")
		}
		if _, reason, err := CNFFor(model, "wide_measurement"); err != nil || !strings.Contains(reason, "TILE") {
			t.Fatalf("CNF: %q, %v", reason, err)
		}
	}
}

func TestProofCapturesOperandsWhenEvaluated(t *testing.T) {
	const src = `Big: type = struct { a: u64, b: u64, c: u64 }
combine: (v: Big, n: u64): u64 = v.a + n
arg_order: theorem () {
  v: Big = Big { a: u64(5), b: u64(0), c: u64(0) }
  combine(v, true ? { v.a = u64(6); v.a } | u64(0)) == u64(11)
}
eq_order: theorem () {
  v: Big = Big { a: u64(5), b: u64(0), c: u64(0) }
  v != (true ? { v.a = u64(6); v } | v)
}
main: (): i32 = 0
`
	rows, err := Theorems(check(t, src), DefaultCases)
	if err != nil || len(rows) != 2 {
		t.Fatalf("rows %+v, error %v", rows, err)
	}
	for _, r := range rows {
		if r.Status != Decided {
			t.Errorf("%s: %s (%s)", r.Name, r.Status, r.Detail)
		}
	}
}

func TestProveEngineF6MutableGlobalOrderIndependence(t *testing.T) {
	// Exact prove-engine F6 shape plus write-only mutation and wide bit-level
	// read: verdicts must not depend on theorem evaluation order, while
	// immutable constants stay decided.
	const src = `package main
CONST_VAL: u32 = 1
counter: u32 = 0
written_only: u32 = 0

bump: (): u32 {
  counter = counter + u32(1)
  counter
}

set_one: (): u32 {
  written_only = u32(1)
  u32(1)
}

first_call: theorem () { bump() == u32(1) }
fresh: theorem (x: u8) { counter == u32(1) || x == x + u8(1) }
write_first: theorem () { set_one() == u32(1) }
read_after_write: theorem (x: u8) { written_only == u32(1) || x == x + u8(1) }
wide_mutable: theorem (x: u32) { counter == u32(0) || x == x + u32(1) }
const_only: theorem (x: u8) { CONST_VAL == u32(1) && x == x }

main: (): i32 = 0
`
	rows, err := Theorems(check(t, src), DefaultCases)
	if err != nil {
		t.Fatal(err)
	}
	got := map[string]Result{}
	for _, r := range rows {
		got[r.Name] = r
	}
	for _, name := range []string{"first_call", "fresh", "write_first", "read_after_write", "wide_mutable"} {
		r, ok := got[name]
		if !ok {
			t.Fatalf("missing theorem %q", name)
		}
		if r.Status != Open {
			t.Errorf("%s: got %s (%s), want open", name, r.Status, r.Detail)
		}
	}
	if r := got["const_only"]; r.Status != Decided {
		t.Errorf("const_only: got %s (%s), want decided", r.Status, r.Detail)
	}
}
