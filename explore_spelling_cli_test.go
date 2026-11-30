package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// The explorer written in Oak spells a protocol state as the Go explorer
// does (prove/liveness.go canonicalKey, prove/solver/explore.oak
// value_text): an array as `[e0, e1]`, a record as `{name: value}` in name
// order, a sum's value by its variant's name. It printed the first leaf
// of every field, so `{flag: [true, false], pc: [1, 0], turn: 0}` read
// `{flag: true, pc: 1, turn: 0}` and two different states could print
// alike (replace-tla-modelcheck F6). The rows' statuses agreed, which is
// all the cross-check compares, so here each refuted row is compared
// with Go's byte for byte.
func TestOakExplorerSpellsStatesLikeGo(t *testing.T) {
	const protocols = `
Mode: type = Idle | Busy
Pair: type = struct { a: u8, b: Bool }

// Process 1 may stay in its critical section: process 0 starves.
Peterson: protocol = {
  data { flag: [2]Bool, turn: u8, pc: [2]u8 }
  init { flag: [2]Bool{ false, false }, turn: u8(0), pc: [2]u8{ 0, 0 } }
  initial Run
  want0: Run -> Run when data.pc[0] == u8(0) then { data.flag[0] = true; data.pc[0] = u8(1) }
  yield0: Run -> Run when data.pc[0] == u8(1) then { data.turn = u8(1); data.pc[0] = u8(2) }
  enter0: Run -> Run when data.pc[0] == u8(2) && (!data.flag[1] || data.turn == u8(0)) then { data.pc[0] = u8(3) }
  exit0: Run -> Run when data.pc[0] == u8(3) then { data.flag[0] = false; data.pc[0] = u8(0) }
  want1: Run -> Run when data.pc[1] == u8(0) then { data.flag[1] = true; data.pc[1] = u8(1) }
  yield1: Run -> Run when data.pc[1] == u8(1) then { data.turn = u8(0); data.pc[1] = u8(2) }
  enter1: Run -> Run when data.pc[1] == u8(2) && (!data.flag[0] || data.turn == u8(1)) then { data.pc[1] = u8(3) }
  exit1: Run -> Run when data.pc[1] == u8(3) then { data.flag[1] = false; data.pc[1] = u8(0) }
  fair yield0
  fair enter0
  fair exit0
  fair yield1
  fair enter1
  eventually data.pc[0] == u8(1) -> data.pc[0] == u8(3)
}

// An array of a sum type and a nested record, never reaching n = 4.
Shapes: protocol = {
  data { m: [2]Mode, p: Pair, n: u8 }
  init { m: [2]Mode{ Mode.Idle, Mode.Idle }, p: Pair { a: u8(0), b: false }, n: u8(0) }
  initial Run
  go0: Run -> Run when data.n < u8(3) then { data.m[0] = Mode.Busy; data.p.a = data.p.a + u8(1); data.n = data.n + u8(1) }
  stop0: Run -> Run when data.n < u8(3) then { data.m[0] = Mode.Idle; data.p.b = true }
  fair go0
  eventually data.n == u8(4)
}

main: (): i32 = 0
`
	path := filepath.Join(t.TempDir(), "protocols.oak")
	if err := os.WriteFile(path, []byte(protocols), 0o644); err != nil {
		t.Fatal(err)
	}
	rows := func(solver string) map[string]string {
		_, out := oak(t, "prove", "--solver", solver, path)
		found := map[string]string{}
		for _, line := range strings.Split(out, "\n") {
			if strings.HasPrefix(line, "refuted   ") {
				name, _, _ := strings.Cut(strings.TrimPrefix(line, "refuted   "), ":")
				found[name] = line
			}
		}
		return found
	}
	self, golang := rows("self"), rows("go")
	for name, want := range map[string]string{
		"peterson_live1": "from Run with {flag: [true, false], pc: [1, 0], turn: 0}",
		"shapes_live1":   "from Run with {m: [Idle, Idle], n: 0, p: {a: 0, b: false}}",
	} {
		if !strings.Contains(golang[name], want) {
			t.Errorf("%s: the Go row %q lacks %q", name, golang[name], want)
		}
		if self[name] != golang[name] {
			t.Errorf("%s: the Oak row differs from Go's\n oak: %s\n  go: %s", name, self[name], golang[name])
		}
	}
}
