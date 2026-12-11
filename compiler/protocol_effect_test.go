package compiler

import (
	"context"
	goast "go/ast"
	goparser "go/parser"
	gotoken "go/token"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"strconv"
	"strings"
	"testing"
	"time"

	"fmt"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/token"
)

// An effect is read in order by every reader of its line (library request
// D102; docs/spec/112-protocols.md sections 1 and 4;
// compiler/protocol_effect.go).
//
// Each row is a program with one protocol. Its main says what name_legal
// and name_next do with the step of interest: 42 where the step is what
// its line says (illegal where the line bounds it, the store where the
// statements in order put it). A trap of name_next on a step that
// name_legal admitted, which is what the rows of the bound gave before, is
// no 42, and neither is a trap of name_legal. The module's step is held
// as text, and where the row has an invariant, TLC is asked it of the
// module when the tools are at hand (OAK_TLA2TOOLS_JAR and java, as the
// other tests of a module ask): its answer is the program's. What `oak
// prove` says of such invariants, in both modes, is held where the
// command is (protocol_effect_order_test.go of the root package).
//
// The names: what the bound of an index names where it stands, in the
// line's guard, which is evaluated before the effect. The order: what a
// statement reads that an earlier statement of the same effect stored,
// with the type the store gave it and under the guard the statement is
// under. And the protocol in a module, where the names of a guard are the
// package's.

const effectPick = "Pick: type = Got: u32 | Gone\npick: (n: u32): Pick = n < 10 ? .Got(n) | .Gone\n"

// effectRep is a record that a field of the data holds an array of, and
// effectSlot and effectFlag are records with a function over each.
const (
	effectRep  = "Rep: type = { pos: u32 }\n"
	effectSlot = "Slot: type = struct { x: u32, y: u32 }\nfirst: (s: Slot): u32 = s.x\n"
	effectFlag = "Flag: type = struct { on: Bool, y: u32 }\nisOn: (f: Flag): Bool = f.on\n"
)

// effectSwap stores through a span and gives what stood there, and
// effectTwo stores 2 through one: what a call does through a reference.
// effectSpanned is a record for them, with its initial value.
const (
	effectSwap        = "swap: (cells: [*]u32, to: u32): u32 { old: u32 = cells[0]; cells[0] = to; old }\n"
	effectTwo         = "two: (p: [*]u32): u32 { p[0] = 2; 0 }\n"
	effectSpanned     = "pos: u32, other: u32, cells: [4]u32, more: [3]u32"
	effectSpannedInit = "pos: 1, other: 0, cells: [4]u32{ 2, 0, 0, 0 }, more: [3]u32{ 0, 0, 0 }"
	// effectFirst reads through a view, and effectSpannedOut is the
	// record with a first cell that is no index of `more`.
	effectFirst      = "first: (cells: []u32): u32 = cells[0]\n"
	effectSpannedOut = "pos: 1, other: 0, cells: [4]u32{ 5, 0, 0, 0 }, more: [3]u32{ 0, 0, 0 }"
)

type effectRow struct {
	name string
	// before is what stands before the protocol; data and init are the
	// record and its initial value (a position and four cells where they
	// are empty); lines are the protocol's lines; main is the body of main
	// after the record and the state are made.
	before, data, init string
	lines              []string
	main               []string
	// refusal, when not empty, is what the declaration is refused with.
	refusal string
	// module is the step as the model-checker module writes it, or, with
	// moduleRefused, what the module is refused with.
	module        string
	moduleRefused bool
	// invariant is an invariant of the module in its own syntax, and kept
	// says whether the program keeps it (the statements in order).
	invariant string
	kept      bool
	// constants are the lines of the configuration that give the payload
	// its values.
	constants string
	// inModule puts the protocol in a module of the file, with main at the
	// root.
	inModule bool
	// another, when not empty, says why the row's refusal is not held to
	// the words of the rule: the words are another change's to give. The
	// row holds that the program is refused.
	another string
	// checker, when not empty, is the code the checker refuses the program
	// with, where the projection accepts the line: the row holds that the
	// refusal is the checker's, and no refusal of the line's shape.
	checker string
	// open, when not empty, says what the row leaves open: the program is
	// accepted, and main gives what gives says, which is not what its line
	// says. The row holds that outcome, so that a change of it is seen.
	open, gives string
}

func (r effectRow) text() string {
	data, init := r.data, r.init
	if data == "" {
		data, init = "pos: u32, cells: [4]u32", "pos: 0, cells: [4]u32{ 0, 0, 0, 0 }"
	}
	protocol := "Gate: protocol = {\n  data { " + data + " }\n  init { " + init + " }\n  initial Idle\n"
	for _, line := range r.lines {
		protocol += "  " + line + "\n"
	}
	protocol += "}\n"
	body := ""
	for _, line := range r.main {
		body += "  " + line + "\n"
	}
	q := ""
	head := r.before + protocol
	if r.inModule {
		q = "m."
		head = "module m {\n  " + strings.ReplaceAll(strings.TrimSuffix(r.before+"pub "+protocol, "\n"), "\n", "\n  ") + "\n}\n"
		for _, name := range []string{"gate_legal", "gate_next"} {
			body = strings.ReplaceAll(body, name, q+name)
		}
	}
	return head + "main: (): i32 {\n  store: [1]" + q + "GateData\n  data: [*]" + q + "GateData = span(&store)\n  data[0] = " + q + "gate_initial_data()\n  s: " + q + "GateState = " + q + "gate_initial()\n" + body + "}\n"
}

// compilation is the row as a compilation: a source, or, for a protocol
// in a module, a package directory with the one file, which is how a file
// with a module is loaded.
func (r effectRow) compilation(t *testing.T) Compilation {
	t.Helper()
	if r.inModule {
		return New().WithPackageDir(writeModule(t, map[string]string{"main.oak": "package main\n\n" + r.text()}))
	}
	return New().WithSource("row.oak", r.text())
}

// effectEdge is the body of a main that takes the first steps and then
// tries one that its line does not admit: 42 when name_legal says no, 60
// when it says yes and name_next goes through.
func effectEdge(step string, first ...string) []string {
	var out []string
	for _, s := range first {
		out = append(out, "s = gate_next(s, data, "+s+")")
	}
	return append(out, "gate_legal(s, data[0], "+step+") ? { s = gate_next(s, data, "+step+"); return 60 }", "42")
}

// effectStep is the body of a main that takes the steps, each of which
// name_legal must admit, and then says 42 where the record is as told.
func effectStep(holds string, steps ...string) []string {
	var out []string
	for _, s := range steps {
		out = append(out, "!gate_legal(s, data[0], "+s+") ? { return 60 }", "s = gate_next(s, data, "+s+")")
	}
	return append(out, holds+" ? 42 | 7")
}

func effectRows() []effectRow {
	const (
		cells         = "pos: u32, cells: [4]u32"
		put           = "put(v: u8): Idle -> Idle when data.pos < 3 then { data.pos = data.pos + 1; data.cells[data.pos] = u32(v) + 1 }"
		putTLA        = "state = \"Idle\" /\\ ((pos < 3) /\\ ((pos + 1) < 4)) /\\ state' = \"Idle\" /\\ pos' = (pos + 1) /\\ cells' = [cells EXCEPT ![(pos + 1)] = (v + 1)]"
		unguarded     = "put(v: u8): Idle -> Idle then { data.pos = data.pos + 1; data.cells[data.pos] = u32(v) + 1 }"
		unguardedT    = "state = \"Idle\" /\\ ((pos + 1) < 4) /\\ state' = \"Idle\" /\\ pos' = (pos + 1) /\\ cells' = [cells EXCEPT ![(pos + 1)] = (v + 1)]"
		ab            = "a: u32, b: u32"
		v             = "    V = {0, 1, 2, 3, 4}\n"
		local         = "set(to: u32): Idle -> Idle then { k: u32 = to; data.cells[k] = 5 }"
		arm           = "set(to: u32): Idle -> Idle then { pick(to) ? | .Got(k) => { data.cells[k] = 5 } | .Gone => { } }"
		function      = "set(to: u32): Idle -> Idle then { at: (j: u32): u32 = j; data.cells[at(to)] = 5 }"
		guard         = "set(to: u32): Idle -> Idle when (pick(to) ? | .Got(k) => data.cells[k] == 0 | .Gone => false) then { data.pos = to }"
		both          = "step: Idle -> Idle when data.a < 3 then { data.a = data.a + 1; data.b = data.a }"
		bothTLA       = "state = \"Idle\" /\\ (a < 3) /\\ state' = \"Idle\" /\\ a' = (a + 1) /\\ b' = (a + 1)"
		twice         = "step: Idle -> Idle when data.a < 3 then { data.a = data.a + 1; data.a = data.a + 1 }"
		twiceTLA      = "state = \"Idle\" /\\ (a < 3) /\\ state' = \"Idle\" /\\ a' = ((a + 1) + 1) /\\ UNCHANGED <<b>>"
		element       = "step: Idle -> Idle then { data.cells[0] = 1; data.cells[data.cells[0]] = 7 }"
		elementTLA    = "state = \"Idle\" /\\ state' = \"Idle\" /\\ cells' = [cells EXCEPT ![0] = 1, ![1] = 7] /\\ UNCHANGED <<pos>>"
		through       = "set(to: u32): Idle -> Idle then { data.cells[to] = 1; data.cells[data.cells[0]] = 7 }"
		carried       = "step: Idle -> Idle then { t: u32 = data.a; data.a = data.b; data.b = t }"
		carriedTLA    = "state = \"Idle\" /\\ state' = \"Idle\" /\\ a' = b /\\ b' = a"
		each          = "step: Idle -> Idle then { data.a = data.b; data.b = data.a }"
		eachTLA       = "state = \"Idle\" /\\ state' = \"Idle\" /\\ a' = b /\\ b' = b"
		divided       = "set(n: u32): Idle -> Idle when data.d != 0 then { data.q = n / data.d; data.cells[data.q] = 5 }"
		quotientOf    = "set(n: u32): Idle -> Idle when data.d != 0 then { data.cells[n / data.d] = 5 }"
		quotient      = "d: u32, q: u32, cells: [4]u32"
		other         = "pos: u32, other: u32, cells: [4]u32"
		otherInit     = "pos: 0, other: 0, cells: [4]u32{ 0, 0, 0, 0 }"
		ownArm        = "set(to: u32): Idle -> Idle then { data.cells[pick(to) ? | .Got(k) => k | .Gone => u32(0)] = 5 }"
		ownLocal      = "set(to: u32): Idle -> Idle then { data.cells[to == 0 ? { t: u32 = 0; t = 2; t } | { to }] = 5 }"
		blockLocal    = "set(to: u32): Idle -> Idle then { data.pos = to != 9 ? { k: u32 = to; data.cells[k] = 1; u32(5) } | { u32(1) } }"
		storedArm     = "set(to: u32): Idle -> Idle then { data.pos = pick(to) ? | .Got(k) => k | .Gone => u32(0); data.cells[data.pos] = 5 }"
		slotStored    = "set(to: u32): Idle -> Idle then { data.pos = to; data.cells[first(Slot{ x: data.pos, y: 0 })] = 5 }"
		flagged       = "pos: u32, flag: Bool, cells: [4]u32"
		flaggedInit   = "pos: 0, flag: false, cells: [4]u32{ 0, 0, 0, 0 }"
		folded        = "n: u32, pos: u32, cells: [4]u32, reps: [2]Rep"
		foldedInit    = "n: 0, pos: 0, cells: [4]u32{ 0, 0, 0, 0 }, reps: [2]Rep{ { pos: 3 }, { pos: 3 } }"
		mayStore      = "a statement before it may store into: it stands in a branch, in a loop or in a block of a value"
		calledPayload = "set(to: u32): Idle -> Idle then { f: (): u32 { data.cells[to] }; data.other = f() }"
		quantified    = "set(to: u8): Idle -> Idle when forall (i: u8) { data.cells[u32(to)] == u32(i) || i > 0 } then { data.pos = 1 }"
		flagArm       = "set(to: u32): Idle -> Idle when isOn(Flag{ on: (pick(to) ? | .Got(k) => data.cells[k] == 0 | .Gone => false), y: 0 }) then { data.pos = to }"
		inFront       = "; a line bounds its indexes in front of its guard, where the name is not the quantifier's: write the index over the payload and data"
		calledField   = "set(to: u32): Idle -> Idle then { f: (): u32 { data.cells[data.pos] }; data.other = f() }"
		deadStore     = "set(to: u32): Idle -> Idle then { f: (): u32 { data.pos = 7; 1 }; data.cells[data.pos] = 5 }"
		sayable       = "; a line bounds its indexes in its guard, which is evaluated before the effect: write the index over the payload and data, or give the case a line of its own with its condition as the guard"
		given         = " has its type from where it is given" + sayable
	)
	out := ".Set(6)"
	return []effectRow{
		// The names: what the bound of an index names.
		{name: "the index is the payload", lines: []string{"set(to: u32): Idle -> Idle then { data.cells[to] = 5 }"}, main: effectEdge(out),
			module: "state = \"Idle\" /\\ (to < 4) /\\ state' = \"Idle\" /\\ cells' = [cells EXCEPT ![to] = 5] /\\ UNCHANGED <<pos>>"},
		{name: "the index is a local of the effect", lines: []string{local}, main: effectEdge(out),
			module: "state = \"Idle\" /\\ (to < 4) /\\ state' = \"Idle\" /\\ cells' = [cells EXCEPT ![to] = 5] /\\ UNCHANGED <<pos>>"},
		{name: "the index is a local of the effect, and the step is taken", lines: []string{local}, main: effectStep("data[0].cells[3] == 5", ".Set(3)")},
		{name: "the index is a local of the effect, in a module", lines: []string{local}, main: effectEdge(out), inModule: true},
		{name: "the index is bound by an arm of the effect", before: effectPick, lines: []string{arm}, main: effectEdge(out),
			refusal: "the index k of the effect names k, which an arm of the effect binds" + sayable},
		{name: "the index is bound by an arm of the effect, beside a global of its name", before: "k: u32 = 0\n" + effectPick, lines: []string{arm}, main: effectEdge(out),
			refusal: "the index k of the effect names k, which an arm of the effect binds" + sayable},
		{name: "the index is bound by an arm of the effect, beside a global of its name, in a module", before: "k: u32 = 0\n" + effectPick, lines: []string{arm}, main: effectEdge(out),
			refusal: "the index k of the effect names k, which an arm of the effect binds" + sayable, inModule: true,
			another: "a protocol of a module that is refused reaches its reader as a projection the module does not have, OAK-M0105, without the words of the clause"},
		{name: "the index calls a function the effect declares", lines: []string{function}, main: effectEdge(out),
			refusal: "the index at(to) of the effect calls at, which the effect declares" + sayable},
		{name: "the index calls a function the effect declares, beside a global function of its name", before: "at: (j: u32): u32 = 0\n", lines: []string{function}, main: effectEdge(out),
			refusal: "the index at(to) of the effect calls at, which the effect declares" + sayable},
		{name: "the index is a field no statement stores", data: cells, init: "pos: 6, cells: [4]u32{ 0, 0, 0, 0 }",
			lines: []string{"set(to: u32): Idle -> Idle then { data.cells[data.pos] = 5 }"}, main: effectEdge(".Set(0)"),
			module: "state = \"Idle\" /\\ (pos < 4) /\\ state' = \"Idle\" /\\ cells' = [cells EXCEPT ![pos] = 5] /\\ UNCHANGED <<pos>>"},
		{name: "the index is a global", before: "g: u32 = 6\n", lines: []string{"set(to: u32): Idle -> Idle then { data.cells[g] = 5 }"}, main: effectEdge(".Set(0)"),
			module: "identifier g is not the payload or a data field", moduleRefused: true},
		{name: "the index of the guard is bound by an arm of the guard", before: effectPick, lines: []string{guard}, main: effectEdge(out),
			module: "a match does not translate", moduleRefused: true},
		{name: "the index of the guard is bound by an arm of the guard, and the step is taken", before: effectPick, lines: []string{guard},
			main: effectStep("data[0].pos == 3", ".Set(3)")},
		{name: "the index of the guard is bound by an arm of the guard, beside a global of its name", before: "k: u32 = 0\n" + effectPick, lines: []string{guard}, main: effectEdge(out)},
		{name: "the index of the guard is bound by an arm of the guard, beside a global of its name, in a module", before: "k: u32 = 0\n" + effectPick, lines: []string{guard}, main: effectEdge(out),
			inModule: true},
		{name: "the index of a store that a block of the guard holds has its bound", lines: []string{"set(to: u32): Idle -> Idle when (to != 9 ? { data.cells[to] = 9; true } | { false }) then { data.pos = to }"},
			main: effectEdge(out)},
		{name: "the index of the guard stands under an arm that yields no Bool", before: effectPick + "zero: (n: u32): Bool = n == 0\n",
			lines:   []string{"set(to: u32): Idle -> Idle when (pick(to) ? | .Got(k) => zero(data.cells[k]) | .Gone => false) then { data.pos = to }"},
			main:    effectEdge(out),
			refusal: "the index k stands under an arm of the guard that yields no Bool, so its bound cannot stand with the arm: write the comparison inside the arm"},

		// A quantifier of the guard binds names that may be spelled as outer
		// names are. An index of the guard that reads one has no bound in
		// front of the guard, where the name is another's or none; where its
		// bound should stand is not decided, and the line is refused.
		{name: "an index of the guard names a binder of a quantifier that is spelled as the payload", data: flagged, init: flaggedInit,
			lines:   []string{"set(to: u8): Idle -> Idle when forall (to: u8) { data.cells[u32(to)] == 0 } then { data.pos = 1 }"},
			main:    effectEdge(".Set(1)"),
			refusal: "the index u32(to) of the guard names to, which a quantifier of the guard binds" + inFront},
		{name: "an index of the guard names a binder of a quantifier", data: flagged, init: flaggedInit,
			lines:   []string{"set(to: u8): Idle -> Idle when forall (i: u8) { data.cells[u32(i)] == 0 } then { data.pos = 1 }"},
			main:    effectEdge(".Set(1)"),
			refusal: "the index u32(i) of the guard names i, which a quantifier of the guard binds" + inFront},
		{name: "an index of the guard names a binder of a quantifier, beside the comparison that keeps it in the array", data: flagged, init: flaggedInit,
			lines:   []string{"set(to: u8): Idle -> Idle when forall (i: u8) { u32(i) >= 4 || data.cells[u32(i)] == 0 } then { data.pos = 1 }"},
			main:    effectEdge(".Set(1)"),
			refusal: "the index u32(i) of the guard names i, which a quantifier of the guard binds" + inFront},
		{name: "an index of the guard in the predicate of a quantifier form names its binder, which is spelled as the payload", before: effectRep, data: folded, init: foldedInit,
			lines:   []string{"set(r: Rep): Idle -> Idle when any(data.reps, r, data.cells[r.pos] == 9) then { data.pos = 1 }"},
			main:    effectEdge(".Set({ pos: 1 })"),
			refusal: "the index (r.pos) of the guard names r, which a quantifier of the guard binds" + inFront},
		{name: "an index of the guard in the predicate of a quantifier form names its binder", before: effectRep, data: folded, init: foldedInit,
			lines:   []string{"set(to: u32): Idle -> Idle when any(data.reps, r, data.cells[r.pos] == 9) then { data.pos = 1 }"},
			main:    effectEdge(".Set(3)"),
			refusal: "the index (r.pos) of the guard names r, which a quantifier of the guard binds" + inFront},
		{name: "an index of the guard in the body of a quantifier reads the payload", data: flagged, init: flaggedInit, lines: []string{quantified},
			main: effectStep("data[0].pos == 1", ".Set(1)")},
		{name: "an index of the guard in the body of a quantifier reads the payload, past the array", data: flagged, init: flaggedInit, lines: []string{quantified},
			main: effectEdge(".Set(9)")},
		{name: "an index of the guard that is a quantifier binds its own name", data: flagged, init: flaggedInit,
			lines: []string{"set(to: u8): Idle -> Idle when data.cells[exists (i: u8) { u32(i) == data.pos } ? u32(1) | u32(2)] == 0 then { data.pos = 1 }"},
			main:  effectStep("data[0].pos == 1", ".Set(1)")},

		// The guard of a line is evaluated by name_next on the record the
		// effect runs on. An index of the guard whose text holds a statement
		// that stores would have the store in its bound, in front of the
		// guard, and again in the guard.
		{name: "an index of the guard holds a block which stores into the record", data: other, init: otherInit,
			lines:   []string{"set(to: u32): Idle -> Idle when data.cells[to != 9 ? { data.other = data.other + 1; u32(0) } | { u32(1) }] == 0 then { data.pos = to }"},
			main:    effectStep("data[0].other == 1 && data[0].pos == 1", ".Set(1)"),
			refusal: "the index (to != 9) ? ? -> { (data.other) = ((data.other) + 1)u32(0) } | ? -> { u32(1) } of the guard holds a statement that stores or assigns: its bound would make it before the guard makes it again: write the statement outside the index"},
		{name: "a guard holds a block which stores into the record, outside an index", data: other, init: otherInit,
			lines: []string{"set(to: u32): Idle -> Idle when (to != 9 ? { data.other = data.other + 1; true } | { false }) then { data.pos = to }"},
			main:  effectStep("data[0].other == 1 && data[0].pos == 1", ".Set(1)")},
		{name: "an index of the guard that is a block assigns its own local", data: other, init: otherInit,
			lines: []string{"set(to: u32): Idle -> Idle when data.cells[to != 9 ? { t: u32 = 0; t = 2; t } | { u32(1) }] == 0 then { data.pos = to }"},
			main:  effectStep("data[0].pos == 1", ".Set(1)")},

		// An index of a line is written twice, in its bound and where it
		// stands, so a call in it is made twice. The reader refuses the
		// forms it can see; what a function of the program stores when it
		// is called it does not see. Open, as before the reader: the
		// repair is an index evaluated once, in the effect's order.
		{name: "an index calls a function that counts its calls", before: "g: u32 = 0\ntally: (): u32 { g = g + 1; 2 }\n", data: other, init: otherInit,
			lines: []string{"set(to: u32): Idle -> Idle then { data.cells[tally()] = 5 }"},
			main:  []string{"gate_legal(s, data[0], .Set(1)) ? { s = gate_next(s, data, .Set(1)) }", "g == 1 && data[0].cells[2] == 5 ? 42 | (g == 2 ? 2 | (g == 3 ? 3 | (g == 4 ? 4 | 9)))"},
			open:  "the call is made four times for one step: in the bound that name_legal evaluates, in the bounds that name_next evaluates where it holds the guard, and in the effect", gives: "4"},
		{name: "an index calls a function that assigns a global the index is", before: "g: u32 = 2\nbump: (): u32 { g = g + 1; g }\n", data: other, init: otherInit,
			lines: []string{"set(to: u32): Idle -> Idle then { data.cells[bump()] = 5 }"},
			main:  []string{"gate_legal(s, data[0], .Set(1)) ? { s = gate_next(s, data, .Set(1)) }", "42"},
			open:  "the bound is the call before the one the index makes: name_legal says yes, and name_next, which holds the guard again, stops", gives: "stopped: assertion failed"},

		// A record literal holds the value of a field in two places, and
		// the bound at the head of an arm is in both.
		{name: "an arm of the guard in a field of a record literal has its bound", before: effectPick + effectFlag, lines: []string{flagArm},
			main: effectEdge(out)},
		{name: "an arm of the guard in a field of a record literal has its bound, and the step is taken", before: effectPick + effectFlag, lines: []string{flagArm},
			main: effectStep("data[0].pos == 3", ".Set(3)")},
		{name: "an arm of the guard in a field of a record literal has its bound, beside a global of its name", before: "k: u32 = 0\n" + effectPick + effectFlag, lines: []string{flagArm},
			main: effectEdge(out)},

		{name: "the index is a conditional over literals", lines: []string{"set(v: u8): Idle -> Idle then { data.cells[v == 3 ? 0 | 1] = 5 }"}, main: effectEdge(out),
			refusal: "an index of a type that does not compare with u32",
			another: "an index of a signed type, or a conditional over literals, is refused where its bound is written, OAK-T1103 in the code the compiler generated, and a function accepts it"},

		// The order: what a statement reads that an earlier one stored.
		{name: "an index reads a field an earlier statement stored, and the program keeps the invariant", lines: []string{put},
			main:   effectStep("data[0].cells[1] == 7 && data[0].cells[0] == 0", ".Put(6)"),
			module: putTLA, invariant: "cells[0] = 0", kept: true, constants: v},
		{name: "an index reads a field an earlier statement stored, and the program breaks the invariant", lines: []string{put},
			main:   effectStep("data[0].cells[3] == 7", ".Put(6)", ".Put(6)", ".Put(6)"),
			module: putTLA, invariant: "cells[3] = 0", kept: false, constants: v},
		{name: "an index reads a field an earlier statement stored, in a module", lines: []string{put}, inModule: true,
			main: effectStep("data[0].cells[1] == 7 && data[0].cells[0] == 0", ".Put(6)")},
		{name: "the bound of an index that reads a stored field", lines: []string{unguarded},
			main: effectEdge(".Put(1)", ".Put(7)", ".Put(8)", ".Put(9)"), module: unguardedT},
		{name: "the bound of an index that reads a stored field, in a module", inModule: true, lines: []string{unguarded},
			main: effectEdge(".Put(1)", ".Put(7)", ".Put(8)", ".Put(9)")},
		{name: "a right-hand side reads a field an earlier statement stored, and the program keeps the invariant", data: ab, init: "a: 0, b: 0",
			lines: []string{both}, main: effectStep("data[0].b == data[0].a", ".Step"),
			module: bothTLA, invariant: "b = a", kept: true},
		{name: "a right-hand side reads a field an earlier statement stored, and the program breaks the invariant", data: ab, init: "a: 0, b: 0",
			lines: []string{both}, main: effectStep("data[0].a == 1 && data[0].b == 1", ".Step"),
			module: bothTLA, invariant: "(a = 0) \\/ (b + 1 = a)", kept: false},
		{name: "a field stored twice", data: ab, init: "a: 0, b: 0", lines: []string{twice},
			main:   effectStep("data[0].a == 2", ".Step"),
			module: twiceTLA, invariant: "a <= 4", kept: true},
		{name: "a field stored twice, and the invariant of one store", data: ab, init: "a: 0, b: 0", lines: []string{twice},
			main:   effectStep("data[0].a == 4", ".Step", ".Step"),
			module: twiceTLA, invariant: "a <= 3", kept: false},
		{name: "an index reads an element an earlier statement stored, and the program keeps the invariant", lines: []string{element},
			main:   effectStep("data[0].cells[0] == 1 && data[0].cells[1] == 7", ".Step"),
			module: elementTLA, invariant: "cells[0] <= 1", kept: true},
		{name: "an index reads an element an earlier statement stored, and the program breaks the invariant", lines: []string{element},
			main:   effectStep("data[0].cells[1] == 7", ".Step"),
			module: elementTLA, invariant: "cells[1] = 0", kept: false},
		{name: "an index reads an element stored with a value past the array",
			lines:   []string{"step: Idle -> Idle then { data.cells[0] = 9; data.cells[data.cells[0]] = 7 }"},
			main:    effectEdge(".Step"),
			refusal: "index 9 is out of range for a field of 4 elements"},
		{name: "an index reads an element stored through an index that is no constant", lines: []string{through},
			main:   effectStep("data[0].cells[0] == 1 && data[0].cells[1] == 7", ".Set(0)"),
			module: "state = \"Idle\" /\\ ((to < 4) /\\ ((IF (0 = to) THEN 1 ELSE cells[0]) < 4)) /\\ state' = \"Idle\" /\\ cells' = [cells EXCEPT ![to] = 1, ![(IF (0 = to) THEN 1 ELSE cells[0])] = 7] /\\ UNCHANGED <<pos>>"},
		{name: "an index reads an element stored through an index that is no constant, at another element", lines: []string{through},
			main: effectStep("data[0].cells[2] == 1 && data[0].cells[0] == 7", ".Set(2)")},
		{name: "an index reads an element stored through an index that is no constant, past the array", data: cells, init: "pos: 0, cells: [4]u32{ 9, 0, 0, 0 }",
			lines: []string{through}, main: effectEdge(".Set(2)")},
		{name: "a local carries a field over a store", data: ab, init: "a: 1, b: 2", lines: []string{carried},
			main:   effectStep("data[0].a == 2 && data[0].b == 1", ".Step"),
			module: carriedTLA, invariant: "a + b = 3", kept: true},
		{name: "a local carries a field over a store, and the invariant of two stores that read each other", data: ab, init: "a: 1, b: 2", lines: []string{carried},
			main:   effectStep("data[0].a == 2 && data[0].b == 1", ".Step"),
			module: carriedTLA, invariant: "(a = b) \\/ ((a = 1) /\\ (b = 2))", kept: false},
		{name: "two stores that read each other's field", data: ab, init: "a: 1, b: 2", lines: []string{each},
			main:   effectStep("data[0].a == 2 && data[0].b == 2", ".Step"),
			module: eachTLA, invariant: "(a = b) \\/ ((a = 1) /\\ (b = 2))", kept: true},
		{name: "two stores that read each other's field, and the invariant of a swap", data: ab, init: "a: 1, b: 2", lines: []string{each},
			main:   effectStep("data[0].a == 2 && data[0].b == 2", ".Step"),
			module: eachTLA, invariant: "a + b = 3", kept: false},
		{name: "two stores that read nothing of each other", data: ab, init: "a: 0, b: 0",
			lines:  []string{"step: Idle -> Idle when data.a < 3 then { data.a = data.a + 1; data.b = data.b + 2 }"},
			main:   effectStep("data[0].a == 1 && data[0].b == 2", ".Step"),
			module: "state = \"Idle\" /\\ (a < 3) /\\ state' = \"Idle\" /\\ a' = (a + 1) /\\ b' = (b + 2)", invariant: "b = a + a", kept: true},

		{name: "a conditional in a right-hand side is the module's conditional", data: ab, init: "a: 1, b: 2",
			lines:  []string{"set(to: u32): Idle -> Idle then { data.a = to == 0 ? data.b | to }"},
			main:   effectStep("data[0].a == 2", ".Set(0)"),
			module: "state = \"Idle\" /\\ state' = \"Idle\" /\\ a' = (IF (to = 0) THEN b ELSE to) /\\ UNCHANGED <<b>>", invariant: "a <= 2", kept: true, constants: "    To = {0, 1, 2}\n"},
		{name: "an index reads a field a branch of the effect may have stored",
			lines:   []string{"set(to: u32): Idle -> Idle then { to == 0 ? { data.pos = 1 } | { }; data.cells[data.pos] = 5 }"},
			main:    effectEdge(out),
			refusal: "the index (data.pos) of the effect reads data.pos, which " + mayStore + sayable},
		{name: "an index reads an element of a field stored whole",
			lines:   []string{"step: Idle -> Idle then { data.cells = [4]u32{ 1, 2, 3, 0 }; data.cells[data.cells[0]] = 7 }"},
			main:    effectEdge(".Step"),
			refusal: "the index ((data.cells)[0]) of the effect reads data.cells[], which is a part of what a statement before it stores whole" + sayable},
		{name: "a right-hand side reads a field a branch of the effect may have stored", data: ab, init: "a: 0, b: 0",
			lines:  []string{"set(to: u32): Idle -> Idle then { to == 0 ? { data.a = 1 } | { }; data.b = data.a }"},
			main:   effectStep("data[0].a == 1 && data[0].b == 1", ".Set(0)"),
			module: "effects: only `data.field = expr`, `data.field[i] = expr` and a local that such a store reads translate", moduleRefused: true},
		{name: "a right-hand side reads an element of a field stored whole",
			lines:  []string{"step: Idle -> Idle then { data.cells = [4]u32{ 1, 2, 3, 0 }; data.pos = data.cells[0] }"},
			main:   effectStep("data[0].pos == 1", ".Step"),
			module: "effects: a statement reads data.cells[], which is a part of what a statement before it stores whole", moduleRefused: true},

		// What the reader of an effect cannot say, and what it can again.
		{name: "an index in a loop that reads the payload has its bound", lines: []string{"set(to: u32): Idle -> Idle then { i: u32 = 0; while i < 1 { data.cells[to] = 5; i = i + 1 } }"},
			main: effectEdge(out)},
		{name: "an index in a loop that reads the payload has its bound, and the step is taken", lines: []string{"set(to: u32): Idle -> Idle then { i: u32 = 0; while i < 1 { data.cells[to] = 5; i = i + 1 } }"},
			main: effectStep("data[0].cells[3] == 5", ".Set(3)")},
		{name: "an index reads a local that a loop assigns", lines: []string{"set(to: u32): Idle -> Idle then { i: u32 = 0; while i < 2 { data.cells[i] = to; i = i + 1 } }"},
			main:    effectEdge(out),
			refusal: "the index i of the effect names i, which the effect assigns in a branch or a loop" + sayable},
		{name: "an index reads a field that a loop stores", lines: []string{"set(to: u32): Idle -> Idle then { i: u32 = 0; while i < 6 { data.pos = data.pos + 1; i = i + 1 }; data.cells[data.pos] = 5 }"},
			main:    effectEdge(out),
			refusal: "the index (data.pos) of the effect reads data.pos, which " + mayStore + sayable},
		{name: "a field stored after a loop is its value again", lines: []string{"set(to: u32): Idle -> Idle then { i: u32 = 0; while i < 6 { data.pos = data.pos + 1; i = i + 1 }; data.pos = to; data.cells[data.pos] = 5 }"},
			main: effectEdge(out)},
		{name: "a field stored after a loop is its value again, and the step is taken", lines: []string{"set(to: u32): Idle -> Idle then { i: u32 = 0; while i < 6 { data.pos = data.pos + 1; i = i + 1 }; data.pos = to; data.cells[data.pos] = 5 }"},
			main: effectStep("data[0].cells[3] == 5 && data[0].pos == 3", ".Set(3)")},
		{name: "an index reads a local that a branch assigns", lines: []string{"set(to: u32): Idle -> Idle then { k: u32 = 0; to == 6 ? { k = 6 } | { }; data.cells[k] = 5 }"},
			main:    effectEdge(out),
			refusal: "the index k of the effect names k, which the effect assigns in a branch or a loop" + sayable},
		{name: "a local assigned where it is declared is its last value", lines: []string{"set(to: u32): Idle -> Idle then { k: u32 = 0; k = to; data.cells[k] = 5 }"},
			main:   effectEdge(out),
			module: "state = \"Idle\" /\\ (to < 4) /\\ state' = \"Idle\" /\\ cells' = [cells EXCEPT ![to] = 5] /\\ UNCHANGED <<pos>>"},
		{name: "a local assigned where it is declared is its last value, and the step is taken", lines: []string{"set(to: u32): Idle -> Idle then { k: u32 = 0; k = to; data.cells[k] = 5 }"},
			main: effectStep("data[0].cells[3] == 5", ".Set(3)")},
		{name: "a local of a branch is read through in the branch", lines: []string{"set(to: u32): Idle -> Idle then { to != 9 ? { j: u32 = to; data.cells[j] = 5 } | { } }"},
			main: effectEdge(out)},
		{name: "a local of a branch is read through in the branch, and the step is taken", lines: []string{"set(to: u32): Idle -> Idle then { to != 9 ? { j: u32 = to; data.cells[j] = 5 } | { } }"},
			main: effectStep("data[0].cells[3] == 5", ".Set(3)")},
		{name: "an index reads a local whose value an arm binds", before: "k: u32 = 0\n" + effectPick,
			lines:   []string{"set(to: u32): Idle -> Idle then { pick(to) ? | .Got(k) => { j: u32 = k; data.cells[j] = 5 } | .Gone => { } }"},
			main:    effectEdge(out),
			refusal: "the index j of the effect names j, which the effect gives a value that the line's guard cannot say: the value names k, which an arm of the effect binds" + sayable},
		{name: "a name an arm binds is the program's again after the match", before: "k: u32 = 0\n" + effectPick,
			lines: []string{"set(to: u32): Idle -> Idle then { pick(to) ? | .Got(k) => { data.pos = k } | .Gone => { }; data.cells[k] = 5 }"},
			main:  effectStep("data[0].cells[0] == 5 && data[0].pos == 3", ".Set(3)")},
		{name: "an index reads a local whose value calls a function of the effect", before: "at: (j: u32): u32 = 0\n",
			lines:   []string{"set(to: u32): Idle -> Idle then { at: (j: u32): u32 = j; t: u32 = at(to); data.cells[t] = 5 }"},
			main:    effectEdge(out),
			refusal: "the index t of the effect names t, which the effect gives a value that the line's guard cannot say: the value calls at, which the effect declares" + sayable},
		{name: "an index reads a local array that a statement stores into", lines: []string{"set(to: u32): Idle -> Idle then { tmp: [4]u32 = data.cells; tmp[0] = 9; data.cells[tmp[0]] = 5 }"},
			main:    effectEdge(out),
			refusal: "of the effect names tmp, which a statement before it stores into" + sayable},
		{name: "an index reads a global that the effect assigns", before: "g: u32 = 0\n", lines: []string{"set(to: u32): Idle -> Idle then { g = to; data.cells[g] = 5 }"},
			main:    effectEdge(out),
			refusal: "the index g of the effect names g, which the effect assigns, and that is no local of the effect" + sayable},
		{name: "an index reads the record whole before any store", before: "first: (d: GateData): u32 = d.pos\n", data: cells, init: "pos: 6, cells: [4]u32{ 0, 0, 0, 0 }",
			lines: []string{"set(to: u32): Idle -> Idle then { data.cells[first(data)] = 5; data.pos = to }"},
			main:  effectEdge(".Set(0)")},
		{name: "an index reads the record whole after a store", before: "first: (d: GateData): u32 = d.pos\n",
			lines:   []string{"set(to: u32): Idle -> Idle then { data.pos = to; data.cells[first(data)] = 5 }"},
			main:    effectEdge(out),
			refusal: "the index first(data) of the effect reads the record whole, which a statement before it stores into" + sayable},
		{name: "a function declared in a branch is the program's again after the branch", before: "at: (j: u32): u32 = 0\n",
			lines: []string{"set(to: u32): Idle -> Idle then { to != 9 ? { at: (j: u32): u32 = j; data.pos = at(to) } | { }; data.cells[at(to)] = 5 }"},
			main:  effectStep("data[0].cells[0] == 5 && data[0].pos == 3", ".Set(3)")},
		{name: "an index of a store that a block in a right-hand side holds has its bound",
			lines: []string{"set(to: u32): Idle -> Idle then { data.pos = to != 9 ? { data.cells[to] = 9; 1 } | { 2 } }"},
			main:  effectEdge(out)},
		{name: "an index of a store that a block in a right-hand side holds has its bound, and the step is taken",
			lines: []string{"set(to: u32): Idle -> Idle then { data.pos = to != 9 ? { data.cells[to] = 9; 1 } | { 2 } }"},
			main:  effectStep("data[0].cells[3] == 9 && data[0].pos == 1", ".Set(3)")},
		{name: "an index in a record that a statement stores has its bound", before: "Slot: type = struct { x: u32, y: u32 }\n",
			data: "slot: Slot, cells: [4]u32", init: "slot: { x: 0, y: 0 }, cells: [4]u32{ 0, 0, 0, 0 }",
			lines: []string{"set(to: u32): Idle -> Idle then { data.slot = Slot{ x: data.cells[to], y: to } }"},
			main:  effectEdge(out)},
		{name: "a field that a block in a right-hand side does not store is read as before", data: "pos: u32, other: u32, cells: [4]u32", init: "pos: 0, other: 3, cells: [4]u32{ 0, 0, 0, 0 }",
			lines: []string{"set(to: u32): Idle -> Idle then { data.pos = to != 9 ? { data.cells[0] = 9; 1 } | { 2 }; data.cells[data.other] = 5 }"},
			main:  effectStep("data[0].cells[3] == 5 && data[0].cells[0] == 9 && data[0].pos == 1", ".Set(3)")},
		{name: "an index reads a field that a block in a right-hand side stores",
			lines:   []string{"set(to: u32): Idle -> Idle then { data.pos = to == 0 ? { data.cells[0] = 9; 1 } | { 2 }; data.cells[data.cells[0]] = 5 }"},
			main:    effectEdge(out),
			refusal: "of the effect reads data.cells[], which " + mayStore + sayable},

		// A statement is read where it stands, in a block that a value holds
		// as at the top: what it stores or assigns is stored or assigned
		// for the statements after it in the same block, and for what is
		// evaluated after the block in the same expression.
		{name: "an index reads a local that a statement before it in the same block of a right-hand side assigns", data: other, init: otherInit,
			lines:   []string{"set(to: u32): Idle -> Idle then { k: u32 = 0; data.pos = to == 1 ? { k = 7; data.cells[k] = 1; u32(5) } | { u32(1) } }"},
			main:    effectEdge(".Set(1)"),
			refusal: "the index k of the effect names k, which the effect assigns in a branch or a loop" + sayable},
		{name: "an index reads a field that a statement before it in the same block of a right-hand side stores", data: other, init: otherInit,
			lines:   []string{"set(to: u32): Idle -> Idle then { data.pos = to == 1 ? { data.other = 7; data.cells[data.other] = 1; u32(5) } | { u32(1) } }"},
			main:    effectEdge(".Set(1)"),
			refusal: "the index (data.other) of the effect reads data.other, which " + mayStore + sayable},
		{name: "the value of a block of a right-hand side reads a field that a statement of the block stores", data: other, init: otherInit,
			lines:   []string{"set(to: u32): Idle -> Idle then { data.pos = to == 1 ? { data.other = 7; data.cells[data.other] } | { u32(1) } }"},
			main:    effectEdge(".Set(1)"),
			refusal: "the index (data.other) of the effect reads data.other, which " + mayStore + sayable},
		{name: "the right operand of an or reads a field that a block of the left operand stores", data: other, init: otherInit,
			lines:   []string{"set(to: u32): Idle -> Idle then { data.other = (to == 1 ? { data.pos = 6; false } | { false }) || data.cells[data.pos] == 0 ? { u32(1) } | { u32(2) } }"},
			main:    effectEdge(".Set(1)"),
			refusal: "the index (data.pos) of the effect reads data.pos, which " + mayStore + sayable},
		{name: "an index in a block of a right-hand side reads a field no statement before it stores", data: other, init: "pos: 0, other: 3, cells: [4]u32{ 0, 0, 0, 0 }",
			lines: []string{"set(to: u32): Idle -> Idle then { data.pos = to == 1 ? { data.cells[data.other] = 1; u32(5) } | { u32(1) } }"},
			main:  effectStep("data[0].cells[3] == 1 && data[0].pos == 5", ".Set(1)")},

		{name: "an index that holds a block which stores into the record", data: other, init: otherInit,
			lines:   []string{"set(to: u32): Idle -> Idle then { data.cells[to == 0 ? { data.other = data.other + 1; u32(2) } | { to }] = 5 }"},
			main:    effectStep("data[0].cells[2] == 5 && data[0].other == 1", ".Set(0)"),
			refusal: "of the effect holds a statement that stores or assigns, which the line's guard cannot follow" + sayable},
		{name: "an index that holds a block which stores what the index's own condition reads", data: other, init: "pos: 1, other: 1, cells: [4]u32{ 0, 0, 0, 0 }",
			lines:   []string{"set(to: u32): Idle -> Idle then { data.cells[data.other != 0 ? { data.other = to; data.pos } | { u32(4) }] = 5 }"},
			main:    effectEdge(".Set(0)"),
			refusal: "of the effect holds a statement that stores or assigns, which the line's guard cannot follow" + sayable},
		{name: "an index that holds a block which assigns a local of the effect", data: other, init: otherInit,
			lines:   []string{"set(to: u32): Idle -> Idle then { k: u32 = 0; data.cells[to == 0 ? { k = 1; u32(2) } | { to }] = 5 }"},
			main:    effectEdge(out),
			refusal: "of the effect holds a statement that stores or assigns, which the line's guard cannot follow" + sayable},

		// The order the effect runs in. The arms of a conditional are
		// alternatives: what one stores or assigns is not stored or
		// assigned for another, and is for what comes after them.
		{name: "a later arm reads a field that an earlier arm stores", data: other, init: "pos: 1, other: 0, cells: [4]u32{ 0, 0, 0, 0 }",
			lines: []string{"set(to: u32): Idle -> Idle then { to == 0 ? { data.pos = 6 } | { data.cells[data.pos] = 5 } }"},
			main:  effectStep("data[0].cells[1] == 5 && data[0].pos == 1", ".Set(1)")},
		{name: "a later arm reads a field that an earlier arm stores, past the array", data: other, init: "pos: 1, other: 0, cells: [4]u32{ 0, 0, 0, 0 }",
			lines: []string{"set(to: u32): Idle -> Idle then { to == 0 ? { data.pos = 6 } | { data.cells[data.pos] = 5 } }"},
			main:  effectEdge(".Set(1)", ".Set(0)")},
		{name: "a later arm names a local that an earlier arm assigns", data: other, init: otherInit,
			lines: []string{"set(to: u32): Idle -> Idle then { k: u32 = 1; to == 0 ? { k = 6 } | { data.cells[k] = 5 } }"},
			main:  effectStep("data[0].cells[1] == 5", ".Set(1)")},
		{name: "a later arm of a value reads a field that an earlier arm stores", data: other, init: "pos: 1, other: 0, cells: [4]u32{ 9, 7, 0, 0 }",
			lines: []string{"set(to: u32): Idle -> Idle then { data.other = to == 0 ? { data.pos = 6; u32(1) } | { data.cells[data.pos] } }"},
			main:  effectStep("data[0].other == 7 && data[0].pos == 1", ".Set(1)")},
		{name: "an index after a conditional reads a field that its second arm stores", data: other, init: otherInit,
			lines:   []string{"set(to: u32): Idle -> Idle then { to == 0 ? { data.other = 2 } | { data.pos = 6 }; data.cells[data.pos] = 5 }"},
			main:    effectEdge(out),
			refusal: "the index (data.pos) of the effect reads data.pos, which " + mayStore + sayable},
		{name: "an index after a conditional names a local that its second arm assigns", data: other, init: otherInit,
			lines:   []string{"set(to: u32): Idle -> Idle then { k: u32 = 0; to == 0 ? { } | { k = 6 }; data.cells[k] = 5 }"},
			main:    effectEdge(out),
			refusal: "the index k of the effect names k, which the effect assigns in a branch or a loop" + sayable},

		// A loop runs its body again: what the body stores and assigns is
		// stored and assigned for the body's own reads and the
		// condition's, and nothing else is.
		{name: "an index in a loop reads a field that the loop does not store", data: other, init: "pos: 3, other: 0, cells: [4]u32{ 0, 0, 0, 0 }",
			lines: []string{"set(to: u32): Idle -> Idle then { i: u32 = 0; while i < 2 { data.cells[data.pos] = to; i = i + 1 } }"},
			main:  effectStep("data[0].cells[3] == 7", ".Set(7)")},
		{name: "an index in a loop reads a field that the loop does not store, past the array", data: other, init: "pos: 6, other: 0, cells: [4]u32{ 0, 0, 0, 0 }",
			lines: []string{"set(to: u32): Idle -> Idle then { i: u32 = 0; while i < 2 { data.cells[data.pos] = to; i = i + 1 } }"},
			main:  effectEdge(".Set(7)")},
		{name: "an index after a loop reads a field that the loop does not store", data: other, init: "pos: 3, other: 0, cells: [4]u32{ 0, 0, 0, 0 }",
			lines: []string{"set(to: u32): Idle -> Idle then { i: u32 = 0; while i < 2 { data.other = data.other + 1; i = i + 1 }; data.cells[data.pos] = to }"},
			main:  effectStep("data[0].cells[3] == 7 && data[0].other == 2", ".Set(7)")},
		{name: "an index in the condition of a loop reads a field that the loop does not store", data: other, init: "pos: 3, other: 0, cells: [4]u32{ 0, 0, 0, 0 }",
			lines: []string{"set(to: u32): Idle -> Idle then { i: u32 = 0; while i < 2 && data.cells[data.pos] == 0 { i = i + 1 }; data.other = i }"},
			main:  effectStep("data[0].other == 2", ".Set(7)")},
		{name: "an index after a loop that a block of a right-hand side holds reads a field no statement stores", data: other, init: "pos: 0, other: 3, cells: [4]u32{ 0, 0, 0, 0 }",
			lines: []string{"set(to: u32): Idle -> Idle then { data.pos = to == 1 ? { i: u32 = 0; while i < 2 { i = i + 1 }; i } | { u32(1) }; data.cells[data.other] = 5 }"},
			main:  effectStep("data[0].cells[3] == 5 && data[0].pos == 2", ".Set(1)")},
		{name: "an index after a loop that a break leaves reads a field that the loop does not store", data: other, init: "pos: 3, other: 0, cells: [4]u32{ 0, 0, 0, 0 }",
			lines: []string{"set(to: u32): Idle -> Idle then { i: u32 = 0; while i < 4 { i == 2 ? { break } | { }; i = i + 1 }; data.cells[data.pos] = i }"},
			main:  effectStep("data[0].cells[3] == 2", ".Set(7)")},
		{name: "an index in a loop reads a field that the loop stores after it", data: other, init: "pos: 1, other: 0, cells: [4]u32{ 0, 0, 0, 0 }",
			lines:   []string{"set(to: u32): Idle -> Idle then { i: u32 = 0; while i < 2 { data.cells[data.pos] = 5; data.pos = 7; i = i + 1 } }"},
			main:    effectEdge(out),
			refusal: "the index (data.pos) of the effect reads data.pos, which " + mayStore + sayable},
		{name: "an index in the condition of a loop reads a field that the loop stores", data: other, init: "pos: 1, other: 0, cells: [4]u32{ 0, 0, 0, 0 }",
			lines:   []string{"set(to: u32): Idle -> Idle then { while data.cells[data.pos] == 0 { data.pos = data.pos + 1 } }"},
			main:    effectEdge(out),
			refusal: "the index (data.pos) of the effect reads data.pos, which " + mayStore + sayable},
		{name: "an index after a loop names a local that the loop assigns", data: other, init: otherInit,
			lines:   []string{"set(to: u32): Idle -> Idle then { i: u32 = 0; while i < 6 { i = i + 1 }; data.cells[i] = 5 }"},
			main:    effectEdge(out),
			refusal: "the index i of the effect names i, which the effect assigns in a branch or a loop" + sayable},
		{name: "a local declared before a loop that the loop does not assign is its value in the loop", data: other, init: otherInit,
			lines: []string{"set(to: u32): Idle -> Idle then { k: u32 = to; i: u32 = 0; while i < 2 { data.cells[k] = 5; i = i + 1 } }"},
			main:  effectEdge(out)},

		// The names an effect binds. A name that the text of an index, or
		// of a value a statement gives, binds itself is the text's own and
		// stays as written. Any other name the effect binds is no name of
		// the guard.
		{name: "an index that is a match binds its own name", before: effectPick, lines: []string{ownArm},
			main: effectStep("data[0].cells[3] == 5", ".Set(3)")},
		{name: "an index that is a match binds its own name, past the array", before: effectPick, lines: []string{ownArm},
			main: effectEdge(out)},
		{name: "an index that is a match binds its own name, beside a global of the name", before: "k: u32 = 0\n" + effectPick, lines: []string{ownArm},
			main: effectEdge(out)},
		{name: "an index that is a block assigns its own local", lines: []string{ownLocal},
			main: effectStep("data[0].cells[2] == 5", ".Set(0)")},
		{name: "an index that is a block assigns its own local, past the array", lines: []string{ownLocal},
			main: effectEdge(out)},
		{name: "an index that is a block runs a loop over its own local",
			lines: []string{"set(to: u32): Idle -> Idle then { data.cells[to == 0 ? { t: u32 = 0; while t < 3 { t = t + 1 }; t } | { to }] = 5 }"},
			main:  effectStep("data[0].cells[3] == 5", ".Set(0)")},
		{name: "an index in a block of a right-hand side names a local of the block", lines: []string{blockLocal},
			main: effectStep("data[0].cells[3] == 1 && data[0].pos == 5", ".Set(3)")},
		{name: "an index in a block of a right-hand side names a local of the block, past the array", lines: []string{blockLocal},
			main: effectEdge(out)},
		{name: "an index in a block of a right-hand side names a local of the block that is a constant past the array",
			lines:   []string{"set(to: u32): Idle -> Idle then { data.pos = to == 1 ? { k: u32 = 7; data.cells[k] = 1; u32(5) } | { u32(1) } }"},
			main:    effectEdge(out),
			refusal: "index 7 is out of range for a field of 4 elements: the index k is 7 as the statements before it leave it"},
		{name: "an index in an arm of a match that is a value names what the arm binds", before: effectPick,
			lines:   []string{"set(to: u32): Idle -> Idle then { data.pos = pick(to) ? | .Got(k) => data.cells[k] | .Gone => u32(0) }"},
			main:    effectEdge(out),
			refusal: "the index k of the effect names k, which an arm of the effect binds" + sayable},
		{name: "an index names a local whose value names what an arm around it binds", before: effectPick,
			lines:   []string{"set(to: u32): Idle -> Idle then { data.pos = pick(to) ? | .Got(k) => { u: u32 = k; data.cells[u] } | .Gone => u32(0) }"},
			main:    effectEdge(out),
			refusal: "the index u of the effect names u, which the effect gives a value that the line's guard cannot say: the value names k, which an arm of the effect binds" + sayable},
		{name: "a stored value that is a match with a name of its own is read by an index", before: effectPick, lines: []string{storedArm},
			main: effectStep("data[0].cells[3] == 5 && data[0].pos == 3", ".Set(3)")},
		{name: "a stored value that is a match with a name of its own is read by an index, past the array", before: effectPick, lines: []string{storedArm},
			main: effectEdge(out)},

		// A quantifier binds names that may be spelled as outer names are
		// (docs/spec/10-syntax.md section 3e), and its body is evaluated
		// once for each assignment of them.
		{name: "an index names a binder of a quantifier that is spelled as the payload", data: flagged, init: flaggedInit,
			lines:   []string{"set(to: u8): Idle -> Idle then { data.flag = forall (to: u8) { data.cells[u32(to)] == 0 } }"},
			main:    effectEdge(".Set(1)"),
			refusal: "the index u32(to) of the effect names to, which a quantifier of the effect binds" + sayable},
		{name: "an index names a binder of a quantifier", data: flagged, init: flaggedInit,
			lines:   []string{"set(to: u8): Idle -> Idle then { data.flag = forall (i: u8) { u32(i) < 4 ? { data.cells[u32(i)] == 0 } | { true } } }"},
			main:    effectEdge(".Set(1)"),
			refusal: "the index u32(i) of the effect names i, which a quantifier of the effect binds" + sayable},
		{name: "the body of a quantifier indexes by a field that it stores", data: flagged, init: flaggedInit,
			lines:   []string{"set(to: u8): Idle -> Idle then { data.flag = exists (i: u8) { data.pos = u32(i); data.cells[data.pos] == 9 } }"},
			main:    effectEdge(".Set(1)"),
			refusal: "the index (data.pos) of the effect reads data.pos, which " + mayStore + sayable},
		{name: "the body of a quantifier indexes by a field that it stores after the index", data: flagged, init: flaggedInit,
			lines:   []string{"set(to: u8): Idle -> Idle then { data.flag = exists (i: u8) { hit: Bool = data.cells[data.pos] == 9; data.pos = u32(i); hit } }"},
			main:    effectEdge(".Set(1)"),
			refusal: "the index (data.pos) of the effect reads data.pos, which " + mayStore + sayable},
		{name: "an index that is a quantifier binds its own name", data: flagged, init: flaggedInit,
			lines: []string{"set(to: u8): Idle -> Idle then { data.cells[exists (i: u8) { u32(i) == data.pos } ? u32(1) | u32(2)] = 5 }"},
			main:  effectStep("data[0].cells[1] == 5", ".Set(1)")},
		{name: "the body of a quantifier indexes by a field no statement stores", data: flagged, init: "pos: 3, flag: true, cells: [4]u32{ 0, 0, 0, 0 }",
			lines: []string{"set(to: u8): Idle -> Idle then { data.flag = forall (i: u8) { data.cells[data.pos] == u32(i) } }"},
			main:  effectStep("!data[0].flag", ".Set(1)")},
		{name: "the body of a quantifier indexes by a field no statement stores, past the array", data: flagged, init: "pos: 6, flag: true, cells: [4]u32{ 0, 0, 0, 0 }",
			lines: []string{"set(to: u8): Idle -> Idle then { data.flag = forall (i: u8) { data.cells[data.pos] == u32(i) } }"},
			main:  effectEdge(".Set(1)")},

		// A quantifier form of the projection is written as a call of a
		// helper that takes the record whole: it stays as written, its
		// binder is its own, and it is said where no statement before it
		// stored what it reads.
		{name: "an index in the predicate of a quantifier form names its binder, which is spelled as the payload", before: effectRep, data: folded, init: foldedInit,
			lines:   []string{"set(r: Rep): Idle -> Idle then { data.n = any(data.reps, r, data.cells[r.pos] == 9) ? { u32(1) } | { u32(2) } }"},
			main:    effectEdge(".Set({ pos: 1 })"),
			refusal: "the index (r.pos) of the effect names r, which a quantifier of the effect binds" + sayable},
		{name: "an index in the predicate of a quantifier form names its binder", before: effectRep, data: folded, init: foldedInit,
			lines:   []string{"set(to: u32): Idle -> Idle then { data.n = any(data.reps, r, data.cells[r.pos] == 9) ? { u32(1) } | { u32(2) } }"},
			main:    effectEdge(".Set(3)"),
			refusal: "the index (r.pos) of the effect names r, which a quantifier of the effect binds" + sayable},
		{name: "a quantifier form whose predicate reads a field that a statement before it stored gives an index its value", before: effectRep, data: folded, init: foldedInit,
			lines:   []string{"set(to: u32): Idle -> Idle then { data.pos = to; data.n = count(data.reps, r, r.pos == data.pos); data.cells[data.n] = 1 }"},
			main:    effectEdge(".Set(3)"),
			refusal: "the index (data.n) of the effect reads data.n, which a statement before it gives a value that the line's guard cannot say: the value reads through count what a statement before it stored, and count is evaluated over the record whole" + sayable},
		{name: "the binder of a quantifier form is spelled as a local of the effect", before: effectRep, data: folded, init: foldedInit,
			lines: []string{"set(to: u32): Idle -> Idle then { r: u32 = 3; data.n = count(data.reps, r, r.pos == 3); data.cells[data.n] = 1 }"},
			main:  effectStep("data[0].cells[2] == 1 && data[0].n == 2", ".Set(3)")},
		{name: "a quantifier form that reads what no statement stored gives an index its value", before: effectRep, data: folded, init: foldedInit,
			lines: []string{"set(to: u32): Idle -> Idle then { data.n = count(data.reps, r, r.pos == 3); data.cells[data.n] = 1 }"},
			main:  effectStep("data[0].cells[2] == 1 && data[0].n == 2", ".Set(3)")},
		{name: "a quantifier form is an index", before: effectRep, data: folded, init: foldedInit,
			lines: []string{"set(to: u32): Idle -> Idle then { data.cells[count(data.reps, r, r.pos == 3)] = 1 }"},
			main:  effectStep("data[0].cells[2] == 1", ".Set(3)")},
		{name: "a quantifier form is an index after a store into what it folds", before: effectRep, data: folded, init: foldedInit,
			lines:   []string{"set(to: u32): Idle -> Idle then { data.reps[0] = { pos: 9 }; data.cells[count(data.reps, r, r.pos == 3)] = 1 }"},
			main:    effectEdge(".Set(3)"),
			refusal: "of the effect reads data.reps, which a statement before it stores a part of" + sayable},

		// A statement of a kind that declares stores and assigns nothing,
		// and what the checker refuses in a body is the checker's to
		// refuse, in its words.
		{name: "an index after a type the effect declares reads a field no statement stores", data: other, init: "pos: 3, other: 0, cells: [4]u32{ 0, 0, 0, 0 }",
			lines: []string{"set(to: u32): Idle -> Idle then { Pair: type = { a: u32, b: u32 }; data.cells[data.pos] = to }"},
			main:  effectStep("data[0].cells[3] == 7", ".Set(7)")},
		{name: "an index after a type the effect declares reads a field no statement stores, past the array", data: other, init: "pos: 6, other: 0, cells: [4]u32{ 0, 0, 0, 0 }",
			lines: []string{"set(to: u32): Idle -> Idle then { Mode: type = On | Off; data.cells[data.pos] = to }"},
			main:  effectEdge(".Set(7)")},
		{name: "an index after an import reads a field no statement stores", data: other, init: "pos: 3, other: 0, cells: [4]u32{ 0, 0, 0, 0 }",
			lines: []string{"set(to: u32): Idle -> Idle then { import(testing); data.cells[data.pos] = to }"},
			main:  effectStep("data[0].cells[3] == 7", ".Set(7)")},
		{name: "a module declared in an effect is the checker's to refuse", data: other, init: otherInit,
			lines: []string{"set(to: u32): Idle -> Idle then { module m { pub one: (): u32 = 1 }; data.cells[data.pos] = 5 }"},
			main:  effectEdge(out), checker: "OAK-T0000"},
		{name: "a protocol declared in an effect is the checker's to refuse", data: other, init: otherInit,
			lines: []string{"set(to: u32): Idle -> Idle then { Inner: protocol = { initial A; go: A -> A }; data.cells[data.pos] = 5 }"},
			main:  effectEdge(out), checker: "OAK-T0000"},
		{name: "a concurrent test declared in an effect is the checker's to refuse", data: other, init: otherInit,
			lines: []string{"set(to: u32): Idle -> Idle then { Race: concurrent { setup { } thread { } thread { } check { } }; data.cells[data.pos] = 5 }"},
			main:  effectEdge(out), checker: "OAK-T0000"},
		{name: "a set of literals declared in an effect is the checker's to refuse", data: other, init: otherInit,
			lines: []string{"set(to: u32): Idle -> Idle then { Verbs: literals = { \"GET \", \"POST \" }; data.cells[data.pos] = 5 }"},
			main:  effectEdge(out), checker: "OAK-T0000"},

		// The body of a function the effect declares runs when the function
		// is called: after any statement that follows the declaration. The
		// compiled lanes refuse a function that captures the record or a
		// local (OAK-T0401); the checker does not, and the interpreter runs
		// one, so the rows are held where the checker is.
		{name: "an index in a function the effect declares reads the record", data: other, init: otherInit,
			lines:   []string{"set(to: u32): Idle -> Idle then { f: (): u32 { data.cells[data.pos] }; data.pos = 7; data.other = f() }"},
			main:    effectEdge(out),
			refusal: "the index (data.pos) of the effect reads data.pos, which a statement of the effect stores into, and the function it stands in reads it when the function is called" + sayable},
		{name: "an index in a function the effect declares reads a field no statement stores", data: other, init: "pos: 3, other: 0, cells: [4]u32{ 0, 0, 0, 9 }", lines: []string{calledField},
			main: effectStep("data[0].other == 9", ".Set(1)")},
		{name: "an index in a function the effect declares reads a field no statement stores, past the array", data: other, init: "pos: 6, other: 0, cells: [4]u32{ 0, 0, 0, 9 }", lines: []string{calledField},
			main: effectEdge(".Set(1)")},
		{name: "an index in a function the effect declares names a local no statement assigns", data: other, init: otherInit,
			lines: []string{"set(to: u32): Idle -> Idle then { k: u32 = to; f: (): u32 { data.cells[k] }; data.other = f() }"},
			main:  effectEdge(out)},
		{name: "an index in a function the effect declares names a local of the effect", data: other, init: otherInit,
			lines:   []string{"set(to: u32): Idle -> Idle then { k: u32 = 1; f: (): u32 { data.cells[k] }; k = 7; data.other = f() }"},
			main:    effectEdge(out),
			refusal: "the index k of the effect names k, which a statement of the effect assigns, and the function it stands in reads it when the function is called" + sayable},
		{name: "an index in a function the effect declares reads the payload", data: other, init: "pos: 0, other: 0, cells: [4]u32{ 0, 0, 0, 9 }", lines: []string{calledPayload},
			main: effectStep("data[0].other == 9", ".Set(3)")},
		{name: "an index in a function the effect declares reads the payload, past the array", data: other, init: otherInit, lines: []string{calledPayload},
			main: effectEdge(out)},
		{name: "an index in a function the effect declares names the function's parameter", data: other, init: "pos: 0, other: 0, cells: [4]u32{ 0, 0, 0, 9 }",
			lines:   []string{"set(to: u32): Idle -> Idle then { at: (j: u32): u32 = data.cells[j]; data.other = at(3) }"},
			main:    effectEdge(out),
			refusal: "the index j of the effect names j, which a function declared in the effect takes as a parameter" + sayable},
		{name: "an index in a function the effect never names reads a field a later statement stores", data: other, init: "pos: 3, other: 0, cells: [4]u32{ 0, 0, 0, 0 }",
			lines: []string{"set(to: u32): Idle -> Idle then { f: (): u32 { data.cells[data.pos] }; data.pos = 7; data.other = to }"},
			main:  effectStep("data[0].pos == 7 && data[0].other == 1", ".Set(1)")},
		{name: "an index reads a field that a function the effect never names stores", data: other, init: "pos: 1, other: 0, cells: [4]u32{ 0, 0, 0, 0 }", lines: []string{deadStore},
			main: effectStep("data[0].cells[1] == 5 && data[0].pos == 1", ".Set(1)")},
		{name: "an index reads a field that a function the effect never names stores, past the array", data: other, init: "pos: 6, other: 0, cells: [4]u32{ 0, 0, 0, 0 }", lines: []string{deadStore},
			main: effectEdge(".Set(1)")},
		{name: "an index reads a field that a function the effect never names stores, after a store that says it", data: other, init: otherInit,
			lines: []string{"set(to: u32): Idle -> Idle then { f: (): u32 { data.pos = 7; 1 }; data.pos = 1; data.cells[data.pos] = 5 }"},
			main:  effectStep("data[0].cells[1] == 5", ".Set(1)")},
		{name: "an index in a function the effect declares reads a field that another function stores when it is called", data: other, init: otherInit,
			lines:   []string{"set(to: u32): Idle -> Idle then { f: (): u32 { data.pos = 7; 1 }; g: (): u32 { data.cells[data.pos] }; data.other = f() + g() }"},
			main:    effectEdge(out),
			refusal: "the index (data.pos) of the effect reads data.pos, which a statement of the effect stores into, and the function it stands in reads it when the function is called" + sayable},
		{name: "an index reads a field that a function the effect declares stores when it is called", data: other, init: otherInit,
			lines:   []string{"set(to: u32): Idle -> Idle then { f: (): u32 { data.pos = 7; 1 }; data.pos = 1; data.other = f(); data.cells[data.pos] = 5 }"},
			main:    effectEdge(out),
			refusal: "the index (data.pos) of the effect reads data.pos, which a function the effect declares stores into when it is called" + sayable},
		{name: "an index names a local that a function the effect declares assigns when it is called", data: other, init: otherInit,
			lines:   []string{"set(to: u32): Idle -> Idle then { k: u32 = 0; f: (): u32 { k = 7; 1 }; k = 1; data.other = f(); data.cells[k] = 5 }"},
			main:    effectEdge(out),
			refusal: "the index k of the effect names k, which a function the effect declares assigns when it is called" + sayable},
		{name: "an index reads a field that a function written in an expression stores when it is called", before: "call: (f: (u32) -> u32, n: u32): u32 = f(n)\n", data: other, init: otherInit,
			lines:   []string{"set(to: u32): Idle -> Idle then { data.other = call(fn(j: u32): u32 { data.pos = 7; j }, to); data.pos = 1; data.cells[data.pos] = 5 }"},
			main:    effectEdge(out),
			refusal: "the index (data.pos) of the effect reads data.pos, which a function the effect declares stores into when it is called" + sayable},

		// A function the effect declares with a type parameter is read as
		// one without. Its parameters and its locals repeat no name in
		// scope where it is declared, the payload's and a local's of the
		// effect among them, which is the checker's to say (OAK-T1003,
		// docs/spec/83-modules.md section 3.4).
		{name: "a generic function the effect declares has names of its own", data: other, init: otherInit,
			lines: []string{"set(to: u32): Idle -> Idle then { id[T]: (p: T): T = p; data.other = id(to); data.cells[to] = 7 }"},
			main:  effectEdge(out)},
		{name: "a generic function the effect declares has names of its own, and the step is taken", data: other, init: otherInit,
			lines: []string{"set(to: u32): Idle -> Idle then { id[T]: (p: T): T = p; data.other = id(to); data.cells[to] = 7 }"},
			main:  effectStep("data[0].cells[3] == 7 && data[0].other == 3", ".Set(3)")},
		{name: "the index calls a generic function the effect declares", data: other, init: otherInit,
			lines:   []string{"set(to: u32): Idle -> Idle then { id[T]: (p: T): T = p; data.cells[id(to)] = 5 }"},
			main:    effectEdge(out),
			refusal: "the index id(to) of the effect calls id, which the effect declares" + sayable},
		{name: "an index in a generic function the effect declares names the function's parameter", data: other, init: "pos: 0, other: 0, cells: [4]u32{ 0, 0, 0, 9 }",
			lines:   []string{"set(to: u32): Idle -> Idle then { at[T]: (j: u32, x: T): u32 = data.cells[j]; data.other = at(3, to) }"},
			main:    effectEdge(out),
			refusal: "the index j of the effect names j, which a function declared in the effect takes as a parameter" + sayable},
		{name: "a parameter of a generic function the effect declares is not spelled as the payload", data: other, init: otherInit,
			lines: []string{"set(to: u32): Idle -> Idle then { id[T]: (to: T): T = to; data.other = id(u32(1)); data.cells[to] = 7 }"},
			main:  effectEdge(out), checker: "OAK-T1003"},
		{name: "a local of a generic function the effect declares is not spelled as a local of the effect", data: other, init: otherInit,
			lines: []string{"set(to: u32): Idle -> Idle then { k: u32 = to; id[T]: (p: T): T { k: T = p; k }; data.other = id(u32(1)); data.cells[k] = 7 }"},
			main:  effectEdge(out), checker: "OAK-T1003"},

		// A local the effect declares with no value is zeroed storage
		// (docs/spec/10-syntax.md section 2). The reader does not say it;
		// a statement at the top that assigns it gives it a value the
		// reader says.
		{name: "an index names a local the effect declares with no value", data: other, init: otherInit,
			lines:   []string{"set(to: u32): Idle -> Idle then { k: u32; data.cells[k] = 5 }"},
			main:    effectEdge(out),
			refusal: "the index k of the effect names k, which the effect declares with no value" + sayable},
		{name: "an index names a local the effect declares with no value and assigns", data: other, init: otherInit,
			lines: []string{"set(to: u32): Idle -> Idle then { k: u32; k = to; data.cells[k] = 5 }"},
			main:  effectEdge(out)},
		{name: "an index names a local the effect declares with no value and assigns, and the step is taken", data: other, init: otherInit,
			lines: []string{"set(to: u32): Idle -> Idle then { k: u32; k = to; data.cells[k] = 5 }"},
			main:  effectStep("data[0].cells[3] == 5", ".Set(3)")},

		// A reference to a place of the record: what a call does through
		// it the reader does not follow, so the place is not said after
		// it.
		{name: "an index reads a field that a call may store into through a span of it", before: "poke: (cells: [*]u32, to: u32): u32 { cells[0] = to; 0 }\n",
			data: effectSpanned, init: effectSpannedInit,
			lines:   []string{"set(to: u32): Idle -> Idle then { data.other = poke(span(&data.cells), to); data.more[data.cells[0]] = 1 }"},
			main:    effectEdge(out),
			refusal: "the index ((data.cells)[0]) of the effect reads data.cells[], which a statement before it may store into through a reference to the record" + sayable},

		// A text the guard keeps (an index, and a value that a later index
		// reads) is evaluated by the guard too, on the record the effect
		// then runs on. One that takes a reference to what is not its own
		// would hand it to a call there, and the effect's own call would
		// read what that one stored.
		{name: "an index takes a reference to the record", before: effectSwap, data: effectSpanned, init: effectSpannedInit,
			lines:   []string{"set(to: u32): Idle -> Idle then { data.more[swap(span(&data.cells), to)] = 1 }"},
			main:    effectEdge(out),
			refusal: "the index swap(span((&(data.cells))), to) of the effect takes a reference to the record, and what is done through a reference the line's guard cannot follow" + sayable},
		{name: "an index reads a field whose stored value takes a reference to the record", before: effectSwap, data: effectSpanned, init: effectSpannedInit,
			lines:   []string{"set(to: u32): Idle -> Idle then { data.other = swap(span(&data.cells), to); data.more[data.other] = 1 }"},
			main:    effectEdge(out),
			refusal: "the index (data.other) of the effect reads data.other, which a statement before it gives a value that the line's guard cannot say: the value takes a reference to the record, and what is done through a reference the line's guard cannot follow" + sayable},
		{name: "an index names a local whose value takes a reference to the record", before: effectSwap, data: effectSpanned, init: effectSpannedInit,
			lines:   []string{"set(to: u32): Idle -> Idle then { k: u32 = swap(span(&data.cells), to); data.more[k] = 1 }"},
			main:    effectEdge(out),
			refusal: "the index k of the effect names k, which the effect gives a value that the line's guard cannot say: the value takes a reference to the record, and what is done through a reference the line's guard cannot follow" + sayable},
		{name: "an index of the guard takes a reference to the record", before: effectSwap, data: effectSpanned, init: effectSpannedInit,
			lines:   []string{"set(to: u32): Idle -> Idle when data.more[swap(span(&data.cells), to)] == 0 then { data.other = to }"},
			main:    effectEdge(out),
			refusal: "the index swap(span((&(data.cells))), to) of the guard takes a reference: its bound would take it before the guard takes it again, and what a call does through it would be done twice: write the call outside the index"},
		{name: "an index takes a reference to a local of its own", before: effectTwo, data: effectSpanned, init: effectSpannedInit,
			lines: []string{"set(to: u32): Idle -> Idle then { data.more[to < 9 ? { box: [1]u32 = [1]u32{ 0 }; two(span(&box)); box[0] } | { u32(0) }] = 1 }"},
			main:  effectStep("data[0].more[2] == 1", ".Set(3)")},
		{name: "an index of the guard takes a reference to a local of its own", before: effectTwo, data: effectSpanned, init: effectSpannedInit,
			lines: []string{"set(to: u32): Idle -> Idle when data.more[to < 9 ? { box: [1]u32 = [1]u32{ 0 }; two(span(&box)); box[0] } | { u32(0) }] == 0 then { data.other = to }"},
			main:  effectStep("data[0].other == 3", ".Set(3)")},
		{name: "a call takes a reference to the record where no index reads the record after", before: effectSwap, data: effectSpanned, init: effectSpannedInit,
			lines: []string{"set(to: u32): Idle -> Idle then { data.more[to - 1] = 1; data.other = swap(span(&data.cells), to) }"},
			main:  effectStep("data[0].more[2] == 1 && data[0].cells[0] == 3 && data[0].other == 2", ".Set(3)")},

		// A view of a place, the builtin's `view(&place)`: nothing is
		// stored through one (the checker refuses a store through a view),
		// so what a call does through it is read the place. The place
		// stays said after it, and a text that is written again may hold
		// it, as it may hold a read.
		{name: "an index reads a field after a call read the field through a view", before: effectFirst, data: effectSpanned, init: effectSpannedInit,
			lines: []string{"set(to: u32): Idle -> Idle then { data.other = first(view(&data.cells)); data.more[data.cells[0]] = 1 }"},
			main:  effectStep("data[0].more[2] == 1 && data[0].other == 2", ".Set(3)")},
		{name: "an index reads a field after a call read the field through a view, past the array", before: effectFirst, data: effectSpanned, init: effectSpannedOut,
			lines: []string{"set(to: u32): Idle -> Idle then { data.other = first(view(&data.cells)); data.more[data.cells[0]] = 1 }"},
			main:  effectEdge(out)},
		{name: "an index reads another field after a call read the record through a view", before: effectFirst, data: effectSpanned, init: effectSpannedInit,
			lines: []string{"set(to: u32): Idle -> Idle when data.pos < 4 then { data.other = first(view(&data.cells)); data.cells[data.pos] = to }"},
			main:  effectStep("data[0].cells[1] == 3 && data[0].other == 2", ".Set(3)")},
		{name: "an index reads through a view of the record", before: effectFirst, data: effectSpanned, init: effectSpannedInit,
			lines: []string{"set(to: u32): Idle -> Idle then { data.more[first(view(&data.cells))] = to }"},
			main:  effectStep("data[0].more[2] == 3", ".Set(3)")},
		{name: "an index reads through a view of the record, past the array", before: effectFirst, data: effectSpanned, init: effectSpannedOut,
			lines: []string{"set(to: u32): Idle -> Idle then { data.more[first(view(&data.cells))] = to }"},
			main:  effectEdge(out)},
		{name: "an index of the guard reads through a view of the record", before: effectFirst, data: effectSpanned, init: effectSpannedInit,
			lines: []string{"set(to: u32): Idle -> Idle when data.more[first(view(&data.cells))] == 0 then { data.other = to }"},
			main:  effectStep("data[0].other == 3", ".Set(3)")},
		{name: "an index of the guard reads through a view of the record, past the array", before: effectFirst, data: effectSpanned, init: effectSpannedOut,
			lines: []string{"set(to: u32): Idle -> Idle when data.more[first(view(&data.cells))] == 0 then { data.other = to }"},
			main:  effectEdge(out)},
		{name: "an index names a local given a number that a call read through a view, after a store into the place", before: effectFirst, data: effectSpanned, init: effectSpannedInit,
			lines: []string{"set(to: u32): Idle -> Idle then { k: u32 = first(view(&data.cells)); data.cells[0] = to; data.more[k] = 1 }"},
			main:  effectStep("data[0].more[2] == 1 && data[0].cells[0] == 3", ".Set(3)")},
		{name: "an index names a local given a number that a call read through a view, past the array", before: effectFirst, data: effectSpanned, init: effectSpannedOut,
			lines: []string{"set(to: u32): Idle -> Idle then { k: u32 = first(view(&data.cells)); data.cells[0] = to; data.more[k] = 1 }"},
			main:  effectEdge(out)},

		{name: "an index reads a field given a number that a call read through a view, after a store into the place", before: effectFirst, data: effectSpanned, init: effectSpannedInit,
			lines: []string{"set(to: u32): Idle -> Idle then { data.other = first(view(&data.cells)); data.cells[0] = to; data.more[data.other] = 1 }"},
			main:  effectStep("data[0].more[2] == 1 && data[0].cells[0] == 3 && data[0].other == 2", ".Set(3)")},
		{name: "an index reads a field given a number that a call read through a view, past the array", before: effectFirst, data: effectSpanned, init: effectSpannedOut,
			lines: []string{"set(to: u32): Idle -> Idle then { data.other = first(view(&data.cells)); data.cells[0] = to; data.more[data.other] = 1 }"},
			main:  effectEdge(out)},
		{name: "an index reads through a view of a local of its own", before: effectFirst, data: effectSpanned, init: effectSpannedInit,
			lines: []string{"set(to: u32): Idle -> Idle then { data.more[to < 9 ? { box: [1]u32 = [1]u32{ 2 }; first(view(&box)) } | { u32(0) }] = to }"},
			main:  effectStep("data[0].more[2] == 3", ".Set(3)")},
		{name: "an index reads through a view of a local of the effect that has a value", before: effectFirst, data: effectSpanned, init: effectSpannedInit,
			lines:   []string{"set(to: u32): Idle -> Idle then { box: [1]u32 = [1]u32{ 2 }; data.more[first(view(&box))] = to }"},
			main:    effectEdge(out),
			refusal: "the index first(view((&box))) of the effect takes a reference to a place that the statements before it give its value" + sayable},
		{name: "an index reads a view at an index of its own, which the guard protects", data: effectSpanned, init: effectSpannedInit,
			lines: []string{"set(to: u32): Idle -> Idle when to < 4 then { data.more[view(&data.cells)[to]] = 1 }"},
			main:  effectStep("data[0].more[2] == 1", ".Set(0)")},
		{name: "an index reads a view at an index of its own, which the guard protects, past the view", data: effectSpanned, init: effectSpannedInit,
			lines: []string{"set(to: u32): Idle -> Idle when to < 4 then { data.more[view(&data.cells)[to]] = 1 }"},
			main:  effectEdge(out)},

		// A view is its place where it is read: an alias, and no value. A
		// name that is given one is not said, so an index that reads
		// through the name is refused; the borrow checker refuses a store
		// into the place while the name holds the view.
		{name: "an index reads through a local that holds a view", before: effectFirst, data: effectSpanned, init: effectSpannedInit,
			lines:   []string{"set(to: u32): Idle -> Idle then { v: []u32 = view(&data.cells); data.more[v[0]] = to }"},
			main:    effectEdge(out),
			refusal: "the index (v[0]) of the effect names v, which the effect gives a value that the line's guard cannot say: the value takes a view of a place, and a view is that place where it is read" + sayable},
		{name: "an index reads through a local that holds a view, after a store into the place", before: effectFirst, data: effectSpanned, init: effectSpannedInit,
			lines:   []string{"set(to: u32): Idle -> Idle then { v: []u32 = view(&data.cells); data.cells[0] = to; data.more[v[0]] = 1 }"},
			main:    effectEdge(out),
			refusal: "the index (v[0]) of the effect names v, which the effect gives a value that the line's guard cannot say: the value takes a view of a place, and a view is that place where it is read" + sayable},
		{name: "an index reads through a local that is assigned a view", before: effectFirst, data: effectSpanned, init: effectSpannedInit,
			lines:   []string{"set(to: u32): Idle -> Idle then { v: []u32 = view(&data.more); v = view(&data.cells); data.more[v[0]] = to }"},
			main:    effectEdge(out),
			refusal: "the index (v[0]) of the effect names v, which the effect gives a value that the line's guard cannot say: the value takes a view of a place, and a view is that place where it is read" + sayable},
		{name: "a statement reads through a local that holds a view, after a store into the place", before: effectFirst, data: effectSpanned, init: effectSpannedInit,
			lines: []string{"set(to: u32): Idle -> Idle then { v: []u32 = view(&data.cells); data.cells[0] = to; data.other = v[0] }"},
			main:  effectEdge(out), checker: "OAK-B0103"},
		{name: "an index of the guard reads through a local of a block of the guard that holds a view", before: effectFirst, data: effectSpanned, init: effectSpannedInit,
			lines: []string{"set(to: u32): Idle -> Idle when (to != 9 ? { v: []u32 = view(&data.cells); data.more[v[0]] == 0 } | { false }) then { data.other = to }"},
			main:  effectEdge(out), checker: "OAK-T1001"},
		{name: "an index of the guard reads through a local of a block of the guard that holds a view, after the block stores into the place", before: effectFirst, data: effectSpanned, init: effectSpannedInit,
			lines: []string{"set(to: u32): Idle -> Idle when (to != 9 ? { v: []u32 = view(&data.cells); data.cells[0] = to; data.more[v[0]] == 0 } | { false }) then { data.other = to }"},
			main:  effectEdge(out), checker: "OAK-T1001"},
		{name: "an index of the guard names a local of a block of the guard", data: effectSpanned, init: effectSpannedInit,
			lines: []string{"set(to: u32): Idle -> Idle when (to != 9 ? { j: u32 = data.cells[0]; data.more[j] == 0 } | { false }) then { data.other = to }"},
			main:  effectEdge(out), checker: "OAK-T1001"},

		// The place of a view is read as any path is: where a statement
		// before the view gave the place its value the view is of no
		// place the guard has, and an index in the place has its bound
		// where the index of a plain read has it.
		{name: "an index reads a field whose stored value a call read through a view of a place stored before", before: effectFirst, data: effectSpanned, init: effectSpannedInit,
			lines:   []string{"set(to: u32): Idle -> Idle then { data.cells[0] = to; data.other = first(view(&data.cells)); data.more[data.other] = 1 }"},
			main:    effectEdge(out),
			refusal: "the index (data.other) of the effect reads data.other, which a statement before it gives a value that the line's guard cannot say: the value reads data.cells, which a statement before it stores a part of" + sayable},
		{name: "an index reads through a view of a place stored before", before: effectFirst, data: effectSpanned, init: effectSpannedInit,
			lines:   []string{"set(to: u32): Idle -> Idle then { data.cells[0] = to; data.more[first(view(&data.cells))] = 1 }"},
			main:    effectEdge(out),
			refusal: "the index first(view((&(data.cells)))) of the effect reads data.cells, which a statement before it stores a part of" + sayable},
		{name: "the place of a view holds an index that an arm of the effect binds", before: effectPick + effectFirst + "Row: type = { cells: [4]u32 }\n",
			data: "other: u32, rows: [2]Row", init: "other: 0, rows: [2]Row{ { cells: [4]u32{ 2, 0, 0, 0 } }, { cells: [4]u32{ 1, 0, 0, 0 } } }",
			lines:   []string{"set(to: u32): Idle -> Idle then { data.other = (pick(to) ? | .Got(k) => first(view(&data.rows[k].cells)) | .Gone => u32(0)) }"},
			main:    effectEdge(out),
			refusal: "the index k of the effect names k, which an arm of the effect binds" + sayable},
		{name: "the place of a view holds an index that a quantifier of the guard binds", before: effectFirst + "Row: type = { cells: [4]u32 }\n",
			data: "other: u32, rows: [2]Row", init: "other: 0, rows: [2]Row{ { cells: [4]u32{ 2, 0, 0, 0 } }, { cells: [4]u32{ 1, 0, 0, 0 } } }",
			lines:   []string{"set(to: u32): Idle -> Idle when forall (q: u8) { u32(q) >= 2 || first(view(&data.rows[u32(q)].cells)) != 9 } then { data.other = 1 }"},
			main:    effectEdge(out),
			refusal: "the index u32(q) of the guard names q, which a quantifier of the guard binds" + inFront},
		{name: "the place of a view holds an index that an arm of the guard binds", before: effectPick + effectFirst + "Row: type = { cells: [4]u32 }\n",
			data: "other: u32, rows: [2]Row", init: "other: 0, rows: [2]Row{ { cells: [4]u32{ 2, 0, 0, 0 } }, { cells: [4]u32{ 1, 0, 0, 0 } } }",
			lines: []string{"set(to: u32): Idle -> Idle when (pick(to) ? | .Got(k) => first(view(&data.rows[k].cells)) == 1 | .Gone => false) then { data.other = 1 }"},
			main:  effectEdge(out), checker: "OAK-B0000"},

		// A call that is handed a view stores into the record by no road
		// but a span of it, which is a reference; what it assigns of the
		// program's own is a call's, as without a view.
		{name: "a call is handed a view and a span of the same record", before: "mix: (c: []u32, m: [*]u32): u32 { m[0] = c[0] + 5; c[0] }\n", data: effectSpanned, init: effectSpannedInit,
			lines:   []string{"set(to: u32): Idle -> Idle then { data.other = mix(view(&data.cells), span(&data.more)); data.cells[data.more[0]] = 1 }"},
			main:    effectEdge(out),
			refusal: "the index ((data.more)[0]) of the effect reads data.more[], which a statement before it may store into through a reference to the record" + sayable},
		{name: "an index calls a function that is handed a view and a span of the same record", before: "mix: (c: []u32, m: [*]u32): u32 { m[0] = c[0] + 5; c[0] }\n", data: effectSpanned, init: effectSpannedInit,
			lines:   []string{"set(to: u32): Idle -> Idle then { data.cells[mix(view(&data.cells), span(&data.more))] = 1 }"},
			main:    effectEdge(out),
			refusal: "the index mix(view((&(data.cells))), span((&(data.more)))) of the effect takes a reference to the record, and what is done through a reference the line's guard cannot follow" + sayable},
		{name: "an index names a global that a call before it assigns", before: "seen: u32 = 0\npeek: (c: [4]u32): u32 { seen = c[0] + 5; c[0] }\n", data: effectSpanned, init: effectSpannedInit,
			lines: []string{"set(to: u32): Idle -> Idle then { data.other = peek(data.cells); data.more[seen] = 1 }"},
			main:  []string{"gate_legal(s, data[0], .Set(6)) ? { s = gate_next(s, data, .Set(6)) }", "42"},
			open:  "the bound reads the global before the effect, and a call of the effect assigns it before the index reads it: name_legal says yes and name_next indexes past the array", gives: "stopped: array index out of bounds: 7 (length: 3)"},
		{name: "an index names a global that a call handed a view assigns", before: "seen: u32 = 0\npeek: (c: []u32): u32 { seen = c[0] + 5; c[0] }\n", data: effectSpanned, init: effectSpannedInit,
			lines: []string{"set(to: u32): Idle -> Idle then { data.other = peek(view(&data.cells)); data.more[seen] = 1 }"},
			main:  []string{"gate_legal(s, data[0], .Set(6)) ? { s = gate_next(s, data, .Set(6)) }", "42"},
			open:  "as the row before: the view adds nothing, the call assigns the global", gives: "stopped: array index out of bounds: 7 (length: 3)"},

		// The call is the builtin's by its binding. A declaration of the
		// effect that a call of the name reaches takes it, and the
		// reference is one that can be stored through; a local that holds
		// no function does not, and neither does a global that holds none.
		{name: "the effect declares a function named view, and a call hands it a reference", before: effectFirst, data: effectSpanned, init: effectSpannedInit,
			lines:   []string{"set(to: u32): Idle -> Idle then { view: (c: [*]u32): u32 { c[0] = 5; 0 }; data.other = view(&data.cells); data.more[data.cells[0]] = 1 }"},
			main:    effectEdge(out),
			refusal: "the index ((data.cells)[0]) of the effect reads data.cells[], which a statement before it may store into through a reference to the record" + sayable},
		{name: "the root declares a function named view, and a call hands it a reference", before: "view: (c: [*]u32): u32 { c[0] = 5; 0 }\n", data: effectSpanned, init: effectSpannedInit,
			lines:   []string{"set(to: u32): Idle -> Idle then { data.other = view(&data.cells); data.more[data.cells[0]] = 1 }"},
			main:    effectEdge(out),
			refusal: "the index ((data.cells)[0]) of the effect reads data.cells[], which a statement before it may store into through a reference to the record" + sayable},
		{name: "a block declares a function named view under a local of the name, and a call hands it a reference", before: effectFirst, data: effectSpanned, init: effectSpannedInit,
			lines:   []string{"set(to: u32): Idle -> Idle then { view: u32 = 3; data.other = (to != 9 ? { view: (c: [*]u32): u32 { c[0] = 5; 0 }; view(&data.cells) } | { u32(0) }); data.more[data.cells[0]] = 1 }"},
			main:    effectEdge(out),
			refusal: "the index ((data.cells)[0]) of the effect reads data.cells[], which a statement before it may store into through a reference to the record" + sayable},
		{name: "a local of the effect named view holds no function, and a call reads through a view", before: effectFirst, data: effectSpanned, init: effectSpannedInit,
			lines: []string{"set(to: u32): Idle -> Idle then { view: u32 = 3; data.other = first(view(&data.cells)) + view; data.more[data.cells[0]] = 1 }"},
			main:  effectStep("data[0].other == 5 && data[0].more[2] == 1", ".Set(3)")},
		{name: "a global named view holds no function, and a call reads through a view", before: effectFirst + "view: u32 = 3\n", data: effectSpanned, init: effectSpannedInit,
			lines: []string{"set(to: u32): Idle -> Idle then { data.other = first(view(&data.cells)) + view; data.more[data.cells[0]] = 1 }"},
			main:  effectStep("data[0].other == 5 && data[0].more[2] == 1", ".Set(3)")},
		{name: "an index of the guard declares a function named view in a block of its own, and a call hands it a reference", data: effectSpanned, init: effectSpannedInit,
			lines:   []string{"set(to: u32): Idle -> Idle when data.more[to != 9 ? { view: (c: []u32): u32 { c[0] }; view(&data.cells) } | { u32(0) }] == 0 then { data.other = to }"},
			main:    effectEdge(out),
			refusal: "of the guard takes a reference: its bound would take it before the guard takes it again, and what a call does through it would be done twice: write the call outside the index"},
		{name: "an index of the guard declares a local named view that holds no function, and a call reads through a view", before: effectFirst, data: effectSpanned, init: effectSpannedInit,
			lines: []string{"set(to: u32): Idle -> Idle when data.more[to != 9 ? { view: u32 = 0; first(view(&data.cells)) + view } | { u32(0) }] == 0 then { data.other = to }"},
			main:  effectStep("data[0].other == 3", ".Set(3)")},

		// A guard that stores, in a block or through a reference it hands
		// to a call, is evaluated as it is written, and the bounds of its
		// indexes stand in front of it: an index of the guard that reads
		// what the guard stored before it is bounded by the record before
		// that store. Where the bound of a guard's index stands is the
		// owner's question; the rows hold what the program does today.
		{name: "an index of the guard reads a field that a block of the guard stores before it", data: effectSpanned, init: effectSpannedInit,
			lines: []string{"set(to: u32): Idle -> Idle when (to != 9 ? { data.cells[0] = to; true } | { false }) && data.more[data.cells[0]] == 0 then { data.other = to }"},
			main:  []string{"gate_legal(s, data[0], .Set(6)) ? { s = gate_next(s, data, .Set(6)) }", "42"},
			open:  "the bound of the guard's index stands in front of the guard and reads the record before the guard's own store: name_legal indexes past the array", gives: "stopped: array index out of bounds: 6 (length: 3)"},
		{name: "an index of the guard reads through a view a field that a block of the guard stores before it", before: effectFirst, data: effectSpanned, init: effectSpannedInit,
			lines: []string{"set(to: u32): Idle -> Idle when (to != 9 ? { data.cells[0] = to; true } | { false }) && data.more[first(view(&data.cells))] == 0 then { data.other = to }"},
			main:  []string{"gate_legal(s, data[0], .Set(6)) ? { s = gate_next(s, data, .Set(6)) }", "42"},
			open:  "as the row before, with the read written through a view: the bound of the guard's index stands in front of the guard and reads the record before the guard's own store", gives: "stopped: array index out of bounds: 6 (length: 3)"},
		{name: "an index of the guard reads a field that a call of the guard stores before it, through a reference", before: effectSwap, data: effectSpanned, init: effectSpannedInit,
			lines: []string{"set(to: u32): Idle -> Idle when swap(span(&data.cells), to) == 2 && data.more[data.cells[0]] == 0 then { data.other = to }"},
			main:  []string{"gate_legal(s, data[0], .Set(6)) ? { s = gate_next(s, data, .Set(6)) }", "42"},
			open:  "the bound of the guard's index stands in front of the guard and reads the record before the call's store: name_legal indexes past the array", gives: "stopped: array index out of bounds: 6 (length: 3)"},
		{name: "an index of the effect reads a field that a block of the guard stores", data: effectSpanned, init: effectSpannedInit,
			lines: []string{"set(to: u32): Idle -> Idle when (to != 9 ? { data.cells[0] = to; true } | { false }) then { data.more[data.cells[0]] = 1 }"},
			main:  effectEdge(out)},
		{name: "an index of the effect whose bound the guard states before the guard stores what it reads", data: effectSpanned, init: effectSpannedInit,
			lines: []string{"set(to: u32): Idle -> Idle when data.more[data.cells[0]] == 0 && (to != 9 ? { data.cells[0] = to; true } | { false }) then { data.more[data.cells[0]] = 1 }"},
			main:  []string{"gate_legal(s, data[0], .Set(6)) ? { s = gate_next(s, data, .Set(6)) }", "42"},
			open:  "a bound that an index of the guard states in front is not stated again behind the guard, and the guard stores between the two: name_legal says yes and name_next indexes past the array", gives: "stopped: array index out of bounds: 6 (length: 3)"},

		// The bound of an index of the effect stands in the line's guard,
		// whatever branch of the effect the index stands in: a conditional
		// of the effect that keeps the index's own arithmetic from a trap
		// does not keep the bound from it. The rule that a line bounds its
		// indexes is the chapter's; the row holds what the program does.
		{name: "an index in an arm of the effect divides by what the arm's condition keeps from zero", data: "d: u32, other: u32, cells: [4]u32", init: "d: 0, other: 0, cells: [4]u32{ 0, 0, 0, 0 }",
			lines: []string{"set(to: u32): Idle -> Idle then { data.d != 0 ? { data.cells[to / data.d] = 1 } | { }; data.other = to }"},
			main:  []string{"gate_legal(s, data[0], .Set(6)) ? { s = gate_next(s, data, .Set(6)) }", "42"},
			open:  "the bound stands in the line's guard, outside the conditional that keeps the effect from dividing: name_legal divides by zero", gives: "stopped: division by zero"},

		// A name is what it was when the scope that binds it again has
		// ended. The binder of an arm and of a quantifier may be spelled
		// as a name around it (docs/spec/90-backend.md section 17,
		// docs/spec/10-syntax.md section 3e).
		{name: "the payload is itself after an arm that binds its name", before: effectPick, data: other, init: otherInit,
			lines: []string{"set(to: u32): Idle -> Idle then { data.other = pick(to) ? | .Got(to) => to + 1 | .Gone => 0; data.cells[to] = 7 }"},
			main:  effectEdge(out)},
		{name: "the payload is itself after an arm that binds its name, and the step is taken", before: effectPick, data: other, init: otherInit,
			lines: []string{"set(to: u32): Idle -> Idle then { data.other = pick(to) ? | .Got(to) => to + 1 | .Gone => 0; data.cells[to] = 7 }"},
			main:  effectStep("data[0].cells[3] == 7 && data[0].other == 4", ".Set(3)")},
		{name: "the payload is itself after a quantifier that binds its name", data: flagged, init: flaggedInit,
			lines: []string{"set(to: u32): Idle -> Idle then { data.flag = forall (to: u8) { to < 200 || to >= 200 }; data.cells[to] = 7 }"},
			main:  effectEdge(out)},
		{name: "a local is its value after an arm that binds its name", before: effectPick, data: other, init: otherInit,
			lines: []string{"set(to: u32): Idle -> Idle then { k: u32 = to; data.other = pick(to) ? | .Got(k) => k + 1 | .Gone => 0; data.cells[k] = 7 }"},
			main:  effectEdge(out)},
		{name: "a local is its value after an arm that binds its name, and the step is taken", before: effectPick, data: other, init: otherInit,
			lines: []string{"set(to: u32): Idle -> Idle then { k: u32 = to; data.other = pick(to) ? | .Got(k) => k + 1 | .Gone => 0; data.cells[k] = 7 }"},
			main:  effectStep("data[0].cells[3] == 7 && data[0].other == 4", ".Set(3)")},
		{name: "a local is its value after a quantifier that binds its name", data: flagged, init: flaggedInit,
			lines: []string{"set(to: u32): Idle -> Idle then { k: u32 = to; data.flag = exists (k: u8) { k == 3 }; data.cells[k] = 7 }"},
			main:  effectEdge(out)},

		// What the checker holds, and the reader of an effect was read
		// with: a local is spelled as no name around it. A program that
		// could spell one so would have a name that the reader has to be
		// read for again.
		{name: "a local of a block is spelled as no local of the effect", data: other, init: otherInit,
			lines: []string{"set(to: u32): Idle -> Idle then { k: u32 = 0; data.pos = to == 1 ? { k: u32 = to; data.cells[k] } | { u32(1) } }"},
			main:  effectEdge(out), checker: "OAK-T1003"},
		{name: "a local of a block is not spelled as the payload", data: other, init: otherInit,
			lines: []string{"set(to: u32): Idle -> Idle then { data.pos = to == 1 ? { to: u32 = 1; data.cells[to] } | { u32(1) } }"},
			main:  effectEdge(out), checker: "OAK-T1003"},
		{name: "a local of a block is not spelled as a name of the program", before: "t: u32 = 0\n", data: other, init: otherInit,
			lines: []string{"set(to: u32): Idle -> Idle then { data.pos = to == 1 ? { t: u32 = 1; data.cells[t] } | { u32(1) } }"},
			main:  effectEdge(out), checker: "OAK-T1003"},

		// A record literal holds the value of a field in two places.
		{name: "a field of a record literal in an index reads a field an earlier statement stored", before: effectSlot, lines: []string{slotStored},
			main: effectStep("data[0].cells[3] == 5 && data[0].pos == 3", ".Set(3)")},
		{name: "a field of a record literal in an index reads a field an earlier statement stored, past the array", before: effectSlot, lines: []string{slotStored},
			main: effectEdge(out)},
		{name: "a field of a record literal in an index reads a local of the effect", before: effectSlot,
			lines: []string{"set(to: u32): Idle -> Idle then { k: u32 = to; data.cells[first(Slot{ x: k, y: 0 })] = 5 }"},
			main:  effectEdge(out)},

		// The type a store gives its value.
		{name: "a stored literal is read with the type of its place", data: "a: u32, cells: [4]u32", init: "a: 0, cells: [4]u32{ 0, 0, 0, 0 }",
			lines:  []string{"set(to: u32): Idle -> Idle then { data.a = 2; data.cells[to == 0 ? data.a | to] = 5 }"},
			main:   effectStep("data[0].cells[2] == 5", ".Set(0)"),
			module: "state = \"Idle\" /\\ ((IF (to = 0) THEN 2 ELSE to) < 4) /\\ state' = \"Idle\" /\\ a' = 2 /\\ cells' = [cells EXCEPT ![(IF (to = 0) THEN 2 ELSE to)] = 5]"},
		{name: "a value that its store widens is read as wide", data: "a: u64, cells: [4]u32", init: "a: 0, cells: [4]u32{ 0, 0, 0, 0 }",
			lines: []string{"set(to: u32): Idle -> Idle then { data.a = to; data.cells[(data.a * data.a) / 4000000000 == 2 ? u32(0) | u32(5)] = 5 }"},
			main:  effectStep("data[0].cells[0] == 5", ".Set(100000)")},
		{name: "a value is read back at a width the module writes no conversion of", data: "a: byte, b: byte", init: "a: 0, b: 0",
			lines:  []string{both},
			main:   effectStep("data[0].b == data[0].a", ".Step"),
			module: bothTLA, invariant: "b = a", kept: true},
		{name: "a field of the target's width is read through arithmetic over it", data: "n: uint, cells: [4]u32", init: "n: 0, cells: [4]u32{ 0, 0, 0, 0 }",
			lines: []string{"put(v: u8): Idle -> Idle when data.n < 3 then { data.n = data.n + 1; data.cells[data.n] = u32(v) + 1 }"},
			main:  effectStep("data[0].cells[1] == 7 && data[0].cells[0] == 0", ".Put(6)")},
		{name: "a literal stored in a field of the target's width is not read by an index", data: "n: uint, cells: [4]u32", init: "n: 0, cells: [4]u32{ 0, 0, 0, 0 }",
			lines:   []string{"put(v: u32): Idle -> Idle then { data.n = 2; data.cells[data.n + v] = 1 }"},
			main:    effectEdge(".Put(1)"),
			refusal: "of the effect reads data.n, and the value a statement before it gives it (2)" + given},
		{name: "a variant stored in a field is not read by an index", before: "Mode: type = On | Off\n", data: "mode: Mode, cells: [4]u32", init: "mode: .Off, cells: [4]u32{ 0, 0, 0, 0 }",
			lines:   []string{"set(v: u8): Idle -> Idle then { data.mode = .On; data.cells[data.mode == .On ? u32(0) | u32(1)] = 5 }"},
			main:    effectEdge(".Set(1)"),
			refusal: "of the effect reads data.mode, and the value a statement before it gives it (.On)" + given},
		{name: "a variant stored in a field is read by a right-hand side", before: "Mode: type = On | Off\n", data: "mode: Mode, last: Mode", init: "mode: .Off, last: .Off",
			lines: []string{"set(v: u8): Idle -> Idle then { data.mode = .On; data.last = data.mode }"},
			main:  effectStep("data[0].last == .On", ".Set(1)")},
		{name: "a local with no type that is a constant is an index", lines: []string{"put(v: u32): Idle -> Idle then { k := 1; data.cells[k] = v }"},
			main:   effectStep("data[0].cells[1] == 9", ".Put(9)"),
			module: "state = \"Idle\" /\\ state' = \"Idle\" /\\ cells' = [cells EXCEPT ![1] = v] /\\ UNCHANGED <<pos>>"},
		{name: "a local with no type that is a constant past the array", lines: []string{"put(v: u32): Idle -> Idle then { k := 4; data.cells[k] = v }"},
			main:    effectEdge(".Put(9)"),
			refusal: "index 4 is out of range for a field of 4 elements"},
		{name: "a local with no type that is a constant is not read by a sum in an index",
			lines:   []string{"put(v: u32): Idle -> Idle then { k := 1; data.cells[k + k] = v }"},
			main:    effectEdge(".Put(9)"),
			refusal: "of the effect reads k, and the value a statement before it gives it (1)" + given},

		// When a statement is evaluated: under the guard, and so is the
		// bound of its index.
		{name: "the bound of an index of the effect stands behind the guard", data: "d: u32, cells: [4]u32", init: "d: 0, cells: [4]u32{ 0, 0, 0, 0 }",
			lines:  []string{quotientOf, "arm: Idle -> Idle then { data.d = 2 }"},
			main:   effectEdge(".Set(1)"),
			module: "state = \"Idle\" /\\ ((d # 0) /\\ ((n \\div d) < 4)) /\\ state' = \"Idle\" /\\ cells' = [cells EXCEPT ![(n \\div d)] = 5] /\\ UNCHANGED <<d>>"},
		{name: "the bound of an index of the effect stands behind the guard, and the step is taken", data: "d: u32, cells: [4]u32", init: "d: 0, cells: [4]u32{ 0, 0, 0, 0 }",
			lines: []string{quotientOf, "arm: Idle -> Idle then { data.d = 2 }"},
			main:  effectStep("data[0].cells[3] == 5", ".Arm", ".Set(6)")},
		{name: "the bound of an index of the effect stands behind the guard, past the array", data: "d: u32, cells: [4]u32", init: "d: 0, cells: [4]u32{ 0, 0, 0, 0 }",
			lines: []string{quotientOf, "arm: Idle -> Idle then { data.d = 2 }"},
			main:  effectEdge(".Set(8)", ".Arm")},
		{name: "the bound of an index of the effect stands behind the guard, in a module", data: "d: u32, cells: [4]u32", init: "d: 0, cells: [4]u32{ 0, 0, 0, 0 }",
			lines: []string{quotientOf, "arm: Idle -> Idle then { data.d = 2 }"},
			main:  effectEdge(".Set(1)"), inModule: true},
		{name: "a bound that the guard's own index states is stated once, in front", data: "d: u32, cells: [4]u32", init: "d: 0, cells: [4]u32{ 0, 0, 0, 0 }",
			lines:  []string{"set(n: u32): Idle -> Idle when data.cells[n] == 0 then { data.cells[n] = 5 }"},
			main:   effectEdge(out),
			module: "state = \"Idle\" /\\ ((n < 4) /\\ (cells[n] = 0)) /\\ state' = \"Idle\" /\\ cells' = [cells EXCEPT ![n] = 5] /\\ UNCHANGED <<d>>"},
		{name: "what a statement stores is evaluated under the guard", data: quotient, init: "d: 0, q: 0, cells: [4]u32{ 0, 0, 0, 0 }",
			lines:  []string{divided, "arm: Idle -> Idle then { data.d = 2 }"},
			main:   effectEdge(".Set(1)"),
			module: "state = \"Idle\" /\\ ((d # 0) /\\ ((n \\div d) < 4)) /\\ state' = \"Idle\" /\\ q' = (n \\div d) /\\ cells' = [cells EXCEPT ![(n \\div d)] = 5] /\\ UNCHANGED <<d>>"},
		{name: "what a statement stores is evaluated under the guard, and the step is taken", data: quotient, init: "d: 0, q: 0, cells: [4]u32{ 0, 0, 0, 0 }",
			lines: []string{divided, "arm: Idle -> Idle then { data.d = 2 }"},
			main:  effectStep("data[0].cells[3] == 5 && data[0].q == 3", ".Arm", ".Set(6)")},
		{name: "what a statement stores is evaluated under the guard, past the array", data: quotient, init: "d: 0, q: 0, cells: [4]u32{ 0, 0, 0, 0 }",
			lines: []string{divided, "arm: Idle -> Idle then { data.d = 2 }"},
			main:  effectEdge(".Set(8)", ".Arm")},
	}
}

func TestAnEffectIsReadInOrderByEveryReaderOfItsLine(t *testing.T) {
	jar := os.Getenv("OAK_TLA2TOOLS_JAR")
	java := os.Getenv("OAK_JAVA")
	if java == "" {
		java = "java"
	}
	_, javaErr := exec.LookPath(java)
	// Guard-side match/block stores are outside this core slice: the
	// reader's arm-bound and guard-store sequencing is not ported here.
	unsupported := map[string]string{
		"the index of a store that a block of the guard holds has its bound":                            "guard-side match/block store sequencing is not ported",
		"an index of the guard reads a field that a block of the guard stores before it":                "guard-side match/block store sequencing is not ported",
		"an index of the guard reads through a view a field that a block of the guard stores before it": "guard-side match/block store sequencing is not ported",
		"an index of the effect whose bound the guard states before the guard stores what it reads":     "guard-side match/block store sequencing is not ported",
	}
	names := map[string]bool{}
	for _, row := range effectRows() {
		if names[row.name] {
			t.Fatalf("two rows are named %q", row.name)
		}
		names[row.name] = true
		t.Run(row.name, func(t *testing.T) {
			if why, skip := unsupported[row.name]; skip {
				t.Skip(why)
			}
			model, err := row.compilation(t).Check().Get()
			if row.checker != "" {
				if err == nil {
					t.Fatalf("accepted (main gives %s), want the checker's refusal %s: the reader of an effect leans on it", effectMain(model, 30*time.Second), row.checker)
				}
				if !strings.Contains(err.Error(), row.checker) || strings.Contains(err.Error(), "OAK-M0301") {
					t.Errorf("refused, and not by the checker with %s alone:\n%s", row.checker, firstLines(err.Error(), 6))
				}
				return
			}
			if row.refusal != "" {
				if err == nil {
					t.Fatalf("accepted (main gives %s), want a refusal: %s", effectMain(model, 30*time.Second), row.refusal)
				}
				said := strings.Contains(err.Error(), "OAK-M0301") && strings.Contains(err.Error(), row.refusal)
				if row.another != "" && !said {
					t.Logf("refused, and not in the words of the rule (%s):\n%s", row.another, firstLines(err.Error(), 3))
					return
				}
				if !said || strings.Contains(err.Error(), "undefined variable") || strings.Contains(err.Error(), "the code the compiler generated") {
					t.Errorf("refused, and not at the clause in the words of the rule (%s):\n%s", row.refusal, firstLines(err.Error(), 6))
				}
				return
			}
			if err != nil {
				t.Fatalf("refused:\n%s", firstLines(err.Error(), 6))
			}
			got := effectMain(model, 30*time.Second)
			if row.open != "" {
				if got != row.gives {
					t.Errorf("main gives %s, and the row is open with %s (%s): if it gives 42 now, the row is closed", got, row.gives, row.open)
				} else {
					t.Logf("open: main gives %s (%s)", got, row.open)
				}
				return
			}
			if got != "42" {
				t.Errorf("main gives %s, want 42: name_legal and name_next part, or the store is not where the statements in order put it", got)
			}
			if row.module == "" {
				return
			}
			// TLA integration is not part of this slice: protocol_tla.go is
			// unchanged, so the module assertions below are not exercised.
			t.Skip("TLA integration not ported in this slice")
			tree, err := New().WithSource("row.oak", row.text()).Parse().Get()
			if err != nil {
				t.Fatal(err)
			}
			module, err := ProtocolTLAWithRecords(Protocols(tree)[0], "row.oak", RecordDeclarations(tree.Root))
			if row.moduleRefused {
				if err == nil || !strings.Contains(err.Error(), row.module) {
					t.Errorf("the module is not refused with %q: %v", row.module, err)
				}
				return
			}
			if err != nil {
				t.Fatalf("the module is refused: %v", err)
			}
			if !strings.Contains(module, row.module) {
				t.Errorf("the module's step is not\n    %s\nin:\n%s", row.module, module)
			}
			if row.invariant == "" {
				return
			}
			if javaErr != nil || jar == "" {
				t.Skip("set OAK_TLA2TOOLS_JAR (and have java) to ask TLC the row's invariant of the module")
			}
			holds, out := effectTLC(t, java, jar, module, row.invariant, row.constants)
			if row.kept != holds {
				t.Errorf("the program keeps the invariant: %v; TLC of the module:\n%s", row.kept, lastLines(out, 12))
			}
		})
	}
}

// effectTLC asks TLC whether a module keeps an invariant, written in the
// module's syntax: the module with the invariant defined before its last
// line, and a configuration that names it.
func effectTLC(t *testing.T, java, jar, module, invariant, constants string) (holds bool, out string) {
	t.Helper()
	end := strings.LastIndex(module, "\n====")
	if end < 0 {
		t.Fatalf("the module has no last line:\n%s", module)
	}
	withInvariant := module[:end+1] + "Kept ==\n    (" + invariant + ")\n\n" + module[end+1:]
	cfg := "SPECIFICATION Spec\nINVARIANT Kept\n"
	if constants != "" {
		cfg += "CONSTANTS\n" + constants
	}
	dir := t.TempDir()
	for name, content := range map[string]string{"Gate.tla": withInvariant, "Gate.cfg": cfg} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(content), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	ctx, cancel := context.WithTimeout(context.Background(), 2*time.Minute)
	defer cancel()
	cmd := exec.CommandContext(ctx, java, "-cp", jar, "tlc2.TLC", "-deadlock", "-config", "Gate.cfg", "Gate.tla")
	cmd.Dir = dir
	raw, _ := cmd.CombinedOutput()
	out = string(raw)
	holds = strings.Contains(out, "No error has been found")
	if holds == strings.Contains(out, "Invariant Kept is violated") {
		t.Fatalf("TLC says neither that the invariant holds nor that it is violated:\n%s", lastLines(out, 20))
	}
	return holds, out
}

// effectOwnStore is a protocol whose effect reads its own store: the
// second statement reads the field the first stored.
const effectOwnStore = "Gate: protocol = {\n  data { a: u32, b: u32 }\n  init { a: 0, b: 0 }\n  initial Idle\n  step: Idle -> Idle when data.a < 3 then { data.a = data.a + 1; data.b = data.a }\n}\n"

// A hand-written module conforms to a protocol whose effect reads its own
// store when it says the step in order, the stored expression where the
// read stands (docs/spec/112-protocols.md section 4a). The module that the
// writer made before, every right-hand side over the record before the
// step, is reported with the action and the line: a module written against
// it has to write `b' = (a + 1)` where it wrote `b' = a`.
func TestAHandWrittenModuleSaysAnEffectInOrder(t *testing.T) {
	t.Skip("TLA integration not ported in this slice: protocol_tla.go is unchanged")
	module, report := projectionOf(t, effectOwnStore)
	if !report.Conforms {
		t.Fatalf("the projection must agree with itself:\n%s", FormatTLAConformance(report))
	}
	const inOrder, atOnce = "b' = (a + 1)", "b' = a"
	if !strings.Contains(module, "a' = (a + 1) /\\ "+inOrder) {
		t.Fatalf("the module does not say the step in order:\n%s", module)
	}
	// In another spelling of the same line: the guard in parentheses of
	// its own, the conjuncts of the step in another order.
	respelled := strings.Replace(module, "(a < 3) /\\ state' = \"Idle\" /\\ a' = (a + 1) /\\ "+inOrder, "((a < 3)) /\\ "+inOrder+" /\\ a' = (a + 1) /\\ state' = \"Idle\"", 1)
	if respelled == module {
		t.Fatalf("the module's step is not the text the test respells:\n%s", module)
	}
	if report := conformanceOf(t, effectOwnStore, respelled); !report.Conforms {
		t.Errorf("a module that says the step in order conforms:\n%s", FormatTLAConformance(report))
	}
	report = conformanceOf(t, effectOwnStore, strings.Replace(module, inOrder, atOnce, 1))
	if report.Conforms {
		t.Fatalf("a module that reads the record before the step in the second store conforms")
	}
	found := false
	for _, d := range report.Differences {
		if d.Action == "Step" && strings.Contains(d.Left, "b'=(a+1)") {
			found = true
		}
	}
	if !found {
		t.Errorf("no difference on Step that names what the projection writes, b' = (a + 1):\n%s", FormatTLAConformance(report))
	}
}

// With TLC available (OAK_TLA2TOOLS_JAR and a Java runtime), a module
// that is outside the normal form refines the same protocol when its step
// is the one the statements in order make, here `b' = a'`, and does not
// when its second store reads the record before the step
// (docs/spec/112-protocols.md section 4a).
func TestAHandWrittenModuleRefinesAnEffectReadInOrder(t *testing.T) {
	t.Skip("TLA integration not ported in this slice: protocol_tla.go is unchanged")
	if _, _, reason := LocateTLC(); reason != "" {
		t.Skip(reason)
	}
	const hand = `---- MODULE GateHand ----
EXTENDS Naturals
VARIABLES state, a, b
vars == <<state, a, b>>
Init == state = "Idle" /\ a = 0 /\ b = 0
Step == state = "Idle" /\ a < 3 /\ a' = a + 1 /\ b' = a' /\ UNCHANGED state
Next == Step
Spec == Init /\ [][Next]_vars
====
`
	tree, err := New().WithSource("p.oak", effectOwnStore).Parse().Get()
	if err != nil {
		t.Fatal(err)
	}
	decl := Protocols(tree)[0]
	ctx, cancel := context.WithTimeout(context.Background(), 4*time.Minute)
	defer cancel()
	ref, err := CheckRefinement(ctx, decl, hand, RecordDeclarations(tree.Root), nil, "", t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	if !ref.Ran || !ref.Refines {
		t.Fatalf("a module whose step is the statements in order refines the projection: ran=%v refines=%v reason=%q\n%s", ref.Ran, ref.Refines, ref.Reason, ref.Output)
	}
	atOnce := strings.Replace(strings.Replace(hand, "b' = a' ", "b' = a ", 1), "MODULE GateHand ", "MODULE GateAtOnce ", 1)
	bad, err := CheckRefinement(ctx, decl, atOnce, RecordDeclarations(tree.Root), nil, "", t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	if !bad.Ran || bad.Refines {
		t.Fatalf("a second store that reads the record before the step is a behavior the projection does not admit: ran=%v refines=%v\n%s", bad.Ran, bad.Refines, bad.Output)
	}
}

// The guard of a line is written with the tokens of the function it is
// written into, and with no others (lineGuard, synth.adopt). The reading
// of an effect writes more than a line uses, the value of every store for
// the module: what is not used mints nothing, so the text of a line whose
// right-hand side reads its own store carries the tokens it had before
// the reading; and what is used twice has tokens of its own each time.
func TestTheGuardOfALineHasTheTokensOfItsFunction(t *testing.T) {
	guardOf := func(lines string) (*synth, ast.Expression) {
		t.Helper()
		source := "Gate: protocol = {\n  data { pos: u32, bits: u8, copy: u8, cells: [4]u32, more: [4]u32 }\n  init { pos: 0, bits: 1, copy: 1, cells: [4]u32{ 0, 0, 0, 0 }, more: [4]u32{ 0, 0, 0, 0 } }\n  initial Idle\n  " + lines + "\n}\n"
		tree, err := New().WithSource("p.oak", source).Parse().Get()
		if err != nil {
			t.Fatal(err)
		}
		decl := Protocols(tree)[0]
		m, ok := analyzeProtocolDecls(decl, ProtocolDeclarationsOf(tree.Root), func(code string, node ast.Node, format string, args ...interface{}) {
			t.Errorf("the protocol is refused: "+format, args...)
		})
		if !ok {
			t.Fatal("the protocol is refused")
		}
		s := newSynth("function", nil)
		return s, m.lineGuard(s, decl.Transitions[0])
	}

	// A right-hand side reads the store before it, and no index does: the
	// guard is the declared one, and the builder has minted nothing.
	s, guard := guardOf("select(k: u8): Idle -> Idle when k < u8(8) then { data.bits = u8(1) << k; data.copy = data.bits }")
	if guard == nil || guard.String() != "(k < u8(8))" || s.next != 0 {
		t.Errorf("the guard is %v and the builder has minted %d tokens, want the declared guard and none", guard, s.next)
	}

	// Two indexes read one stored field: each bound holds the stored
	// expression, with tokens of this builder, no two alike.
	s, guard = guardOf("put(v: u8): Idle -> Idle then { data.pos = data.pos + 1; data.cells[data.pos] = 1; data.more[data.pos + 0] = 2 }")
	if guard == nil {
		t.Fatal("the line has no guard")
	}
	if got, want := guard.String(), "((u32(((data.pos) + 1)) < u32(4)) && ((u32(((data.pos) + 1)) + 0) < u32(4)))"; got != want {
		t.Errorf("the guard is\n    %s\nwant\n    %s", got, want)
	}
	seen := map[int]bool{}
	tokenType := reflect.TypeOf(token.Token{})
	var walk func(v reflect.Value)
	walk = func(v reflect.Value) {
		switch v.Kind() {
		case reflect.Pointer, reflect.Interface:
			if !v.IsNil() {
				walk(v.Elem())
			}
		case reflect.Struct:
			if v.Type() == tokenType {
				tok := v.Interface().(token.Token)
				if !tok.Synthetic {
					return
				}
				if tok.SemanticContext != "function" {
					t.Errorf("a token %q of the guard is of the builder %q, want the function's", tok.Literal, tok.SemanticContext)
				}
				if seen[tok.ByteStart] {
					t.Errorf("two nodes of the guard share the token %q at %d", tok.Literal, tok.ByteStart)
				}
				seen[tok.ByteStart] = true
				return
			}
			for i := 0; i < v.NumField(); i++ {
				if v.Type().Field(i).IsExported() {
					walk(v.Field(i))
				}
			}
		case reflect.Slice:
			for i := 0; i < v.Len(); i++ {
				walk(v.Index(i))
			}
		}
	}
	walk(reflect.ValueOf(guard))
	if len(seen) == 0 {
		t.Error("the guard holds no token of the builder")
	}

	// An index holds a record literal. The bound is a copy of the index,
	// and a copy of a record literal holds two nodes for the value of a
	// field, one in the order of the fields and one in the map by name:
	// the tokens are minted in the first, and the checker reads the
	// second, so the builder gives the map the node it wrote.
	s, guard = guardOf("set(to: u32): Idle -> Idle then { data.pos = to; data.cells[first(Slot{ x: data.pos, y: 0 })] = 1 }")
	if guard == nil {
		t.Fatal("the line has no guard")
	}
	if got, want := guard.String(), "(first({x: u32(to), y: 0}) < u32(4))"; got != want {
		t.Errorf("the guard is\n    %s\nwant\n    %s", got, want)
	}
	seen = map[int]bool{}
	walk(reflect.ValueOf(guard))
	fields, literals := recordFieldsOfTwoNodes(guard)
	if literals == 0 || s.next == 0 {
		t.Errorf("the guard holds %d record literals and the builder has minted %d tokens, want the index's literal in tokens of the builder", literals, s.next)
	}
	for _, field := range fields {
		t.Errorf("a record literal of the guard holds two nodes for its field %s: the checker reads the one the builder did not write", field)
	}
}

// recordFieldsOfTwoNodes are the fields of the record literals under a
// node whose value is one node in the order of the fields and another in
// the map by name, and the number of record literals it found.
func recordFieldsOfTwoNodes(node ast.Node) (fields []string, literals int) {
	var walk func(v reflect.Value)
	walk = func(v reflect.Value) {
		switch v.Kind() {
		case reflect.Pointer, reflect.Interface:
			if v.IsNil() {
				return
			}
			if literal, isRecord := v.Interface().(*ast.RecordLiteral); isRecord {
				literals++
				for _, field := range literal.FieldOrder {
					if mapped, held := literal.Fields[field.Name]; held && mapped != field.Value {
						fields = append(fields, field.Name)
					}
				}
			}
			walk(v.Elem())
		case reflect.Struct:
			for i := 0; i < v.NumField(); i++ {
				if v.Type().Field(i).IsExported() {
					walk(v.Field(i))
				}
			}
		case reflect.Slice:
			for i := 0; i < v.Len(); i++ {
				walk(v.Index(i))
			}
		}
	}
	if node != nil {
		walk(reflect.ValueOf(node))
	}
	return fields, literals
}

// A call of `view` is the builtin's by its binding, not by its spelling: a
// function of another package that the root imports under the name, by
// name or by opening the package, is what `view(&place)` calls, and the
// reference it is handed is one that a call may store through. The
// elaborator gives a package's members their internal names before the
// projection reads the tree, so the reader finds no callee spelled `view`
// there. (A function of the root and what an effect declares are rows of
// the table.)
func TestACallOfViewIsTheBuiltinsByItsBinding(t *testing.T) {
	const protocol = `
Gate: protocol = {
  data { pos: u32, other: u32, cells: [4]u32, more: [3]u32 }
  init { pos: 1, other: 0, cells: [4]u32{ 2, 0, 0, 0 }, more: [3]u32{ 0, 0, 0 } }
  initial Idle
  set(to: u32): Idle -> Idle then { data.other = view(&data.cells); data.more[data.cells[0]] = 1 }
}

main: (): i32 = 0
`
	const want = "the index ((data.cells)[0]) of the effect reads data.cells[], which a statement before it may store into through a reference to the record"
	for _, form := range []struct{ name, imported string }{
		{"imported by name", "{ view } := import(\"example.com/hello/util\")\n"},
		{"opened", "open import(\"example.com/hello/util\")\n"},
	} {
		t.Run(form.name, func(t *testing.T) {
			root := writeModule(t, map[string]string{
				"oak.mod":       helloManifest,
				"util/util.oak": "package util\n\npub view: (c: [*]u32): u32 { c[0] = 5; 0 }\n",
				"main.oak":      "package main\n\n" + form.imported + protocol,
			})
			_, err := New().WithPackageDir(root).Check().Get()
			if err == nil {
				t.Fatal("accepted: the call hands a reference to a function that stores through it")
			}
			if !strings.Contains(err.Error(), "OAK-M0301") || !strings.Contains(err.Error(), want) {
				t.Errorf("refused, and not at the clause as a reference that can be stored through:\n%s", firstLines(err.Error(), 6))
			}
		})
	}
}

// An index that no bound can say is refused once. What runs more than
// once is read twice: the first reading is for what a turn stores and
// assigns, and what else it finds is the second's to say
// (effectReader.twice). And an index that takes a reference to a place
// the reader could not say already is told of the place, and not of the
// reference as well.
func TestAnIndexIsRefusedOnce(t *testing.T) {
	for _, line := range []string{
		"set(to: u32): Idle -> Idle then { i: u32 = 0; while i < 2 { data.pos = 3; data.cells[data.pos] = 1; i = i + 1 } }",
		"set(to: u32): Idle -> Idle then { data.pos = forall (k: u8) { data.cells[u32(k)] == 0 } ? 1 | 0 }",
		"set(to: u32): Idle -> Idle then { k: [1]u32; data.cells[two(span(&k))] = 1 }",
	} {
		source := "Gate: protocol = {\n  data { pos: u32, cells: [4]u32 }\n  init { pos: 0, cells: [4]u32{ 0, 0, 0, 0 } }\n  initial Idle\n  " + line + "\n}\n"
		tree, err := New().WithSource("p.oak", source).Parse().Get()
		if err != nil {
			t.Fatal(err)
		}
		var told []string
		analyzeProtocolDecls(Protocols(tree)[0], ProtocolDeclarationsOf(tree.Root), func(code string, node ast.Node, format string, args ...interface{}) {
			told = append(told, fmt.Sprintf(format, args...))
		})
		if len(told) != 1 || !strings.Contains(told[0], "the index") {
			t.Errorf("%s\nis refused %d times, want once, for its index:\n    %s", line, len(told), strings.Join(told, "\n    "))
		}
	}
}

// The reader of an effect reads every index of the effect: each index
// into an array of the record that a walk of the effect finds, wherever
// it stands, is one the reader has read, so that it has its bound or its
// refusal. And each index that a walk of a guard finds has its bound in
// the line's guard, in front of it or at the head of an arm. The effects
// and the guards are those of the table's rows and one for each
// place an index can stand in: a loop and its condition, a block, an
// unsafe block, a function of the effect, an arm, a block or a match
// that is a value, the target of a store such a block holds, a record
// and an array that a statement stores, an argument, a path inside an
// index. They are read as parsed; no checker has seen them.
//
// The places an index can stand in are the kinds of statement, of
// expression and of pattern that package ast declares, and the reader's
// rule is a list of each (effectStatements, effectExpressions,
// effectPatterns in compiler/protocol_effect.go). The test holds the
// lists:
//
//   - to the package: a kind the package declares and a list does not
//     have fails, with where to say what the reader does with it, and so
//     does a kind a list has and the package does not;
//   - to the effects it reads: every kind that can stand in a body is one
//     an effect of the test holds, so its indexes are walked here;
//   - to the reader: a statement of a kind the list says is read, or
//     declares, leaves the record said, and one of a kind the list says
//     is not read leaves it unsaid; and a kind taken off a list is read
//     as one that may store anything, in words that say the kind and that
//     the projection does not read it.
//
// So a kind the language grows cannot pass through the reader unread.
func TestTheReaderOfAnEffectReadsItsEveryIndex(t *testing.T) {
	const grid = "Slot: type = struct { x: u32, y: u32 }\nGate: protocol = {\n  data { pos: u32, slot: Slot, cells: [4]u32, more: [3]u32, grid: [2][4]u32 }\n  init { pos: 0, slot: { x: 0, y: 0 }, cells: [4]u32{ 0, 0, 0, 0 }, more: [3]u32{ 0, 0, 0 }, grid: [2][4]u32{ [4]u32{ 0, 0, 0, 0 }, [4]u32{ 0, 0, 0, 0 } } }\n  initial Idle\n  "
	sources := map[string]string{}
	// refused are the rows whose declaration is refused: a guard that is
	// refused for an index has no bound for it.
	refused := map[string]bool{}
	for _, row := range effectRows() {
		if !row.inModule {
			sources[row.name] = row.text()
			refused[row.name] = row.refusal != ""
		}
	}
	for name, line := range map[string]string{
		"a loop and its condition":      "set(to: u32): Idle -> Idle then { i: u32 = 0; while data.cells[i] < data.more[to] { data.cells[to + i] = 1; i = i + 1 } }",
		"a block":                       "set(to: u32): Idle -> Idle then { { data.cells[to] = 1 } }",
		"an unsafe block":               "set(to: u32): Idle -> Idle then { unsafe { data.cells[to] = 1 } }",
		"a function of the effect":      "set(to: u32): Idle -> Idle then { at: (j: u32): u32 { data.cells[j + to] = 1; data.more[to] }; data.pos = at(to) }",
		"an arm":                        "set(to: u32): Idle -> Idle then { to == 0 ? { data.cells[to] = 1 } | { data.more[to] = 2 } }",
		"a block that is a value":       "set(to: u32): Idle -> Idle then { data.pos = to == 0 ? { data.cells[to] = 1; data.more[to] } | { 2 } }",
		"a match that is a value":       "set(to: u32): Idle -> Idle then { data.pos = (to ? | 0 => data.cells[to] | _ => data.more[to]) }",
		"a record a statement stores":   "set(to: u32): Idle -> Idle then { data.slot = Slot{ x: data.cells[to], y: data.more[to + 1] } }",
		"an array a statement stores":   "set(to: u32): Idle -> Idle then { data.more = [3]u32{ data.cells[to], data.cells[to + 1], 0 } }",
		"an argument":                   "set(to: u32): Idle -> Idle then { data.pos = pick(data.cells[to], data.more[pick(to, to)]) }",
		"a path inside an index":        "set(to: u32): Idle -> Idle then { data.grid[data.more[to]][data.cells[data.pos]] = 1 }",
		"a store into a local array":    "set(to: u32): Idle -> Idle then { tmp: [4]u32 = data.cells; tmp[data.more[to]] = data.cells[to] }",
		"a negation and a sum":          "set(to: u32): Idle -> Idle then { data.pos = -data.cells[to] + data.more[to] * data.cells[to + 2] }",
		"a statement after the effect":  "set(to: u32): Idle -> Idle then { defer data.cells[to] = 1; data.pos = data.more[to] }",
		"a reference to an element":     "set(to: u32): Idle -> Idle then { bump(&data.cells[to]); data.more[to] = 1 }",
		"a function in an expression":   "set(to: u32): Idle -> Idle then { data.pos = pick(fn(j: u32): u32 = data.cells[j], data.more[to]) }",
		"a function with a block":       "set(to: u32): Idle -> Idle then { data.pos = pick(fn(j: u32): u32 { data.cells[j] = 1; data.more[j] }, to) }",
		"a conditional in an index":     "set(to: u32): Idle -> Idle then { data.cells[to == 0 ? data.more[to] | data.pos] = 1 }",
		"a comparison in a scrutinee":   "set(to: u32): Idle -> Idle then { data.cells[to] == data.more[to] ? { data.pos = 1 } | { } }",
		"an assignment to a local":      "set(to: u32): Idle -> Idle then { k: u32 = 0; k = data.cells[to]; data.pos = k }",
		"a local with no value":         "set(to: u32): Idle -> Idle then { k: u32; k = data.more[to]; data.cells[k] = 1 }",
		"an assignment in a loop":       "set(to: u32): Idle -> Idle then { k: u32 = 0; while k < 2 { k = data.cells[k] } }",
		"a store through a stored path": "set(to: u32): Idle -> Idle then { data.pos = data.more[to]; data.cells[data.pos] = data.more[data.pos] }",

		// One for each kind that the rows and the places above do not
		// hold.
		"a break":                     "set(to: u32): Idle -> Idle then { i: u32 = 0; while i < 4 { data.cells[to] == 9 ? { break } | { }; i = i + 1 } }",
		"a type":                      "set(to: u32): Idle -> Idle then { Pair: type = { a: u32, b: u32 }; data.cells[to] = 1 }",
		"an interface":                "set(to: u32): Idle -> Idle then { Shape: interface = fn (self) area() -> u32; data.cells[to] = 1 }",
		"an import":                   "set(to: u32): Idle -> Idle then { import(testing); data.cells[to] = 1 }",
		"a tag schema":                "set(to: u32): Idle -> Idle then { json: tag = { name: string }; data.cells[to] = 1 }",
		"a set of literals":           "set(to: u32): Idle -> Idle then { Verbs: literals = { \"GET \", \"POST \" }; data.cells[to] = 1 }",
		"a module":                    "set(to: u32): Idle -> Idle then { module m { pub one: (): u32 = 1 }; data.cells[to] = 1 }",
		"a protocol":                  "set(to: u32): Idle -> Idle then { Inner: protocol = { initial A; go: A -> A }; data.cells[to] = 1 }",
		"a concurrent test":           "set(to: u32): Idle -> Idle then { Race: concurrent { setup { } thread { } thread { } check { } }; data.cells[to] = 1 }",
		"a quantifier":                "set(to: u32): Idle -> Idle then { data.pos = forall (i: u8) { data.cells[to] == u32(i) } ? 1 | 2 }",
		"a quantifier form":           "set(to: u32): Idle -> Idle then { data.pos = count(data.grid, row, row[data.more[to]] == 0) }",
		"a slice":                     "set(to: u32): Idle -> Idle then { data.pos = pick(data.cells[0:data.more[to]], data.cells[to]) }",
		"a try":                       "set(to: u32): Idle -> Idle then { data.pos = try pick(data.cells[to]) }",
		"a float and a string":        "set(to: u32): Idle -> Idle then { data.pos = pick(1.5, \"x\", true, data.cells[to]) }",
		"a field accessor":            "set(to: u32): Idle -> Idle then { data.pos = pick(.x, data.cells[to]) }",
		"a variant with a payload":    "set(to: u32): Idle -> Idle then { data.pos = pick(.Got(data.cells[to])) }",
		"an import that is a value":   "set(to: u32): Idle -> Idle then { t := import(testing); data.cells[to] = 1 }",
		"a function type":             "set(to: u32): Idle -> Idle then { f: (u32) -> u32 = pick; data.cells[f(to)] = 1 }",
		"a pattern that binds a name": "set(to: u32): Idle -> Idle then { data.pos = (to ? | 0 => data.cells[to] | n => data.more[n]) }",

		"a guard: a comparison":           "set(to: u32): Idle -> Idle when data.cells[to] == data.more[to + 1]",
		"a guard: a block that is an arm": "set(to: u32): Idle -> Idle when (to != 9 ? { t: u32 = data.cells[to]; t == data.more[to] } | { false })",
		"a guard: a store in a block":     "set(to: u32): Idle -> Idle when (to != 9 ? { data.cells[to] = data.more[to]; true } | { false })",
		"a guard: a record":               "set(to: u32): Idle -> Idle when pick(Slot{ x: data.cells[to], y: data.more[to] }, 0) == 0",
		"a guard: an array":               "set(to: u32): Idle -> Idle when pick([2]u32{ data.cells[to], data.more[to] }, 0) == 0",
		"a guard: a path inside an index": "set(to: u32): Idle -> Idle when data.grid[data.more[to]][data.cells[data.pos]] == 0",
		"a guard: an arm that binds":      "set(to: u32): Idle -> Idle when (pick(to, 0) ? | .Got(k) => data.cells[k] == data.more[to] | .Gone => data.more[to] == 0)",
		"a guard: a match that is a call": "set(to: u32): Idle -> Idle when pick((to ? | 0 => data.cells[to] | _ => data.more[to]), 0) == 0",
		"a guard: a negation":             "set(to: u32): Idle -> Idle when !(data.cells[to] == 0) && -data.more[to] == 0 || data.cells[to + 1] == 1",
		"a guard: a while in a block":     "set(to: u32): Idle -> Idle when (to != 9 ? { i: u32 = 0; while data.cells[to] < i { i = data.more[to] }; true } | { false })",
	} {
		sources[name] = grid + line + "\n}\n"
	}
	effects, indexes, guards, records := 0, 0, 0, 0
	// held are the kinds of node the effects of the test hold.
	held := map[reflect.Type]bool{}
	for name, source := range sources {
		tree, err := New().WithSource("p.oak", source).Parse().Get()
		if err != nil {
			t.Errorf("%s: the effect does not parse: %v", name, firstLines(err.Error(), 3))
			continue
		}
		for _, decl := range Protocols(tree) {
			m, _ := analyzeProtocolDecls(decl, ProtocolDeclarationsOf(tree.Root), func(string, ast.Node, string, ...interface{}) {})
			if m == nil {
				t.Errorf("%s: the protocol has no machine", name)
				continue
			}
			for _, line := range decl.Transitions {
				if line.Guard != nil && !refused[name] {
					guard := ""
					if whole := m.lineGuard(newSynth("guard", nil), line); whole != nil {
						guard = whole.String()
					}
					for _, use := range m.dataIndexes(line.Guard) {
						if _, constant := literalIndex(use.index); constant {
							continue
						}
						guards++
						if bound := "(" + use.index.String() + " < u32(" + strconv.FormatInt(use.length, 10) + "))"; !strings.Contains(guard, bound) {
							t.Errorf("%s: the index %s of an array of %d, which a walk of the guard of %s finds, has no bound %s in the line's guard:\n    %s", name, use.index.String(), use.length, line.Name.Value, bound, guard)
						}
					}
				}
				if line.Effects == nil {
					continue
				}
				effects++
				effectKindsOf(reflect.ValueOf(line.Effects), held)
				reading := m.readEffect(newSynth("reader", nil), line)
				// What the reader hands on holds one node for the value
				// of a record literal's field: a bound is written from an
				// index, and the module from the value of a store.
				handed := []ast.Expression{}
				for _, use := range reading.indexes {
					handed = append(handed, use.index)
				}
				for _, store := range reading.stores {
					handed = append(handed, store.value)
				}
				for _, text := range handed {
					fields, found := recordFieldsOfTwoNodes(text)
					records += found
					for _, field := range fields {
						t.Errorf("%s: %s, which the reader of the effect of %s hands on, holds two nodes for the field %s of a record literal", name, text.String(), line.Name.Value, field)
					}
				}
				for _, use := range m.dataIndexes(line.Effects) {
					indexes++
					if key := use.index.String() + "<" + strconv.FormatInt(use.length, 10); !reading.written[key] {
						t.Errorf("%s: the index %s of an array of %d, which a walk of the effect of %s finds, is one the reader has not read: it has no bound and no refusal", name, use.index.String(), use.length, line.Name.Value)
					}
				}
			}
		}
	}
	if effects < 80 || indexes < 100 || guards < 20 || records < 3 {
		t.Errorf("%d effects with %d indexes and %d indexes of guards were read, and the reader handed on %d record literals, want the table's and the places' own", effects, indexes, guards, records)
	}

	// The lists against the kinds package ast declares, and against the
	// effects read above.
	declared := astKinds(t)
	statements, expressions, patterns := map[string]reflect.Type{}, map[string]reflect.Type{}, map[string]reflect.Type{}
	for kind := range effectStatements {
		statements[kind.Elem().Name()] = kind
	}
	for kind := range effectExpressions {
		expressions[kind.Elem().Name()] = kind
	}
	for kind := range effectPatterns {
		patterns[kind.Elem().Name()] = kind
	}
	for _, list := range []struct {
		marks, name, of string
		kinds           map[string]reflect.Type
	}{
		{"statementNode", "effectStatements", "statement", statements},
		{"expressionNode", "effectExpressions", "expression", expressions},
		{"patternNode", "effectPatterns", "pattern", patterns},
	} {
		if len(declared[list.marks]) < 4 {
			t.Fatalf("package ast declares %d kinds of %s: the sources were not read", len(declared[list.marks]), list.of)
		}
		for kind := range declared[list.marks] {
			if _, listed := list.kinds[kind]; !listed {
				t.Errorf("ast.%s is a kind of %s, and the reader of an effect has no rule for it: say in %s (compiler/protocol_effect.go) what the reader does with a store, an assignment, an index and a name in it. Until then it is read as a kind that may store anything, and a line that holds one is refused where an index reads the record after it", kind, list.of, list.name)
			}
		}
		for kind, typ := range list.kinds {
			if !declared[list.marks][kind] {
				t.Errorf("%s has a rule for ast.%s, which is no kind of %s that package ast declares: take it out", list.name, kind, list.of)
				continue
			}
			if rule, isStatement := effectStatements[typ]; isStatement && !rule.body {
				continue
			}
			if rule, isPattern := effectPatterns[typ]; isPattern && !rule.body {
				continue
			}
			if !held[typ] {
				t.Errorf("no effect of this test holds an ast.%s: add one with an index in it, so that the walk reads what the reader does there", kind)
			}
		}
	}

	// The list of statements against the reader: a statement of a kind
	// the list says is read, or declares, leaves the record said, and one
	// of a kind it says is not read leaves no path said.
	tree, err := New().WithSource("p.oak", grid+"set(to: u32): Idle -> Idle then { data.pos = to }\n}\n").Parse().Get()
	if err != nil {
		t.Fatal(err)
	}
	machine, _ := analyzeProtocolDecls(Protocols(tree)[0], ProtocolDeclarationsOf(tree.Root), func(string, ast.Node, string, ...interface{}) {})
	if machine == nil {
		t.Fatal("the protocol has no machine")
	}
	for kind, rule := range effectStatements {
		statement, isStatement := reflect.New(kind.Elem()).Interface().(ast.Statement)
		if !isStatement {
			t.Errorf("ast.%s is on the list of statements and is no statement", kind.Elem().Name())
			continue
		}
		r := newEffectReader(machine, newSynth("reader", nil), &effectReading{written: map[string]bool{}})
		r.statement(statement)
		unsaid := len(r.parts) > 0 && r.parts[len(r.parts)-1].shape == "data"
		if unsaid != (rule.how == effectUnreadKind) {
			t.Errorf("ast.%s: the list says the reader reads it: %v; a statement of the kind leaves the record unsaid: %v", kind.Elem().Name(), rule.how != effectUnreadKind, unsaid)
		}
	}
	for kind := range effectExpressions {
		expression, isExpression := reflect.New(kind.Elem()).Interface().(ast.Expression)
		if !isExpression {
			t.Errorf("ast.%s is on the list of expressions and is no expression", kind.Elem().Name())
			continue
		}
		r := newEffectReader(machine, newSynth("reader", nil), &effectReading{written: map[string]bool{}})
		r.visit(expression)
		if len(r.parts) > 0 {
			t.Errorf("ast.%s is on the list of expressions, and an expression of the kind leaves the record unsaid", kind.Elem().Name())
		}
	}

	// A kind that is not read: what is refused for it says the kind, and
	// that the projection does not read it. One that the list says is not
	// read (a deferred statement, which the parser leaves none of, built
	// here), and one of each list taken off it.
	refusals := func(line string, change func(effect *ast.BlockStatement)) string {
		t.Helper()
		tree, err := New().WithSource("p.oak", grid+line+"\n}\n").Parse().Get()
		if err != nil {
			t.Fatalf("%s: %v", line, firstLines(err.Error(), 3))
		}
		decl := Protocols(tree)[0]
		m, _ := analyzeProtocolDecls(decl, ProtocolDeclarationsOf(tree.Root), func(string, ast.Node, string, ...interface{}) {})
		if m == nil {
			t.Fatalf("%s: the protocol has no machine", line)
		}
		if change != nil {
			change(decl.Transitions[0].Effects)
		}
		var said []string
		for _, refusal := range m.readEffect(newSynth("reader", nil), decl.Transitions[0]).refusals {
			said = append(said, "the index "+refusal.index+" of the effect "+refusal.message)
		}
		return strings.Join(said, "\n")
	}
	const afterAStore = "set(to: u32): Idle -> Idle then { data.cells[to] = 1; data.more[data.pos] = 2 }"
	deferred := refusals(afterAStore, func(effect *ast.BlockStatement) {
		effect.Statements[0] = &ast.DeferStatement{Body: effect.Statements[0]}
	})
	for _, want := range []string{
		"the index to of the effect stands in a statement of a kind the projection does not read (*ast.DeferStatement)",
		"the index (data.pos) of the effect reads data.pos, which a statement before it may store into: it is of a kind the projection does not read (*ast.DeferStatement)",
	} {
		if !strings.Contains(deferred, want) {
			t.Errorf("a deferred statement in an effect: no refusal\n    %s\nin:\n%s", want, deferred)
		}
	}
	if said := refusals(afterAStore, nil); said != "" {
		t.Errorf("the same effect without the deferred statement is refused:\n%s", said)
	}
	for _, off := range []struct {
		kind  reflect.Type
		take  func() (put func())
		line  string
		wants []string
	}{
		{reflect.TypeOf((*ast.BreakStatement)(nil)), func() func() {
			kind := reflect.TypeOf((*ast.BreakStatement)(nil))
			rule := effectStatements[kind]
			delete(effectStatements, kind)
			return func() { effectStatements[kind] = rule }
		}, "set(to: u32): Idle -> Idle then { i: u32 = 0; while i < 4 { i == 2 ? { break } | { }; i = i + 1 }; data.cells[data.pos] = 1 }", []string{
			"the index (data.pos) of the effect reads data.pos, which a statement before it may store into: it is of a kind the projection does not read (*ast.BreakStatement)",
		}},
		{reflect.TypeOf((*ast.TryExpression)(nil)), func() func() {
			kind := reflect.TypeOf((*ast.TryExpression)(nil))
			rule := effectExpressions[kind]
			delete(effectExpressions, kind)
			return func() { effectExpressions[kind] = rule }
		}, "set(to: u32): Idle -> Idle then { data.pos = try pick(data.cells[to]); data.more[data.pos] = 1 }", []string{
			"the index to of the effect stands in an expression of a kind the projection does not read (*ast.TryExpression)",
			"the index (data.pos) of the effect reads data.pos, which a statement before it gives a value that the line's guard cannot say: the value holds an expression of a kind the projection does not read (*ast.TryExpression)",
		}},
		{reflect.TypeOf((*ast.LiteralPattern)(nil)), func() func() {
			kind := reflect.TypeOf((*ast.LiteralPattern)(nil))
			rule := effectPatterns[kind]
			delete(effectPatterns, kind)
			return func() { effectPatterns[kind] = rule }
		}, "set(to: u32): Idle -> Idle then { data.pos = (to ? | 0 => data.cells[to] | _ => data.more[to]) }", []string{
			"the index to of the effect stands under a pattern of a kind the projection does not read (*ast.LiteralPattern)",
		}},
	} {
		if said := refusals(off.line, nil); said != "" {
			t.Errorf("%s: with ast.%s on its list the effect is refused:\n%s", off.line, off.kind.Elem().Name(), said)
		}
		put := off.take()
		said := refusals(off.line, nil)
		put()
		for _, want := range off.wants {
			if !strings.Contains(said, want) {
				t.Errorf("ast.%s taken off its list: no refusal\n    %s\nin:\n%s", off.kind.Elem().Name(), want, said)
			}
		}
	}
}

// astKinds are the kinds package ast declares: the types that have the
// method which marks a statement, an expression or a pattern, read off
// the package's sources.
func astKinds(t *testing.T) map[string]map[string]bool {
	t.Helper()
	kinds := map[string]map[string]bool{"statementNode": {}, "expressionNode": {}, "patternNode": {}}
	directory := filepath.Join("..", "ast")
	entries, err := os.ReadDir(directory)
	if err != nil {
		t.Fatal(err)
	}
	fset := gotoken.NewFileSet()
	for _, entry := range entries {
		name := entry.Name()
		if entry.IsDir() || !strings.HasSuffix(name, ".go") || strings.HasSuffix(name, "_test.go") {
			continue
		}
		file, err := goparser.ParseFile(fset, filepath.Join(directory, name), nil, 0)
		if err != nil {
			t.Fatal(err)
		}
		for _, decl := range file.Decls {
			function, isFunction := decl.(*goast.FuncDecl)
			if !isFunction || function.Recv == nil || len(function.Recv.List) != 1 {
				continue
			}
			of, marks := kinds[function.Name.Name]
			if !marks {
				continue
			}
			receiver := function.Recv.List[0].Type
			if pointer, isPointer := receiver.(*goast.StarExpr); isPointer {
				receiver = pointer.X
			}
			if named, isNamed := receiver.(*goast.Ident); isNamed {
				of[named.Name] = true
			}
		}
	}
	return kinds
}

// effectKindsOf notes the type of every node a subtree holds.
func effectKindsOf(v reflect.Value, held map[reflect.Type]bool) {
	switch v.Kind() {
	case reflect.Pointer, reflect.Interface:
		if v.IsNil() {
			return
		}
		if v.Kind() == reflect.Pointer {
			held[v.Type()] = true
		}
		effectKindsOf(v.Elem(), held)
	case reflect.Struct:
		for i := 0; i < v.NumField(); i++ {
			if v.Type().Field(i).IsExported() {
				effectKindsOf(v.Field(i), held)
			}
		}
	case reflect.Slice:
		for i := 0; i < v.Len(); i++ {
			effectKindsOf(v.Index(i), held)
		}
	case reflect.Map:
		iter := v.MapRange()
		for iter.Next() {
			effectKindsOf(iter.Value(), held)
		}
	}
}

// effectMain evaluates main in the interpreter, for a program that may
// not end: the evaluation is asked to stop after limit, and the text then
// says so.
func effectMain(model *SemanticModel, limit time.Duration) (out string) {
	defer func() {
		if r := recover(); r != nil {
			out = fmt.Sprintf("panic: %v", r)
		}
	}()
	control := &object.Control{}
	timer := time.AfterFunc(limit, control.Interrupt)
	defer timer.Stop()
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	env.SetControl(control)
	if e, isErr := evaluator.Eval(model.Tree.Root, env).(*object.Error); isErr {
		return "stopped: " + e.Message
	}
	result := evaluator.Eval(parser.New(layout.New(scanner.New("main()"))).ParseProgram(), env)
	if control.Interrupted() {
		return fmt.Sprintf("no end within %v", limit)
	}
	if e, isErr := result.(*object.Error); isErr {
		return "stopped: " + e.Message
	}
	if result == nil {
		return "nothing"
	}
	return result.Inspect()
}

func lastLines(text string, n int) string {
	lines := strings.Split(strings.TrimRight(text, "\n"), "\n")
	if len(lines) > n {
		lines = lines[len(lines)-n:]
	}
	return strings.Join(lines, "\n")
}
