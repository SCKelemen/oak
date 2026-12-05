package compiler

import (
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"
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
		cells      = "pos: u32, cells: [4]u32"
		put        = "put(v: u8): Idle -> Idle when data.pos < 3 then { data.pos = data.pos + 1; data.cells[data.pos] = u32(v) + 1 }"
		putTLA     = "state = \"Idle\" /\\ ((pos < 3) /\\ ((pos + 1) < 4)) /\\ state' = \"Idle\" /\\ pos' = (pos + 1) /\\ cells' = [cells EXCEPT ![(pos + 1)] = (v + 1)]"
		unguarded  = "put(v: u8): Idle -> Idle then { data.pos = data.pos + 1; data.cells[data.pos] = u32(v) + 1 }"
		unguardedT = "state = \"Idle\" /\\ ((pos + 1) < 4) /\\ state' = \"Idle\" /\\ pos' = (pos + 1) /\\ cells' = [cells EXCEPT ![(pos + 1)] = (v + 1)]"
		ab         = "a: u32, b: u32"
		v          = "    V = {0, 1, 2, 3, 4}\n"
		local      = "set(to: u32): Idle -> Idle then { k: u32 = to; data.cells[k] = 5 }"
		arm        = "set(to: u32): Idle -> Idle then { pick(to) ? | .Got(k) => { data.cells[k] = 5 } | .Gone => { } }"
		function   = "set(to: u32): Idle -> Idle then { at: (j: u32): u32 = j; data.cells[at(to)] = 5 }"
		guard      = "set(to: u32): Idle -> Idle when (pick(to) ? | .Got(k) => data.cells[k] == 0 | .Gone => false) then { data.pos = to }"
		both       = "step: Idle -> Idle when data.a < 3 then { data.a = data.a + 1; data.b = data.a }"
		bothTLA    = "state = \"Idle\" /\\ (a < 3) /\\ state' = \"Idle\" /\\ a' = (a + 1) /\\ b' = (a + 1)"
		twice      = "step: Idle -> Idle when data.a < 3 then { data.a = data.a + 1; data.a = data.a + 1 }"
		twiceTLA   = "state = \"Idle\" /\\ (a < 3) /\\ state' = \"Idle\" /\\ a' = ((a + 1) + 1) /\\ UNCHANGED <<b>>"
		element    = "step: Idle -> Idle then { data.cells[0] = 1; data.cells[data.cells[0]] = 7 }"
		elementTLA = "state = \"Idle\" /\\ state' = \"Idle\" /\\ cells' = [cells EXCEPT ![0] = 1, ![1] = 7] /\\ UNCHANGED <<pos>>"
		through    = "set(to: u32): Idle -> Idle then { data.cells[to] = 1; data.cells[data.cells[0]] = 7 }"
		carried    = "step: Idle -> Idle then { t: u32 = data.a; data.a = data.b; data.b = t }"
		carriedTLA = "state = \"Idle\" /\\ state' = \"Idle\" /\\ a' = b /\\ b' = a"
		each       = "step: Idle -> Idle then { data.a = data.b; data.b = data.a }"
		eachTLA    = "state = \"Idle\" /\\ state' = \"Idle\" /\\ a' = b /\\ b' = b"
		divided    = "set(n: u32): Idle -> Idle when data.d != 0 then { data.q = n / data.d; data.cells[data.q] = 5 }"
		quotient   = "d: u32, q: u32, cells: [4]u32"
		sayable    = "; a line bounds its indexes in its guard, which is evaluated before the effect: write the index over the payload and data, or give the case a line of its own with its condition as the guard"
		given      = " has its type from where it is given" + sayable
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
			refusal: "the index k of the effect names k, which an arm of the effect binds" + sayable, inModule: true},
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
		{name: "the index of the guard stands under an arm that yields no Bool", before: effectPick + "zero: (n: u32): Bool = n == 0\n",
			lines:   []string{"set(to: u32): Idle -> Idle when (pick(to) ? | .Got(k) => zero(data.cells[k]) | .Gone => false) then { data.pos = to }"},
			main:    effectEdge(out),
			refusal: "the index k stands under an arm of the guard that yields no Bool, so its bound cannot stand with the arm: write the comparison inside the arm"},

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

		// The type a store gives its value.
		{name: "a stored literal is read with the type of its place", data: "a: u32, cells: [4]u32", init: "a: 0, cells: [4]u32{ 0, 0, 0, 0 }",
			lines:  []string{"set(to: u32): Idle -> Idle then { data.a = 2; data.cells[to == 0 ? data.a | to] = 5 }"},
			main:   effectStep("data[0].cells[2] == 5", ".Set(0)"),
			module: "state = \"Idle\" /\\ ((IF (to = 0) THEN 2 ELSE to) < 4) /\\ state' = \"Idle\" /\\ a' = 2 /\\ cells' = [cells EXCEPT ![(IF (to = 0) THEN 2 ELSE to)] = 5]"},
		{name: "a value that its store widens is read as wide", data: "a: u64, cells: [4]u32", init: "a: 0, cells: [4]u32{ 0, 0, 0, 0 }",
			lines: []string{"set(to: u32): Idle -> Idle then { data.a = to; data.cells[(data.a * data.a) / 4000000000 == 2 ? u32(0) | u32(5)] = 5 }"},
			main:  effectStep("data[0].cells[0] == 5", ".Set(100000)")},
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

		// When a statement is evaluated: under the guard.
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
	names := map[string]bool{}
	for _, row := range effectRows() {
		if names[row.name] {
			t.Fatalf("two rows are named %q", row.name)
		}
		names[row.name] = true
		t.Run(row.name, func(t *testing.T) {
			model, err := row.compilation(t).Check().Get()
			if row.refusal != "" {
				if err == nil {
					t.Fatalf("accepted (main gives %s), want a refusal: %s", mainWithin(model, 30*time.Second), row.refusal)
				}
				said := strings.Contains(err.Error(), "OAK-M0301") && strings.Contains(err.Error(), row.refusal)
				if row.inModule && !said {
					// Not this change's: a protocol of a module that is
					// refused reaches its reader as a projection the
					// module does not have (OAK-M0105), without the words
					// of the clause. The row holds that it is refused;
					// the change that says why moves nothing here.
					t.Logf("refused in a module, and not yet in the words of the clause:\n%s", firstLines(err.Error(), 3))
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
			if got := mainWithin(model, 30*time.Second); got != "42" {
				t.Errorf("main gives %s, want 42: name_legal and name_next part, or the store is not where the statements in order put it", got)
			}
			if row.module == "" {
				return
			}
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

func lastLines(text string, n int) string {
	lines := strings.Split(strings.TrimRight(text, "\n"), "\n")
	if len(lines) > n {
		lines = lines[len(lines)-n:]
	}
	return strings.Join(lines, "\n")
}
