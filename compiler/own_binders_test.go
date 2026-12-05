package compiler

import (
	"fmt"
	"regexp"
	"strings"
	"testing"
	"time"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/token"
)

// The rows of library request D83 that are no rows of the table
// (compiler/own_binders_table_test.go): the one the rule comes from, the
// names of the host form of a kernel, and the two kinds of name the change
// leaves as they are, each held here and not by an argument.

// ownBinderPlace stands, in the text of a row, where the name of interest
// is written: the row is the text with that name there, and its twin the
// text with a name of its own.
const ownBinderPlace = "ZQNAME"

// mainWithin is mainInTheInterpreter for a program that may not end: the
// evaluation is asked to stop after limit, and the text then says so.
func mainWithin(model *SemanticModel, limit time.Duration) (out string) {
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

// isTheTwinsByValue holds a program with name where ownBinderPlace stands
// to the same program with a name of its own there: accepted, and 42 in
// the interpreter.
func isTheTwinsByValue(t *testing.T, text, name string) bool {
	t.Helper()
	twin, err := New().WithSource("row.oak", strings.ReplaceAll(text, ownBinderPlace, ownBinderOwnName(0))).Check().Get()
	if err != nil {
		t.Fatalf("the twin is refused: %v", err)
	}
	if got := mainWithin(twin, 30*time.Second); got != "42" {
		t.Fatalf("the twin gives %s, want 42", got)
	}
	named, err := New().WithSource("row.oak", strings.ReplaceAll(text, ownBinderPlace, name)).Check().Get()
	if err != nil {
		t.Errorf("refused where the twin is accepted:\n%s", firstLines(err.Error(), 6))
		return false
	}
	if got := mainWithin(named, 30*time.Second); got != "42" {
		t.Errorf("main gives %s in the interpreter, and 42 with the name %s in its place", got, ownBinderOwnName(0))
	}
	return true
}

// isTheTwins is isTheTwinsByValue, and one emitted C but for the tokens
// that hold the name.
func isTheTwins(t *testing.T, text, name string) {
	t.Helper()
	if !isTheTwinsByValue(t, text, name) {
		return
	}
	namedC, err := New().WithSource("row.oak", strings.ReplaceAll(text, ownBinderPlace, name)).EmitC().Get()
	if err != nil {
		t.Errorf("no C is emitted: %v", err)
		return
	}
	twinC, err := New().WithSource("row.oak", strings.ReplaceAll(text, ownBinderPlace, ownBinderOwnName(0))).EmitC().Get()
	if err != nil {
		t.Fatalf("no C is emitted for the twin: %v", err)
	}
	if where := differsButForOwnNames(cTokens(namedC), cTokens(twinC), []string{name}); where != "" {
		t.Errorf("the emitted C is not the twin's but for the name: %s", where)
	}
}

// The row the rule comes from (compiler/own_binders.go): a guard of the
// program reads a global of the program that is spelled like a local of
// the projection the guard is spliced into. The projection's local takes
// the compiler's spelling, and the guard's identifier, which the program
// wrote, does not follow it: the guard reads the global. With every
// identifier that resolves to the local respelled, the guard read the
// local, which is false where the step is tried, and main gave 7.
func TestAProgramsIdentifierIsNotRespelledWithABinder(t *testing.T) {
	for _, row := range []struct{ name, local, text string }{
		{"a guard that reads a global under the name of the projection's local", "oak_done", ownBinderPlace + `: Bool = true
Gate: protocol = {
  initial Idle
  go: Idle -> Busy when ` + ownBinderPlace + `
  back: Busy -> Idle
}
main: (): i32 {
  s: GateState = gate_initial()
  s = gate_next(s, .Go)
  s ? | .Busy => 42 | .Idle => 7
}
`},
		{"an effect that reads a global under the name of the record's copy", "oak_record", ownBinderPlace + `: u32 = 3
Gate: protocol = {
  data { held: u32 }
  init { held: 7 }
  initial Idle
  mark: Idle -> Idle then { data.held = ` + ownBinderPlace + ` }
}
main: (): i32 {
  store: [1]GateData
  data: [*]GateData = span(&store)
  data[0] = gate_initial_data()
  s: GateState = gate_initial()
  s = gate_next(s, data, .Mark)
  data[0].held == 3 ? 42 | 7
}
`},
		{"a guard that reads a global under the name of the state parameter", "state", ownBinderPlace + `: Bool = true
Gate: protocol = {
  initial Idle
  go: Idle -> Busy when ` + ownBinderPlace + `
  back: Busy -> Idle
}
main: (): i32 {
  s: GateState = gate_initial()
  gate_legal(s, .Go) ? { s = gate_next(s, .Go) }
  s ? | .Busy => 42 | .Idle => 7
}
`},
	} {
		t.Run(row.name, func(t *testing.T) {
			isTheTwins(t, row.text, row.local)
			// The row shows something only while the projection declares
			// the local: its name is one of the binders of the checked
			// tree.
			model, err := New().WithSource("row.oak", strings.ReplaceAll(row.text, ownBinderPlace, ownBinderOwnName(0))).Check().Get()
			if err != nil {
				t.Fatal(err)
			}
			own, _ := generatedBinders(model.Tree.Root, row.text)
			found := false
			for _, name := range own {
				found = found || name == row.local
			}
			if !found {
				t.Errorf("the projections of the row declare no binder %s (they declare %v): the row no longer shows a spliced identifier beside one", row.local, own)
			}
		})
	}
}

// A name of a projection is no name of the program. The projections of a
// protocol with data work on a copy of the record, and an effect of the
// program is spliced in beside it. An effect that named the copy by the
// spelling it had, `oak_record`, was accepted and read it: a program that
// declares no such name read a variable of the compiler's. It is refused
// where it names it, as the other variables of the projections were
// before (`oak_done`, `oak_result`, `state`: some projection that takes
// the effect or the guard never declared them).
func TestAnEffectCannotNameAVariableOfTheProjection(t *testing.T) {
	for _, name := range []string{"oak_record", "oak_done", "oak_result", "state", "step"} {
		t.Run(name, func(t *testing.T) {
			read := name
			if name == "oak_record" {
				read = name + ".other"
			} else {
				read = "(" + name + " == " + name + " ? u32(3) | u32(9))"
			}
			_, err := New().WithSource("row.oak", `Gate: protocol = {
  data { held: u32, other: u32 }
  init { held: 7, other: 3 }
  initial Idle
  mark: Idle -> Idle then { data.held = `+read+` }
}
main: (): i32 {
  store: [1]GateData
  data: [*]GateData = span(&store)
  data[0] = gate_initial_data()
  s: GateState = gate_initial()
  s = gate_next(s, data, .Mark)
  data[0].held == 3 ? 42 | 7
}
`).Check().Get()
			if err == nil {
				t.Fatalf("an effect that names %s, which the program does not declare, is accepted", name)
			}
			if want := "]: 5:"; !strings.Contains(err.Error(), "undefined variable: "+name) || !strings.Contains(err.Error(), want) {
				t.Errorf("the effect is refused, and not as an undefined %s at its line:\n%s", name, firstLines(err.Error(), 4))
			}
			if strings.Contains(err.Error(), "0gen_") {
				t.Errorf("the refusal shows the compiler's spelling:\n%s", firstLines(err.Error(), 4))
			}
		})
	}
}

// A binder that a clause of the program declares keeps its spelling. A
// guard, an effect and an initial value of a protocol are spliced into the
// projections, and a clause may bind a name of its own: the arm of a
// match, a local of an effect's block. The compiler did not write the
// identifier that declares such a binder, so the binder is the program's
// (compiler/own_binders.go). Taken for one of the compiler's, because it
// stands in a function the compiler made, it was respelled while the
// identifiers that read it were not: each of these programs, accepted
// before the binders had their spelling, was refused for an undefined
// name.
//
// Each row is held under a name of its own and under every name that the
// projections of the row have for a binder of theirs, so that the
// clause's binder and the compiler's are apart whatever the clause calls
// its own.
//
// And each is held beside a global of the program under the binder's
// name. An arm may bind a name that a global has, as a function declared
// in a body may take one, and the clause reads what it binds; a local of
// an effect and a parameter may not be declared under one (OAK-T1003, at
// the clause). Respelled, the binder met nothing and the identifiers of
// the clause read the global: main gave 1 and 7 for 42, and the local
// that the language refuses was accepted.
func TestABinderOfAProgramsClauseKeepsItsSpelling(t *testing.T) {
	program := func(initial, clause, rest string) string {
		return `Pick: type = Got: u32 | Gone
pick: (n: u32): Pick = n < 10 ? .Got(n) | .Gone
Gate: protocol = {
  data { held: u32 }
  init { held: ` + initial + ` }
  initial Idle
  set(to: u32): Idle -> Idle ` + clause + `
}
main: (): i32 {
  store: [1]GateData
  data: [*]GateData = span(&store)
  data[0] = gate_initial_data()
  ` + rest + `
}
`
	}
	const (
		place = ownBinderPlace
		// The step is tried with 3, which the guard of the first row
		// asks for, and the record then holds what the effect wrote.
		step = `s: GateState = gate_initial()
  w: u32 = 3
  !gate_legal(s, data[0], .Set(w)) ? { return 1 }
  s = gate_next(s, data, .Set(w))
  data[0].held == 3 ? 42 | 7`
		clauseLine = 7
	)
	for _, row := range []struct {
		name, text string
		// refused says that the language refuses the row beside a global
		// under the binder's name.
		refused bool
		// shows is a binder of the clause that the functions generated
		// for the row declare under the program's spelling: the binder of
		// the row, or one beside it.
		shows string
	}{
		{"the binder of an arm in a guard", program("7", "when (pick(to) ? | .Got("+place+") => "+place+" == 3 | .Gone => false) then { data.held = to }", step), false, ownBinderOwnName(0)},
		{"the binder of an arm in an effect", program("7", "then { data.held = (pick(to) ? | .Got("+place+") => "+place+" | .Gone => 0) }", step), false, ownBinderOwnName(0)},
		{"a local of an effect", program("7", "then { "+place+": u32 = to + 1; data.held = "+place+" - 1 }", step), true, ownBinderOwnName(0)},
		{"the binder of an arm in an initial value", program("(pick(7) ? | .Got("+place+") => "+place+" | .Gone => 0)", "then { data.held = to }", "data[0].held == 7 ? 42 | 1"), false, ownBinderOwnName(0)},
		{"a function declared in an effect", program("7", "then { "+place+": (x: u32): u32 = x + 1; data.held = "+place+"(to) - 1 }", step), false, "x"},
		{"a parameter of a function declared in an effect", program("7", "then { f: ("+place+": u32): u32 = "+place+" + 1; data.held = f(to) - 1 }", step), true, ownBinderOwnName(0)},
	} {
		t.Run(row.name, func(t *testing.T) {
			twin := strings.ReplaceAll(row.text, place, ownBinderOwnName(0))
			model, err := New().WithSource("row.oak", twin).Check().Get()
			if err != nil {
				t.Fatalf("a clause that binds a name of its own is refused:\n%s", firstLines(err.Error(), 6))
			}
			if got := mainWithin(model, 30*time.Second); got != "42" {
				t.Fatalf("main gives %s, want 42", got)
			}
			// The row shows something only while the clause's binder stands
			// in a function a generator made, beside binders of the
			// compiler's.
			own, plain := generatedBinders(model.Tree.Root, twin)
			if _, spliced := plain[row.shows]; !spliced {
				t.Errorf("no generated function of the row declares the clause's binder %s (the binders spelled as a program spells them: %v): the row no longer shows a clause that binds a name", row.shows, plain)
			}
			if len(own) == 0 {
				t.Errorf("the projections of the row declare no binder of the compiler's")
			}
			for _, name := range own {
				t.Run("under "+name, func(t *testing.T) { isTheTwins(t, row.text, name) })
			}

			t.Run("beside a global under its name", func(t *testing.T) {
				beside := ownBinderOwnName(0) + ": u32 = 9\n" + twin
				model, err := New().WithSource("row.oak", beside).Check().Get()
				if !row.refused {
					if err != nil {
						t.Fatalf("refused, where the binder may take a name that a global has:\n%s", firstLines(err.Error(), 6))
					}
					if got := mainWithin(model, 30*time.Second); got != "42" {
						t.Errorf("main gives %s, and 42 without the global: the clause does not read what it binds", got)
					}
					return
				}
				if err == nil {
					t.Fatalf("accepted (main gives %s), where the binder may not be declared under the name of a global", mainWithin(model, 30*time.Second))
				}
				if want := fmt.Sprintf("]: %d:", clauseLine+1); !strings.Contains(err.Error(), "OAK-T1003") || !strings.Contains(err.Error(), ownBinderOwnName(0)) || !strings.Contains(err.Error(), "already declared") || !strings.Contains(err.Error(), want) {
					t.Errorf("refused, and not as a second declaration of the name at the clause (line %d):\n%s", clauseLine+1, firstLines(err.Error(), 4))
				}
				if strings.Contains(err.Error(), "0gen_") {
					t.Errorf("the refusal shows the compiler's spelling:\n%s", firstLines(err.Error(), 4))
				}
			})
		})
	}
}

// The element of a quantifier's predicate form is the program's, under
// the name the program gave it, whatever the helper of the form calls its
// own locals. The helper is text the compiler writes and parses, and the
// text bound the element by the program's name beside the helper's index
// and accumulator: `count(data.peers, i, i.acked)` was refused for a second
// declaration of `i` at a place of the helper's text ("5:5", no file),
// before the binders had their spelling and with it, since the element's
// name was kept wherever the text held it. The text now binds the element
// under a name of the compiler's, and the program's name is written on
// the declaration after the helper's locals have their spelling
// (compiler/protocols.go, quantifierHelpers).
//
// Each name that the functions generated for the row declare is a row. A
// binder `state` or `step` is the language's to refuse (OAK-M0301,
// docs/spec/112-protocols.md section 1), and stays refused there.
func TestTheElementOfAQuantifierFormIsTheProgramsName(t *testing.T) {
	const text = `Peer: type = struct { acked: Bool, view: u8 }
Quorum: protocol = {
  data { peers: [3]Peer, view: u32, committed: Bool }
  init { peers: [3]Peer{ Peer { acked: false, view: u8(0) }, Peer { acked: false, view: u8(0) }, Peer { acked: false, view: u8(0) } }, view: u32(1), committed: false }
  initial Open
  ack(who: u8): Open -> Open when u32(who) < u32(3) then { data.peers[u32(who)].acked = true; data.peers[u32(who)].view = u8(1) }
  commit: Open -> Done when count(data.peers, ` + ownBinderPlace + `, ` + ownBinderPlace + `.acked && u32(` + ownBinderPlace + `.view) == data.view) >= u32(2) && !any(data.peers, ` + ownBinderPlace + `, ` + ownBinderPlace + `.acked && u32(` + ownBinderPlace + `.view) > data.view) && all(data.peers, ` + ownBinderPlace + `, u32(` + ownBinderPlace + `.view) <= data.view) then { data.committed = true }
}
is_done: (s: QuorumState): Bool = s ? | .Done => true | _ => false
main: (): i32 {
  store: [1]QuorumData
  data: [*]QuorumData = span(&store)
  data[0] = quorum_initial_data()
  s: QuorumState = quorum_initial()
  quorum_legal(s, data[0], .Commit) ? { return 1 }
  s = quorum_next(s, data, .Ack(u8(0)))
  quorum_legal(s, data[0], .Commit) ? { return 2 }
  s = quorum_next(s, data, .Ack(u8(2)))
  !quorum_legal(s, data[0], .Commit) ? { return 3 }
  s = quorum_next(s, data, .Commit)
  is_done(s) && data[0].committed ? 42 | 1
}
`
	twin := strings.ReplaceAll(text, ownBinderPlace, ownBinderOwnName(0))
	model, err := New().WithSource("row.oak", twin).Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	own, plain := generatedBinders(model.Tree.Root, twin)
	if helper, bound := plain[ownBinderOwnName(0)]; !bound || !strings.Contains(helper, "_count_") && !strings.Contains(helper, "_any_") && !strings.Contains(helper, "_all_") {
		t.Errorf("no helper of a quantifier form declares the element under the program's name (the binders spelled as a program spells them: %v)", plain)
	}
	// The three forms of the row declare an index and each its own
	// accumulator: the names the element could have met.
	for _, name := range []string{"i", "n", "ok", "found"} {
		found := false
		for _, declared := range own {
			found = found || declared == name
		}
		if !found {
			t.Errorf("the helpers of the row declare no binder %s (they and the projections declare %v): the row no longer shows the element beside it", name, own)
		}
	}
	reserved := map[string]bool{"state": true, "step": true}
	for _, name := range own {
		t.Run(name, func(t *testing.T) {
			if !reserved[name] {
				isTheTwins(t, text, name)
				return
			}
			_, err := New().WithSource("row.oak", strings.ReplaceAll(text, ownBinderPlace, name)).Check().Get()
			if err == nil {
				t.Fatalf("an element named %s is accepted, where the language reserves the name", name)
			}
			if !strings.Contains(err.Error(), "OAK-M0301") || strings.Contains(err.Error(), "0gen_") {
				t.Errorf("an element named %s is refused, and not by the rule of the form (OAK-M0301):\n%s", name, firstLines(err.Error(), 4))
			}
		})
	}
}

// `data` in a clause is the record where it names the record. The
// projections work on a copy of the record, and a guard and an effect are
// made to mean the copy (compiler/own_binders.go, recordAs). A field
// `data` of another record, after a dot, is a label, and an arm of the
// clause may bind `data` for its own body: neither names the record. With
// every identifier of the clause that is spelled `data` rewritten, `cmd.data`
// was `cmd.oak_record`, and a program whose payload is a record with a
// field `data` was refused, "field oak_record not found in record type
// Cmd", before the binders had their spelling and with it.
func TestAClausesDataIsTheRecordWhereItNamesIt(t *testing.T) {
	program := func(clause, step string) string {
		return `Pick: type = Got: u32 | Gone
pick: (n: u32): Pick = n < 10 ? .Got(n) | .Gone
Cmd: type = struct { data: u32, other: u32 }
Gate: protocol = {
  data { held: u32 }
  init { held: 7 }
  initial Idle
  ` + clause + `
}
main: (): i32 {
  store: [1]GateData
  data: [*]GateData = span(&store)
  data[0] = gate_initial_data()
  s: GateState = gate_initial()
  !gate_legal(s, data[0], ` + step + `) ? { return 1 }
  s = gate_next(s, data, ` + step + `)
  data[0].held == 3 ? 42 | 7
}
`
	}
	const (
		put = ".Put(Cmd { data: 3, other: 0 })"
		set = ".Set(3)"
	)
	for _, row := range []struct{ name, text string }{
		{"a field of the payload's record in an effect", program("put(cmd: Cmd): Idle -> Idle then { data.held = cmd.data }", put)},
		{"a field of the payload's record in a guard", program("put(cmd: Cmd): Idle -> Idle when cmd.data == 3 && data.held == 7 then { data.held = cmd.other + 3 }", put)},
		{"a field of a record the effect makes", program("set(to: u32): Idle -> Idle then { data.held = Cmd { data: to, other: 0 }.data }", set)},
		{"an arm of a guard that binds it", program("set(to: u32): Idle -> Idle when (pick(to) ? | .Got(data) => data == 3 | .Gone => false) then { data.held = to }", set)},
		{"an arm of an effect that binds it", program("set(to: u32): Idle -> Idle then { data.held = (pick(to) ? | .Got(data) => data | .Gone => 0) }", set)},
	} {
		t.Run(row.name, func(t *testing.T) {
			model, err := New().WithSource("row.oak", row.text).Check().Get()
			if err != nil {
				t.Fatalf("refused:\n%s", firstLines(err.Error(), 6))
			}
			if got := mainWithin(model, 30*time.Second); got != "42" {
				t.Errorf("main gives %s in the interpreter, want 42", got)
			}
			if _, err := New().WithSource("row.oak", row.text).EmitC().Get(); err != nil {
				t.Errorf("no C is emitted: %v", err)
			}
		})
	}
}

// A declaration of the program that generated text names, under the name
// the generator has for a binder of that text. The table's declarations
// are ones nothing reads; these are the type a derive is asked for and
// the type of the commands of a test: the generated text
// writes their names, as the type before the dot of a variant, the type
// of a record it constructs, a type of a parameter. The builder says
// of each such identifier that it names a declaration (synth.name), and
// it is not respelled with a binder, though it stands in the binder's
// scope and is spelled like it.
//
// With the builder's identifiers respelled by their spelling alone,
// `field0.Put(field0)` for a command type the program calls `field0` was
// `0gen_field0.Put(0gen_field0)`, a method of a `u8` that does not exist,
// and the program was refused in text no reader can open, where before
// the binders had their spelling it was accepted: the checker reads a
// name before a dot as the type a program declares under it.
func TestADeclarationGeneratedTextNamesIsNotTakenForABinder(t *testing.T) {
	for _, row := range []struct {
		name, text string
		// binders are names the generated text of the row is known to
		// declare; the names of the rows are read from the tree.
		binders []string
	}{
		{"a sum type that derive.equal and derive.hash are asked for", ownBinderPlace + `: type = Plain | Tagged: u16
kind_eq: (p: ` + ownBinderPlace + `, q: ` + ownBinderPlace + `): Bool = derive.equal
kind_hash: (p: ` + ownBinderPlace + `): u64 = derive.hash
main: (): i32 = kind_eq(` + ownBinderPlace + `.Tagged(3), ` + ownBinderPlace + `.Tagged(3)) && !kind_eq(` + ownBinderPlace + `.Plain, ` + ownBinderPlace + `.Tagged(1)) && kind_hash(` + ownBinderPlace + `.Plain) != kind_hash(` + ownBinderPlace + `.Tagged(1)) ? 42 | 1
`, []string{"a", "b", "v", "x"}},
		{"a record that three derives are asked for", ownBinderPlace + `: type = struct { left: u32, right: u8, reserved: u8 }
pair_eq: (p: ` + ownBinderPlace + `, q: ` + ownBinderPlace + `): Bool = derive.equal
pair_hash: (p: ` + ownBinderPlace + `): u64 = derive.hash
pair_clean: (p: ` + ownBinderPlace + `): Bool = derive.reserved_zero
main: (): i32 = {
  one := ` + ownBinderPlace + ` { left: 7, right: 1, reserved: 0 }
  two := ` + ownBinderPlace + ` { left: 7, right: 2, reserved: 0 }
  pair_eq(one, one) && !pair_eq(one, two) && pair_hash(one) != pair_hash(two) && pair_clean(one) ? 42 | 1
}
`, []string{"a", "b", "h", "v", "ok"}},
		{"the type of the typed commands of a test", `import(std)
import(testing)
` + ownBinderPlace + `: type = Put: u8 | Wide: u16 | Flag: Bool | Word: u32
cmd_generate: (draws: [*]TestChoices, bytes: []u8): ` + ownBinderPlace + ` = derive.test_generate
cmd_encode: (c: ` + ownBinderPlace + `): TestCommand = derive.test_encode
cmd_decode: (encoded: TestCommand): Option[` + ownBinderPlace + `] = derive.test_decode
put_back: (): u32 = cmd_decode(cmd_encode(.Put(200))) ? | .Some(c) => (c ? | .Put(n) => u32_trunc_u64(u64(n)) | _ => 1000) | .None => 2000
wide_back: (): u32 = cmd_decode(cmd_encode(.Wide(300))) ? | .Some(c) => (c ? | .Wide(n) => u32_trunc_u64(u64(n)) | _ => 1000) | .None => 2000
main: (): i32 = put_back() == 200 && wide_back() == 300 ? 42 | 7
`, []string{"field0", "variant"}},
		// The record a command carries: the generated text writes its name
		// as the type of a record literal.
		{"the record a typed command carries", `import(std)
import(testing)
` + ownBinderPlace + `: type = struct { task: u8, ticks: u8 }
Cmd: type = Admit: u8 | Sleep: ` + ownBinderPlace + ` | Tick
cmd_generate: (draws: [*]TestChoices, bytes: []u8): Cmd = derive.test_generate
cmd_encode: (c: Cmd): TestCommand = derive.test_encode
cmd_decode: (encoded: TestCommand): Option[Cmd] = derive.test_decode
slept: (): u32 = cmd_decode(cmd_encode(.Sleep(` + ownBinderPlace + ` { task: 3, ticks: 9 }))) ? | .Some(c) => (c ? | .Sleep(s) => u32_trunc_u64(u64(s.task)) * 10 + u32_trunc_u64(u64(s.ticks)) | _ => 1000) | .None => 2000
main: (): i32 = slept() == 39 ? 42 | 7
`, []string{"field0", "field1", "variant"}},
		// The refinement a command carries: the generated text writes its
		// name as the callee of the construction.
		{"the refinement a typed command carries", `import(std)
import(testing)
` + ownBinderPlace + `: type = u8 where value < u8(100)
Cmd: type = Put: ` + ownBinderPlace + ` | Tick
cmd_generate: (draws: [*]TestChoices, bytes: []u8): Cmd = derive.test_generate
cmd_encode: (c: Cmd): TestCommand = derive.test_encode
cmd_decode: (encoded: TestCommand): Option[Cmd] = derive.test_decode
put_back: (): u32 = cmd_decode(cmd_encode(.Put(` + ownBinderPlace + `(42)))) ? | .Some(c) => (c ? | .Put(n) => u32_trunc_u64(u64(n)) | _ => 1000) | .None => 2000
main: (): i32 = put_back() == 42 ? 42 | 7
`, []string{"field0", "variant"}},
	} {
		t.Run(row.name, func(t *testing.T) {
			text := strings.ReplaceAll(row.text, ownBinderPlace, ownBinderOwnName(0))
			model, err := New().WithSource("row.oak", text).Check().Get()
			if err != nil {
				t.Fatalf("the twin is refused: %v", err)
			}
			own, _ := generatedBinders(model.Tree.Root, text)
			for _, binder := range row.binders {
				found := false
				for _, name := range own {
					found = found || name == binder
				}
				if !found {
					t.Errorf("the generated text of the row declares no binder %s (it declares %v): the row no longer shows a declaration beside one", binder, own)
				}
			}
			names := own
			if strings.Contains(row.text, "import(") {
				// A type of the program under a name that the library's
				// own text uses is refused in that text (library request
				// D94): the rows of a program that imports are the names
				// stated, which the library does not use so.
				names = row.binders
			}
			rows := 0
			for _, name := range names {
				if holdsWord(row.text, name) {
					continue
				}
				rows++
				t.Run(name, func(t *testing.T) {
					if strings.Contains(row.text, "import(") {
						// The C names an instance of a library type by
						// its argument, `Option_field0`, and emits such
						// types in the order of their names: the texts
						// of the row and of its twin are no longer token
						// for token one text. The values are held.
						isTheTwinsByValue(t, row.text, name)
						return
					}
					isTheTwins(t, row.text, name)
				})
			}
			if rows < len(row.binders) {
				t.Errorf("the row has %d names to try, fewer than the %d it is known to declare", rows, len(row.binders))
			}
		})
	}
}

// The names the host form of a kernel declares (hostform): the lane
// counter, the per-lane copy of a local that lives across a barrier, and
// the per-lane temporary of a shuffle. A local of the kernel under one of
// the spellings they had is a local like any other. Before, the kernel
// with a private `v` and an array `oak_priv_v` stored its values into the
// array of the program and main gave 1; with a scalar under that name the
// C did not compile; a local `oak_lane` was the one the lane loop stepped,
// and the program did not end; a threadgroup array under any of the three
// was declared twice in the C.
func TestTheHostFormsNamesAreNoNamesOfAKernel(t *testing.T) {
	arena := strings.TrimPrefix(kernelArenaProgram, "package main\n\n")
	simd := strings.TrimPrefix(kernelSimdProgram, "package main\n\n")
	edit := func(text string, pairs ...string) string {
		for i := 0; i+1 < len(pairs); i += 2 {
			if strings.Count(text, pairs[i]) != 1 {
				t.Fatalf("the kernel no longer holds %q once", pairs[i])
			}
			text = strings.Replace(text, pairs[i], pairs[i+1], 1)
		}
		return text
	}
	const afterTile = "  tile: [4]f32 (threadgroup)\n"
	const firstOfSimd = "  i: u32 = gid * 8 + lane(8)\n"
	for _, row := range []struct{ name, was, text string }{
		{"an array under the name of a private copy", "oak_priv_v", edit(arena,
			afterTile, afterTile+"  "+ownBinderPlace+": [4]f32 = [0.0, 0.0, 0.0, 0.0]\n",
			"    v = x[i] * 10.0\n", "    v = x[i] * 10.0 + "+ownBinderPlace+"[0]\n")},
		{"a scalar under the name of a private copy", "oak_priv_v", edit(arena,
			afterTile, afterTile+"  "+ownBinderPlace+": f32 = 2.0\n",
			"    v = x[i] * 10.0\n", "    v = x[i] * 10.0 * ("+ownBinderPlace+" - 1.0)\n")},
		{"a threadgroup array under the name of a private copy", "oak_priv_v", edit(arena,
			afterTile, afterTile+"  "+ownBinderPlace+": [4]f32 (threadgroup)\n")},
		{"a local under the name of the lane counter", "oak_lane", edit(arena,
			afterTile, afterTile+"  "+ownBinderPlace+": u32 = 0\n",
			"    v = x[i] * 10.0\n", "    v = x[i] * 10.0 * ("+ownBinderPlace+" == 0 ? 1.0 | 2.0)\n")},
		{"a threadgroup array under the name of the lane counter", "oak_lane", edit(arena,
			afterTile, afterTile+"  "+ownBinderPlace+": [4]u32 (threadgroup)\n")},
		{"an array under the name of a shuffle's temporary", "oak_sh1", edit(simd,
			firstOfSimd, "  "+ownBinderPlace+": [8]f32 = [0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0]\n"+firstOfSimd,
			"{ v = x[i] }", "{ v = x[i] + "+ownBinderPlace+"[0] }")},
		{"a threadgroup array under the name of a shuffle's temporary", "oak_sh1", edit(simd,
			firstOfSimd, "  "+ownBinderPlace+": [8]f32 (threadgroup)\n"+firstOfSimd)},
	} {
		t.Run(row.name, func(t *testing.T) {
			isTheTwins(t, row.text, row.was)
		})
	}
}

// The binder of the propagation form keeps the spelling it has,
// `oak_try_<role>_<n>` (compiler/try.go, tryName), which a program can
// write. It stays because two extractions of the library that are checked
// in hold it, spec/lean/Oak/Stdlib/EncodingExtracted.lean and
// NetExtracted.lean (TestLeanStdlibExtract, TestLeanNetTextExtract), and
// their custody pins hold the files: another spelling is another text of
// both. What makes that safe is held here: the binder is an arm's, it is
// read only by the arm that declares it, and a local, a parameter, a
// function and a global of the program under each name the form binds in
// the function are the program's own. The names are read from the lowered
// program, so the rows follow the form's numbering.
func TestTheBinderOfThePropagationFormKeepsItsSpelling(t *testing.T) {
	const head = `Fault: type = | Bad
Result: type[T, E] = | Ok: T | Err: E
step: (n: u32): Result[u32, Fault] = n > u32(0) ? .Ok(n - u32(1)) | .Err(.Bad)
`
	const main = `main: (): i32 = twice(u32(5)) ? | .Ok(v) => { v == u32(3) ? 42 | 2 } | .Err(_) => 9
`
	ways := []struct{ name, text string }{
		{"a local", head + `twice: (n: u32): Result[u32, Fault] {
  ` + ownBinderPlace + `: u32 = u32(0)
  a: u32 = try step(n)
  try step(a + ` + ownBinderPlace + `)
}
` + main},
		{"a parameter", head + `twice_from: (` + ownBinderPlace + `: u32, n: u32): Result[u32, Fault] {
  a: u32 = try step(n)
  try step(a + ` + ownBinderPlace + `)
}
twice: (n: u32): Result[u32, Fault] = twice_from(u32(0), n)
` + main},
		{"a function", head + ownBinderPlace + `: (): u32 = u32(0)
twice: (n: u32): Result[u32, Fault] {
  a: u32 = try step(n)
  try step(a + ` + ownBinderPlace + `())
}
` + main},
		{"a global", head + ownBinderPlace + `: u32 = u32(0)
twice: (n: u32): Result[u32, Fault] {
  a: u32 = try step(n)
  try step(a + ` + ownBinderPlace + `)
}
` + main},
	}
	for _, way := range ways {
		// The names the form binds in this program.
		model, err := New().WithSource("row.oak", strings.ReplaceAll(way.text, ownBinderPlace, ownBinderOwnName(0))).Check().Get()
		if err != nil {
			t.Fatalf("%s: %v", way.name, err)
		}
		bound := map[string]bool{}
		var names []string
		roles := map[string]bool{}
		for _, found := range tryBinderSpelled.FindAllStringSubmatch(model.Tree.Root.String(), -1) {
			if !bound[found[0]] {
				bound[found[0]] = true
				names = append(names, found[0])
				roles[found[1]] = true
			}
		}
		if !roles["ok"] || !roles["err"] {
			t.Fatalf("%s: the lowered program binds %v: the propagation form no longer binds a name of each role there, and this test holds rows of nothing", way.name, names)
		}
		for _, name := range names {
			t.Run(way.name+" under "+name, func(t *testing.T) {
				if way.name == "a function" {
					// One value, and a C that differs in one marker: the
					// emitter does not force a function inline whose name
					// some body reads as a value, and it tells that by the
					// spelling (codegen, functionValueUses). An arm of the
					// form reads its binder, `.Err(name) => .Err(name)`.
					isTheTwinsByValue(t, way.text, name)
					return
				}
				isTheTwins(t, way.text, name)
			})
		}
	}
}

var tryBinderSpelled = regexp.MustCompile(`oak_try_(ok|err)_[0-9]+`)

// The names of the helpers a generator declares (`__derive_hash_T`,
// `__oak_json_read_T`) keep their spelling too. OAK-M0108 refuses a
// declaration of the program whose name holds `__`, but it is not applied
// to the name of a variant or of a method, so a program can declare
// those. Neither can meet the generated call of a helper: a variant is
// reached through its type or a pattern, a method through a receiver, and
// the call names a function of the package.
func TestAHelpersNameIsNotMetByAVariantOrAMethod(t *testing.T) {
	const rest = `point_hash: (v: Point): u64 = derive.hash
main: (): i32 {
  a := Point { x: 7, y: 1 }
  b := Point { x: 7, y: 1 }
  c := Point { x: 7, y: 2 }
  k: Kind = .Plain
  ok: Bool = k ? | .Plain => true | _ => false
  ok && point_hash(a) == point_hash(b) && point_hash(a) != point_hash(c) ? 42 | 7
}
`
	for _, row := range []struct{ name, text string }{
		{"a variant", "Kind: type = | Plain | " + ownBinderPlace + ": u16\nPoint: type = struct { x: u32, y: u16 }\n" + rest},
		{"a method", "Kind: type = | Plain | Tagged: u16\nPoint: type = struct { x: u32, y: u16 }\nfn (p: Point) " + ownBinderPlace + "(): u64 = u64(7)\n" + rest},
	} {
		t.Run(row.name, func(t *testing.T) {
			isTheTwins(t, row.text, "__derive_hash_Point")
			model, err := New().WithSource("row.oak", strings.ReplaceAll(row.text, ownBinderPlace, ownBinderOwnName(0))).Check().Get()
			if err != nil {
				t.Fatal(err)
			}
			if !strings.Contains(model.Tree.Root.String(), "__derive_hash_Point") {
				t.Error("the checked program holds no helper __derive_hash_Point: the derive names its helper another way, and this test holds rows of nothing")
			}
		})
	}
}

// The rule at the builder, with no generator around it: a function the
// builder makes declares a local `oak_done` and a parameter `state`, and
// reads both; the program's expression `oak_done && state`, parsed from
// its text and spliced in, names neither. The builder's identifiers
// follow their binders to the compiler's spelling and the program's keep
// theirs, whether or not the builder was given a record of what it
// generates: it tells its own identifiers by the mark on the token.
func TestTheBuilderRespellsItsOwnIdentifiersOnly(t *testing.T) {
	for _, recorded := range []bool{true, false} {
		var generated *token.Generated
		if recorded {
			generated = &token.Generated{What: "a row of this test"}
		}
		s := newSynth("row", generated)
		program := parser.New(layout.New(scanner.New("oak_done && state"))).ParseProgram()
		spliced, isExpression := program.Statements[0].(*ast.ExpressionStatement)
		if len(program.Statements) != 1 || !isExpression {
			t.Fatal("the program's expression does not parse to one expression")
		}
		fn := s.fn("row_next", []*ast.FunctionParameter{s.param("state", s.id("Bool")), s.programParam("data", s.id("Bool"))}, s.id("Bool"),
			s.decl("oak_done", s.id("Bool"), s.id("state")),
			s.expr(s.and(s.id("oak_done"), s.id("data"), cloneExpression(spliced.Expression))))
		printed := fn.String()
		local, parameter := ast.CompilerBinder(ast.BinderOfGeneratedText, "oak_done"), ast.CompilerBinder(ast.BinderOfGeneratedText, "state")
		for _, want := range []string{
			parameter + ": Bool",            // the parameter the builder made up
			"data: Bool",                    // the one it made under the language's name
			local + ": Bool = " + parameter, // its local, reading its parameter
			"(" + local + " && data)",       // its own reads follow their binders
			"(oak_done && state)",           // the program's do not
		} {
			if !strings.Contains(printed, want) {
				t.Errorf("recorded %v: the function lacks %q:\n%s", recorded, want, printed)
			}
		}
	}
}
