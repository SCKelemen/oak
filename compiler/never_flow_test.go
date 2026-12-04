package compiler

import (
	"errors"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/internal/neverflow"
)

// `never` has no values, and `never <= T` flows in every expected position
// "because no runtime value is produced" (docs/spec/20-types.md sections 2
// and 3). The checker accepts a call of a function that does not return as
// an argument, a field, an element, a payload, a result, an arm, the value
// of a binding; the C backend wrote the expression where the value would
// stand, as a value of a carrier that C converts to a scalar and to
// nothing else, and declared the carrier only in a program one of whose
// functions is spelled `never`. A program `oak vet` accepts stopped in the
// C compiler, or in the code generator on "no statement position"
// (library request D69).
//
// The tests here hold the three lists of internal/neverflow, the programs
// of the tables that found it: what `oak vet` accepts a build emits, with
// the trap and the value the position expects where the value would
// stand (docs/spec/90-backend.md section 5d).

// neverFlowLists are the programs of the three tables, by the table's
// name.
func neverFlowLists() map[string][]neverflow.Program {
	return map[string][]neverflow.Program{"places": neverflow.Places(), "wide": neverflow.Wide(), "passes": neverflow.Passes()}
}

// emitsOrRefuses returns what a build's code generator says of a program
// that the check accepts: nil when it emits C, and the refusal otherwise.
func emitsOrRefuses(comp Compilation) (string, error) {
	return comp.EmitC().Get()
}

// TestWhatVetAcceptsOfAValueOfTypeNeverABuildEmits holds every program of
// the three lists to one verdict: the program `oak vet` accepts is the
// program a build emits C for, and the one it refuses is refused by a
// build in the same words.
func TestWhatVetAcceptsOfAValueOfTypeNeverABuildEmits(t *testing.T) {
	for list, programs := range neverFlowLists() {
		accepted := 0
		for _, p := range programs {
			comp := New().WithSource(p.Name+".oak", p.Source)
			refused := refusedWith(t, comp)
			_, err := emitsOrRefuses(New().WithSource(p.Name+".oak", p.Source))
			if refused == nil {
				accepted++
				if err != nil {
					t.Errorf("%s/%s: `oak vet` accepts the program and a build does not emit it: %v\n%s", list, p.Name, err, p.Source)
				}
				continue
			}
			var coded *DiagnosticError
			if err == nil {
				t.Errorf("%s/%s: `oak vet` refuses the program (%s) and a build emits it", list, p.Name, strings.Join(refused, "; "))
			} else if !errors.As(err, &coded) {
				t.Errorf("%s/%s: `oak vet` refuses the program with a diagnostic and a build stops without one: %v", list, p.Name, err)
			} else if said := saidBy(coded.Diagnostics); strings.Join(said, "\n") != strings.Join(refused, "\n") {
				t.Errorf("%s/%s: `oak vet` and a build refuse the program in other words:\nvet:   %s\nbuild: %s", list, p.Name, strings.Join(refused, "; "), strings.Join(said, "; "))
			}
		}
		t.Logf("%s: %d programs, %d accepted", list, len(programs), accepted)
		if accepted == 0 {
			t.Errorf("%s: no program is accepted", list)
		}
	}
}

// neverZero is the value the emitted C carries for each kind of expected
// type: the zero of the C type, after the trap.
var neverZero = map[string]string{
	"scalar":   "(u32){0}",
	"record":   "(oak_Pair){0}",
	"sum":      "(oak_Opt){0}",
	"array":    "(oak_arr_u32_2){0}",
	"view":     "(oak_view_u32){0}",
	"string":   "(string){0}",
	"function": "(u32 (*)(u32)){0}",
	"float":    "(f32){0}",
	"u128":     "(u128){0}",
	"bool":     "(Bool){0}",
	"refined":  "(oak_Above){0}",
	"instance": "(oak_Got_u32){0}",
}

// neverTrapEmitted is the trap as the emitted C carries it: the trap of
// the language's own checks, with what it stands for.
const neverTrapEmitted = "__builtin_trap() /* unreachable: a value of type never */"

// TestAValueOfTypeNeverIsWrittenWithTheTrapAndTheZeroOfItsPosition holds
// the emitted C of every accepted program of the wide list whose value
// reaches the backend as an expression, a call of a function that does not
// return, a read of a binding of one, a match whose arms call one, to the
// form of docs/spec/90-backend.md section 5d: the expression, the trap,
// and the zero of the type its position expects, for each of the twelve
// kinds of type a position expects.
func TestAValueOfTypeNeverIsWrittenWithTheTrapAndTheZeroOfItsPosition(t *testing.T) {
	held := map[string]int{}
	for _, p := range neverflow.Wide() {
		if p.Producer != "call" && p.Producer != "name" && p.Producer != "match-call" {
			continue
		}
		emitted, err := emitsOrRefuses(New().WithSource(p.Name+".oak", p.Source))
		if err != nil {
			continue // refused, as TestWhatVetAcceptsOfAValueOfTypeNeverABuildEmits holds it
		}
		zero := neverZero[p.Kind]
		if zero == "" {
			t.Fatalf("%s: no zero is listed for the kind %s", p.Name, p.Kind)
		}
		want := neverTrapEmitted + ", " + zero + " )"
		if !strings.Contains(emitted, want) {
			t.Errorf("%s: the emitted C does not hold %q where the value would stand:\n%s", p.Name, want, emittedFunction(t, emitted, "f"))
			continue
		}
		held[p.Kind]++
	}
	var kinds []string
	for kind := range neverZero {
		kinds = append(kinds, kind)
	}
	sort.Strings(kinds)
	for _, kind := range kinds {
		if held[kind] == 0 {
			t.Errorf("no accepted program holds a value of type never where a %s is expected", kind)
		}
	}
	t.Logf("held: %v", held)

	// The record is the checker's and the form the backend's, with every
	// pass between them: each program of the passes list carries the trap
	// where its value would stand. Two rows have no expression of type
	// never left to write as a value: the helper whose body is a match of
	// arms that are all ruled out is expanded into a declaration, whose
	// arms the lowering assigns, and a conditional whose value is
	// discarded is written as statements.
	written := 0
	for _, p := range neverflow.Passes() {
		emitted, err := emitsOrRefuses(New().WithSource(p.Name+".oak", p.Source))
		if err != nil {
			continue
		}
		carries := strings.Contains(emitted, neverTrapEmitted)
		switch p.Place {
		case "inlined-body", "discarded-arm":
			if carries {
				t.Errorf("%s: the emitted C carries the trap, and the row is listed as one that has no value to write", p.Name)
			}
		default:
			if !carries {
				t.Errorf("%s: the emitted C does not carry %q:\n%s", p.Name, neverTrapEmitted, emittedFunction(t, emitted, "f"))
				continue
			}
			written++
		}
	}
	if written == 0 {
		t.Error("no program of the passes list carries the trap")
	}
}

// TestTheCarrierOfAValueOfTypeNeverIsDeclaredWhereTheCNamesIt holds the
// carrier's typedef to the programs whose C names it. It was written by
// the spelling of the package's functions alone: a binding of type never
// in a program that spells `never` nowhere, the binding of a match whose
// arms are all ruled out, stopped the C compiler on `oak_never`.
func TestTheCarrierOfAValueOfTypeNeverIsDeclaredWhereTheCNamesIt(t *testing.T) {
	const typedef = "typedef u8 oak_never; /* uninhabited Oak bottom carrier */\n"
	cases := []struct {
		name, source string
		declared     bool
	}{
		{"a binding of a match whose arms are all ruled out", `Only[T]: type = | A: u32 => Only[u32]
f: (e: Only[Bool], k: u32): u32 {
  x := e ? .A(j) => j + k
  x
}
main: (): i32 = 42
`, true},
		{"a binding whose arm that is ruled out gives a record", `Only[T]: type = | A: u32 => Only[u32]
Pair: type = struct { a: u32, b: u32 }
f: (e: Only[Bool], k: u32): u32 {
  x := (e ? .A(j) => Pair { a: j, b: k })
  k
}
main: (): i32 = 42
`, true},
		{"a function of the package that does not return", `stop: (): never = stop()
f: (k: u32): u32 = k > 100 ? stop() | k
main: (): i32 = i32(u8_trunc_u32(f(42)))
`, true},
		{"a program that holds no value of type never", `f: (k: u32): u32 = k > 100 ? k - 100 | k
main: (): i32 = i32(u8_trunc_u32(f(42)))
`, false},
	}
	for _, c := range cases {
		emitted, err := emitsOrRefuses(New().WithSource("carrier.oak", c.source))
		if err != nil {
			t.Errorf("%s: %v", c.name, err)
			continue
		}
		count := strings.Count(emitted, typedef)
		switch {
		case c.declared && count != 1:
			t.Errorf("%s: the carrier is declared %d times, want once", c.name, count)
		case !c.declared && (count != 0 || strings.Contains(emitted, "oak_never")):
			t.Errorf("%s: the emitted C names the carrier", c.name)
		case c.declared:
			declared := strings.Index(emitted, typedef)
			if first := strings.Index(emitted, "oak_never"); first < declared {
				t.Errorf("%s: the emitted C names the carrier before its typedef", c.name)
			}
			if scalars := strings.Index(emitted, "typedef uint8_t  u8;\n"); scalars < 0 || declared != scalars+len("typedef uint8_t  u8;\n") {
				t.Errorf("%s: the typedef does not stand with the scalars, after u8", c.name)
			}
		}
	}
	// What a ruled-out arm would give a binding of type never is not
	// stored in the carrier: the arm is written for what it does.
	emitted, err := emitsOrRefuses(New().WithSource("carrier.oak", cases[1].source))
	if err != nil {
		t.Fatal(err)
	}
	if f := emittedFunction(t, emitted, "f"); !strings.Contains(f, "(void)( ((oak_Pair){ .a = j, .b = k }) )") || strings.Contains(f, "x = ") || strings.Contains(f, "x     = ") {
		t.Errorf("the record of the arm is stored in the carrier, or is not evaluated:\n%s", f)
	}
}

// TestAPositionThatExpectsUnitHoldsNoValue holds the one position that
// expects `()` and is built: the result of a function. No value stands
// there (docs/spec/90-backend.md section 5b), and the expression is
// written as it is.
func TestAPositionThatExpectsUnitHoldsNoValue(t *testing.T) {
	const source = `stop: (): never = stop()
f: (k: u32): () = stop()
g: (k: u32) {
  k > 100 ? stop() | f(k)
}
main: (): i32 = 42
`
	emitted, err := emitsOrRefuses(New().WithSource("unit.oak", source))
	if err != nil {
		t.Fatal(err)
	}
	if strings.Contains(emitted, "(void){0}") || strings.Contains(emittedFunction(t, emitted, "f"), neverTrapEmitted) {
		t.Errorf("a position that expects () is written a value:\n%s", emittedFunction(t, emitted, "f"))
	}
}

// TestAValueOfTypeNeverOnEveryLane runs a program of each producer, of
// each form a position takes it in and of each pass that moves it through
// the interpreter, the C backend and the native backend: main gives 42 by
// the path that does not reach the value.
func TestAValueOfTypeNeverOnEveryLane(t *testing.T) {
	want := map[string]bool{
		"places/ruled.declaration":             true,
		"places/ruled.argument":                true,
		"wide/call.arm.record":                 true,
		"wide/call.result.sum":                 true,
		"wide/name.payload.array":              true,
		"wide/match-call.argument.record":      true,
		"wide/match-call.store.sum":            true,
		"wide/ruled.field.record":              true,
		"wide/call.arm-result.function":        true,
		"wide/call.argument.view":              true,
		"passes/inlined-argument.record":       true,
		"passes/instance-of-two.record":        true,
		"passes/literal-body.record":           true,
		"passes/ruled-out-arm-argument.record": true,
		"passes/after-try.record":              true,
		"passes/block-arm.record":              true,
		"passes/operator.record":               true,
	}
	for list, programs := range neverFlowLists() {
		for _, p := range programs {
			name := list + "/" + p.Name
			if !want[name] {
				continue
			}
			delete(want, name)
			source := p.Source
			t.Run(name, func(t *testing.T) {
				comp := func() Compilation { return New().WithSource("never.oak", source) }
				checkOnEveryLane(t, "never_"+strings.NewReplacer(".", "_", "-", "_", "/", "_").Replace(name), comp, int64(p.Value), false)
			})
		}
	}
	for name := range want {
		t.Errorf("%s: no such program is generated", name)
	}
}
