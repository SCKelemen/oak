package prove

import (
	"slices"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
)

// Programs whose rows print records, whose fields come out of a Go map.
const (
	// The valve of the variant tests with a data record of two fields.
	valveWithTwoFields = `
Door: protocol = {
  initial Closed
  open: Closed -> Open
  close: Open -> Closed
}

Valve: protocol = {
  data { opened: u8, armed: Bool }
  init { opened: u8(0), armed: false }
  initial Closed
  open: Closed -> Open when data.opened < u8(3) then { data.opened = data.opened + u8(1) }
  close: Open -> Closed then { data.armed = true }
}

never_armed: theorem (s: ValveState, d: ValveData) { s != .Open || !d.armed }

main: (): i32 = 0
`

	// A plain theorem whose counterexample is a record of three fields.
	recordCounterexample = `
Flags: type = { alpha: Bool, beta: Bool, gamma: Bool }

never_all: theorem (f: Flags) { !(f.alpha && f.beta && f.gamma) }

main: (): i32 = 0
`
)

// The same program gives the same rows on every run: each is checked and
// proved fifty times in this process, every time with a new checker and a
// new interpreter environment, and every run must print what the first
// did. The review counted 11 `decided` and 9 `refuted` in 20 runs of one of
// these files, and a different reachable state named from run to run; the
// two record programs are here because a counterexample's record printed
// its fields in the order of a Go map.
func TestProofRowsAreTheSameOnEveryRun(t *testing.T) {
	file := func(src string) func(*testing.T) []string {
		return func(t *testing.T) []string { return provedRows(t, src) }
	}
	pkg := doorAndLampPackage(t)
	cases := []struct {
		name string
		rows func(*testing.T) []string
	}{
		{"a step and a state of one protocol", file(valveAlone)},
		{"states of two protocols, false invariant", file(valveBesideDoor)},
		{"states of two protocols, true invariant", file(valveBesideDoorTrue)},
		{"two sum types", file(twoSumTypes)},
		{"states of two protocols, plain theorem", file(twoProtocols)},
		{"states of two protocols in two files of a package", func(t *testing.T) []string { return provedPackageRows(t, pkg) }},
		{"a data record of two fields", file(valveWithTwoFields)},
		{"a record counterexample", file(recordCounterexample)},
		{"an instantiation without a symbol", file(unnamedInstance)},
	}
	const runs = 50
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			first := tc.rows(t)
			if len(first) == 0 {
				t.Fatal("no rows")
			}
			for run := 2; run <= runs; run++ {
				if rows := tc.rows(t); !slices.Equal(rows, first) {
					t.Fatalf("run %d of %d differs from the first.\nfirst:\n  %s\nrun %d:\n  %s",
						run, runs, strings.Join(first, "\n  "), run, strings.Join(rows, "\n  "))
				}
			}
		})
	}
	// What the two record programs must print, so that the order pinned is
	// the documented one (name order) and not merely a stable one.
	if row := rowOf(t, provedRows(t, valveWithTwoFields), "never_armed"); !strings.Contains(row, "reachable state Open with {armed: true, opened: 2}") ||
		!strings.Contains(row, "s = ValveState.Closed, d = {armed: true, opened: 0}, step = ValveStep.Open") {
		t.Errorf("never_armed:\n  %s", row)
	}
	if row := rowOf(t, provedRows(t, recordCounterexample), "never_all"); !strings.Contains(row, "counterexample f = {alpha: true, beta: true, gamma: true}") {
		t.Errorf("never_all:\n  %s", row)
	}
}

// Synthesis refuses a protocol whose step has an unguarded alternative, and
// says which. With two such steps the one it named was whichever a Go map
// yielded first; it is the first declared.
func TestSynthesisNamesTheFirstUnguardedStepDeclared(t *testing.T) {
	source := `
Choice: protocol = {
  data { x: u8 }
  init { x: u8(0) }
  initial Running
  tick: Running -> Running when data.x < u8(1)
  tick: Running -> Running
  tock: Running -> Running when data.x < u8(1)
  tock: Running -> Running
}
ordered: theorem (s: ChoiceState, d: ChoiceData) { true }
main: (): i32 = 0
`
	const want = "determinism not established: unguarded alternatives for tick/Running"
	for run := 1; run <= 40; run++ {
		if got := synthesize(t, source, SynthesisOptions{}); got.Status != Open || got.Detail != want {
			t.Fatalf("run %d: %s (%s), want open (%s)", run, got.Status, got.Detail, want)
		}
	}
}

// walkAST visits the entries of a map in key order. A record literal keeps
// its fields in one (ast.RecordLiteral.Fields), and a visitor that keeps
// the first thing it finds would otherwise keep a different one from run
// to run.
func TestWalkASTVisitsMapsInKeyOrder(t *testing.T) {
	literal := &ast.RecordLiteral{Fields: map[string]ast.Expression{}}
	for _, name := range []string{"delta", "alpha", "charlie", "bravo", "echo"} {
		literal.Fields[name] = &ast.Identifier{Value: name}
	}
	want := []string{"alpha", "bravo", "charlie", "delta", "echo"}
	for run := 1; run <= 50; run++ {
		var visited []string
		walkAST(literal, func(n ast.Node) {
			if id, isIdent := n.(*ast.Identifier); isIdent {
				visited = append(visited, id.Value)
			}
		})
		// A node in an interface-typed slot is visited as the interface and
		// again as the pointer it holds.
		if visited = slices.Compact(visited); !slices.Equal(visited, want) {
			t.Fatalf("run %d: visited %v, want %v", run, visited, want)
		}
	}
}

// The row of a theorem Lean checked names the operation whose totality the
// source still owes (CheckProgramWithLean). With a division in one field of
// a record literal and a shift in another, the operation named was the one
// the map of fields yielded first, and then the one in the field whose name
// sorts first; it is the one in the field the source writes first.
func TestTotalityOperationIsTheSameOnEveryRun(t *testing.T) {
	model := check(t, `
Pair: type = { quotient: u8, shifted: u8 }

build: (x: u8, y: u8): Pair = Pair{ shifted: x << y, quotient: x / y }

claim: theorem (x: u8, y: u8) { build(x, y).quotient <= x }

main: (): i32 = 0
`)
	functions, err := proofFunctions(model.Tree.Root)
	if err != nil {
		t.Fatal(err)
	}
	for run := 1; run <= 50; run++ {
		if got := projectionRequiresTotality(functions["claim"], functions, model); got != "a shift count" {
			t.Fatalf("run %d: the operation named is %q, want %q", run, got, "a shift count")
		}
	}
}
