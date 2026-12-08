package prove

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/compiler"
)

// The programs of the readiness review's finding on shared variant names
// (reports/replace-tla-modelcheck.md, finding 1; roadmap item MC-01). The
// interpreter used to give a contextual variant such as `.Open` the first
// sum type a Go map happened to yield, so with two sum types owning the
// name the same file was `decided` on one run and `refuted` on the next.
// The interpreter now takes the type the checker resolved
// (object.Environment.SetCheckedTypes, docs/spec/30-adts-patterns.md
// sections 1a and 2); these tests hold it there. The last two programs,
// and the module of unnamedAcrossPackages, are the constructors the checker
// resolved without a symbol to name the instantiation by
// (typechecker.TypeChecker.VariantNames).
const (
	// One protocol is enough: the step `open` projects ValveStep.Open and
	// the state `Open` projects ValveState.Open. The theorem is false, one
	// `open` reaches Open.
	valveAlone = `
Valve: protocol = {
  data { n: u8 }
  init { n: u8(0) }
  initial Closed
  open: Closed -> Open when data.n < u8(3) then { data.n = data.n + u8(1) }
  close: Open -> Closed
}

never_open: invariant (s: ValveState, d: ValveData) { s != .Open }

main: (): i32 = 0
`

	// Two machines whose control states share names. The theorem is false.
	valveBesideDoor = `
Door: protocol = {
  initial Closed
  open: Closed -> Open
  close: Open -> Closed
}

Valve: protocol = {
  data { n: u8 }
  init { n: u8(0) }
  initial Closed
  open: Closed -> Open when data.n < u8(3) then { data.n = data.n + u8(1) }
  close: Open -> Closed
}

valve_never_open: invariant (s: ValveState, d: ValveData) { !(s == .Open) }

main: (): i32 = 0
`

	// The same two machines with a true invariant and a liveness entry:
	// the valve is open only after at least one `open`.
	valveBesideDoorTrue = `
Door: protocol = {
  initial Closed
  open: Closed -> Open
  close: Open -> Closed
}

Valve: protocol = {
  data { n: u8 }
  init { n: u8(0) }
  initial Closed
  open: Closed -> Open when data.n < u8(3) then { data.n = data.n + u8(1) }
  close: Open -> Closed
  fair open
  eventually Open
}

opened_counts: invariant (s: ValveState, d: ValveData) { s == .Closed || d.n > u8(0) }

main: (): i32 = 0
`

	// Two plain sum types that share both variant names. The theorem is
	// false: a = Busy, b = Busy.
	twoSumTypes = `
A: type = Idle | Busy
B: type = Idle | Busy
both: theorem (a: A, b: B) { !(a == .Busy && b == .Busy) }
main: (): i32 = 0
`

	// The same claim over the states of two protocols.
	twoProtocols = `
A: protocol = {
  initial Idle
  go: Idle -> Busy
  done: Busy -> Idle
}
B: protocol = {
  initial Idle
  go: Idle -> Busy
  done: Busy -> Idle
}
both: theorem (a: AState, b: BState) { !(a == .Busy && b == .Busy) }
main: (): i32 = 0
`

	// A package of two files, each with a protocol whose states are named
	// alike and a false invariant written at the same line and column of
	// its file, so the two `.Open` differ in nothing but the file.
	doorFile = `package main
Door: protocol = {
  initial Closed
  open: Closed -> Open
  close: Open -> Closed
}
door_never_open: invariant (s: DoorState) { s != .Open }
main: (): i32 = 0
`
	lampFile = `package main
Lamp: protocol = {
  initial Closed
  open: Closed -> Open
  close: Open -> Closed
}
lamp_never_open: invariant (s: LampState) { s != .Open }
`

	// A sum type instantiated at an argument that has no name, alone and
	// nested in another, beside a second sum type whose variants are named
	// alike. An array is identified by its spelling and the instantiation
	// has a symbol (typechecker/structural_atoms.go); nothing names an
	// anonymous shape, so the checker gives Opt[{ v: u8 }] no symbol
	// (typechecker.typeAtom). unnamed_is_never_some is false: a = 1 is a
	// Some.
	unnamedInstance = `
Opt[T]: type = Some: T | None
Gate: type = Some | Shut | None

pair: (a: u8): Opt[[2]u8] = a < u8(128) ? .Some([2]u8{ a, a }) | .None

shaped: (a: u8): Opt[{ v: u8 }] = a < u8(128) ? .Some({ v: a }) | .None

held: (o: Opt[{ v: u8 }]): u8 = o ?
  | .Some(shape) => shape.v
  | .None => u8(0)

first: (o: Opt[[2]u8]): u8 = o ?
  | .Some(items) => items[0]
  | .None => u8(0)

deep: (a: u8): Opt[Opt[[2]u8]] = a < u8(100) ? .Some(.Some([2]u8{ a, a })) | (a < u8(200) ? .Some(.None) | .None)

depth: (o: Opt[Opt[[2]u8]]): u8 = o ?
  | .Some(inner) => (inner ? | .Some(items) => u8(2) | .None => u8(1))
  | .None => u8(0)

gate: (n: u8): Gate = n == u8(0) ? .None | (n == u8(1) ? .Shut | .Some)

unnamed_roundtrip: theorem (a: u8) { first(pair(a)) == (a < u8(128) ? a | u8(0)) }
shaped_roundtrip: theorem (a: u8) { held(shaped(a)) == (a < u8(128) ? a | u8(0)) }
unnamed_is_never_some: theorem (a: u8) { first(pair(a)) == u8(0) }
nested_depth: theorem (a: u8) { depth(deep(a)) == (a < u8(100) ? u8(2) | (a < u8(200) ? u8(1) | u8(0))) }
gate_follows: theorem (n: u8) { (gate(n) == Gate.None) == (n == u8(0)) && (gate(n) == Gate.Some) == (n > u8(1)) }

main: (): i32 = 0
`

	// The prelude's Option and Result at such an argument, beside sum
	// types of the file that reuse all four of their variant names. twice
	// and relay propagate with try, which builds the Err and the Ok of
	// the function's own result. result_never_fails is false at a = 0.
	unnamedPreludeInstances = `
import(std)

Lamp: type = Some | None
Reply: type = Ok | Err
Fault: type = Low | High

pair: (a: u8): Option[[2]u8] = a < u8(128) ? .Some([2]u8{ a, a }) | .None

parse: (a: u8): Result[[2]u8, Fault] = a == u8(0) ? .Err(.Low) | .Ok([2]u8{ a, a })

twice: (a: u8): Result[[2]u8, Fault] {
  items: [2]u8 = try parse(a)
  .Ok([2]u8{ items[1], items[0] })
}

relay: (a: u8): Result[[2]u8, Fault] {
  try parse(a)
}

lamp: (on: Bool): Lamp = on ? .Some | .None
reply: (ok: Bool): Reply = ok ? .Ok | .Err

option_first: theorem (a: u8) {
  pair(a) ? | .Some(items) => items[0] == a && a < u8(128) | .None => a >= u8(128)
}
result_first: theorem (a: u8) {
  parse(a) ? | .Ok(items) => items[1] == a && a != u8(0) | .Err(fault) => fault == .Low && a == u8(0)
}
try_first: theorem (a: u8) {
  twice(a) ? | .Ok(items) => items[0] == a && a != u8(0) | .Err(fault) => a == u8(0)
}
relay_first: theorem (a: u8) {
  relay(a) ? | .Ok(items) => items[0] == a && a != u8(0) | .Err(fault) => a == u8(0)
}
result_never_fails: theorem (a: u8) {
  parse(a) ? | .Ok(items) => true | .Err(fault) => false
}
lamp_follows: theorem (on: Bool) { (lamp(on) == Lamp.Some) == on && (reply(on) == Reply.Ok) == on }

main: (): i32 = 0
`
)

// provedRows is what `oak prove --solver go` prints for the file src, one
// row per line of its output: the source is checked and the theorems are
// decided from scratch, with a new checker and a new interpreter
// environment on every call.
func provedRows(t *testing.T, src string) []string {
	t.Helper()
	return rowsOf(t, check(t, src))
}

// provedPackageRows is provedRows for the package directory dir.
func provedPackageRows(t *testing.T, dir string) []string {
	t.Helper()
	model, err := compiler.New().WithSyntaxRewrite(Obligations).WithPackageDir(dir).Check().Get()
	if err != nil {
		t.Fatalf("check failed: %v", err)
	}
	return rowsOf(t, model)
}

func rowsOf(t *testing.T, model *compiler.SemanticModel) []string {
	t.Helper()
	results, err := Theorems(model, 0)
	if err != nil {
		t.Fatalf("prove: %v", err)
	}
	rows := make([]string, len(results))
	for i, r := range results {
		rows[i] = fmt.Sprintf("%-9s %s: %s", r.Status, r.Name, r.Detail)
	}
	return rows
}

// doorAndLampPackage writes the two-file package to a directory of its own.
func doorAndLampPackage(t *testing.T) string {
	t.Helper()
	dir := t.TempDir()
	for name, text := range map[string]string{"door.oak": doorFile, "lamp.oak": lampFile} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	return dir
}

// unnamedAcrossPackages writes a module of two packages to a directory of
// its own. Package shapes declares a generic sum type and builds it at an
// argument that has no name; package main builds the same instantiation
// from outside, beside a sum type of its own with a variant named alike.
// The declaration the checker resolved is then a name of another package.
func unnamedAcrossPackages(t *testing.T) string {
	t.Helper()
	dir := t.TempDir()
	for name, text := range map[string]string{
		"oak.mod": "module example.com/probe\n",
		"shapes/shapes.oak": `package shapes

pub Box[T]: type = Full: T | Hollow
pub Lid: type = Full | Off

pub pack: (a: u8): Box[[2]u8] = a < u8(128) ? .Full([2]u8{ a, a }) | .Hollow
pub first: (b: Box[[2]u8]): u8 = b ?
  | .Full(items) => items[0]
  | .Hollow => u8(0)
`,
		"main.oak": `package main
import("example.com/probe/shapes")

Seal: type = Full | Broken

local: (a: u8): shapes.Box[[2]u8] = a < u8(100) ? .Full([2]u8{ a, a }) | .Hollow
seal: (ok: Bool): Seal = ok ? .Full | .Broken

across: theorem (a: u8) { shapes.first(shapes.pack(a)) == (a < u8(128) ? a | u8(0)) }
here: theorem (a: u8) { shapes.first(local(a)) == (a < u8(100) ? a | u8(0)) }
seals: theorem (ok: Bool) { (seal(ok) == Seal.Full) == ok }

main: (): i32 = 0
`,
	} {
		path := filepath.Join(dir, filepath.FromSlash(name))
		if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	return dir
}

// rowOf finds the row of one theorem.
func rowOf(t *testing.T, rows []string, name string) string {
	t.Helper()
	for _, row := range rows {
		if _, rest, found := strings.Cut(row, " "); found && strings.HasPrefix(strings.TrimLeft(rest, " "), name+": ") {
			return row
		}
	}
	t.Fatalf("no row for %s in:\n%s", name, strings.Join(rows, "\n"))
	return ""
}

// The review's reproductions: each verdict is the true one, and a refuted
// row names the same values it would on any run.
func TestSharedVariantNamesKeepTheirCheckedTypes(t *testing.T) {
	ring, err := os.ReadFile(filepath.Join("..", "golden", "quint", "ewd426.oak"))
	if err != nil {
		t.Fatal(err)
	}
	// The repository's own exposure: RingState and RingDemonState both
	// have a state Running. The planted invariant is false, the ring runs.
	ringNeverRuns := strings.Replace(string(ring), "\nmain: (): i32 = 0\n",
		"\nnever_runs: invariant (s: RingState, d: RingData) { s != .Running }\n\nmain: (): i32 = 0\n", 1)
	if ringNeverRuns == string(ring) {
		t.Fatal("golden/quint/ewd426.oak no longer ends with its main; plant the invariant another way")
	}
	cases := []struct {
		name string
		src  string
		// want maps a theorem to its status and to what its detail says.
		want map[string][]string
	}{
		{"a step and a state of one protocol", valveAlone, map[string][]string{
			"never_open": {"refuted", "invariant fails at the reachable state Open with {n: 1}", "s = ValveState.Closed, d = {n: 0}, step = ValveStep.Open"},
		}},
		{"states of two protocols, false invariant", valveBesideDoor, map[string][]string{
			"valve_never_open": {"refuted", "invariant fails at the reachable state Open with {n: 1}", "s = ValveState.Closed, d = {n: 0}, step = ValveStep.Open"},
		}},
		{"states of two protocols, true invariant", valveBesideDoorTrue, map[string][]string{
			"opened_counts": {"decided", "invariant: "},
			"valve_live1":   {"decided", "eventually Open: holds on all 7 reachable states under fair open"},
		}},
		{"two sum types", twoSumTypes, map[string][]string{
			"both": {"refuted", "counterexample a = A.Busy, b = B.Busy"},
		}},
		{"states of two protocols, plain theorem", twoProtocols, map[string][]string{
			"both": {"refuted", "counterexample a = AState.Busy, b = BState.Busy"},
		}},
		{"golden/quint/ewd426.oak with a false invariant", ringNeverRuns, map[string][]string{
			"never_runs":   {"refuted", "invariant fails at the reachable state Running with "},
			"token_exists": {"decided", "step at the bit level"},
		}},
		// The checker gave these instantiations no symbol, so it recorded
		// no resolution for their constructors, and the interpreter fell
		// back on the variant's name: every theorem that builds one was
		// left open with "cannot infer unique type for variant: .Some".
		// An instantiation at an array has a symbol now, and one at an
		// anonymous shape still has none.
		{"an instantiation without a symbol", unnamedInstance, map[string][]string{
			"unnamed_roundtrip":     {"decided", "all 256 cases"},
			"shaped_roundtrip":      {"decided", "all 256 cases"},
			"unnamed_is_never_some": {"refuted", "counterexample a = 1"},
			"nested_depth":          {"decided", "all 256 cases"},
			"gate_follows":          {"decided", "all 256 cases"},
		}},
		{"the prelude's Option and Result without a symbol", unnamedPreludeInstances, map[string][]string{
			"option_first":       {"decided", "all 256 cases"},
			"result_first":       {"decided", "all 256 cases"},
			"try_first":          {"decided", "all 256 cases"},
			"relay_first":        {"decided", "all 256 cases"},
			"result_never_fails": {"refuted", "counterexample a = 0"},
			"lamp_follows":       {"decided", "all 2 cases"},
		}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			rows := provedRows(t, tc.src)
			for name, want := range tc.want {
				row := rowOf(t, rows, name)
				if !strings.HasPrefix(row, want[0]+" ") {
					t.Errorf("%s: want %s, got:\n  %s", name, want[0], row)
				}
				for _, detail := range want[1:] {
					if !strings.Contains(row, detail) {
						t.Errorf("%s: the row lacks %q:\n  %s", name, detail, row)
					}
				}
			}
		})
	}
	t.Run("states of two protocols in two files of a package", func(t *testing.T) {
		rows := provedPackageRows(t, doorAndLampPackage(t))
		for theorem, machine := range map[string]string{"door_never_open": "Door", "lamp_never_open": "Lamp"} {
			row := rowOf(t, rows, theorem)
			counterexample := fmt.Sprintf("counterexample s = %sState.Closed, step = %sStep.Open", machine, machine)
			if !strings.HasPrefix(row, "refuted ") || !strings.Contains(row, "invariant fails at the reachable state Open") || !strings.Contains(row, counterexample) {
				t.Errorf("%s: want refuted at the reachable state Open, with %q, got:\n  %s", theorem, counterexample, row)
			}
		}
	})
	t.Run("an instantiation without a symbol across packages", func(t *testing.T) {
		rows := provedPackageRows(t, unnamedAcrossPackages(t))
		for theorem, cases := range map[string]string{"across": "all 256 cases", "here": "all 256 cases", "seals": "all 2 cases"} {
			if row := rowOf(t, rows, theorem); !strings.HasPrefix(row, "decided ") || !strings.Contains(row, cases) {
				t.Errorf("%s: want decided, %s, got:\n  %s", theorem, cases, row)
			}
		}
	})
}
