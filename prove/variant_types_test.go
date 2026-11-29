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
// sections 1a and 2); these tests hold it there.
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

never_open: theorem (s: ValveState, d: ValveData) { s != .Open }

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

valve_never_open: theorem (s: ValveState, d: ValveData) { !(s == .Open) }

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

opened_counts: theorem (s: ValveState, d: ValveData) { s == .Closed || d.n > u8(0) }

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
door_never_open: theorem (s: DoorState) { s != .Open }
main: (): i32 = 0
`
	lampFile = `package main
Lamp: protocol = {
  initial Closed
  open: Closed -> Open
  close: Open -> Closed
}
lamp_never_open: theorem (s: LampState) { s != .Open }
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
		"\nnever_runs: theorem (s: RingState, d: RingData) { s != .Running }\n\nmain: (): i32 = 0\n", 1)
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
			"token_exists": {"decided", "holds on all 40 reachable states"},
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
}
