package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// An invariant of a package's protocol stays an invariant (library
// request D89).
//
// A theorem over a protocol's state and data is an invariant: the prover
// decides it at the initial state and across every legal step from a
// state where it holds, and not over every value of the two types
// (docs/spec/112-protocols.md section 4). The prover finds such a theorem
// by the name of its first parameter's type, the protocol's and `State`,
// and makes the names of the functions it steps with from the protocol's
// name. What a protocol projects is now a member of its package, under
// the package's internal name where the package is not the root: the
// declaration carries the package's name for the protocol, so the type's
// name is still the declaration's and the suffix, and each projected
// function has a second name under which the prover's own spelling finds
// it (compiler.ProtocolPrefix).
//
// The protocol here counts to three and then rests. `bounded` holds in
// every state the machine reaches and in no other: read as a plain
// theorem over every value of the data, it is refuted at n = 4. Its step
// `up` has two guarded lines from one state, whose guards the prover
// shows exclusive, and it states that it ends, which the prover decides
// under the fairness it declares: both are rows the prover makes from the
// declaration, and names what the protocol projects to decide them
// (compiler.ProtocolLivenessName, compiler.ProtocolGuardExclusivity). In
// one file, in a module nested in a file, and in a package behind a
// root, both modes of the prover decide the five rows, the invariant as
// the invariant with the same cases. The liveness row of a package's
// protocol was left open, "the projection … is not loaded", while its
// name was made without the prefix the other readers ask.
func TestAnInvariantOfAPackagesProtocolStaysAnInvariant(t *testing.T) {
	const protocol = `Meter: protocol = {
  data { n: u8 }
  init { n: u8(0) }
  initial Run
  up: Run -> Run when data.n < u8(3) then { data.n = data.n + u8(1) }
  up: Run -> Done when data.n >= u8(3)
  rest: Done -> Done
  fair up
  eventually Done
}
bounded: invariant (s: MeterState, d: MeterData) { d.n <= u8(3) }
`
	indented := "  " + strings.ReplaceAll(strings.TrimSuffix(protocol, "\n"), "\n", "\n  ") + "\n"
	for _, placed := range []struct {
		name, target string
		files        map[string]string
	}{
		{"one file", "main.oak", map[string]string{"main.oak": protocol + "main: (): i32 = 42\n"}},
		{"a nested module", "main.oak", map[string]string{"main.oak": "module m {\n" + indented + "  pub run: (): i32 = 42\n}\nmain: (): i32 = m.run()\n"}},
		{"a package", ".", map[string]string{
			"oak.mod":  "module example.com/held\noak 0.1.0\n",
			"main.oak": "package main\n\nimport(\"example.com/held/m\")\nmain: (): i32 = m.run()\n",
			"m/m.oak":  "package m\n\n" + protocol + "pub run: (): i32 = 42\n",
		}},
	} {
		dir := t.TempDir()
		for name, text := range placed.files {
			path := filepath.Join(dir, filepath.FromSlash(name))
			if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
				t.Fatal(err)
			}
			if err := os.WriteFile(path, []byte(text), 0o644); err != nil {
				t.Fatal(err)
			}
		}
		for _, mode := range [][]string{nil, {"--solver", "go"}} {
			args := append(append([]string{"prove"}, mode...), filepath.Join(dir, placed.target))
			code, text := oak(t, args...)
			for _, row := range []string{
				"bounded: invariant: base all 1 cases, step all 1024 cases",
				"Meter: guards of up from Run: pairwise exclusive (1 pairs)",
				"meter_live1: eventually Done: holds on all 5 reachable states under fair up",
				"oak prove: 5 decided",
			} {
				if !strings.Contains(text, row) {
					t.Errorf("%s, oak %s: no row %q", placed.name, strings.Join(args[:len(args)-1], " "), row)
				}
			}
			if code != 0 || strings.Contains(text, "refuted") || strings.Contains(text, "\nopen ") || strings.HasPrefix(text, "open ") {
				t.Errorf("%s, oak %s: exit %d, want every row decided:\n%s", placed.name, strings.Join(args[:len(args)-1], " "), code, text)
			}
		}
	}
}
