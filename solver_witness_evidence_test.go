package main

import (
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/prove"
)

func witnessRows(n int, failing map[int]bool) (string, []prove.Result) {
	var src strings.Builder
	rows := make([]prove.Result, n)
	for i := range rows {
		name := fmt.Sprintf("r%d", i+1)
		fmt.Fprintf(&src, "%s: theorem () = %t\n", name, !failing[i+1])
		rows[i] = prove.Result{Name: name, Status: prove.Decided, Detail: "all 1 cases"}
	}
	src.WriteString("main: (): i32 = 0\n")
	return src.String(), rows
}

// Feed the compiled rung two genuine counterexamples after its 255th row.
// The earlier rung's decisions are deliberately wrong at exactly those rows.
func TestCompiledWitnessEvidenceAcrossBatches(t *testing.T) {
	failures := map[int]bool{256: true, 259: true}
	src, rows := witnessRows(260, failures)
	comp := compiler.New().WithSource("evidence.oak", src)
	if _, err := compiledWitnesses(comp, rows, 16, io.Discard, io.Discard); err != nil {
		t.Fatal(err)
	}
	for i, row := range rows {
		if failures[i+1] {
			if row.Status != prove.Refuted {
				t.Errorf("%s: %+v", row.Name, row)
			}
		} else if row.Status != prove.Decided || strings.Count(row.Detail, "witnessed in the compiled program") != 1 {
			t.Errorf("%s: %+v", row.Name, row)
		}
	}
}

func TestSelfHostedWitnessEvidence(t *testing.T) {
	binary, err := oakSolverBinary()
	if err != nil {
		t.Fatal(err)
	}
	real, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	// A stand-in compiler reads the shell's argv by position, which is
	// build -o BIN --generated --entry NAME SRC (witness_run in
	// prove/solver/witness.oak). The one that rebuilds the driver checks the
	// fourth word first, so a change of the argv fails here and writes nothing.
	for _, scenario := range []struct {
		name     string
		count    int
		compiler string
		exit     int
	}{
		{"multiple failures", 260, `test "$4" = --generated
sed 's/^r256: theorem () = true/r256: theorem () = false/;s/^r259: theorem () = true/r259: theorem () = false/' "$7" > "$7.test.oak"
exec "$(dirname "$0")/real-oak" build -o "$3" --generated --entry "$6" "$7.test.oak"`, 1},
		{"signaled child", 2, `printf '%s\n' '#!/bin/sh' 'kill -TERM $$' > "$3"
chmod +x "$3"`, 2},
		{"unassigned exit code", 2, `printf '%s\n' '#!/bin/sh' 'exit 17' > "$3"
chmod +x "$3"`, 2},
	} {
		t.Run(scenario.name, func(t *testing.T) {
			dir := t.TempDir()
			input := filepath.Join(dir, "original.oak")
			fake := filepath.Join(dir, "compiler")
			src, _ := witnessRows(scenario.count, nil)
			if err := os.WriteFile(input, []byte(src), 0600); err != nil {
				t.Fatal(err)
			}
			if err := os.Symlink(real, filepath.Join(dir, "real-oak")); err != nil {
				t.Fatal(err)
			}
			if err := os.WriteFile(fake, []byte("#!/bin/sh\nset -e\n"+scenario.compiler+"\n"), 0700); err != nil {
				t.Fatal(err)
			}
			cmd := exec.Command(binary)
			cmd.Env = append(os.Environ(), "OAK_SOLVER_MODE=prove", "OAK_PROVE_FILE="+input, "OAK_PROVE_CASES=16", "OAK_PROVE_WITNESS=1", "OAK_PROVE_COMPILER="+fake,
				"OAK_PROVE_WITNESS_SOURCE="+filepath.Join(dir, "witness.oak"), "OAK_PROVE_WITNESS_BINARY="+filepath.Join(dir, "witness"))
			bytes, err := cmd.CombinedOutput()
			exit, ok := err.(*exec.ExitError)
			out := string(bytes)
			if !ok || exit.ExitCode() != scenario.exit {
				t.Fatalf("status %v, want %d:\n%s", err, scenario.exit, out)
			}
			count := strings.Count(out, "witnessed in the compiled program")
			if scenario.exit == 1 {
				if count != 258 || !strings.Contains(out, "refuted   r256:") || !strings.Contains(out, "refuted   r259:") {
					t.Fatalf("witnessed %d:\n%s", count, out)
				}
			} else if count != 0 {
				t.Fatalf("invalid witness attested to %d rows:\n%s", count, out)
			}
		})
	}
}

func TestWitnessDriverUsesSourceParameterNames(t *testing.T) {
	const src = `witness_failing: theorem (flag: Bool) = flag || !flag
other: theorem (witness_k0: Bool) = !witness_k0 || witness_k0
main: (): i32 = 0
`
	path := filepath.Join(t.TempDir(), "names.oak")
	if err := os.WriteFile(path, []byte(src), 0600); err != nil {
		t.Fatal(err)
	}
	for _, solver := range []string{"go", "self"} {
		code, out := oak(t, "prove", "--solver", solver, "--witness", path)
		if code != 0 || strings.Count(out, "witnessed in the compiled program") != 2 {
			t.Errorf("%s exit %d: %s", solver, code, out)
		}
	}
}

func TestWitnessReturnsBeforeLaterTrappingValuation(t *testing.T) {
	const src = `bad: theorem (flag: Bool) = flag ? { assert(false); true } | false
main: (): i32 = 0`
	rows := []prove.Result{{Name: "bad", Status: prove.Decided, Detail: "all 2 cases"}}
	comp := compiler.New().WithSource("short.oak", src)
	if _, err := compiledWitnesses(comp, rows, 2, io.Discard, io.Discard); err != nil {
		t.Fatal(err)
	}
	if rows[0].Status != prove.Refuted {
		t.Fatalf("the first valuation is false: %+v", rows)
	}
}
