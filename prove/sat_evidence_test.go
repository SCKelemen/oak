package prove

import (
	"fmt"
	"math"
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
	"time"

	"github.com/SCKelemen/oak/asm"
)

func TestSATTranscriptRequiresOneCompleteVerdict(t *testing.T) {
	for _, input := range []string{
		"s UNKNOWN 3 40\ns SATISFIABLE\nv 1 0\n",
		"s SATISFIABLE\nv 1 0\ns UNKNOWN 3 40\n",
		"s SATISFIABLE_EXTRA\nv 1 0\n",
		"s SATISFIABLE\ns SATISFIABLE\nv 1 0\n",
		"s UNSATISFIABLE\nv 1 0\n",
		"s SATISFIABLE\n",
		"s SATISFIABLE\nv 1\n",
		"s SATISFIABLE\nv 1 0\nv -1\n",
		"s SATISFIABLE\nv 1 0\n2 0 1 0\n",
	} {
		if outcome, err := ParseSolverOutput(input, true); err == nil || outcome.Unsatisfiable || outcome.Satisfiable {
			t.Errorf("malformed %q returned %+v, %v", input, outcome, err)
		}
	}
	good, err := ParseSolverOutput("c ordinary solver output\n7 1 0 3 0\ns SATISFIABLE\nv 1\nv\t-2 0\n", true)
	if err != nil || !good.Satisfiable || len(good.Model) != 2 || good.Model[0] != 1 || good.Model[1] != -2 {
		t.Fatalf("complete split model: %+v, %v", good, err)
	}
}

func TestSATModelIsOneAssignmentToDeclaredVariables(t *testing.T) {
	formula := "p cnf 2 2\n-1 0\n2 0\n"
	for _, denied := range [][]int{{1, -1, 2}, {-1, 1, 2}, {-1, 2, 3}, {-1, 2, 0}, {-1, 2, math.MinInt}} {
		if holds, err := ModelSatisfies(formula, denied); err == nil || holds {
			t.Errorf("accepted malformed model %v", denied)
		}
	}
	for _, admitted := range [][]int{{-1, 2}, {2}, {-1, 2, 2}} {
		if holds, err := ModelSatisfies(formula, admitted); err != nil || !holds {
			t.Errorf("refused %v: %v %v", admitted, holds, err)
		}
	}
	// Default-false completion remains within the declared domain even when
	// a DIMACS header describes a massive sparse variable space.
	if holds, err := ModelSatisfies("p cnf 2147483647 1\n2147483647 0\n", []int{2147483647}); err != nil || !holds {
		t.Fatal(holds, err)
	}
}

func TestSATSubprocessRequiresMatchingExit(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("POSIX child status")
	}
	dir := t.TempDir()
	formula := asm.CNF{Text: "p cnf 1 1\n-1 0\n"}
	for _, c := range []struct {
		name, body string
		ok         bool
		timeout    time.Duration
	}{
		{"cadical", "printf 's SATISFIABLE\\nv -1 0\\n'\nexit 10", true, 30 * time.Second},
		{"normal", "printf 's SATISFIABLE\\nv -1 0\\n'\nexit 0", true, 30 * time.Second},
		{"other-status", "printf 's SATISFIABLE\\nv -1 0\\n'\nexit 20", false, 30 * time.Second},
		{"failed", "printf 's SATISFIABLE\\nv -1 0\\n'\nexit 42", false, 30 * time.Second},
		{"signal", "printf 's SATISFIABLE\\nv -1 0\\n'\nkill -TERM $$", false, 30 * time.Second},
		{"timeout", "printf 's SATISFIABLE\\nv -1 0\\n'\nexec sleep 4", false, 30 * time.Millisecond},
	} {
		t.Run(c.name, func(t *testing.T) {
			path := filepath.Join(dir, c.name)
			if err := os.WriteFile(path, []byte("#!/bin/sh\n"+c.body+"\n"), 0700); err != nil {
				t.Fatal(err)
			}
			got, err := RunSolver(path, formula, c.timeout)
			if (err == nil) != c.ok || got.Satisfiable != c.ok {
				t.Fatalf("got %+v, %v", got, err)
			}
			if c.name == "timeout" && !strings.Contains(err.Error(), "exceeded") {
				t.Fatal(err)
			}
		})
	}
}

// A real full SAT assignment to a four-literal-clause ring. Input
// construction is outside the timed parsing and model check.
func BenchmarkSATModelEvidence(b *testing.B) {
	const variables = 4096
	var formula strings.Builder
	fmt.Fprintf(&formula, "p cnf %d %d\n", variables, variables)
	model := make([]int, variables)
	for i := range model {
		model[i] = i + 1
		fmt.Fprintf(&formula, "%d -%d %d -%d 0\n", i+1, (i+1)%variables+1, (i+2)%variables+1, (i+3)%variables+1)
	}
	text := formula.String()
	b.ReportAllocs()
	b.ResetTimer()
	for b.Loop() {
		if holds, err := ModelSatisfies(text, model); err != nil || !holds {
			b.Fatal(holds, err)
		}
	}
}
