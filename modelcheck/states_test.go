package modelcheck

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/compiler"
)

// The reduction (states.go) must not change what the exploration reaches.
// For every program below, every assignment of candidate values to its
// result cells is checked for reachability twice: with the state cache
// and with RevisitStates, which runs every execution to its end. The two
// must agree on every outcome, under every pair of bounds tried.

// outcomeProgram is a program whose threads leave their loads' results in
// r, with the values each cell may plausibly hold.
type outcomeProgram struct {
	name       string
	src        string
	threads    []string
	candidates [][]uint32
}

// pollCount counts the polls of a spin-wait in a local: the number of
// polls before the flag is seen depends on how late the writer runs, so
// states that differ only in it must not be taken for one another.
const pollCount = `flag: [1]Atomic[u32]
r: [1]u32

writer: (): () { atomic_store_release(flag[0], u32(1)) }

poller: (): () {
  n: u32 = u32(0)
  while atomic_load_acquire(flag[0]) == u32(0) {
    n = n + u32(1)
  }
  r[0] = n
}

main: (): i32 = 0
`

// counters mixes read-modify-writes, a compare-exchange and plain loads of
// one cell, so that stores are named through modification order.
const counters = `x: [1]Atomic[u32]
r: [3]u32

adder: (): () {
  r[0] = atomic_fetch_add_ORDER(x[0], u32(1))
}

swapper: (): () {
  r[1] = atomic_compare_exchange_ORDER_relaxed(x[0], u32(1), u32(5))
}

reader: (): () {
  a: u32 = atomic_load_relaxed(x[0])
  b: u32 = atomic_load_relaxed(x[0])
  r[2] = a * u32(10) + b
}

main: (): i32 = 0
`

func outcomePrograms() []outcomeProgram {
	var programs []outcomeProgram
	for _, order := range []struct{ store, load, fence string }{
		{"relaxed", "relaxed", ""},
		{"release", "acquire", ""},
		{"seq_cst", "seq_cst", ""},
		{"relaxed", "relaxed", "atomic_fence_seq_cst()"},
	} {
		programs = append(programs, outcomeProgram{
			name:       "store buffering " + order.store + " " + order.fence,
			src:        litmus(storeBuffering, "STORE", order.store, "LOAD", order.load, "FENCE", order.fence),
			threads:    []string{"left", "right"},
			candidates: [][]uint32{{0, 1}, {0, 1}},
		})
		if order.fence != "" {
			continue // the independent-reads shape has no fence to place
		}
		programs = append(programs, outcomeProgram{
			name:       "independent reads " + order.store,
			src:        litmus(independentReads, "STORE", order.store, "LOAD", order.load),
			threads:    []string{"store_x", "store_y", "read_xy", "read_yx"},
			candidates: [][]uint32{{0, 1}, {0, 1}, {0, 1}, {0, 1}},
		})
	}
	for _, order := range []struct{ store, load, wfence, rfence string }{
		{"relaxed", "relaxed", "", ""},
		{"release", "acquire", "", ""},
		{"relaxed", "relaxed", "atomic_fence_release()", "atomic_fence_acquire()"},
	} {
		programs = append(programs, outcomeProgram{
			name:       "message passing " + order.store + " " + order.wfence,
			src:        litmus(messagePassingAtomic, "STORE", order.store, "LOAD", order.load, "WFENCE", order.wfence, "RFENCE", order.rfence),
			threads:    []string{"writer", "reader"},
			candidates: [][]uint32{{0, 1}, {0, 42}},
		})
	}
	programs = append(programs,
		outcomeProgram{name: "coherence", src: coherence, threads: []string{"writer", "reader"}, candidates: [][]uint32{{0, 1, 2}, {0, 1, 2}}},
		outcomeProgram{name: "load buffering", src: loadBuffering, threads: []string{"left", "right"}, candidates: [][]uint32{{0, 1}, {0, 1}}},
		outcomeProgram{name: "poll count", src: pollCount, threads: []string{"writer", "poller"}, candidates: [][]uint32{{0, 1, 2, 3, 4}}},
	)
	for _, order := range []string{"relaxed", "acq_rel", "seq_cst"} {
		programs = append(programs, outcomeProgram{
			name:       "counters " + order,
			src:        strings.ReplaceAll(counters, "ORDER", order),
			threads:    []string{"adder", "swapper", "reader"},
			candidates: [][]uint32{{0, 1, 5}, {0, 1}, {0, 1, 5, 6, 10, 11, 15, 16, 55, 56, 65, 66}},
		})
	}
	return programs
}

// outcomes appends one check per assignment of candidates to r, each
// false exactly at its assignment, and returns the program and the checks'
// names with the assignments they rule out.
func outcomes(p outcomeProgram) (string, []string, []string) {
	var src strings.Builder
	src.WriteString(p.src)
	var names, spelled []string
	assignment := make([]uint32, len(p.candidates))
	var visit func(i int)
	visit = func(i int) {
		if i == len(p.candidates) {
			name := fmt.Sprintf("not_outcome_%d", len(names))
			var terms, values []string
			for j, v := range assignment {
				terms = append(terms, fmt.Sprintf("r[%d] == u32(%d)", j, v))
				values = append(values, fmt.Sprint(v))
			}
			fmt.Fprintf(&src, "%s: (): Bool = !(%s)\n", name, strings.Join(terms, " && "))
			names = append(names, name)
			spelled = append(spelled, "r = ("+strings.Join(values, ", ")+")")
			return
		}
		for _, v := range p.candidates[i] {
			assignment[i] = v
			visit(i + 1)
		}
	}
	visit(0)
	return src.String(), names, spelled
}

func TestReductionReachesEveryOutcome(t *testing.T) {
	bounds := []struct{ preemptions, stale int }{{-1, -1}, {1, 1}, {2, 1}, {2, 2}}
	for _, p := range outcomePrograms() {
		t.Run(p.name, func(t *testing.T) {
			src, checks, spelled := outcomes(p)
			m := model(t, src)
			for _, b := range bounds {
				reachable := 0
				for i, check := range checks {
					var reached [2]bool
					for mode, revisit := range []bool{false, true} {
						report, err := Explore(m, Options{Threads: p.threads, Check: check, PreemptionBound: b.preemptions, StaleReadBound: b.stale, RevisitStates: revisit})
						if err != nil {
							t.Fatalf("explore: %v", err)
						}
						switch {
						case report.Failure != nil && report.Failure.Kind == "check":
							reached[mode] = true
						case report.Failure != nil:
							t.Fatalf("bounds %+v, %s: %v", b, spelled[i], report.Failure)
						case !report.Complete:
							t.Fatalf("bounds %+v, %s: incomplete after %d executions", b, spelled[i], report.Executions)
						}
					}
					if reached[0] != reached[1] {
						t.Errorf("bounds %+v: %s is reached %v with the state cache and %v without it", b, spelled[i], reached[0], reached[1])
					}
					if reached[1] {
						reachable++
					}
				}
				if reachable == 0 {
					t.Errorf("bounds %+v: no outcome reached: the candidates miss every outcome", b)
				}
			}
		})
	}
}

// The reduction prunes: on the standard SPSC ring it runs fewer
// executions than the exploration without it, stops some at explored
// states, and still explores within the bounds completely.
func TestReductionPrunesRevisitedStates(t *testing.T) {
	dir := t.TempDir()
	for name, body := range map[string]string{"oak.mod": "module example.com/rings\noak 0.1.0\n", "main.oak": stdlibRing} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(body), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	m, err := compiler.New().WithPackageDir(dir).SemanticModel().Get()
	if err != nil {
		t.Fatal(err)
	}
	opts := Options{Threads: []string{
		"produce(span(&cursor), span(&storage), u32(3))",
		"consume(span(&cursor), span(&storage), u32(3))",
	}}
	reduced, err := Explore(m, opts)
	if err != nil {
		t.Fatal(err)
	}
	opts.RevisitStates = true
	whole, err := Explore(m, opts)
	if err != nil {
		t.Fatal(err)
	}
	for _, r := range []Report{reduced, whole} {
		if r.Failure != nil || !r.Complete {
			t.Fatalf("%d executions: %+v, complete %v", r.Executions, r.Failure, r.Complete)
		}
	}
	if reduced.Pruned == 0 || reduced.Executions >= whole.Executions || whole.Pruned != 0 {
		t.Errorf("with the state cache %d executions (%d pruned), without it %d (%d pruned)", reduced.Executions, reduced.Pruned, whole.Executions, whole.Pruned)
	}
	t.Logf("with the state cache %d executions (%d pruned), without it %d", reduced.Executions, reduced.Pruned, whole.Executions)
}
