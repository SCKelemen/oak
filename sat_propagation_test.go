package main

import (
	"bytes"
	"fmt"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/target"
)

type watchFixture struct {
	name     string
	clauses  [][]int // signed DIMACS literals; each variable appears once per clause
	batches  [][]int // one partial assignment per propagation, with backtracking between batches
	circular bool
}

// Repeatedly scan every immutable clause. This oracle has no watches, blockers,
// cursor, trail, or clause visitation order in common with the Oak worker.
func scanWatchClauses(clauses [][]int, initial []int) ([9]int, bool) {
	var values [9]int
	for _, lit := range initial {
		values[abs(lit)] = lit
	}
	for {
		changed := false
		for _, clause := range clauses {
			open, count := watchOpen(clause, values)
			if count == 0 {
				return values, true
			}
			if count == 1 {
				values[abs(open)] = open
				changed = true
			}
		}
		if !changed {
			return values, false
		}
	}
}

// A negative count denotes a satisfied clause.
func watchOpen(clause []int, values [9]int) (open, count int) {
	for _, lit := range clause {
		switch values[abs(lit)] {
		case lit:
			return 0, -1
		case 0:
			open, count = lit, count+1
		}
	}
	return open, count
}

func watchFixtures() []watchFixture {
	fixtures := []watchFixture{
		{"unlink-head-and-interior", [][]int{{-2, 8}, {-1, 2}, {3, -1, 5}, {-1, 4}, {-1, 6, 7}}, [][]int{{1, 4}, {}}, false},
		{"true-replacement", [][]int{{-1, 2, 3}}, [][]int{{1, 3}}, false},
		{"conflict-leaves-queue", [][]int{{-1, 2}, {-1, 3}, {-1, 4}}, [][]int{{1, -3, 5}}, false},
	}
	for _, wide := range []bool{false, true} {
		// In the narrow-input policy a learned clause can still be wide.
		fixtures = append(fixtures, watchFixture{fmt.Sprint("cursor-", wide), [][]int{{1, 2, 3, 4, 5}}, [][]int{{-1}, {-3}, {-4, -5}}, wide})
	}
	rng := rand.New(rand.NewSource(81173))
	literals := func(n int) []int {
		vars := rng.Perm(8)[:n]
		for i, v := range vars {
			vars[i] = v + 1
			if rng.Intn(2) == 0 {
				vars[i] = -vars[i]
			}
		}
		return vars
	}
	for i := range 96 {
		f := watchFixture{name: fmt.Sprintf("seed-81173-%d", i), circular: i%2 == 0}
		for range 2 + rng.Intn(11) {
			f.clauses = append(f.clauses, literals(2+rng.Intn(4)))
		}
		for range 3 {
			f.batches = append(f.batches, literals(1+rng.Intn(5)))
		}
		fixtures = append(fixtures, f)
	}
	return fixtures
}

func watchInput(f watchFixture) []byte {
	encode := func(lits []int) []byte {
		out := []byte{byte(len(lits))}
		for _, lit := range lits {
			k := 2 * (abs(lit) - 1)
			if lit > 0 {
				k++
			}
			out = append(out, byte(k))
		}
		return out
	}
	input := []byte{0, byte(len(f.clauses))}
	if f.circular {
		input[0] = 1
	}
	for _, c := range f.clauses {
		input = append(input, encode(c)...)
	}
	input = append(input, byte(len(f.batches)))
	for _, batch := range f.batches {
		input = append(input, encode(batch)...)
	}
	return input
}

func checkWatchOutput(t *testing.T, f watchFixture, output []byte) {
	t.Helper()
	index := 0
	read := func() int {
		t.Helper()
		if index >= len(output) {
			t.Fatal("incomplete propagation output")
		}
		n := int(output[index])
		index++
		return n
	}
	readLiteral := func() int {
		t.Helper()
		k := read()
		if k >= 16 {
			t.Fatalf("invalid encoded literal %d", k)
		}
		if k%2 == 0 {
			return -(k/2 + 1)
		}
		return k/2 + 1
	}
	for step, batch := range f.batches {
		conflict, head, visits, hits, count := read(), read(), read(), read(), read()
		want, wantConflict := scanWatchClauses(f.clauses, batch)
		if (conflict != 255) != wantConflict || (conflict != 255 && conflict >= len(f.clauses)) || head > count || (!wantConflict && head != count) || count < len(batch) || count > 8 {
			t.Fatalf("step %d: conflict %d, head %d/%d; full-scan conflict %t", step, conflict, head, count, wantConflict)
		}
		var actual [9]int
		var trail []int
		for i := range count {
			lit, reason := readLiteral(), read()
			if actual[abs(lit)] != 0 {
				t.Fatalf("step %d: reassigned %d", step, lit)
			}
			if i < len(batch) {
				if lit != batch[i] || reason != 255 {
					t.Fatalf("step %d: changed initial trail", step)
				}
			} else {
				if reason >= len(f.clauses) {
					t.Fatalf("step %d: no reason for %d", step, lit)
				}
				unit, open := watchOpen(f.clauses[reason], actual)
				if open != 1 || unit != lit {
					t.Fatalf("step %d: clause %v does not force %d after %v", step, f.clauses[reason], lit, trail)
				}
			}
			trail = append(trail, lit)
			actual[abs(lit)] = lit
		}
		for v := 1; v <= 8; v++ {
			code := read()
			exp := 0
			if actual[v] < 0 {
				exp = 1
			} else if actual[v] > 0 {
				exp = 2
			}
			if code != exp {
				t.Fatalf("step %d: variable %d has assignment %d, trail gives %d", step, v, code, exp)
			}
		}
		if wantConflict {
			if _, open := watchOpen(f.clauses[conflict], actual); open != 0 {
				t.Fatalf("step %d: clause %v is not false under %v", step, f.clauses[conflict], trail)
			}
		} else if actual != want {
			t.Fatalf("step %d: trail %v disagrees with full scan %v", step, trail, want)
		}
		for c, original := range f.clauses {
			cursor := read()
			stored := make([]int, len(original))
			for i := range stored {
				stored[i] = readLiteral()
			}
			if (len(stored) == 2 && cursor != 2) || (len(stored) > 2 && (cursor < 2 || cursor >= len(stored))) {
				t.Fatalf("step %d: invalid cursor %d for clause %d", step, cursor, c)
			}
			if strings.HasPrefix(f.name, "cursor-") {
				slots := []int{3, 1, 1}
				cursors := []int{3, 3, 3}
				if f.circular {
					slots = []int{3, 4, 1}
					cursors = []int{3, 4, 3}
				}
				if stored[0] != slots[step] || cursor != cursors[step] {
					t.Fatalf("step %d: stored %v, cursor %d", step, stored, cursor)
				}
			}
			want := slices.Clone(original)
			slices.Sort(want)
			slices.Sort(stored)
			if !slices.Equal(stored, want) {
				t.Fatalf("step %d: changed clause %v into %v", step, original, stored)
			}
		}
		var seen []int
		for k := range 16 {
			var list []int
			for node := read(); node != 255; node = read() {
				list = append(list, node)
				seen = append(seen, node)
			}
			if f.name == "unlink-head-and-interior" && step == 0 && k == 0 && !slices.Equal(list, []int{6, 2}) {
				t.Fatalf("remaining -1 watches %v", list)
			}
		}
		slices.Sort(seen)
		if len(seen) != 2*len(f.clauses) {
			t.Fatalf("step %d: watch nodes %v", step, seen)
		}
		for i, node := range seen {
			if i != node {
				t.Fatalf("step %d: lost or duplicated watch in %v", step, seen)
			}
		}
		if f.name == "unlink-head-and-interior" && step == 0 && (visits != 5 || hits != 1 || !slices.Equal(trail, []int{1, 4, 2, 8})) {
			t.Fatalf("visits %d hits %d trail %v", visits, hits, trail)
		}
		if f.name == "unlink-head-and-interior" && step == 1 && (visits != 5 || hits != 1) {
			t.Fatalf("an empty queue changed visits to %d and hits to %d", visits, hits)
		}
		if f.name == "conflict-leaves-queue" && (conflict != 1 || head != 1 || visits != 2 || hits != 0 || !slices.Equal(trail, []int{1, -3, 5, 4})) {
			t.Fatalf("early conflict %d head %d visits %d hits %d trail %v", conflict, head, visits, hits, trail)
		}
	}
	if index != len(output) {
		t.Fatal("unconsumed propagation output")
	}
}

func TestOakSATPropagationDifferential(t *testing.T) {
	driver, err := os.ReadFile("prove/testdata/watch_propagation_driver.oak")
	if err != nil {
		t.Fatal(err)
	}
	source := lratSourceRegion(t, oakSATSource, "SAT_NONE: u32", "// Read a framed clause") +
		lratSourceRegion(t, oakSATSource, "sat_propagate:", "// An indexed max heap") +
		lratSourceRegion(t, oakSATSource, "sat_heap_up:", "sat_heap_down:") +
		lratSourceRegion(t, oakSATSource, "sat_heap_insert:", "sat_heap_pop:") +
		lratSourceRegion(t, oakSATSource, "sat_backtrack:", "sat_decide:") + string(driver)
	for _, lane := range []string{"hosted", "native"} {
		t.Run(lane, func(t *testing.T) {
			if _, err := exec.LookPath("cc"); err != nil {
				t.Skip("no system C compiler")
			}
			bin := filepath.Join(t.TempDir(), "watch")
			var diagnostics bytes.Buffer
			comp := compiler.New().WithSource("watch.oak", source).WithDiagnosticSink(asmVerdicts(&diagnostics))
			mode := "c"
			if lane == "native" {
				if runtime.GOARCH != "arm64" {
					t.Skip("requires the ARM64 native worker")
				}
				t.Setenv("OAK_NATIVE_ONLY", "sat_propagate")
				comp = comp.WithNativeBodies()
				mode = "native"
			}
			if err := compileBinaryTo(&diagnostics, &diagnostics, comp, bin, mode, target.Host(), ""); err != nil {
				t.Fatalf("%v\n%s", err, diagnostics.Bytes())
			}
			if lane == "native" && !strings.Contains(diagnostics.String(), "asm unit sat_propagate:") {
				t.Fatalf("worker was not compiled to ARM64:\n%s", diagnostics.Bytes())
			}
			for _, f := range watchFixtures() {
				t.Run(f.name, func(t *testing.T) {
					out := lratEntryRun(t, bin, watchInput(f))
					checkWatchOutput(t, f, []byte(out))
				})
			}
		})
	}
}
