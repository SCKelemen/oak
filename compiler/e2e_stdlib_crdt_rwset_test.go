package compiler

import (
	"fmt"
	"math/rand"
	"strings"
	"testing"
)

// The remove-wins set of stdlib/crdt_dots.oak (`rwset_*`; Almeida, Shoker,
// Baquero 2018, figure 16) against the dot-store model of
// e2e_stdlib_crdt_test.go. The set is the shared dot store with two keys
// per element (2*elem for remove events, 2*elem + 1 for add events), so the
// driver, the model's `assign` and join, the trace generator (kind 3) and
// the seen-set convergence check are the ones of TestE2EStdlibCrdtDots;
// this file adds the generated traces for the set, and scripted scenarios
// whose expected answers are written out here and not only taken from the
// model: a remove concurrent with an add wins in either delivery order, an
// add that has observed the remove restores the element, other elements
// are untouched, and an element of 2^63 or more is Invalid.

// crdtRWCheck asserts the result code and the first query word of one
// output line.
func crdtRWCheck(t *testing.T, lines []string, i int, what string, code, q1 uint64) {
	t.Helper()
	want := crdtLine([]uint64{code, q1})
	if !strings.HasPrefix(lines[i], want) {
		t.Fatalf("operation %d (%s): got %s, want prefix %s", i, what, lines[i], want)
	}
}

func TestE2EStdlibCrdtRWSet(t *testing.T) {
	for _, replicas := range []int{3, 4, 5} {
		for _, tight := range []bool{false, true} {
			name := fmt.Sprintf("crdt_rwset_%d_%v", replicas, tight)
			t.Run(name, func(t *testing.T) {
				t.Parallel()
				random := rand.New(rand.NewSource(int64(3000 + 10*replicas + len(name))))
				keys := 7
				// Roomy: an element holds at most one entry per actor, so no
				// operation can fail and the final sync must converge. The
				// store does not shrink on removes (a remove is an entry).
				// Tight: Full is frequent; the entry capacity is above the
				// element count because removed elements keep their entry.
				cfg := crdtDotsConfig{replicas: replicas, capacity: keys*replicas + 2, cloudCap: 400, deadCap: keys*replicas + 2}
				if tight {
					cfg = crdtDotsConfig{replicas: replicas, capacity: 10, cloudCap: 3, deadCap: 2}
				}
				ops := crdtDotsTrace(random, cfg, 3, 500, keys, 97, tight)
				if !tight {
					// Final anti-entropy, then every replica answers every
					// membership query.
					for round := 0; round < 2; round++ {
						for i := 0; i < replicas; i++ {
							for j := 0; j < replicas; j++ {
								if i != j {
									ops = append(ops, crdtOp{4, uint64(i), uint64(j), 0})
								}
							}
						}
					}
					for key := 1; key <= keys; key++ {
						for i := 0; i < replicas; i++ {
							ops = append(ops, crdtOp{17, uint64(i), uint64(key), 0})
						}
					}
				}
				model := newCrdtDotsModel(cfg)
				want := make([]string, len(ops))
				failures, clouded, present, absent, shadowed := 0, 0, 0, 0, 0
				for i, o := range ops {
					want[i] = model.step(o)
					if !strings.HasPrefix(want[i], "0000000000000000 ") {
						failures++
					}
					s := model.states[o.r]
					if len(s.cloud(replicas)) != 0 {
						clouded++
					}
					if o.op == 17 {
						adds, removes := len(s.withKey(2*o.x+1)), len(s.withKey(2*o.x))
						switch {
						case removes == 0 && adds != 0:
							present++
						case removes != 0 && adds != 0:
							// A surviving add shadowed by a concurrent remove:
							// the case that separates remove-wins from add-wins.
							shadowed++
						default:
							absent++
						}
					}
				}
				t.Logf("%d operations, %d deltas, %d failed calls, %d states with a non-empty cloud; queries: %d present, %d absent, %d with an add shadowed by a concurrent remove", len(ops), len(model.deltas), failures, clouded, present, absent, shadowed)
				if clouded == 0 {
					t.Fatalf("no out-of-order delta left a dot in a cloud")
				}
				if present == 0 || absent == 0 || (!tight && shadowed == 0) {
					t.Fatalf("queries did not cover present (%d), absent (%d) and shadowed (%d)", present, absent, shadowed)
				}
				if tight && failures == 0 {
					t.Fatalf("tight trace exercised no failure path")
				}
				if !tight && failures != 0 {
					t.Fatalf("roomy trace has %d failures; convergence would be vacuous", failures)
				}
				got := crdtRun(t, name, crdtDotsProgram(cfg, ops))
				crdtCompareLines(t, name, got, want, crdtDotsDescribe(ops))
				lines := strings.Split(strings.TrimRight(got, "\n"), "\n")
				groups := crdtCheckConvergence(t, name, lines, ops, model.seen)
				if !tight {
					if groups != 1 {
						t.Fatalf("after full anti-entropy the replicas form %d groups, want 1", groups)
					}
					// The final queries: every replica gives the same answer
					// for every element (the whole line, answer included).
					tail := lines[len(lines)-keys*replicas:]
					for i, line := range tail {
						if line != tail[i-i%replicas] {
							t.Fatalf("replicas disagree on element %d after convergence:\n%s\n%s", i/replicas+1, tail[i-i%replicas], line)
						}
					}
				}
			})
		}
	}

	// Scripted scenarios over three replicas. `expect` is the result code
	// and the membership answer the remove-wins rule requires, stated here
	// independently of the model; every line is compared with the model as
	// well.
	t.Run("crdt_rwset_scenarios", func(t *testing.T) {
		t.Parallel()
		const (
			add, remove, addDelta, removeDelta = 13, 14, 15, 16
			merge, apply, contains             = 4, 5, 17
			e, other, never                    = 5, 6, 7
			top                                = uint64(1)<<63 - 1
			outside                            = uint64(1) << 63
		)
		type step struct {
			op         crdtOp
			what       string
			code, want uint64
		}
		steps := []step{
			// A common history: elements `e` and `other` everywhere.
			{crdtOp{add, 0, e, 0}, "r0 adds e", crdtOk, 0},
			{crdtOp{add, 0, other, 0}, "r0 adds other", crdtOk, 0},
			{crdtOp{merge, 1, 0, 0}, "r1 merges r0", crdtOk, 0},
			{crdtOp{merge, 2, 0, 0}, "r2 merges r0", crdtOk, 0},
			{crdtOp{contains, 1, e, 0}, "e present at r1", crdtOk, 1},
			{crdtOp{contains, 1, never, 0}, "an untouched element is absent", crdtOk, 0},
			// Concurrent: r0 re-adds e (delta 0), r1 removes e (delta 1).
			{crdtOp{addDelta, 0, e, 0}, "r0 re-adds e concurrently", crdtOk, 1},
			{crdtOp{removeDelta, 1, e, 1}, "r1 removes e concurrently", crdtOk, 1},
			{crdtOp{contains, 0, e, 0}, "the adder still sees e", crdtOk, 1},
			{crdtOp{contains, 1, e, 0}, "the remover does not", crdtOk, 0},
			// r2 receives the add, then the remove.
			{crdtOp{apply, 2, 0, 0}, "r2 applies the add delta", crdtOk, 0},
			{crdtOp{contains, 2, e, 0}, "e present at r2 before the remove arrives", crdtOk, 1},
			{crdtOp{apply, 2, 1, 0}, "r2 applies the remove delta", crdtOk, 0},
			{crdtOp{contains, 2, e, 0}, "remove wins at r2 (add first, remove second)", crdtOk, 0},
			// r1 held the remove first and now receives the add; r0 the
			// other way around, by full-state merge; duplicates change
			// nothing.
			{crdtOp{apply, 1, 0, 0}, "r1 applies the add delta", crdtOk, 0},
			{crdtOp{contains, 1, e, 0}, "remove wins at r1 (remove first, add second)", crdtOk, 0},
			{crdtOp{merge, 0, 1, 0}, "r0 merges r1", crdtOk, 0},
			{crdtOp{contains, 0, e, 0}, "remove wins at r0 (full-state merge)", crdtOk, 0},
			{crdtOp{apply, 0, 0, 0}, "r0 applies its own add delta again", crdtOk, 0},
			{crdtOp{apply, 0, 1, 0}, "r0 applies the remove delta again", crdtOk, 0},
			{crdtOp{contains, 0, e, 0}, "still absent at r0", crdtOk, 0},
			{crdtOp{contains, 0, other, 0}, "other untouched at r0", crdtOk, 1},
			{crdtOp{contains, 1, other, 0}, "other untouched at r1", crdtOk, 1},
			{crdtOp{contains, 2, other, 0}, "other untouched at r2", crdtOk, 1},
			// An add that has observed the remove restores the element.
			{crdtOp{addDelta, 2, e, 2}, "r2 adds e after observing the remove", crdtOk, 1},
			{crdtOp{contains, 2, e, 0}, "e restored at r2", crdtOk, 1},
			{crdtOp{apply, 0, 2, 0}, "r0 applies the later add", crdtOk, 0},
			{crdtOp{contains, 0, e, 0}, "e restored at r0", crdtOk, 1},
			{crdtOp{merge, 1, 2, 0}, "r1 merges r2", crdtOk, 0},
			{crdtOp{contains, 1, e, 0}, "e restored at r1", crdtOk, 1},
			{crdtOp{apply, 1, 1, 0}, "the old remove delta, redelivered", crdtOk, 0},
			{crdtOp{contains, 1, e, 0}, "an observed remove does not come back", crdtOk, 1},
			// A remove of an element never added is recorded and defeats a
			// concurrent add of it.
			{crdtOp{removeDelta, 0, never, 0}, "r0 removes an element never added", crdtOk, 1},
			{crdtOp{add, 1, never, 1}, "r1 adds it concurrently", crdtOk, 0},
			{crdtOp{contains, 1, never, 0}, "present at r1 before the merge", crdtOk, 1},
			{crdtOp{merge, 1, 0, 0}, "r1 merges r0", crdtOk, 0},
			{crdtOp{contains, 1, never, 0}, "remove wins", crdtOk, 0},
			{crdtOp{contains, 1, e, 0}, "e untouched", crdtOk, 1},
			{crdtOp{contains, 1, other, 0}, "other untouched", crdtOk, 1},
			// The domain: 2^63 - 1 is the greatest element; 2^63 is Invalid
			// and writes nothing.
			{crdtOp{add, 2, top, 2}, "r2 adds 2^63 - 1", crdtOk, 0},
			{crdtOp{contains, 2, top, 0}, "2^63 - 1 present", crdtOk, 1},
			{crdtOp{remove, 2, top, 2}, "r2 removes 2^63 - 1", crdtOk, 0},
			{crdtOp{contains, 2, top, 0}, "2^63 - 1 absent", crdtOk, 0},
			{crdtOp{add, 2, outside, 2}, "add of 2^63", crdtInvalid, 0},
			{crdtOp{remove, 2, outside, 2}, "remove of 2^63", crdtInvalid, 0},
			{crdtOp{addDelta, 2, outside, 2}, "add delta of 2^63", crdtInvalid, 0},
			{crdtOp{removeDelta, 2, outside, 2}, "remove delta of 2^63", crdtInvalid, 0},
			{crdtOp{add, 2, ^uint64(0), 2}, "add of 2^64 - 1", crdtInvalid, 0},
			{crdtOp{contains, 2, outside, 0}, "2^63 is not a member", crdtOk, 0},
			{crdtOp{contains, 2, ^uint64(0), 0}, "2^64 - 1 is not a member", crdtOk, 0},
			{crdtOp{add, 2, e, 3}, "actor out of range", crdtActorOutOfRange, 0},
			// Final anti-entropy.
			{crdtOp{merge, 0, 1, 0}, "sync", crdtOk, 0},
			{crdtOp{merge, 0, 2, 0}, "sync", crdtOk, 0},
			{crdtOp{merge, 1, 0, 0}, "sync", crdtOk, 0},
			{crdtOp{merge, 2, 0, 0}, "sync", crdtOk, 0},
		}
		for _, x := range []uint64{e, other, never, top} {
			present := uint64(1)
			if x == never || x == top {
				present = 0
			}
			for r := uint64(0); r < 3; r++ {
				steps = append(steps, step{crdtOp{contains, r, x, 0}, "after convergence", crdtOk, present})
			}
		}
		cfg := crdtDotsConfig{replicas: 3, capacity: 8, cloudCap: 8, deadCap: 8}
		ops := make([]crdtOp, len(steps))
		model := newCrdtDotsModel(cfg)
		want := make([]string, len(steps))
		for i, s := range steps {
			ops[i] = s.op
			want[i] = model.step(s.op)
		}
		got := crdtRun(t, "crdt_rwset_scenarios", crdtDotsProgram(cfg, ops))
		lines := strings.Split(strings.TrimRight(got, "\n"), "\n")
		if len(lines) != len(steps) {
			t.Fatalf("%d output lines, want %d", len(lines), len(steps))
		}
		for i, s := range steps {
			crdtRWCheck(t, lines, i, s.what, s.code, s.want)
		}
		crdtCompareLines(t, "crdt_rwset_scenarios", got, want, crdtDotsDescribe(ops))
		if groups := crdtCheckConvergence(t, "crdt_rwset_scenarios", lines, ops, model.seen); groups != 1 {
			t.Fatalf("after anti-entropy the replicas form %d groups, want 1", groups)
		}
		// The metadata cost, stated: every element ever touched still holds
		// an entry at the end, the removed ones included. `e` and `other`
		// hold their add, `top` its remove, and `never` both the remove and
		// the add concurrent with it.
		if n := len(model.states[0].entries); n != 5 {
			t.Fatalf("final state holds %d entries, want 5", n)
		}
	})
}
