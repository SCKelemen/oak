package compiler

import (
	"fmt"
	"math/rand"
	"strings"
	"testing"
)

// The observed-remove map of stdlib/crdt_dots.oak (`ormap_*`; Almeida,
// Shoker, Baquero 2018, figure 17) against the dot-store model of
// e2e_stdlib_crdt_test.go. The map is the shared dot store with the map key
// in the high 32 bits of an entry's key and the embedded value in the low
// 32, so the driver, the model's `assign`, `clear` and join, the trace
// generator (kinds 4 to 6) and the seen-set convergence check are the ones
// of TestE2EStdlibCrdtDots. This file adds the model of the map mutators
// (key removal over the whole range of a key, the register put, the set
// add and remove, the causal counter's increment), generated traces for
// each of the three value kinds, and scripted scenarios whose expected
// answers are written out here and not only taken from the model: an update
// concurrent with a key removal survives in either delivery order and the
// key then holds only what the remover had not observed, a removal that
// observed everything removes the key for good, other keys are untouched,
// the counter's value is the sum of the surviving contributions, and the
// error paths (Overflow of a counter, Full, ActorOutOfRange) write nothing.

const crdtMapLow = uint64(1)<<32 - 1

// withMapKey lists the entries of map key k, in store order.
func (s *crdtDots) withMapKey(k uint64) []crdtEntry {
	var list []crdtEntry
	for _, e := range s.sorted() {
		if e.key>>32 == k {
			list = append(list, e)
		}
	}
	return list
}

// mapStep is the model of the map mutators. Even operations are the plain
// forms, odd ones return the delta.
func (m *crdtDotsModel) mapStep(r int, o crdtOp) (uint64, *crdtDelta) {
	s := m.states[r]
	k := o.x >> 32
	record := o.op%2 == 1
	var code uint64
	var delta *crdtDelta
	switch o.op {
	case 18, 19:
		// Register put: the key's whole range is replaced by one entry.
		code, delta = m.assign(r, o.y, o.x, s.withMapKey(k), record)
	case 20, 21:
		// Key removal: the key's whole range is cleared.
		code, delta = m.clear(r, s.withMapKey(k), record)
	case 22, 23:
		// Set add: the entries of exactly (k, e) are replaced.
		code, delta = m.assign(r, o.y, o.x, s.withKey(o.x), record)
	case 24, 25:
		code, delta = m.clear(r, s.withKey(o.x), record)
	case 26, 27:
		// Counter increment: the actor's own entry of the key is replaced
		// by one holding its count plus the amount.
		if o.y >= uint64(m.cfg.replicas) {
			return crdtActorOutOfRange, nil
		}
		var own []crdtEntry
		total := o.x & crdtMapLow
		for _, e := range s.withMapKey(k) {
			if e.dot>>48 == o.y {
				own = []crdtEntry{e}
				total += e.key & crdtMapLow
				break
			}
		}
		if total > crdtMapLow {
			return crdtOverflow, nil
		}
		code, delta = m.assign(r, o.y, k<<32|total, own, record)
	}
	if !record {
		delta = nil
	}
	return code, delta
}

// mapQuery is the model of ormap_contains with ormap_counter_value
// (operation 28) and of ormap_range (operation 29).
func (m *crdtDotsModel) mapQuery(r int, o crdtOp) (uint64, uint64) {
	s := m.states[r]
	k := o.x >> 32
	if o.op == 28 {
		var present, sum uint64
		for _, e := range s.withMapKey(k) {
			present = 1
			sum += e.key & crdtMapLow
		}
		return present, sum
	}
	var lo, hi uint64
	for _, e := range s.sorted() {
		if e.key>>32 < k {
			lo++
		}
		if e.key>>32 <= k {
			hi++
		}
	}
	return lo, hi
}

// crdtMapOp draws one operation of a map trace over three map keys and
// three embedded values. Kind 4 is the map of registers, 5 of sets, 6 of
// counters; phase 0 is the kind's update, phase 1 a removal or an update
// shipped as a delta, phase 2 a query.
func crdtMapOp(random *rand.Rand, kind, phase int, r, key uint64) crdtOp {
	k := key%3 + 1
	x := k<<32 | (uint64(random.Intn(3)) + 1)
	update := []uint64{18, 22, 26}[kind-4]
	delta := uint64(random.Intn(2))
	switch phase {
	case 0:
		return crdtOp{update + delta, r, x, r}
	case 1:
		switch c := random.Intn(3); {
		case c == 0:
			return crdtOp{20 + delta, r, k << 32, 0}
		case c == 1 && kind == 5:
			return crdtOp{24 + delta, r, x, 0}
		default:
			return crdtOp{update + 1, r, x, r}
		}
	default:
		if kind == 5 && delta == 0 {
			return crdtOp{11, r, x, 0}
		}
		if kind == 4 && delta == 0 {
			return crdtOp{29, r, k << 32, 0}
		}
		return crdtOp{28, r, k << 32, 0}
	}
}

// crdtMapAny as an expected second query word: not checked by the scenario
// (the model comparison still covers it).
const crdtMapAny = ^uint64(0)

type crdtMapStep struct {
	op           crdtOp
	what         string
	code, q1, q2 uint64
}

// crdtMapScenario runs scripted steps: every line's result code and query
// words against the expectations written in the script, every whole line
// against the model, and the seen-set convergence check.
func crdtMapScenario(t *testing.T, name string, cfg crdtDotsConfig, steps []crdtMapStep) (*crdtDotsModel, int) {
	t.Helper()
	ops := make([]crdtOp, len(steps))
	model := newCrdtDotsModel(cfg)
	want := make([]string, len(steps))
	for i, s := range steps {
		ops[i] = s.op
		want[i] = model.step(s.op)
	}
	got := crdtRun(t, name, crdtDotsProgram(cfg, ops))
	lines := strings.Split(strings.TrimRight(got, "\n"), "\n")
	if len(lines) != len(steps) {
		t.Fatalf("%d output lines, want %d", len(lines), len(steps))
	}
	for i, s := range steps {
		words := []uint64{s.code, s.q1, s.q2}
		if s.q2 == crdtMapAny {
			words = words[:2]
		}
		if expect := crdtLine(words); !strings.HasPrefix(lines[i], expect) {
			t.Fatalf("operation %d (%s): got %s, want prefix %s", i, s.what, lines[i], expect)
		}
	}
	crdtCompareLines(t, name, got, want, crdtDotsDescribe(ops))
	return model, crdtCheckConvergence(t, name, lines, ops, model.seen)
}

func TestE2EStdlibCrdtORMap(t *testing.T) {
	kinds := []string{"register", "set", "counter"}
	for index, kindName := range kinds {
		kind := index + 4
		for _, replicas := range []int{3, 4, 5} {
			for _, tight := range []bool{false, true} {
				name := fmt.Sprintf("crdt_ormap_%s_%d_%v", kindName, replicas, tight)
				t.Run(name, func(t *testing.T) {
					t.Parallel()
					random := rand.New(rand.NewSource(int64(4000 + 100*kind + 10*replicas + len(name))))
					const mapKeys = 3
					// Roomy: a key holds at most one entry per actor (register,
					// counter) or per actor and element (set, three elements),
					// so no operation can fail and the final sync must
					// converge. Tight: Full is frequent.
					cfg := crdtDotsConfig{replicas: replicas, capacity: 3*mapKeys*replicas + 2, cloudCap: 400, deadCap: 3*mapKeys*replicas + 2}
					if tight {
						cfg = crdtDotsConfig{replicas: replicas, capacity: 6, cloudCap: 3, deadCap: 2}
					}
					ops := crdtDotsTrace(random, cfg, kind, 500, 7, 97, tight)
					if !tight {
						// Final anti-entropy, then every replica answers the
						// query for every key.
						for round := 0; round < 2; round++ {
							for i := 0; i < replicas; i++ {
								for j := 0; j < replicas; j++ {
									if i != j {
										ops = append(ops, crdtOp{4, uint64(i), uint64(j), 0})
									}
								}
							}
						}
						for k := 1; k <= mapKeys; k++ {
							for i := 0; i < replicas; i++ {
								ops = append(ops, crdtOp{28, uint64(i), uint64(k) << 32, 0})
							}
						}
					}
					model := newCrdtDotsModel(cfg)
					want := make([]string, len(ops))
					// removals: the delta ids of key removals, with their key.
					removals := map[uint64]uint64{}
					failures, clouded, present, absent, survived, multi := 0, 0, 0, 0, 0, 0
					for i, o := range ops {
						before := len(model.deltas)
						want[i] = model.step(o)
						ok := strings.HasPrefix(want[i], "0000000000000000 ")
						if !ok {
							failures++
						}
						s := model.states[o.r]
						if len(s.cloud(replicas)) != 0 {
							clouded++
						}
						if o.op == 21 && len(model.deltas) > before {
							removals[uint64(before)] = o.x >> 32
						}
						if k, removal := removals[o.x]; o.op == 5 && removal && ok && len(s.withMapKey(k)) != 0 {
							// A key removal was delivered and the key is still
							// present: something the remover had not observed
							// survived it.
							survived++
						}
						if o.op == 28 {
							switch n := len(s.withMapKey(o.x >> 32)); {
							case n == 0:
								absent++
							case n == 1:
								present++
							default:
								present++
								multi++
							}
						}
					}
					t.Logf("%d operations, %d deltas (%d key removals), %d failed calls, %d states with a non-empty cloud; queries: %d present (%d with several entries), %d absent; %d delivered key removals left the key present", len(ops), len(model.deltas), len(removals), failures, clouded, present, multi, absent, survived)
					if clouded == 0 {
						t.Fatalf("no out-of-order delta left a dot in a cloud")
					}
					// The tight stores are too small for every case to be sure
					// to occur; the roomy ones must show all of them.
					if present == 0 || len(removals) == 0 || (!tight && (absent == 0 || multi == 0)) {
						t.Fatalf("queries did not cover present (%d), several entries (%d), absent (%d), or no key removal was shipped (%d)", present, multi, absent, len(removals))
					}
					if !tight && survived == 0 {
						t.Fatalf("no update survived a concurrent key removal")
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
						// for every key (the whole line, answer included).
						tail := lines[len(lines)-mapKeys*replicas:]
						for i, line := range tail {
							if line != tail[i-i%replicas] {
								t.Fatalf("replicas disagree on key %d after convergence:\n%s\n%s", i/replicas+1, tail[i-i%replicas], line)
							}
						}
					}
				})
			}
		}
	}

	const (
		put, putDelta, remove, removeDelta        = 18, 19, 20, 21
		setAdd, setAddDelta, setRm, setRmDelta    = 22, 23, 24, 25
		inc, incDelta, has, span, member          = 26, 27, 28, 29, 11
		merge, apply                              = 4, 5
		top                                       = crdtMapLow
		ok, overflow, full, actorOutOfRange, skip = crdtOk, crdtOverflow, crdtFull, crdtActorOutOfRange, crdtMapAny
	)
	mk := func(k, low uint64) uint64 { return k<<32 | low }
	sync := func() []crdtMapStep {
		var steps []crdtMapStep
		for _, pair := range [][2]uint64{{0, 1}, {0, 2}, {1, 0}, {2, 0}} {
			steps = append(steps, crdtMapStep{crdtOp{merge, pair[0], pair[1], 0}, "sync", ok, 0, 0})
		}
		return steps
	}
	roomy := crdtDotsConfig{replicas: 3, capacity: 12, cloudCap: 8, deadCap: 8}

	// A map of registers over three replicas. For `has` the second word is
	// the sum of the low 32 bits of the key's entries: with one sibling,
	// its value. For `span` the words are the bounds of the key's range.
	t.Run("crdt_ormap_register_scenarios", func(t *testing.T) {
		t.Parallel()
		const a, b = 1, 2
		steps := []crdtMapStep{
			{crdtOp{put, 0, mk(a, 10), 0}, "r0 puts a = 10", ok, 0, 0},
			{crdtOp{put, 0, mk(b, 20), 0}, "r0 puts b = 20", ok, 0, 0},
			{crdtOp{merge, 1, 0, 0}, "r1 merges r0", ok, 0, 0},
			{crdtOp{merge, 2, 0, 0}, "r2 merges r0", ok, 0, 0},
			{crdtOp{span, 1, mk(a, 0), 0}, "a is the first entry at r1", ok, 0, 1},
			// Concurrent: r0 puts a = 11 (delta 0), r1 removes a (delta 1).
			{crdtOp{putDelta, 0, mk(a, 11), 0}, "r0 puts a = 11 concurrently", ok, 1, 1},
			{crdtOp{removeDelta, 1, mk(a, 0), 0}, "r1 removes a concurrently", ok, 0, 1},
			{crdtOp{has, 0, mk(a, 0), 0}, "the writer sees a = 11", ok, 1, 11},
			{crdtOp{has, 1, mk(a, 0), 0}, "the remover does not see a", ok, 0, 0},
			// r2 receives the put, then the removal.
			{crdtOp{apply, 2, 0, 0}, "r2 applies the put delta", ok, 0, 0},
			{crdtOp{apply, 2, 1, 0}, "r2 applies the removal delta", ok, 0, 0},
			{crdtOp{has, 2, mk(a, 0), 0}, "the update survives at r2 with only the new value", ok, 1, 11},
			{crdtOp{span, 2, mk(a, 0), 0}, "exactly one sibling at r2", ok, 0, 1},
			// r1 held the removal first; r0 learns of it by full-state merge.
			{crdtOp{apply, 1, 0, 0}, "r1 applies the put delta", ok, 0, 0},
			{crdtOp{has, 1, mk(a, 0), 0}, "the update survives at r1 (removal first)", ok, 1, 11},
			{crdtOp{merge, 0, 1, 0}, "r0 merges r1", ok, 0, 0},
			{crdtOp{has, 0, mk(a, 0), 0}, "the update survives at r0 (full-state merge)", ok, 1, 11},
			{crdtOp{apply, 0, 1, 0}, "the removal delta again", ok, 0, 0},
			{crdtOp{apply, 2, 0, 0}, "the put delta again", ok, 0, 0},
			{crdtOp{has, 0, mk(a, 0), 0}, "duplicates change nothing at r0", ok, 1, 11},
			{crdtOp{has, 2, mk(a, 0), 0}, "duplicates change nothing at r2", ok, 1, 11},
			{crdtOp{has, 0, mk(b, 0), 0}, "b untouched at r0", ok, 1, 20},
			{crdtOp{has, 1, mk(b, 0), 0}, "b untouched at r1", ok, 1, 20},
			{crdtOp{has, 2, mk(b, 0), 0}, "b untouched at r2", ok, 1, 20},
			// A removal that has observed every put removes the key for good.
			{crdtOp{removeDelta, 2, mk(a, 0), 0}, "r2 removes a after observing the put", ok, 0, 1},
			{crdtOp{has, 2, mk(a, 0), 0}, "a absent at r2", ok, 0, 0},
			{crdtOp{apply, 0, 2, 0}, "r0 applies the removal", ok, 0, 0},
			{crdtOp{has, 0, mk(a, 0), 0}, "a absent at r0", ok, 0, 0},
			{crdtOp{merge, 1, 2, 0}, "r1 merges r2", ok, 0, 0},
			{crdtOp{has, 1, mk(a, 0), 0}, "a absent at r1", ok, 0, 0},
			{crdtOp{apply, 1, 0, 0}, "the old put delta, redelivered", ok, 0, 0},
			{crdtOp{has, 1, mk(a, 0), 0}, "an observed put does not come back", ok, 0, 0},
			{crdtOp{remove, 0, mk(9, 0), 0}, "removing a key never put", ok, 0, 0},
			// Concurrent puts of one key are siblings; a later put replaces
			// both.
			{crdtOp{putDelta, 0, mk(a, 5), 0}, "r0 puts a = 5", ok, 1, 0},
			{crdtOp{putDelta, 1, mk(a, 6), 1}, "r1 puts a = 6 concurrently", ok, 1, 0},
			{crdtOp{apply, 0, 4, 0}, "r0 applies r1's put", ok, 0, 0},
			{crdtOp{span, 0, mk(a, 0), 0}, "two siblings at r0", ok, 0, 2},
			{crdtOp{has, 0, mk(a, 0), 0}, "the siblings are 5 and 6", ok, 1, 11},
			{crdtOp{put, 0, mk(a, 7), 0}, "r0 puts a = 7 over both", ok, 0, 0},
			{crdtOp{span, 0, mk(a, 0), 0}, "one sibling at r0", ok, 0, 1},
			// The ends of the key and value domains.
			{crdtOp{put, 2, mk(top, top), 2}, "r2 puts 2^32 - 1 under key 2^32 - 1", ok, 0, 0},
			{crdtOp{has, 2, mk(top, 0), 0}, "the greatest key is present", ok, 1, top},
			{crdtOp{span, 2, mk(top, 0), 0}, "its range ends at the count", ok, 1, 2},
			{crdtOp{put, 2, mk(0, 0), 2}, "r2 puts 0 under key 0", ok, 0, 0},
			{crdtOp{has, 2, mk(0, 0), 0}, "key 0 is present with value 0", ok, 1, 0},
			{crdtOp{span, 2, mk(0, 0), 0}, "its range is the first entry", ok, 0, 1},
			{crdtOp{remove, 2, mk(top, 0), 0}, "r2 removes the greatest key", ok, 0, 0},
			{crdtOp{has, 2, mk(top, 0), 0}, "the greatest key is absent", ok, 0, 0},
			{crdtOp{has, 2, mk(top-1, 0), 0}, "its neighbor was never present", ok, 0, 0},
			{crdtOp{put, 2, mk(a, 1), 3}, "actor out of range", actorOutOfRange, 0, 0},
			{crdtOp{putDelta, 2, mk(a, 1), 3}, "actor out of range, delta form", actorOutOfRange, 0, 0},
		}
		steps = append(steps, sync()...)
		for r := uint64(0); r < 3; r++ {
			steps = append(steps,
				crdtMapStep{crdtOp{has, r, mk(a, 0), 0}, "a = 7 after convergence", ok, 1, 7},
				crdtMapStep{crdtOp{has, r, mk(b, 0), 0}, "b = 20 after convergence", ok, 1, 20},
				crdtMapStep{crdtOp{has, r, mk(0, 0), 0}, "key 0 after convergence", ok, 1, 0},
				crdtMapStep{crdtOp{has, r, mk(top, 0), 0}, "greatest key after convergence", ok, 0, 0})
		}
		if _, groups := crdtMapScenario(t, "crdt_ormap_register_scenarios", roomy, steps); groups != 1 {
			t.Fatalf("after anti-entropy the replicas form %d groups, want 1", groups)
		}
	})

	// A map of sets. `member` is awset_contains on the packed key.
	t.Run("crdt_ormap_set_scenarios", func(t *testing.T) {
		t.Parallel()
		const k, other = 3, 4
		steps := []crdtMapStep{
			{crdtOp{setAdd, 0, mk(k, 1), 0}, "r0 adds 1 to k", ok, 0, 0},
			{crdtOp{setAdd, 0, mk(k, 2), 0}, "r0 adds 2 to k", ok, 0, 0},
			{crdtOp{setAdd, 0, mk(other, 9), 0}, "r0 adds 9 to other", ok, 0, 0},
			{crdtOp{merge, 1, 0, 0}, "r1 merges r0", ok, 0, 0},
			{crdtOp{merge, 2, 0, 0}, "r2 merges r0", ok, 0, 0},
			{crdtOp{member, 1, mk(k, 1), 0}, "1 in k at r1", ok, 1, skip},
			// Concurrent: r0 adds 3 to k (delta 0), r1 removes k (delta 1).
			{crdtOp{setAddDelta, 0, mk(k, 3), 0}, "r0 adds 3 to k concurrently", ok, 1, 0},
			{crdtOp{removeDelta, 1, mk(k, 0), 0}, "r1 removes k concurrently", ok, 0, 2},
			// r2 receives the removal, then the add.
			{crdtOp{apply, 2, 1, 0}, "r2 applies the removal", ok, 0, 0},
			{crdtOp{has, 2, mk(k, 0), 0}, "k absent at r2 before the add arrives", ok, 0, 0},
			{crdtOp{apply, 2, 0, 0}, "r2 applies the add", ok, 0, 0},
			{crdtOp{has, 2, mk(k, 0), 0}, "k present at r2", ok, 1, 3},
			{crdtOp{member, 2, mk(k, 3), 0}, "the concurrent element is in k", ok, 1, skip},
			{crdtOp{member, 2, mk(k, 1), 0}, "an observed element is not", ok, 0, skip},
			{crdtOp{member, 2, mk(k, 2), 0}, "nor the other one", ok, 0, skip},
			{crdtOp{merge, 0, 1, 0}, "r0 merges r1", ok, 0, 0},
			{crdtOp{has, 0, mk(k, 0), 0}, "k holds only 3 at r0", ok, 1, 3},
			{crdtOp{merge, 1, 0, 0}, "r1 merges r0", ok, 0, 0},
			{crdtOp{has, 1, mk(k, 0), 0}, "k holds only 3 at r1", ok, 1, 3},
			{crdtOp{member, 0, mk(other, 9), 0}, "other untouched at r0", ok, 1, skip},
			{crdtOp{member, 1, mk(other, 9), 0}, "other untouched at r1", ok, 1, skip},
			{crdtOp{member, 2, mk(other, 9), 0}, "other untouched at r2", ok, 1, skip},
			// Inside the value the add-wins rule holds: an element removal
			// concurrent with a re-add of the element loses.
			{crdtOp{setAddDelta, 0, mk(k, 3), 0}, "r0 adds 3 to k again", ok, 1, 1},
			{crdtOp{setRmDelta, 1, mk(k, 3), 0}, "r1 removes 3 from k concurrently", ok, 0, 1},
			{crdtOp{has, 1, mk(k, 0), 0}, "a key whose set is empty is absent", ok, 0, 0},
			{crdtOp{apply, 2, 3, 0}, "r2 applies the element removal", ok, 0, 0},
			{crdtOp{apply, 2, 2, 0}, "r2 applies the re-add", ok, 0, 0},
			{crdtOp{member, 2, mk(k, 3), 0}, "the add wins at r2", ok, 1, skip},
			{crdtOp{setRm, 2, mk(k, 3), 0}, "r2 removes 3 after observing the re-add", ok, 0, 0},
			{crdtOp{has, 2, mk(k, 0), 0}, "k absent at r2", ok, 0, 0},
			{crdtOp{setAdd, 2, mk(k, 1), 3}, "actor out of range", actorOutOfRange, 0, 0},
		}
		steps = append(steps, sync()...)
		for r := uint64(0); r < 3; r++ {
			steps = append(steps,
				crdtMapStep{crdtOp{has, r, mk(k, 0), 0}, "k absent after convergence", ok, 0, 0},
				crdtMapStep{crdtOp{has, r, mk(other, 0), 0}, "other after convergence", ok, 1, 9})
		}
		if _, groups := crdtMapScenario(t, "crdt_ormap_set_scenarios", roomy, steps); groups != 1 {
			t.Fatalf("after anti-entropy the replicas form %d groups, want 1", groups)
		}
	})

	// A map of counters. For `has` the second word is ormap_counter_value.
	t.Run("crdt_ormap_counter_scenarios", func(t *testing.T) {
		t.Parallel()
		const k, other, big = 4, 5, 6
		steps := []crdtMapStep{
			{crdtOp{inc, 0, mk(k, 5), 0}, "r0 adds 5 to k", ok, 0, 0},
			{crdtOp{inc, 1, mk(k, 3), 1}, "r1 adds 3 to k", ok, 0, 0},
			{crdtOp{inc, 2, mk(other, 9), 2}, "r2 adds 9 to other", ok, 0, 0},
		}
		steps = append(steps, sync()...)
		steps = append(steps,
			crdtMapStep{crdtOp{has, 0, mk(k, 0), 0}, "k = 8 at r0", ok, 1, 8},
			crdtMapStep{crdtOp{has, 1, mk(k, 0), 0}, "k = 8 at r1", ok, 1, 8},
			crdtMapStep{crdtOp{has, 2, mk(k, 0), 0}, "k = 8 at r2", ok, 1, 8},
			// Concurrent: r0 adds 2 (delta 0; its entry becomes 7), r2
			// removes k (delta 1) having observed r0's 5 and r1's 3.
			crdtMapStep{crdtOp{incDelta, 0, mk(k, 2), 0}, "r0 adds 2 to k concurrently", ok, 1, 1},
			crdtMapStep{crdtOp{removeDelta, 2, mk(k, 0), 0}, "r2 removes k concurrently", ok, 0, 2},
			crdtMapStep{crdtOp{has, 0, mk(k, 0), 0}, "k = 10 at the incrementer", ok, 1, 10},
			crdtMapStep{crdtOp{has, 2, mk(k, 0), 0}, "k absent at the remover", ok, 0, 0},
			// The increment survives as r0's entry, which holds r0's whole
			// count (7): r1's observed contribution is reset, r0's earlier 5
			// is not. The value is the sum of the surviving contributions.
			crdtMapStep{crdtOp{apply, 1, 0, 0}, "r1 applies the increment", ok, 0, 0},
			crdtMapStep{crdtOp{has, 1, mk(k, 0), 0}, "k = 3 + 7 at r1", ok, 1, 10},
			crdtMapStep{crdtOp{apply, 1, 1, 0}, "r1 applies the removal", ok, 0, 0},
			crdtMapStep{crdtOp{has, 1, mk(k, 0), 0}, "k = 7 at r1: r0's surviving contribution", ok, 1, 7},
			crdtMapStep{crdtOp{apply, 2, 0, 0}, "r2 applies the increment", ok, 0, 0},
			crdtMapStep{crdtOp{has, 2, mk(k, 0), 0}, "k = 7 at r2 (removal first)", ok, 1, 7},
			crdtMapStep{crdtOp{merge, 0, 2, 0}, "r0 merges r2", ok, 0, 0},
			crdtMapStep{crdtOp{has, 0, mk(k, 0), 0}, "k = 7 at r0 (full-state merge)", ok, 1, 7},
			crdtMapStep{crdtOp{has, 0, mk(other, 0), 0}, "other untouched at r0", ok, 1, 9},
			crdtMapStep{crdtOp{has, 1, mk(other, 0), 0}, "other untouched at r1", ok, 1, 9},
			crdtMapStep{crdtOp{has, 2, mk(other, 0), 0}, "other untouched at r2", ok, 1, 9},
			// An increment after the removal counts from what survived.
			crdtMapStep{crdtOp{incDelta, 1, mk(k, 1), 1}, "r1 adds 1 after observing the removal", ok, 1, 0},
			crdtMapStep{crdtOp{has, 1, mk(k, 0), 0}, "k = 8 at r1", ok, 1, 8},
			crdtMapStep{crdtOp{apply, 0, 2, 0}, "r0 applies r1's increment", ok, 0, 0},
			crdtMapStep{crdtOp{apply, 0, 1, 0}, "the removal delta again", ok, 0, 0},
			crdtMapStep{crdtOp{apply, 0, 0, 0}, "r0's own increment delta again", ok, 0, 0},
			crdtMapStep{crdtOp{has, 0, mk(k, 0), 0}, "k = 8 at r0", ok, 1, 8},
			// A removal that has observed every contribution resets the key.
			crdtMapStep{crdtOp{remove, 0, mk(k, 0), 0}, "r0 removes k after observing everything", ok, 0, 0},
			crdtMapStep{crdtOp{merge, 1, 0, 0}, "r1 merges r0", ok, 0, 0},
			crdtMapStep{crdtOp{has, 1, mk(k, 0), 0}, "k absent at r1", ok, 0, 0},
			crdtMapStep{crdtOp{inc, 1, mk(k, 0), 1}, "r1 adds 0 to k", ok, 0, 0},
			crdtMapStep{crdtOp{has, 1, mk(k, 0), 0}, "k present with value 0", ok, 1, 0},
			// The 32-bit count of one actor: Overflow writes nothing; the
			// value, a sum over actors, is a u64.
			crdtMapStep{crdtOp{inc, 2, mk(big, top), 2}, "r2 adds 2^32 - 1 to big", ok, 0, 0},
			crdtMapStep{crdtOp{has, 2, mk(big, 0), 0}, "big = 2^32 - 1", ok, 1, top},
			crdtMapStep{crdtOp{inc, 2, mk(big, 1), 2}, "one more overflows r2's count", overflow, 0, 0},
			crdtMapStep{crdtOp{incDelta, 2, mk(big, top), 2}, "so does the delta form", overflow, 0, 0},
			crdtMapStep{crdtOp{has, 2, mk(big, 0), 0}, "big unchanged", ok, 1, top},
			crdtMapStep{crdtOp{inc, 2, mk(big, 0), 2}, "adding 0 at the limit succeeds", ok, 0, 0},
			crdtMapStep{crdtOp{merge, 1, 2, 0}, "r1 merges r2", ok, 0, 0},
			crdtMapStep{crdtOp{inc, 1, mk(big, 1), 1}, "another actor adds 1", ok, 0, 0},
			crdtMapStep{crdtOp{has, 1, mk(big, 0), 0}, "big = 2^32", ok, 1, top + 1},
			crdtMapStep{crdtOp{inc, 2, mk(k, 1), 3}, "actor out of range", actorOutOfRange, 0, 0},
			crdtMapStep{crdtOp{incDelta, 2, mk(k, 1), 3}, "actor out of range, delta form", actorOutOfRange, 0, 0},
		)
		steps = append(steps, sync()...)
		for r := uint64(0); r < 3; r++ {
			steps = append(steps,
				crdtMapStep{crdtOp{has, r, mk(k, 0), 0}, "k after convergence", ok, 1, 0},
				crdtMapStep{crdtOp{has, r, mk(other, 0), 0}, "other after convergence", ok, 1, 9},
				crdtMapStep{crdtOp{has, r, mk(big, 0), 0}, "big after convergence", ok, 1, top + 1})
		}
		if _, groups := crdtMapScenario(t, "crdt_ormap_counter_scenarios", roomy, steps); groups != 1 {
			t.Fatalf("after anti-entropy the replicas form %d groups, want 1", groups)
		}
	})

	// Full: two replicas, two entries, one dead slot. The store is emptied
	// between the three value kinds. A failed call writes nothing (the
	// model comparison checks the whole state on every line).
	t.Run("crdt_ormap_full", func(t *testing.T) {
		t.Parallel()
		steps := []crdtMapStep{
			{crdtOp{put, 0, mk(1, 1), 0}, "put key 1", ok, 0, 0},
			{crdtOp{put, 0, mk(2, 1), 0}, "put key 2", ok, 0, 0},
			{crdtOp{put, 0, mk(3, 1), 0}, "a third key does not fit", full, 0, 0},
			{crdtOp{putDelta, 0, mk(3, 1), 0}, "nor as a delta", full, 0, 0},
			{crdtOp{put, 0, mk(1, 2), 0}, "replacing a key fits", ok, 0, 0},
			{crdtOp{put, 1, mk(1, 9), 1}, "r1 puts key 1 concurrently", ok, 0, 0},
			{crdtOp{merge, 0, 1, 0}, "the merge would hold three entries", full, 0, 0},
			{crdtOp{remove, 0, mk(2, 0), 0}, "remove key 2", ok, 0, 0},
			{crdtOp{merge, 0, 1, 0}, "now the merge fits: two siblings", ok, 0, 0},
			{crdtOp{span, 0, mk(1, 0), 0}, "two siblings of key 1", ok, 0, 2},
			{crdtOp{putDelta, 0, mk(1, 5), 0}, "two replaced entries, one dead slot", full, 0, 0},
			{crdtOp{removeDelta, 0, mk(1, 0), 0}, "two removed entries, one dead slot", full, 0, 0},
			{crdtOp{span, 0, mk(1, 0), 0}, "the failed calls removed nothing", ok, 0, 2},
			{crdtOp{remove, 0, mk(1, 0), 0}, "the plain removal needs no dead slot", ok, 0, 0},
			// Counters.
			{crdtOp{inc, 0, mk(1, 4), 0}, "add 4 to key 1", ok, 0, 0},
			{crdtOp{inc, 0, mk(2, 4), 0}, "add 4 to key 2", ok, 0, 0},
			{crdtOp{inc, 0, mk(3, 1), 0}, "a third counter does not fit", full, 0, 0},
			{crdtOp{incDelta, 0, mk(3, 1), 0}, "nor as a delta", full, 0, 0},
			{crdtOp{inc, 0, mk(1, 1), 0}, "an increment of an own entry fits a full store", ok, 0, 0},
			{crdtOp{incDelta, 0, mk(1, 1), 0}, "and as a delta, with one dead entry", ok, 1, 1},
			{crdtOp{has, 0, mk(1, 0), 0}, "key 1 = 6", ok, 1, 6},
			{crdtOp{has, 0, mk(2, 0), 0}, "key 2 = 4", ok, 1, 4},
			{crdtOp{remove, 0, mk(1, 0), 0}, "remove key 1", ok, 0, 0},
			{crdtOp{remove, 0, mk(2, 0), 0}, "remove key 2", ok, 0, 0},
			// Sets.
			{crdtOp{setAdd, 0, mk(1, 1), 0}, "add 1 to key 1", ok, 0, 0},
			{crdtOp{setAdd, 0, mk(1, 2), 0}, "add 2 to key 1", ok, 0, 0},
			{crdtOp{setAdd, 0, mk(1, 3), 0}, "a third element does not fit", full, 0, 0},
			{crdtOp{setAddDelta, 0, mk(2, 1), 0}, "nor an element of another key", full, 0, 0},
			{crdtOp{removeDelta, 0, mk(1, 0), 0}, "removing a key of two entries with one dead slot", full, 0, 0},
			{crdtOp{setRmDelta, 0, mk(1, 1), 0}, "removing one element fits", ok, 0, 1},
			{crdtOp{setAdd, 0, mk(1, 3), 0}, "and makes room", ok, 0, 0},
			{crdtOp{has, 0, mk(1, 0), 0}, "key 1 holds 2 and 3", ok, 1, 5},
		}
		cfg := crdtDotsConfig{replicas: 2, capacity: 2, cloudCap: 4, deadCap: 1}
		model, _ := crdtMapScenario(t, "crdt_ormap_full", cfg, steps)
		if n := len(model.states[0].entries); n != 2 {
			t.Fatalf("final state holds %d entries, want 2", n)
		}
	})
}
