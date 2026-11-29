package compiler

import (
	"fmt"
	"math/big"
	"math/rand"
	"strings"
	"testing"
)

// The bounded (escrow) counter of the crdt package against a Go model of
// Balegas et al., "Extending Eventually Consistent Cloud Services with
// Numeric Invariants" (SRDS 2015), section III-B, figure 2, with the bound
// K = 0 (see e2e_stdlib_crdt_test.go for the harness). Each replica is one
// actor. The model computes over unbounded integers, so the checked
// arithmetic of the package is compared with the mathematical definition.

// crdtBCounterDriver keeps one bounded counter per replica. After every
// operation it prints three result words, the replica's whole state, the
// value, the local rights of every actor, and the actor count.
const crdtBCounterDriver = `
all_zero: (src: []u64): Bool {
  ok: Bool = true
  i: u32 = 0
  while i < len(src) {
    ok = ok && src[i] == u64(0)
    i = i + u32(1)
  }
  ok
}

main: (): i32 {
  bc: [$RW]u64
  w: [$W]u64
  s: [$W]u64
  short: [$WM1]u64
  trace: [$TLEN]u64 = [$TLEN]u64{ $TRACE }
  t: u32 = 0
  while t < u32($NOPS) {
    op: u64 = trace[t * u32(4)]
    r: u32 = u32_trunc_u64(trace[t * u32(4) + u32(1)])
    x: u64 = trace[t * u32(4) + u32(2)]
    y: u64 = trace[t * u32(4) + u32(3)]
    source: u32 = op == u64(3) ? u32_trunc_u64(x) | u32(0)
    code: u64 = 0
    q1: u64 = 0
    q2: u64 = 0
    copy_words(span(&w), u32(0), view(&bc), r * u32($W), u32($W))
    copy_words(span(&s), u32(0), view(&bc), source * u32($W), u32($W))
    op == u64(0) ? {
      res: Result[u64, crdt.Error] = crdt.bcounter_inc(span(&w), u32_trunc_u64(y), x)
      code = code_u64(res)
      q1 = value_u64(res, u64(0))
    }
    op == u64(1) ? {
      res: Result[u64, crdt.Error] = crdt.bcounter_dec(span(&w), u32_trunc_u64(y), x)
      code = code_u64(res)
      q1 = value_u64(res, u64(0))
    }
    op == u64(2) ? {
      // y is the receiver; y >= 100 makes the sender out of range.
      sender: u32 = y >= u64(100) ? u32($R) | r
      receiver: u32 = y >= u64(100) ? u32_trunc_u64(y - u64(100)) | u32_trunc_u64(y)
      res: Result[u64, crdt.Error] = crdt.bcounter_transfer(span(&w), sender, receiver, x)
      code = code_u64(res)
      q1 = value_u64(res, u64(0))
    }
    op == u64(3) ? {
      res: Result[u32, crdt.Error] = crdt.bcounter_merge(span(&w), view(&s))
      code = code_u32(res)
      q1 = u64(value_u32(res, u32(0)))
    }
    op == u64(4) ? {
      // An array that is not n*n + n words long: nothing may be written.
      into: Result[u32, crdt.Error] = crdt.bcounter_merge(span(&w), view(&short))
      code = code_u32(into)
      from: Result[u32, crdt.Error] = crdt.bcounter_merge(span(&short), view(&w))
      q1 = code_u32(from)
      made: Result[u64, crdt.Error] = crdt.bcounter_inc(span(&short), u32(0), x)
      used: Result[u64, crdt.Error] = crdt.bcounter_dec(span(&short), u32(0), u64(0))
      moved: Result[u64, crdt.Error] = crdt.bcounter_transfer(span(&short), u32(0), u32(1), u64(0))
      total: Result[u64, crdt.Error] = crdt.bcounter_value(view(&short))
      rights: Result[u64, crdt.Error] = crdt.bcounter_local(view(&short), u32(0))
      count: Result[u32, crdt.Error] = crdt.bcounter_actors(view(&short))
      q2 = code_u64(made) + u64(16) * code_u64(used) + u64(256) * code_u64(moved) + u64(4096) * code_u64(total) + u64(65536) * code_u64(rights) + u64(1048576) * code_u32(count)
      assert(all_zero(view(&short)))
    }
    copy_words(span(&bc), r * u32($W), view(&w), u32(0), u32($W))
    emit(code)
    emit(q1)
    emit(q2)
    i: u32 = 0
    while i < u32($W) {
      emit(w[i])
      i = i + u32(1)
    }
    value: Result[u64, crdt.Error] = crdt.bcounter_value(view(&w))
    emit(code_u64(value))
    emit(value_u64(value, u64(0)))
    i = u32(0)
    while i < u32($R) {
      rights: Result[u64, crdt.Error] = crdt.bcounter_local(view(&w), i)
      emit(code_u64(rights))
      emit(value_u64(rights, u64(0)))
      i = i + u32(1)
    }
    beyond: Result[u64, crdt.Error] = crdt.bcounter_local(view(&w), u32($R))
    emit(code_u64(beyond))
    count: Result[u32, crdt.Error] = crdt.bcounter_actors(view(&w))
    emit(code_u32(count))
    emit(u64(value_u32(count, u32(0))))
    newline()
    t = t + u32(1)
  }
  42
}
`

func crdtBCounterProgram(replicas int, ops []crdtOp) string {
	words := replicas*replicas + replicas
	r := strings.NewReplacer(
		"$RW", fmt.Sprint(replicas*words),
		"$WM1", fmt.Sprint(words-1),
		"$W", fmt.Sprint(words),
		"$R", fmt.Sprint(replicas),
		"$TLEN", fmt.Sprint(4*len(ops)),
		"$NOPS", fmt.Sprint(len(ops)),
		"$TRACE", crdtTraceLiteral(ops),
	)
	return crdtDriverPrelude + r.Replace(crdtBCounterDriver)
}

// crdtBCounter is one replica of the model: the rights matrix and the
// consumed vector of figure 2.
type crdtBCounter struct {
	rights [][]uint64
	used   []uint64
}

var crdtU64Max = new(big.Int).SetUint64(^uint64(0))

func crdtBig(v uint64) *big.Int { return new(big.Int).SetUint64(v) }

// local is localRights() of figure 2 over the integers: the rights held
// (created plus received) and the rights spent (given plus consumed).
func (c *crdtBCounter) local(actor int) (held, spent *big.Int) {
	held, spent = crdtBig(c.rights[actor][actor]), crdtBig(c.used[actor])
	for j := range c.used {
		if j != actor {
			held.Add(held, crdtBig(c.rights[j][actor]))
			spent.Add(spent, crdtBig(c.rights[actor][j]))
		}
	}
	return held, spent
}

// value is value() of figure 2 with K = 0, as created and consumed totals.
func (c *crdtBCounter) value() (created, consumed *big.Int) {
	created, consumed = new(big.Int), new(big.Int)
	for i := range c.used {
		created.Add(created, crdtBig(c.rights[i][i]))
		consumed.Add(consumed, crdtBig(c.used[i]))
	}
	return created, consumed
}

// crdtBCounterDifference is the package's checked reading of plus - minus.
func crdtBCounterDifference(plus, minus *big.Int) (uint64, uint64) {
	switch {
	case plus.Cmp(crdtU64Max) > 0 || minus.Cmp(crdtU64Max) > 0:
		return crdtOverflow, 0
	case minus.Cmp(plus) > 0:
		return crdtInvalid, 0
	}
	return crdtOk, new(big.Int).Sub(plus, minus).Uint64()
}

type crdtBCounterModel struct {
	replicas int
	states   []*crdtBCounter
}

func newCrdtBCounterModel(replicas int) *crdtBCounterModel {
	m := &crdtBCounterModel{replicas: replicas}
	for i := 0; i < replicas; i++ {
		c := &crdtBCounter{used: make([]uint64, replicas)}
		for j := 0; j < replicas; j++ {
			c.rights = append(c.rights, make([]uint64, replicas))
		}
		m.states = append(m.states, c)
	}
	return m
}

// spend is the guard shared by decrement and transfer: the amount must not
// exceed the local rights.
func (c *crdtBCounter) spend(actor int, amount uint64) uint64 {
	code, rights := crdtBCounterDifference(c.local(actor))
	if code != crdtOk {
		return code
	}
	if amount > rights {
		return crdtInsufficient
	}
	return crdtOk
}

func (m *crdtBCounterModel) step(o crdtOp) string {
	s := m.states[o.r]
	var code, q1, q2 uint64
	switch o.op {
	case 0:
		if o.y >= uint64(m.replicas) {
			code = crdtActorOutOfRange
		} else {
			code, q1 = crdtCheckedInc(s.rights[o.y], int(o.y), o.x)
		}
	case 1:
		if o.y >= uint64(m.replicas) {
			code = crdtActorOutOfRange
		} else if code = s.spend(int(o.y), o.x); code == crdtOk {
			code, q1 = crdtCheckedInc(s.used, int(o.y), o.x)
		}
	case 2:
		from, to := o.r, o.y
		if o.y >= 100 {
			from, to = uint64(m.replicas), o.y-100
		}
		switch {
		case from >= uint64(m.replicas) || to >= uint64(m.replicas):
			code = crdtActorOutOfRange
		case from == to:
			code = crdtInvalid
		default:
			if code = s.spend(int(from), o.x); code == crdtOk {
				code, q1 = crdtCheckedInc(s.rights[from], int(to), o.x)
			}
		}
	case 3:
		other := m.states[o.x]
		for i := range s.used {
			s.used[i] = max(s.used[i], other.used[i])
			for j := range s.used {
				s.rights[i][j] = max(s.rights[i][j], other.rights[i][j])
			}
		}
		q1 = uint64(m.replicas*m.replicas + m.replicas)
	case 4:
		code, q1 = crdtShapeMismatch, crdtShapeMismatch
		q2 = crdtShapeMismatch * (1 + 16 + 256 + 4096 + 65536 + 1048576)
	}
	words := []uint64{code, q1, q2}
	for _, row := range s.rights {
		words = append(words, row...)
	}
	words = append(words, s.used...)
	valueCode, value := crdtBCounterDifference(s.value())
	words = append(words, valueCode, value)
	for i := 0; i < m.replicas; i++ {
		localCode, local := crdtBCounterDifference(s.local(i))
		words = append(words, localCode, local)
	}
	return crdtLine(append(words, crdtActorOutOfRange, crdtOk, uint64(m.replicas)))
}

// checkInvariant is the numeric invariant over the integers, at every
// replica: the value is not negative, and no actor has spent more than it
// holds in that replica's view.
func (m *crdtBCounterModel) checkInvariant(t *testing.T, at int) {
	t.Helper()
	for r, s := range m.states {
		if created, consumed := s.value(); consumed.Cmp(created) > 0 {
			t.Fatalf("operation %d: replica %d has value %s - %s < 0", at, r, created, consumed)
		}
		for i := 0; i < m.replicas; i++ {
			if held, spent := s.local(i); spent.Cmp(held) > 0 {
				t.Fatalf("operation %d: replica %d sees actor %d with rights %s - %s < 0", at, r, i, held, spent)
			}
		}
	}
}

// crdtBCounterTrace is random increments, decrements, transfers and merges.
// Amounts are small, so decrements and transfers both succeed and run out of
// rights; the last quarter adds amounts near 2^63, which overflow a word,
// the rights of an actor, and the value.
func crdtBCounterTrace(random *rand.Rand, replicas, length int) []crdtOp {
	var ops []crdtOp
	replica := func() uint64 { return uint64(random.Intn(replicas)) }
	for len(ops) < length {
		r := replica()
		actor := r
		if random.Intn(40) == 0 {
			actor = uint64(replicas) // out of range
		}
		amount := uint64(random.Intn(24))
		if len(ops) > 3*length/4 && random.Intn(8) == 0 {
			amount = 1<<63 - uint64(random.Intn(3))
		}
		switch random.Intn(10) {
		case 0, 1:
			ops = append(ops, crdtOp{0, r, amount, actor})
		case 2, 3, 4:
			ops = append(ops, crdtOp{1, r, amount, actor})
		case 5, 6:
			to := replica() // the sender itself now and then: Invalid
			switch random.Intn(30) {
			case 0:
				to = uint64(replicas)
			case 1:
				to += 100 // sender out of range
			}
			ops = append(ops, crdtOp{2, r, amount, to})
		case 7, 8:
			merge := crdtOp{3, r, replica(), 0}
			ops = append(ops, merge)
			if random.Intn(3) == 0 {
				ops = append(ops, merge) // delivered twice
			}
		case 9:
			if random.Intn(4) == 0 {
				ops = append(ops, crdtOp{4, r, amount, 0})
			}
		}
	}
	return ops
}

func TestE2EStdlibCrdtBCounter(t *testing.T) {
	names := map[uint64]string{0: "bcounter_inc", 1: "bcounter_dec", 2: "bcounter_transfer", 3: "bcounter_merge", 4: "shape mismatch"}
	for _, replicas := range []int{3, 4, 5} {
		name := fmt.Sprintf("crdt_bcounter_%d", replicas)
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			random := rand.New(rand.NewSource(int64(4219 * replicas)))
			ops := crdtBCounterTrace(random, replicas, 900)
			// Final anti-entropy, twice, the second round in the opposite order.
			for round := 0; round < 2; round++ {
				for i := 0; i < replicas; i++ {
					for j := 0; j < replicas; j++ {
						if i != j && round == 0 {
							ops = append(ops, crdtOp{3, uint64(i), uint64(j), 0})
						} else if i != j {
							ops = append(ops, crdtOp{3, uint64(replicas - 1 - i), uint64(replicas - 1 - j), 0})
						}
					}
				}
			}
			model := newCrdtBCounterModel(replicas)
			want := make([]string, len(ops))
			codes := map[uint64]int{}
			succeeded := map[uint64]int{}
			queryOverflow := 0
			for i, o := range ops {
				before := fmt.Sprint(*model.states[o.r])
				want[i] = model.step(o)
				model.checkInvariant(t, i)
				var code uint64
				fmt.Sscanf(want[i][:16], "%x", &code)
				codes[code]++
				if code == crdtOk {
					succeeded[o.op]++
				} else if after := fmt.Sprint(*model.states[o.r]); after != before {
					t.Fatalf("operation %d: the model changed state on error %d", i, code)
				}
				if valueCode, _ := crdtBCounterDifference(model.states[o.r].value()); valueCode == crdtOverflow {
					queryOverflow++
				}
			}
			t.Logf("%d operations, result codes %v, successes by operation %v, value overflows %d", len(ops), codes, succeeded, queryOverflow)
			for _, code := range []uint64{crdtShapeMismatch, crdtActorOutOfRange, crdtOverflow, crdtInvalid, crdtInsufficient} {
				if codes[code] == 0 {
					t.Fatalf("trace never produced error code %d", code)
				}
			}
			for op := uint64(0); op <= 3; op++ {
				if succeeded[op] < 20 {
					t.Fatalf("%s succeeded only %d times", names[op], succeeded[op])
				}
			}
			if queryOverflow == 0 {
				t.Fatalf("trace never overflowed the value")
			}
			got := crdtRun(t, name, crdtBCounterProgram(replicas, ops))
			describe := func(i int) string {
				return fmt.Sprintf("%s r=%d x=%d y=%d", names[ops[i].op], ops[i].r, ops[i].x, ops[i].y)
			}
			crdtCompareLines(t, name, got, want, describe)
			// After anti-entropy every replica holds the same words and
			// answers every query alike: everything after the result words.
			lines := strings.Split(strings.TrimRight(got, "\n"), "\n")
			last := map[uint64]string{}
			for i, o := range ops {
				last[o.r] = lines[i][3*17:]
			}
			for r := 1; r < replicas; r++ {
				if last[uint64(r)] != last[0] {
					t.Fatalf("replicas 0 and %d did not converge:\n%s\n%s", r, last[0], last[uint64(r)])
				}
			}
		})
	}
}
