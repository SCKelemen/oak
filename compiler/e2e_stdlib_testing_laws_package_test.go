package compiler

import "testing"

// The ready-made test properties (docs/spec/111-test-properties.md):
// testing/laws and testing/consistency load through the module system as
// qualified library packages and run in the interpreter. Both import
// testing (the reporting boundary and the choice tape), so the native
// lane is the test runner's — testrunner/laws_example_test.go and
// testrunner/consistency_example_test.go run the same packages through
// the C backend under `oak test`.
//
// Every law here holds, so no reporting extern is reached. The laws are
// instantiated at a scalar and at a record in one program: a generic
// library function must specialize at more than one type.
const testingLawsProgram = `package main
import(std)
import(testing)
import("testing/laws")
import("sort")
byteops := import("bytes")
import("testing/simulation")
import("testing/consistency")

eq_u64: (a: u64, b: u64): Bool = a == b
le_u64: (a: u64, b: u64): Bool = a <= b
max_u64: (a: u64, b: u64): u64 = a < b ? b | a
min_u64: (a: u64, b: u64): u64 = b < a ? b | a

Pair: type = struct { hi: u32, lo: u32 }
pair_eq: (a: Pair, b: Pair): Bool = a.hi == b.hi && a.lo == b.lo
pair_join: (a: Pair, b: Pair): Pair = Pair { hi: a.hi < b.hi ? b.hi | a.hi, lo: a.lo < b.lo ? b.lo | a.lo }
pair_le: (a: Pair, b: Pair): Bool = a.hi <= b.hi && a.lo <= b.lo
pair_key_order: (row: Pair, key: u32): Ordering =
  row.hi < key ? .Less | (row.hi == key ? .Equal | .Greater)

pair_order: (a: Pair, b: Pair): Ordering = pair_key_order(a, b.hi)

band: (k: u32, x: u8): Bool {
  k == u32(0) ? { x < u8(10) } | { x >= u8(10) }
}
byte_at: (i: u32): u8 = u8_trunc_u32(i)
byte_view_le: (a: []u8, b: []u8): Bool = byteops.compare(a, b) <= i32(0)

// A grow-only register: a command raises the state to its value.
raise: (s: [*]Pair, c: TestCommand): u64 {
  s[0] = pair_join(s[0], Pair { hi: c.target, lo: c.value })
  u64(s[0].hi)
}

register: (state: u64, op: simulation.Op): Option[u64] {
  op.kind == u32(0) ? { .Some(op.arg) } | {
    op.done == simulation.PENDING || op.ret == state ? { .Some(state) } | { .None }
  }
}

main: (): i32 {
  laws.law_lattice(u64(3), u64(9), u64(5), max_u64, min_u64, eq_u64, u32(1))
  laws.law_join_order(u64(3), u64(9), u64(5), max_u64, le_u64, eq_u64, u32(2))
  laws.law_total_order(u64(3), u64(9), u64(5), le_u64, eq_u64, u32(3))
  a: Pair = Pair { hi: u32(1), lo: u32(7) }
  b: Pair = Pair { hi: u32(4), lo: u32(2) }
  c: Pair = Pair { hi: u32(0), lo: u32(9) }
  laws.law_join_semilattice(a, b, c, pair_join, pair_eq, u32(4))
  laws.law_join_order(a, b, c, pair_join, pair_le, pair_eq, u32(5))
  laws.law_partial_order(a, b, c, pair_le, pair_eq, u32(6))
  laws.law_bounded_join(Pair { hi: u32(0), lo: u32(0) }, a, pair_join, pair_eq, u32(7))
  laws.law_partition_all(byte_at, u32(256), band, u32(2), u32(8), u32(9))

  state: [1]Pair
  state[0] = a
  command: TestCommand = TestCommand { kind: u32(0), target: u32(6), value: u32(1) }
  laws.law_op_idempotent(span(&state), command, raise, pair_eq, u32(10))
  laws.law_state_convergent(span(&state), b, c, command, raise, pair_join, pair_eq, u32(11))
  tape: [1]TestChoices
  bytes: [16]u8
  i: u32 = u32(0)
  while i < u32(16) {
    bytes[i] = u8_trunc_u32(i * u32(37) + u32(11))
    i = i + u32(1)
  }
  keys: []u8 = view(&bytes)
  laws.law_total_order_views(keys[0:7], keys[0:8], keys, byte_view_le, byteops.equal, u32(13))
  laws.law_comparator_views(keys[0:7], keys[0:8], keys, byteops.order, u32(15))
  laws.law_comparator(a, Pair { hi: a.hi, lo: b.lo }, c, pair_order, u32(16))
  rows: [3]Pair = [a, b, b]
  window: []Pair = view(&rows)[1:3]
  claimed: u32 = laws.checked_first_true(len(window), fn(j: u32): Bool = window[j].hi >= b.hi, u32(17))
  assert(claimed == u32(0))
  visits: [1]u32
  next: [*]u32 = span(&visits)
  laws.law_first_true(len(window), claimed, fn(j: u32): Bool {
    assert(next[0] == j)
    next[0] = j + u32(1)
    window[j].hi >= b.hi
  }, u32(18))
  assert(next[0] == len(window))
  bounds: sort.SortRange = sort.sort_equal_range_by(window, u32(4), pair_key_order)
  laws.law_equal_range_by(window, u32(4), bounds, pair_key_order, u32(14))
  commands: [3]TestCommand = [command, TestCommand { kind: u32(0), target: u32(2), value: u32(8) }, TestCommand { kind: u32(0), target: u32(9), value: u32(0) }]
  replicas: [2]Pair
  replicas[0] = a
  replicas[1] = a
  laws.law_converges(span(&replicas), view(&commands), span(&tape), view(&bytes), raise, pair_eq, u32(12))
  fuse: [1]laws.Fuse
  fuse[0] = laws.fuse_after(u32(1))
  fused: Bool = laws.fuse_step(span(&fuse)) && !laws.fuse_step(span(&fuse)) && !laws.fuse_step(span(&fuse))

  // A stale read: not linearizable, sequentially consistent, serializable.
  hs: [1]simulation.History
  h: [*]simulation.History = span(&hs)
  simulation.history_init(h)
  memo: [256]u64
  w: u32 = simulation.invoke(h, u32(0), u32(0), u64(1))
  simulation.respond(h, w, u64(0))
  r: u32 = simulation.invoke(h, u32(1), u32(1), u64(0))
  simulation.respond(h, r, u64(0))
  lin: consistency.Verdict = consistency.linearizable(h, u64(0), register, span(&memo), u32(10000))
  seq: consistency.Verdict = consistency.sequential(h, u64(0), register, span(&memo), u32(10000))
  ser: consistency.Verdict = consistency.serializable(h, u64(0), register, span(&memo), u32(10000))
  short: consistency.Verdict = consistency.linearizable(h, u64(0), register, span(&memo), u32(0))
  orders: Bool = lin.result == consistency.VIOLATION && lin.op == r && seq.result == consistency.HOLDS && ser.result == consistency.HOLDS && short.result == consistency.UNKNOWN && !consistency.holds(short)

  // A session that loses a write it had read.
  simulation.history_init(h)
  add: u32 = simulation.invoke(h, u32(0), consistency.ADD, u64(0))
  simulation.respond(h, add, u64(0))
  first: u32 = simulation.invoke(h, u32(1), consistency.READ, u64(0))
  simulation.respond(h, first, u64(1))
  second: u32 = simulation.invoke(h, u32(1), consistency.READ, u64(0))
  simulation.respond(h, second, u64(0))
  mr: consistency.Verdict = consistency.monotonic_reads(h)
  observations: Bool = mr.result == consistency.VIOLATION && mr.op == second && mr.other == add && consistency.holds(consistency.read_your_writes(h)) && consistency.holds(consistency.consistent_prefix(h)) && !consistency.holds(consistency.causal(h))

  fused && orders && observations ? 42 | 1
}
`

func TestE2EStdlibTestingLawsPackageInterpreted(t *testing.T) {
	root := writeModule(t, map[string]string{
		"oak.mod":  "module example.com/testing_laws\noak 0.1.0\n",
		"main.oak": testingLawsProgram,
	})
	if got := interpretModule(t, root); got != 42 {
		t.Fatalf("main() returned %d, want 42", got)
	}
}
