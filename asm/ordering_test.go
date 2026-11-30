package asm

import (
	"slices"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
)

// Loads among system effects, fences off the top level, and the ordering
// strength of atomic accesses (docs/spec/94-assembler.md §8 "System
// effects", docs/spec/65-machine-memory.md section 7a).

const (
	readDecl = "apply: (v: [*]u64) -> ()"
	readBind = "  system\n  bind x0, w1 = v\n  clobber x9\n"
	readTrap = "  ret\ntrap:\n  brk #1"
)

// A load has a place among the events: it never crosses one.
func TestVerifySystemEffectsPlaceLoads(t *testing.T) {
	before := "{\n  assert(len(v) >= u32(1))\n  x: u64 = v[0]\n  arm64.isb()\n  arm64.write_hcr_el2(x)\n}"
	after := "{\n  assert(len(v) >= u32(1))\n  arm64.isb()\n  x: u64 = v[0]\n  arm64.write_hcr_el2(x)\n}"
	loadFirst := readBind + "  cbz w1, trap\n  ldr x9, [x0]\n  isb\n  msr hcr_el2, x9\n" + readTrap
	loadLast := readBind + "  cbz w1, trap\n  isb\n  ldr x9, [x0]\n  msr hcr_el2, x9\n" + readTrap

	// The controls: the load where the Oak body has it.
	requireSystemProof(t, "load before the barrier", verifyCase(t, readDecl, before, loadFirst), "isb", "msr hcr_el2")
	requireSystemProof(t, "load after the barrier", verifyCase(t, readDecl, after, loadLast), "isb", "msr hcr_el2")
	// A load with no event after it has no place to keep.
	requireSystemProof(t, "load after every event",
		verifyCase(t, "last: (v: [*]u64, w: [*]u64) -> ()", "{\n  assert(len(v) >= u32(1))\n  assert(len(w) >= u32(1))\n  arm64.isb()\n  w[0] = v[0]\n}",
			"  bind x0, w1 = v\n  bind x2, w3 = w\n  clobber x9\n  cbz w1, trap\n  cbz w3, trap\n  isb\n  ldr x9, [x0]\n  str x9, [x2]\n"+readTrap),
		"isb")

	cases := []struct {
		name          string
		decl, oak, as string
		reason        string
	}{
		{"a load moved below the barrier", readDecl, before, loadLast,
			"the loads before effect 1 of 2 (isb) are not proven the same ordered loads on both sides (0 on the machine, 1 in the Oak body)"},
		{"a load moved above the barrier", readDecl, after, loadFirst,
			"the loads before effect 1 of 2 (isb) are not proven the same ordered loads on both sides (1 on the machine, 0 in the Oak body)"},
		{"a load moved below a translation change", "swap: (v: [*]u64, t: u64) -> ()",
			"{\n  assert(len(v) >= u32(1))\n  x: u64 = v[0]\n  arm64.write_vttbr_el2(t)\n  arm64.write_hcr_el2(x)\n}",
			"  system\n  bind x0, w1 = v\n  bind x2 = t\n  clobber x9\n  cbz w1, trap\n  msr vttbr_el2, x2\n  ldr x9, [x0]\n  msr hcr_el2, x9\n" + readTrap,
			"the loads before effect 1 of 2 (msr vttbr_el2)"},
		{"a load moved below an invalidation", readDecl,
			"{\n  assert(len(v) >= u32(1))\n  x: u64 = v[0]\n  arm64.tlbi_vmalls12e1is()\n  arm64.write_hcr_el2(x)\n}",
			readBind + "  cbz w1, trap\n  tlbi vmalls12e1is\n  ldr x9, [x0]\n  msr hcr_el2, x9\n" + readTrap,
			"the loads before effect 1 of 2 (tlbi vmalls12e1is)"},
		{"a load repeated after the barrier", readDecl, before,
			readBind + "  cbz w1, trap\n  ldr x9, [x0]\n  isb\n  ldr x9, [x0]\n  msr hcr_el2, x9\n" + readTrap,
			"the loads before effect 2 of 2 (msr hcr_el2) are not proven the same ordered loads on both sides (2 on the machine, 1 in the Oak body)"},
		{"another cell loaded before the barrier", "pick: (v: [*]u64) -> ()",
			"{\n  assert(len(v) >= u32(2))\n  x: u64 = v[0]\n  y: u64 = v[1]\n  arm64.isb()\n  arm64.write_hcr_el2(x)\n  arm64.write_vttbr_el2(y)\n}",
			"  system\n  bind x0, w1 = v\n  clobber x9, x10\n  cmp w1, #2\n  b.lo trap\n  ldr x10, [x0, #8]\n  ldr x9, [x0]\n  isb\n  msr hcr_el2, x9\n  msr vttbr_el2, x10\n" + readTrap,
			"load 1 before effect 1 of 3 (isb) is not proven the same load on both sides"},
	}
	for _, test := range cases {
		t.Run(test.name, func(t *testing.T) {
			verdict := verifyCase(t, test.decl, test.oak, test.as)
			if verdict.Kind != VerdictTrusted || !strings.Contains(verdict.Message, test.reason) {
				t.Fatalf("got %s: %s\nwant trusted naming %q", verdict.Kind, verdict.Message, test.reason)
			}
			if len(verdict.SystemEffects) != 0 {
				t.Fatalf("a trusted verdict names no proven system effects: %q", verdict.SystemEffects)
			}
		})
	}
}

// verifyWithHelper verifies a caller whose machine body may call the
// helper `sync`, whose Oak body is given.
func verifyWithHelper(t *testing.T, decl, oakBody, asmBody, helper string) Verdict {
	t.Helper()
	unit, errs := ParseUnit("v.oakasm", decl+" = {\n"+asmBody+"\n}\n")
	if len(errs) != 0 {
		t.Fatal(errs)
	}
	sig, err := parseSignature(decl)
	if err != nil {
		t.Fatal(err)
	}
	callee, err := parseSignatureWithBody(helper)
	if err != nil {
		t.Fatal(err)
	}
	unit.Functions[0].Callees = map[string]*ast.FunctionStatement{"sync": callee}
	if findings := Check(unit.Functions[0], sig, map[string]bool{"sync": true}); len(findings) != 0 {
		t.Fatalf("checker: %v", findings)
	}
	spec, err := parseSignatureWithBody(decl + " = " + oakBody)
	if err != nil {
		t.Fatal(err)
	}
	return Verify(unit.Functions[0], sig, spec.Body)
}

// A fence the Oak lowering passes over is compared against nothing unless
// the machine reaches it by a real call to the same callee.
func TestVerifyFencesOffTheTopLevel(t *testing.T) {
	const helper = "sync: () -> () {\n  atomic_fence_seq_cst()\n}"
	const frame = "  clobber x29, x30\n  frame 16\n  sub sp, sp, #16\n  stp x29, x30, [sp]\n"
	const leave = "  ldp x29, x30, [sp]\n  add sp, sp, #16\n  ret"

	// The helper itself: its top-level fence is its own event.
	requireSystemProof(t, "the helper", verifyCase(t, "sync: () -> ()", "{\n  atomic_fence_seq_cst()\n}", "  dmb ish\n  ret"), "dmb ish")

	// The legitimate case: the machine calls the helper. The caller is
	// proven relative to the helper (Verdict.Callees), whose own verdict
	// carries the fence; the caller claims no system effect of its own.
	called := verifyWithHelper(t, "caller: () -> ()", "{\n  sync()\n}", frame+"  bl sync\n"+leave, helper)
	if called.Kind != VerdictProven || !slices.Contains(called.Callees, "sync") || len(called.SystemEffects) != 0 {
		t.Fatalf("a caller reaching the fence by a real call must be proven relative to sync, got %s %q %q: %s", called.Kind, called.Callees, called.SystemEffects, called.Message)
	}

	cases := []struct {
		name          string
		decl, oak, as string
		helper        string
		reason        string
	}{
		{"a fence under a conditional, no barrier on the machine", "maybe: (c: u64) -> ()",
			"{\n  c > u64(0) ? { atomic_fence_seq_cst() } | { }\n}", "  bind x0 = c\n  ret", "",
			"an atomic fence (dmb ish) the Oak body reaches under a conditional, in a loop or in a value"},
		{"a fence in a value, no barrier on the machine", "pass: (x: u64) -> u64",
			"{\n  atomic_fence_seq_cst()\n  x\n}", "  bind x0 = x\n  ret", "",
			"an atomic fence (dmb ish) the Oak body reaches under a conditional, in a loop or in a value"},
		{"a fence in a loop, no barrier on the machine", "spin: (n: u32) -> u32",
			"{\n  i: u32 = 0\n  while i < n {\n    atomic_fence_seq_cst()\n    i = i + u32(1)\n  }\n  i\n}",
			"  bind w0 = n\n  ret", "",
			""},
		{"a fence through an inlined call, no barrier on the machine", "caller: () -> ()",
			"{\n  sync()\n}", "  ret", helper,
			"an atomic fence the Oak body reaches through a call (sync: dmb ish) that the machine body does not make as a call"},
		{"a fence through a call made once of twice", "caller: () -> ()",
			"{\n  sync()\n  sync()\n}", frame + "  bl sync\n" + leave, helper,
			"an atomic fence the Oak body reaches through a call (sync: dmb ish; sync: dmb ish) that the machine body does not make as a call"},
		{"a fence through an inlined call, the barrier inline", "caller: () -> ()",
			"{\n  sync()\n}", "  dmb ish\n  ret", helper,
			"an atomic fence the Oak body reaches through a call (sync: dmb ish) that the machine body does not make as a call"},
	}
	for _, test := range cases {
		t.Run(test.name, func(t *testing.T) {
			var verdict Verdict
			if test.helper == "" {
				verdict = verifyCase(t, test.decl, test.oak, test.as)
			} else {
				verdict = verifyWithHelper(t, test.decl, test.oak, test.as, test.helper)
			}
			if verdict.Kind == VerdictProven || verdict.Kind == VerdictWitnessed {
				t.Fatalf("a fence compared against nothing must not be proven, got %s: %s", verdict.Kind, verdict.Message)
			}
			if test.reason != "" && (verdict.Kind != VerdictTrusted || !strings.Contains(verdict.Message, test.reason)) {
				t.Fatalf("got %s: %s\nwant trusted naming %q", verdict.Kind, verdict.Message, test.reason)
			}
		})
	}

	// `atomic_fence_relaxed` is not a builtin (the catalog has no relaxed
	// fence): a call to it is an unknown statement, and the body trusted.
	relaxed := verifyCase(t, "none: () -> ()", "{\n  atomic_fence_relaxed()\n}", "  ret")
	if relaxed.Kind != VerdictTrusted || !strings.Contains(relaxed.Message, "an expression statement for its effect") {
		t.Fatalf("a call to a fence the catalog does not have must stay trusted, got %s: %s", relaxed.Kind, relaxed.Message)
	}
}

const (
	cellDecl = "cell: (v: [*]Atomic[u32], i: u32, x: u32) -> u32"
	cellHead = "  bind x0, w1 = v\n  bind w2 = i\n  bind w3 = x\n  clobber x8, x9, x10\n  cmp w2, w1\n  b.hs trap\n  add x8, x0, w2, uxtw #2\n"
	cellTail = "\ntrap:\n  brk #1"
)

// Every row of the atomics table (docs/spec/65-machine-memory.md section
// 7a): the table's form, and any stronger one, is proven; a weaker one is
// a mismatch.
func TestVerifyAtomicOrderingStrength(t *testing.T) {
	loop := func(load, store string) string {
		return "retry:\n  " + load + " w0, [x8]\n  add w9, w0, w3\n  " + store + " w10, w9, [x8]\n  cbnz w10, retry\n  ret"
	}
	casLoop := func(load, store string) string {
		return "retry:\n  " + load + " w0, [x8]\n  cmp w0, w3\n  b.ne fail\n  " + store + " w9, w3, [x8]\n  cbnz w9, retry\n  ret\nfail:\n  clrex\n  ret"
	}
	cases := []struct {
		name, oak, as string
		want          VerdictKind
	}{
		// Loads: relaxed / acquire / seq_cst are ldr / ldar / ldar.
		{"relaxed load, ldr", "atomic_load_relaxed(v[i])", "  ldr w0, [x8]\n  ret", VerdictProven},
		{"relaxed load, ldar", "atomic_load_relaxed(v[i])", "  ldar w0, [x8]\n  ret", VerdictProven},
		{"acquire load, ldar", "atomic_load_acquire(v[i])", "  ldar w0, [x8]\n  ret", VerdictProven},
		{"acquire load, ldapr", "atomic_load_acquire(v[i])", "  ldapr w0, [x8]\n  ret", VerdictProven},
		{"acquire load, ldr", "atomic_load_acquire(v[i])", "  ldr w0, [x8]\n  ret", VerdictMismatch},
		{"seq_cst load, ldar", "atomic_load_seq_cst(v[i])", "  ldar w0, [x8]\n  ret", VerdictProven},
		{"seq_cst load, ldapr", "atomic_load_seq_cst(v[i])", "  ldapr w0, [x8]\n  ret", VerdictMismatch},
		{"seq_cst load, ldr", "atomic_load_seq_cst(v[i])", "  ldr w0, [x8]\n  ret", VerdictMismatch},
		// Stores: relaxed / release / seq_cst are str / stlr / stlr.
		{"relaxed store, str", "{\n  atomic_store_relaxed(v[i], x)\n  x\n}", "  str w3, [x8]\n  mov w0, w3\n  ret", VerdictProven},
		{"relaxed store, stlr", "{\n  atomic_store_relaxed(v[i], x)\n  x\n}", "  stlr w3, [x8]\n  mov w0, w3\n  ret", VerdictProven},
		{"release store, stlr", "{\n  atomic_store_release(v[i], x)\n  x\n}", "  stlr w3, [x8]\n  mov w0, w3\n  ret", VerdictProven},
		{"release store, str", "{\n  atomic_store_release(v[i], x)\n  x\n}", "  str w3, [x8]\n  mov w0, w3\n  ret", VerdictMismatch},
		{"seq_cst store, stlr", "{\n  atomic_store_seq_cst(v[i], x)\n  x\n}", "  stlr w3, [x8]\n  mov w0, w3\n  ret", VerdictProven},
		{"seq_cst store, str", "{\n  atomic_store_seq_cst(v[i], x)\n  x\n}", "  str w3, [x8]\n  mov w0, w3\n  ret", VerdictMismatch},
		// Read-modify-writes: the exclusive pair, acquire when the order
		// acquires, release when it releases; the LSE forms alike.
		{"relaxed fetch-add, ldxr/stxr", "atomic_fetch_add_relaxed(v[i], x)", loop("ldxr", "stxr"), VerdictProven},
		{"acquire fetch-add, ldaxr/stxr", "atomic_fetch_add_acquire(v[i], x)", loop("ldaxr", "stxr"), VerdictProven},
		{"acquire fetch-add, ldxr/stxr", "atomic_fetch_add_acquire(v[i], x)", loop("ldxr", "stxr"), VerdictMismatch},
		{"release fetch-add, ldxr/stlxr", "atomic_fetch_add_release(v[i], x)", loop("ldxr", "stlxr"), VerdictProven},
		{"release fetch-add, ldxr/stxr", "atomic_fetch_add_release(v[i], x)", loop("ldxr", "stxr"), VerdictMismatch},
		{"acq_rel fetch-add, ldaxr/stlxr", "atomic_fetch_add_acq_rel(v[i], x)", loop("ldaxr", "stlxr"), VerdictProven},
		{"acq_rel fetch-add, ldaxr/stxr", "atomic_fetch_add_acq_rel(v[i], x)", loop("ldaxr", "stxr"), VerdictMismatch},
		{"acq_rel fetch-add, ldxr/stlxr", "atomic_fetch_add_acq_rel(v[i], x)", loop("ldxr", "stlxr"), VerdictMismatch},
		{"seq_cst fetch-add, ldaxr/stlxr", "atomic_fetch_add_seq_cst(v[i], x)", loop("ldaxr", "stlxr"), VerdictProven},
		{"seq_cst fetch-add, ldxr/stxr", "atomic_fetch_add_seq_cst(v[i], x)", loop("ldxr", "stxr"), VerdictMismatch},
		{"acq_rel fetch-add, ldaddal", "atomic_fetch_add_acq_rel(v[i], x)", "  ldaddal w3, w0, [x8]\n  ret", VerdictProven},
		{"acq_rel fetch-add, ldadd", "atomic_fetch_add_acq_rel(v[i], x)", "  ldadd w3, w0, [x8]\n  ret", VerdictMismatch},
		{"acq_rel fetch-add, ldadda", "atomic_fetch_add_acq_rel(v[i], x)", "  ldadda w3, w0, [x8]\n  ret", VerdictMismatch},
		{"acq_rel fetch-add, ldaddl", "atomic_fetch_add_acq_rel(v[i], x)", "  ldaddl w3, w0, [x8]\n  ret", VerdictMismatch},
		{"relaxed fetch-add, ldadd", "atomic_fetch_add_relaxed(v[i], x)", "  ldadd w3, w0, [x8]\n  ret", VerdictProven},
		{"acq_rel exchange, swpal", "atomic_exchange_acq_rel(v[i], x)", "  swpal w3, w0, [x8]\n  ret", VerdictProven},
		{"acq_rel exchange, swp", "atomic_exchange_acq_rel(v[i], x)", "  swp w3, w0, [x8]\n  ret", VerdictMismatch},
		// Compare-exchange: the load acquires when either order does, the
		// store releases when the success order does.
		{"acq_rel/acquire cas, ldaxr/stlxr", "atomic_compare_exchange_acq_rel_acquire(v[i], x, x)", casLoop("ldaxr", "stlxr"), VerdictProven},
		{"acq_rel/acquire cas, ldxr/stlxr", "atomic_compare_exchange_acq_rel_acquire(v[i], x, x)", casLoop("ldxr", "stlxr"), VerdictMismatch},
		{"acq_rel/acquire cas, ldaxr/stxr", "atomic_compare_exchange_acq_rel_acquire(v[i], x, x)", casLoop("ldaxr", "stxr"), VerdictMismatch},
		{"acq_rel/acquire cas, casal", "atomic_compare_exchange_acq_rel_acquire(v[i], x, x)", "  mov w9, w3\n  casal w9, w3, [x8]\n  mov w0, w9\n  ret", VerdictProven},
		{"acq_rel/acquire cas, cas", "atomic_compare_exchange_acq_rel_acquire(v[i], x, x)", "  mov w9, w3\n  cas w9, w3, [x8]\n  mov w0, w9\n  ret", VerdictMismatch},
	}
	for _, test := range cases {
		t.Run(test.name, func(t *testing.T) {
			verdict := verifyCase(t, cellDecl, test.oak, cellHead+test.as+cellTail)
			if verdict.Kind != test.want {
				t.Fatalf("got %s, want %s: %s", verdict.Kind, test.want, verdict.Message)
			}
			if test.want == VerdictMismatch && !strings.Contains(verdict.Message, "in the ordering of an atomic access") {
				t.Fatalf("the mismatch must name the ordering: %s", verdict.Message)
			}
		})
	}
}

// The comparison is by span. Where it cannot say a weak access is the one
// an ordered operation needs, the body is trusted, never proven; a
// forwarded load, which has no instruction, is judged by none.
func TestVerifyAtomicOrderingBySpan(t *testing.T) {
	// One span read relaxed and acquiring, each with its right instruction,
	// on one path: the accesses pair in order, and the body is proven.
	mixed := verifyCase(t, cellDecl, "atomic_load_relaxed(v[i]) + atomic_load_acquire(v[i])",
		cellHead+"  ldr w9, [x8]\n  ldar w10, [x8]\n  add w0, w9, w10\n  ret"+cellTail)
	if mixed.Kind != VerdictProven {
		t.Fatalf("mixed orders, each with its instruction, must be proven, got %s: %s", mixed.Kind, mixed.Message)
	}
	// The same two instructions the other way round: the plain load is the
	// acquire load's. Not proven; not definite either (one load is strong
	// enough for one operation), so trusted.
	swapped := verifyCase(t, cellDecl, "atomic_load_relaxed(v[i]) + atomic_load_acquire(v[i])",
		cellHead+"  ldar w9, [x8]\n  ldr w10, [x8]\n  add w0, w9, w10\n  ret"+cellTail)
	if swapped.Kind != VerdictTrusted || !strings.Contains(swapped.Message, "a load of v's cells weaker") {
		t.Fatalf("the plain load for the acquire load must be trusted, got %s: %s", swapped.Kind, swapped.Message)
	}
	// A compare-exchange that fails stores nothing: on that path the next
	// operation's plain store is not held to the first one's release.
	twice := verifyCase(t, cellDecl, "{\n  atomic_compare_exchange_acq_rel_acquire(v[i], x, x)\n  atomic_fetch_add_relaxed(v[i], x)\n}",
		cellHead+"first:\n  ldaxr w9, [x8]\n  cmp w9, w3\n  b.ne second\n  stlxr w10, w3, [x8]\n  cbnz w10, first\nsecond:\n  ldxr w0, [x8]\n  add w9, w0, w3\n  stxr w10, w9, [x8]\n  cbnz w10, second\n  ret"+cellTail)
	if twice.Kind != VerdictProven {
		t.Fatalf("an ordered compare-exchange then a relaxed fetch-add must be proven, got %s: %s", twice.Kind, twice.Message)
	}
	// The same body with the compare-exchange's load plain: never proven.
	weakFirst := verifyCase(t, cellDecl, "{\n  atomic_compare_exchange_acq_rel_acquire(v[i], x, x)\n  atomic_fetch_add_relaxed(v[i], x)\n}",
		cellHead+"first:\n  ldxr w9, [x8]\n  cmp w9, w3\n  b.ne second\n  stlxr w10, w3, [x8]\n  cbnz w10, first\nsecond:\n  ldxr w0, [x8]\n  add w9, w0, w3\n  stxr w10, w9, [x8]\n  cbnz w10, second\n  ret"+cellTail)
	if weakFirst.Kind == VerdictProven || weakFirst.Kind == VerdictWitnessed {
		t.Fatalf("a plain load for an acquiring compare-exchange must not be proven, got %s: %s", weakFirst.Kind, weakFirst.Message)
	}
	// Both loads plain where one must acquire: still never proven.
	weak := verifyCase(t, cellDecl, "atomic_load_relaxed(v[i]) + atomic_load_acquire(v[i])",
		cellHead+"  ldr w9, [x8]\n  ldr w10, [x8]\n  add w0, w9, w10\n  ret"+cellTail)
	if weak.Kind == VerdictProven || weak.Kind == VerdictWitnessed {
		t.Fatalf("a plain load for an acquire load must not be proven, got %s: %s", weak.Kind, weak.Message)
	}
	// A store then its own load, forwarded from the register: no load
	// instruction, nothing too weak.
	forwarded := verifyCase(t, cellDecl, "{\n  atomic_store_release(v[i], x)\n  atomic_load_acquire(v[i])\n}",
		cellHead+"  stlr w3, [x8]\n  mov w0, w3\n  ret"+cellTail)
	if forwarded.Kind != VerdictProven {
		t.Fatalf("a forwarded load must stay proven, got %s: %s", forwarded.Kind, forwarded.Message)
	}
	// Another span's plain data beside the cells is not held to their order.
	beside := verifyCase(t, "both: (v: [*]Atomic[u32], d: [*]u32) -> u32", "{\n  assert(len(v) >= u32(1))\n  assert(len(d) >= u32(1))\n  atomic_load_acquire(v[0]) + d[0]\n}",
		"  bind x0, w1 = v\n  bind x2, w3 = d\n  clobber x9, x10\n  cbz w1, trap\n  cbz w3, trap\n  ldar w9, [x0]\n  ldr w10, [x2]\n  add w0, w9, w10\n  ret\ntrap:\n  brk #1")
	if beside.Kind != VerdictProven {
		t.Fatalf("plain data beside the cells must stay proven, got %s: %s", beside.Kind, beside.Message)
	}
}

func TestAccessStrength(t *testing.T) {
	cases := []struct {
		mnemonic    string
		loads       bool
		load, store int
	}{
		{"ldr", true, 0, 0}, {"ldrb", true, 0, 0}, {"ldxr", true, 0, 0}, {"ldapr", true, 1, 0}, {"ldaprb", true, 1, 0},
		{"ldar", true, 2, 0}, {"ldarh", true, 2, 0}, {"ldaxr", true, 2, 0},
		{"str", true, 0, 0}, {"stlr", false, 0, 1}, {"stlrb", false, 0, 1}, {"stllr", true, 0, 0},
		{"stxr", false, 0, 0}, {"stlxr", false, 0, 1}, {"stlxrb", false, 0, 1},
		{"cas", true, 0, 0}, {"casa", true, 2, 0}, {"casl", true, 0, 1}, {"casal", true, 2, 1}, {"casalb", true, 2, 1},
		{"ldadd", true, 0, 0}, {"ldaddal", true, 2, 1}, {"ldaddalh", true, 2, 1}, {"swpa", true, 2, 0}, {"staddl", true, 0, 1},
		{"lr.w", true, 0, 0}, {"lr.w.aq", true, 1, 0}, {"lr.w.aqrl", true, 2, 1}, {"sc.w", false, 0, 0}, {"sc.w.rl", false, 0, 1},
		{"amoadd.w", true, 0, 0}, {"amoadd.w.aqrl", true, 2, 1}, {"", true, 0, 0},
	}
	for _, test := range cases {
		loads, load, store := accessStrength(test.mnemonic)
		if loads != test.loads || load != test.load || store != test.store {
			t.Errorf("%q: loads %v, load %d, store %d; want %v, %d, %d", test.mnemonic, loads, load, store, test.loads, test.load, test.store)
		}
	}
}
