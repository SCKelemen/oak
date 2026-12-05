package asm

import (
	"strings"
	"testing"
)

// Atomics under the sequential model (docs/spec/65-machine-memory.md
// section 7a, asm/atomics.go): a compare-exchange on a span cell is the
// element's value and a guarded write, on the Oak side and for both of
// AArch64's spellings — the LSE `casal` and the exclusive loop, whose
// store succeeds in the sequential model so the retry is decided.
const casDecl = "cas_cell: (v: [*]Atomic[u32], i: u32, expected, desired: u32) -> u32"
const casBody = "atomic_compare_exchange_acq_rel_acquire(v[i], expected, desired)"

const casLSE = "  bind x0, w1 = v\n  bind w2 = i\n  bind w3 = expected\n  bind w4 = desired\n  clobber x8\n  cmp w2, w1\n  b.hs trap\n  add x8, x0, w2, uxtw #2\n  casal w3, w4, [x8]\n  mov w0, w3\n  ret\ntrap:\n  brk #1"

const casLoop = "  bind x0, w1 = v\n  bind w2 = i\n  bind w3 = expected\n  bind w4 = desired\n  clobber x8, x9\n  cmp w2, w1\n  b.hs trap\n  add x8, x0, w2, uxtw #2\nretry:\n  ldaxr w0, [x8]\n  cmp w0, w3\n  b.ne fail\n  stlxr w9, w4, [x8]\n  cbnz w9, retry\n  ret\nfail:\n  clrex\n  ret\ntrap:\n  brk #1"

func TestVerifyAtomicsCompareExchange(t *testing.T) {
	for name, body := range map[string]string{"lse": casLSE, "exclusive loop": casLoop} {
		v := verifyCase(t, casDecl, casBody, body)
		if v.Kind != VerdictProven || !strings.Contains(v.Message, "the span memory it writes (v)") {
			t.Errorf("%s: a compare-exchange must be proven in its result and its span, got %s: %s", name, v.Kind, v.Message)
		}
	}
	// The wrong desired value is a mismatch in the span.
	wrong := verifyCase(t, casDecl, casBody, strings.Replace(casLSE, "  casal w3, w4, [x8]", "  add w4, w4, #1\n  casal w3, w4, [x8]", 1))
	if wrong.Kind != VerdictMismatch {
		t.Errorf("a compare-exchange storing another value must be a mismatch, got %s: %s", wrong.Kind, wrong.Message)
	}
	// An unconditional store where the Oak body compares first is a mismatch.
	unguarded := verifyCase(t, casDecl, casBody, strings.Replace(casLSE, "  casal w3, w4, [x8]\n  mov w0, w3", "  ldar w0, [x8]\n  stlr w4, [x8]", 1))
	if unguarded.Kind != VerdictMismatch {
		t.Errorf("an unconditional store for a compare-exchange must be a mismatch, got %s: %s", unguarded.Kind, unguarded.Message)
	}
}

func TestVerifyAtomicsReadModifyWrite(t *testing.T) {
	decl := "bump_cell: (v: [*]Atomic[u32], i: u32, x: u32) -> u32"
	head := "  bind x0, w1 = v\n  bind w2 = i\n  bind w3 = x\n  clobber x8, x9, x10\n  cmp w2, w1\n  b.hs trap\n  add x8, x0, w2, uxtw #2\n"
	tail := "\ntrap:\n  brk #1"
	// The acquire-release loop takes the acquire load and the release store
	// (docs/spec/65-machine-memory.md section 7a). The plain exclusive pair
	// this case used before is the relaxed loop's form: against an
	// acquire-release operation it is too weak, a mismatch (below, and
	// asm/ordering_test.go).
	fetchAddLoop := head + "retry:\n  ldaxr w0, [x8]\n  add w9, w0, w3\n  stlxr w10, w9, [x8]\n  cbnz w10, retry\n  ret" + tail
	plainLoop := head + "retry:\n  ldxr w0, [x8]\n  add w9, w0, w3\n  stxr w10, w9, [x8]\n  cbnz w10, retry\n  ret" + tail
	if relaxed := verifyCase(t, decl, "atomic_fetch_add_relaxed(v[i], x)", plainLoop); relaxed.Kind != VerdictProven || !strings.Contains(relaxed.Message, "the span memory it writes (v)") {
		t.Errorf("the plain exclusive loop must be proven against the relaxed fetch-add, got %s: %s", relaxed.Kind, relaxed.Message)
	}
	if weak := verifyCase(t, decl, "atomic_fetch_add_acq_rel(v[i], x)", plainLoop); weak.Kind != VerdictMismatch {
		t.Errorf("the plain exclusive loop must be too weak for an acquire-release fetch-add, got %s: %s", weak.Kind, weak.Message)
	}
	fetchAddLSE := head + "  ldaddal w3, w0, [x8]\n  ret" + tail
	exchangeLSE := head + "  swpal w3, w0, [x8]\n  ret" + tail
	for name, c := range map[string][2]string{
		"fetch-add loop": {"atomic_fetch_add_acq_rel(v[i], x)", fetchAddLoop},
		"fetch-add lse":  {"atomic_fetch_add_acq_rel(v[i], x)", fetchAddLSE},
		"exchange lse":   {"atomic_exchange_acq_rel(v[i], x)", exchangeLSE},
	} {
		v := verifyCase(t, decl, c[0], c[1])
		if v.Kind != VerdictProven || !strings.Contains(v.Message, "the span memory it writes (v)") {
			t.Errorf("%s: must be proven in its result and its span, got %s: %s", name, v.Kind, v.Message)
		}
	}
	// A store in statement position, then the load: the write is followed.
	store := verifyCase(t, "set_cell: (v: [*]Atomic[u32], i: u32, x: u32) -> u32", "{\n  atomic_store_release(v[i], x)\n  atomic_load_acquire(v[i])\n}",
		head+"  stlr w3, [x8]\n  mov w0, w3\n  ret"+tail)
	if store.Kind != VerdictProven {
		t.Errorf("an atomic store then load must be proven, got %s: %s", store.Kind, store.Message)
	}
	// An exchange whose asm stores the wrong value is a mismatch.
	wrong := verifyCase(t, decl, "atomic_exchange_acq_rel(v[i], x)", head+"  add w9, w3, #1\n  swpal w9, w0, [x8]\n  ret"+tail)
	if wrong.Kind != VerdictMismatch {
		t.Errorf("an exchange storing another value must be a mismatch, got %s: %s", wrong.Kind, wrong.Message)
	}
}

// atomicBoundsCase is one atomic operation on `v[i]`: its Oak body, and
// the machine code after the cell's address is in x8.
type atomicBoundsCase struct {
	name, body, access string
}

// atomicBoundsCases is every operation kind, with its result used and
// unused, in the LSE and the exclusive-loop spelling.
var atomicBoundsCases = []atomicBoundsCase{
	{"load", "atomic_load_acquire(v[i])", "  ldar w0, [x8]\n  ret"},
	{"store, result unused", "{\n  atomic_store_release(v[i], x)\n  x\n}", "  stlr w3, [x8]\n  mov w0, w3\n  ret"},
	{"store then load", "{\n  atomic_store_release(v[i], x)\n  atomic_load_acquire(v[i])\n}", "  stlr w3, [x8]\n  mov w0, w3\n  ret"},
	{"exchange", "atomic_exchange_acq_rel(v[i], x)", "  swpal w3, w0, [x8]\n  ret"},
	{"exchange, result unused", "{\n  atomic_exchange_acq_rel(v[i], x)\n  x\n}", "  swpal w3, w9, [x8]\n  mov w0, w3\n  ret"},
	{"fetch-add", "atomic_fetch_add_acq_rel(v[i], x)", "  ldaddal w3, w0, [x8]\n  ret"},
	{"fetch-add loop", "atomic_fetch_add_acq_rel(v[i], x)", "retry:\n  ldaxr w0, [x8]\n  add w9, w0, w3\n  stlxr w10, w9, [x8]\n  cbnz w10, retry\n  ret"},
	{"fetch-add, result unused", "{\n  atomic_fetch_add_acq_rel(v[i], x)\n  x\n}", "  ldaddal w3, w9, [x8]\n  mov w0, w3\n  ret"},
	{"fetch-sub loop", "atomic_fetch_sub_relaxed(v[i], x)", "retry:\n  ldxr w0, [x8]\n  sub w9, w0, w3\n  stxr w10, w9, [x8]\n  cbnz w10, retry\n  ret"},
	{"fetch-and loop", "atomic_fetch_and_relaxed(v[i], x)", "retry:\n  ldxr w0, [x8]\n  and w9, w0, w3\n  stxr w10, w9, [x8]\n  cbnz w10, retry\n  ret"},
	{"fetch-or", "atomic_fetch_or_acq_rel(v[i], x)", "  ldsetal w3, w0, [x8]\n  ret"},
	{"fetch-xor", "atomic_fetch_xor_acq_rel(v[i], x)", "  ldeoral w3, w0, [x8]\n  ret"},
	{"compare-exchange", "atomic_compare_exchange_acq_rel_acquire(v[i], x, y)", "  mov w9, w3\n  casal w9, w4, [x8]\n  mov w0, w9\n  ret"},
	{"compare-exchange loop", "atomic_compare_exchange_acq_rel_acquire(v[i], x, y)", "retry:\n  ldaxr w0, [x8]\n  cmp w0, w3\n  b.ne fail\n  stlxr w9, w4, [x8]\n  cbnz w9, retry\n  ret\nfail:\n  clrex\n  ret"},
	{"compare-exchange, result unused", "{\n  atomic_compare_exchange_acq_rel_acquire(v[i], x, y)\n  x\n}", "  mov w9, w3\n  casal w9, w4, [x8]\n  mov w0, w3\n  ret"},
}

const (
	atomicBoundsDecl    = "cell_op: (v: [*]Atomic[u32], i: u32, x: u32, y: u32) -> u32"
	atomicBoundsHead    = "  bind x0, w1 = v\n  bind w2 = i\n  bind w3 = x\n  bind w4 = y\n  clobber x8, x9, x10\n"
	atomicBoundsGuard   = "  cmp w2, w1\n  b.hs trap\n"
	atomicBoundsAddress = "  add x8, x0, w2, uxtw #2\n"
	atomicBoundsTail    = "\ntrap:\n  brk #1"
)

// verifyUnchecked is verifyCase without the seam checker in front: the
// verdict the verifier gives on its own, and what the checker says.
func verifyUnchecked(t *testing.T, decl, oakBody, asmBody string) (Verdict, []string) {
	t.Helper()
	unit, errs := ParseUnit("v.oakasm", decl+" = {\n"+asmBody+"\n}\n")
	if len(errs) != 0 {
		t.Fatal(errs)
	}
	sig, err := parseSignature(decl)
	if err != nil {
		t.Fatal(err)
	}
	spec, err := parseSignatureWithBody(decl + " = " + oakBody)
	if err != nil {
		t.Fatal(err)
	}
	return Verify(unit.Functions[0], sig, spec.Body), Check(unit.Functions[0], sig, nil)
}

// The Oak side of every atomic operation carries the bounds trap of its
// cell path, whether or not the operation's result is used: the guarded
// machine code, which traps exactly when `i >= len(v)`, is proven for each.
// A store whose result was unused had no trap on the Oak side, so its
// guarded lowering was reported as trapping where Oak yields a value.
func TestVerifyAtomicsCarryTheCellBoundsTrap(t *testing.T) {
	for _, c := range atomicBoundsCases {
		v := verifyCase(t, atomicBoundsDecl, c.body, atomicBoundsHead+atomicBoundsGuard+atomicBoundsAddress+c.access+atomicBoundsTail)
		if v.Kind != VerdictProven {
			t.Errorf("%s under its bounds check must be proven, got %s: %s", c.name, v.Kind, v.Message)
		}
	}
}

// The trap is the path's own bound and no other: machine code that also
// traps one element early, at `i >= len(v) - 1`, traps on an input where
// the Oak body yields a value. No operation is proven: the machine's trap
// domain is not within Oak's, and the verdict names the excess.
func TestVerifyAtomicsDoNotProveAnEarlyTrap(t *testing.T) {
	early := "  cbz w1, trap\n  sub w9, w1, #1\n  cmp w2, w9\n  b.hs trap\n  cmp w2, w1\n  b.hs trap\n"
	for _, c := range atomicBoundsCases {
		v, _ := verifyUnchecked(t, atomicBoundsDecl, c.body, atomicBoundsHead+early+atomicBoundsAddress+c.access+atomicBoundsTail)
		// The refuted obligation names an input (i = len(v) - 1), and the
		// run there makes it a mismatch (trapWitnessInputs); where no run
		// decides, the verdict still names the unproven obligation.
		named := v.Kind == VerdictMismatch && strings.Contains(v.Message, "the machine traps where Oak yields")
		unproven := v.Kind != VerdictProven && strings.Contains(v.Message, "the machine trap-domain obligation is not proven") && strings.Contains(v.Message, "len(v) sub 1")
		if !named && !unproven {
			t.Errorf("%s trapping one element early must not be proven, and the verdict must name the trap, got %s: %s", c.name, v.Kind, v.Message)
		}
	}
}

// The bounds check deleted from the machine code. The verifier's trap claim
// runs one way — the machine traps only where Oak traps
// (docs/spec/94-assembler.md, "The machine traps only where Oak traps") — so
// an access the machine makes where Oak would have trapped is not its to
// refuse, for an atomic as for a plain `v[i]`. It is the seam checker's: no
// load, store, exclusive store or LSE atomic goes through an element
// address that was not formed under the span's length guard. Every
// operation is refused there.
func TestAtomicsWithoutTheBoundsCheckAreRefusedByTheChecker(t *testing.T) {
	for _, c := range atomicBoundsCases {
		_, findings := verifyUnchecked(t, atomicBoundsDecl, c.body, atomicBoundsHead+atomicBoundsAddress+c.access)
		refused := false
		for _, finding := range findings {
			if strings.Contains(finding, "x8 is neither") || strings.Contains(finding, "through x8, which is not a bound span base or an element of one") {
				refused = true
			}
		}
		if !refused {
			t.Errorf("%s through an unguarded element address must be refused by the checker, got %v", c.name, findings)
		}
	}
}
