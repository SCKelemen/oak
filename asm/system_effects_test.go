package asm

import (
	"slices"
	"strings"
	"testing"
)

// System effects (docs/spec/94-assembler.md §8 "System effects"): a body
// with system instructions is proven when it performs the Oak body's
// events in order, with its values, among the same stores — and only then.

const (
	prepareDecl = "prepare: (hcr, vttbr: u64) -> ()"
	prepareOak  = "{\n  arm64.daifset_irq()\n  arm64.write_hcr_el2(hcr)\n  arm64.write_vttbr_el2(vttbr)\n  arm64.isb()\n}"
	prepareBind = "  system\n  bind x0 = hcr\n  bind x1 = vttbr\n"

	bbmDecl = "bbm: (slot: [*]u64, d: u64) -> ()"
	bbmOak  = "{\n  assert(len(slot) >= u32(1))\n  slot[0] = 0\n  arm64.dsb_ish()\n  arm64.tlbi_vmalls12e1is()\n  arm64.dsb_ish()\n  slot[0] = d\n}"
	bbmBind = "  system\n  bind x0, w1 = slot\n  bind x2 = d\n"
	bbmTrap = "  ret\ntrap:\n  brk #1"
)

func requireSystemProof(t *testing.T, name string, verdict Verdict, effects ...string) {
	t.Helper()
	if verdict.Kind != VerdictProven {
		t.Fatalf("%s: must be proven, got %s: %s", name, verdict.Kind, verdict.Message)
	}
	if !slices.Equal(verdict.SystemEffects, effects) {
		t.Fatalf("%s: system effects = %q, want %q", name, verdict.SystemEffects, effects)
	}
	// The label tells this proof from a value-level one.
	for _, want := range []string{"proven as an ordered sequence of system effects", "trusted"} {
		if !strings.Contains(verdict.Message, want) {
			t.Fatalf("%s: a proof under the event model must say %q: %s", name, want, verdict.Message)
		}
	}
}

func TestVerifySystemEffectsProven(t *testing.T) {
	// The cold-entry shape: a PSTATE write, two register writes, a barrier.
	requireSystemProof(t, "prepare",
		verifyCase(t, prepareDecl, prepareOak, prepareBind+"  msr daifset, #2\n  msr hcr_el2, x0\n  msr vttbr_el2, x1\n  isb\n  ret"),
		"msr daifset, #2", "msr hcr_el2", "msr vttbr_el2", "isb")
	// The value may travel through a scratch register: the event's value is
	// what is compared, not the register that holds it.
	requireSystemProof(t, "prepare through copies",
		verifyCase(t, prepareDecl, prepareOak, prepareBind+"  clobber x9, x10\n  msr daifset, #2\n  mov x9, x0\n  msr hcr_el2, x9\n  mov x10, x1\n  msr vttbr_el2, x10\n  isb\n  ret"),
		"msr daifset, #2", "msr hcr_el2", "msr vttbr_el2", "isb")
	// A computed value: proven equal where the event runs.
	requireSystemProof(t, "computed value",
		verifyCase(t, "set: (a, b: u64) -> ()", "{\n  arm64.write_hcr_el2((a | b) & u64(255))\n}", "  system\n  bind x0 = a\n  bind x1 = b\n  clobber x9\n  orr x9, x1, x0\n  and x9, x9, #255\n  msr hcr_el2, x9\n  ret"),
		"msr hcr_el2")
	// An exception return ends the body; `eret_x0` hands its argument over.
	requireSystemProof(t, "enter",
		verifyCase(t, "enter: (pc: u64) -> never", "{\n  arm64.write_elr_el2(pc)\n  arm64.isb()\n  arm64.eret()\n}", "  system\n  bind x0 = pc\n  msr elr_el2, x0\n  isb\n  eret"),
		"msr elr_el2", "isb", "eret")
	requireSystemProof(t, "enter with x0",
		verifyCase(t, "enter: (pc, arg: u64) -> never", "{\n  arm64.write_elr_el2(pc)\n  arm64.eret_x0(arg)\n}", "  system\n  bind x0 = pc\n  bind x1 = arg\n  msr elr_el2, x0\n  mov x0, x1\n  eret"),
		"msr elr_el2", "eret")
	// The break-before-make slice: stores and events in one order, past the
	// span guard both sides take first.
	bbm := verifyCase(t, bbmDecl, bbmOak, bbmBind+"  cbz w1, trap\n  str xzr, [x0]\n  dsb ish\n  tlbi vmalls12e1is\n  dsb ish\n  str x2, [x0]\n"+bbmTrap)
	requireSystemProof(t, "bbm", bbm, "dsb ish", "tlbi vmalls12e1is", "dsb ish")
	if !strings.Contains(bbm.Message, "the span memory it writes (slot)") {
		t.Fatalf("the slice's stores must be proven as memory too: %s", bbm.Message)
	}
	// Event control and an atomic fence are events of the same kind.
	requireSystemProof(t, "wait",
		verifyCase(t, "wait: () -> ()", "{\n  arm64.daifclr_irq()\n  arm64.wfi()\n}", "  system\n  msr daifclr, #2\n  wfi\n  ret"),
		"msr daifclr, #2", "wfi")
	requireSystemProof(t, "fence",
		verifyCase(t, "fence: (v: [*]u64, x: u64) -> ()", "{\n  assert(len(v) >= u32(1))\n  v[0] = x\n  atomic_fence_seq_cst()\n}", "  bind x0, w1 = v\n  bind x2 = x\n  cbz w1, trap\n  str x2, [x0]\n  dmb ish\n  ret\ntrap:\n  brk #1"),
		"dmb ish")
}

// Every way two bodies can differ in their system effects is refused: a
// definite difference is a mismatch, the rest stays trusted; none is proof.
func TestVerifySystemEffectsRefuted(t *testing.T) {
	cases := []struct {
		name          string
		decl, oak, as string
		want          VerdictKind
		reason        string
	}{
		{"events in another order", prepareDecl, prepareOak,
			prepareBind + "  msr daifset, #2\n  msr hcr_el2, x0\n  isb\n  msr vttbr_el2, x1\n  ret",
			VerdictMismatch, "effect 3 of 4 is isb on the machine and msr vttbr_el2 in the Oak body"},
		{"two register writes swapped", prepareDecl, prepareOak,
			prepareBind + "  msr daifset, #2\n  msr vttbr_el2, x1\n  msr hcr_el2, x0\n  isb\n  ret",
			VerdictMismatch, "effect 2 of 4 is msr vttbr_el2 on the machine and msr hcr_el2 in the Oak body"},
		{"another register written", prepareDecl, prepareOak,
			prepareBind + "  msr daifset, #2\n  msr hcr_el2, x0\n  msr vtcr_el2, x1\n  isb\n  ret",
			VerdictMismatch, "effect 3 of 4 is msr vtcr_el2 on the machine and msr vttbr_el2 in the Oak body"},
		{"another value written", prepareDecl, prepareOak,
			prepareBind + "  msr daifset, #2\n  msr hcr_el2, x1\n  msr vttbr_el2, x1\n  isb\n  ret",
			VerdictMismatch, "effect 2 of 4 (msr hcr_el2) takes another value"},
		{"a value off by one bit", prepareDecl, prepareOak,
			prepareBind + "  clobber x9\n  msr daifset, #2\n  orr x9, x0, #1\n  msr hcr_el2, x9\n  msr vttbr_el2, x1\n  isb\n  ret",
			VerdictMismatch, "effect 2 of 4 (msr hcr_el2) takes another value"},
		{"another immediate", prepareDecl, prepareOak,
			prepareBind + "  msr daifset, #3\n  msr hcr_el2, x0\n  msr vttbr_el2, x1\n  isb\n  ret",
			VerdictMismatch, "effect 1 of 4 is msr daifset, #3 on the machine and msr daifset, #2 in the Oak body"},
		{"daifclr for daifset", prepareDecl, prepareOak,
			prepareBind + "  msr daifclr, #2\n  msr hcr_el2, x0\n  msr vttbr_el2, x1\n  isb\n  ret",
			VerdictMismatch, "effect 1 of 4 is msr daifclr, #2"},
		{"a dropped barrier", prepareDecl, prepareOak,
			prepareBind + "  msr daifset, #2\n  msr hcr_el2, x0\n  msr vttbr_el2, x1\n  ret",
			VerdictMismatch, "the machine performs 3 (msr daifset, #2; msr hcr_el2; msr vttbr_el2), the Oak body 4"},
		{"a duplicated barrier", prepareDecl, prepareOak,
			prepareBind + "  msr daifset, #2\n  msr hcr_el2, x0\n  msr vttbr_el2, x1\n  isb\n  isb\n  ret",
			VerdictMismatch, "the machine performs 5"},
		{"a duplicated register write", prepareDecl, prepareOak,
			prepareBind + "  msr daifset, #2\n  msr hcr_el2, x0\n  msr hcr_el2, x0\n  msr vttbr_el2, x1\n  isb\n  ret",
			VerdictMismatch, "the machine performs 5"},
		{"two writes of one register merged", "twice: (a, b: u64) -> ()", "{\n  arm64.write_hcr_el2(a)\n  arm64.write_hcr_el2(b)\n}",
			"  system\n  bind x0 = a\n  bind x1 = b\n  msr hcr_el2, x1\n  ret",
			VerdictMismatch, "the machine performs 1 (msr hcr_el2), the Oak body 2"},
		{"every event dropped", prepareDecl, prepareOak,
			prepareBind + "  ret",
			VerdictMismatch, "the machine performs 0 (none), the Oak body 4"},
		{"an event the body does not make", "store: (v: [*]u64, x: u64) -> ()", "{\n  assert(len(v) >= u32(1))\n  v[0] = x\n}",
			"  bind x0, w1 = v\n  bind x2 = x\n  cbz w1, trap\n  str x2, [x0]\n  isb\n  ret\ntrap:\n  brk #1",
			VerdictMismatch, "the machine performs 1 (isb), the Oak body 0 (none)"},
		{"a wait the body does not make", "idle: () -> ()", "{\n}",
			"  wfi\n  ret",
			VerdictMismatch, "the machine performs 1 (wfi), the Oak body 0 (none)"},
		{"another barrier option", bbmDecl, bbmOak,
			bbmBind + "  cbz w1, trap\n  str xzr, [x0]\n  dsb sy\n  tlbi vmalls12e1is\n  dsb ish\n  str x2, [x0]\n" + bbmTrap,
			VerdictMismatch, "effect 1 of 3 is dsb sy on the machine and dsb ish in the Oak body"},
		{"dmb for dsb", bbmDecl, bbmOak,
			bbmBind + "  cbz w1, trap\n  str xzr, [x0]\n  dmb ish\n  tlbi vmalls12e1is\n  dsb ish\n  str x2, [x0]\n" + bbmTrap,
			VerdictMismatch, "effect 1 of 3 is dmb ish on the machine and dsb ish in the Oak body"},
		{"another maintenance operation", bbmDecl, bbmOak,
			bbmBind + "  cbz w1, trap\n  str xzr, [x0]\n  dsb ish\n  tlbi vmalls12e1\n  dsb ish\n  str x2, [x0]\n" + bbmTrap,
			VerdictMismatch, "effect 2 of 3 is tlbi vmalls12e1 on the machine and tlbi vmalls12e1is in the Oak body"},
		{"the break moved below the first barrier", bbmDecl, bbmOak,
			bbmBind + "  cbz w1, trap\n  dsb ish\n  str xzr, [x0]\n  tlbi vmalls12e1is\n  dsb ish\n  str x2, [x0]\n" + bbmTrap,
			VerdictTrusted, "the stores to slot before effect 1 of 3 (dsb ish) are not proven the same ordered stores on both sides (0 on the machine, 1 in the Oak body)"},
		{"the break moved below the invalidation", bbmDecl, bbmOak,
			bbmBind + "  cbz w1, trap\n  dsb ish\n  tlbi vmalls12e1is\n  str xzr, [x0]\n  dsb ish\n  str x2, [x0]\n" + bbmTrap,
			VerdictTrusted, "the stores to slot before effect 1 of 3 (dsb ish)"},
		{"the make moved above the last barrier", bbmDecl, bbmOak,
			bbmBind + "  cbz w1, trap\n  str xzr, [x0]\n  dsb ish\n  tlbi vmalls12e1is\n  str x2, [x0]\n  dsb ish\n" + bbmTrap,
			VerdictTrusted, "the stores to slot before effect 3 of 3 (dsb ish) are not proven the same ordered stores on both sides (2 on the machine, 1 in the Oak body)"},
		{"the make moved above the invalidation", bbmDecl, bbmOak,
			bbmBind + "  cbz w1, trap\n  str xzr, [x0]\n  dsb ish\n  str x2, [x0]\n  tlbi vmalls12e1is\n  dsb ish\n" + bbmTrap,
			VerdictTrusted, "the stores to slot before effect 2 of 3 (tlbi vmalls12e1is)"},
		{"the break dropped, the final memory the same", bbmDecl, bbmOak,
			bbmBind + "  cbz w1, trap\n  dsb ish\n  tlbi vmalls12e1is\n  dsb ish\n  str x2, [x0]\n" + bbmTrap,
			VerdictTrusted, "the stores to slot before effect 1 of 3 (dsb ish)"},
		{"the break stores another value", bbmDecl, bbmOak,
			bbmBind + "  cbz w1, trap\n  str x2, [x0]\n  dsb ish\n  tlbi vmalls12e1is\n  dsb ish\n  str x2, [x0]\n" + bbmTrap,
			VerdictTrusted, "the stores to slot before effect 1 of 3 (dsb ish)"},
		{"an event hoisted above the guard", bbmDecl, bbmOak,
			bbmBind + "  dsb ish\n  cbz w1, trap\n  str xzr, [x0]\n  tlbi vmalls12e1is\n  dsb ish\n  str x2, [x0]\n" + bbmTrap,
			VerdictTrusted, "effect 1 of 3 (dsb ish) runs on the machine on inputs where the Oak body has trapped before it"},
		{"an event sunk below the guard", "late: (slot: [*]u64, d: u64) -> ()", "{\n  arm64.dsb_ish()\n  assert(len(slot) >= u32(1))\n  slot[0] = d\n}",
			bbmBind + "  cbz w1, trap\n  dsb ish\n  str x2, [x0]\n" + bbmTrap,
			VerdictMismatch, "the machine has trapped before effect 1 of 1 (dsb ish) on inputs where the Oak body performs it"},
		{"an exception return with another x0", "enter: (pc, arg: u64) -> never", "{\n  arm64.write_elr_el2(pc)\n  arm64.eret_x0(arg)\n}",
			"  system\n  bind x0 = pc\n  bind x1 = arg\n  msr elr_el2, x0\n  eret",
			VerdictMismatch, "hands over another x0"},
		{"a fence dropped", "fence: () -> ()", "{\n  atomic_fence_seq_cst()\n}",
			"  ret",
			VerdictMismatch, "the machine performs 0 (none), the Oak body 1 (dmb ish)"},
		{"a weaker fence", "fence: () -> ()", "{\n  atomic_fence_seq_cst()\n}",
			"  dmb ishld\n  ret",
			VerdictMismatch, "effect 1 of 1 is dmb ishld on the machine and dmb ish in the Oak body"},
	}
	for _, test := range cases {
		t.Run(test.name, func(t *testing.T) {
			verdict := verifyCase(t, test.decl, test.oak, test.as)
			if verdict.Kind != test.want || !strings.Contains(verdict.Message, test.reason) {
				t.Fatalf("got %s: %s\nwant %s naming %q", verdict.Kind, verdict.Message, test.want, test.reason)
			}
			if len(verdict.SystemEffects) != 0 {
				t.Fatalf("a verdict short of proof names no proven system effects: %q", verdict.SystemEffects)
			}
		})
	}
}

// What the event model cannot express stays trusted, with its reason:
// never proven, and never a mismatch it cannot stand behind.
func TestVerifySystemEffectsStayTrusted(t *testing.T) {
	cases := []struct {
		name          string
		decl, oak, as string
		reason        string
	}{
		{"a register read", "count: () -> u64", "arm64.read_cntvct_el0()",
			"  system\n  mrs x0, cntvct_el0\n  ret",
			"instruction mrs"},
		{"an event under a branch on the machine", "maybe: (c: u64) -> ()", "{\n  arm64.isb()\n}",
			"  bind x0 = c\n  cbz x0, done\n  isb\ndone:\n  ret",
			"a system instruction in a body with a conditional branch, a loop or a call"},
		{"a branch after an event on the machine", "maybe: (c: u64) -> ()", "{\n  arm64.isb()\n}",
			"  bind x0 = c\n  isb\n  cbz x0, done\n  nop\ndone:\n  ret",
			"a system instruction in a body with a conditional branch, a loop or a call"},
		{"an event under a conditional in the Oak body", "maybe: (c: u64) -> ()", "{\n  c > u64(0) ? { arm64.isb() } | { }\n}",
			"  bind x0 = c\n  ret",
			"the Oak body contains"},
		{"an event in a function with a result", "pass: (x: u64) -> u64", "x",
			"  bind x0 = x\n  isb\n  ret",
			"system instructions in a function with a result"},
		{"a barrier spelled with its alias", "sync: () -> ()", "{\n  arm64.isb()\n}",
			"  isb sy\n  ret",
			"isb with an operand"},
		{"a barrier spelled by its number", "sync: () -> ()", "{\n  arm64.dsb_ish()\n}",
			"  dsb #11\n  ret",
			"dsb with an operand that is not an option name"},
		{"a register spelled by its encoding", "set: (v: u64) -> ()", "{\n  arm64.write_hcr_el2(v)\n}",
			"  system\n  bind x0 = v\n  msr s3_4_c1_c1_0, x0\n  ret",
			"msr to a register spelled by its encoding"},
		{"a maintenance operation outside the model", "flush: (v: u64) -> ()", "{\n}",
			"  system\n  bind x0 = v\n  dc cvau, x0\n  ret",
			"dc (a maintenance operation)"},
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

// A proof that reached its verdict without the event model deciding the
// body's system instructions is not a proof (Verify's last gate). A vector
// result is decided on its own path, which never compares events: the same
// body is proven without the barrier and trusted with it.
func TestSystemEffectsGateTheVerdict(t *testing.T) {
	const decl, oak = "fill: (x: f32) -> simd.F32x4", "simd.splat_f32x4(x)"
	if plain := verifyCase(t, decl, oak, "  bind s0 = x\n  dup v0.4s, v0.s[0]\n  ret"); plain.Kind != VerdictProven {
		t.Fatalf("the vector body without a system instruction must be proven, got %s: %s", plain.Kind, plain.Message)
	}
	gated := verifyCase(t, decl, oak, "  bind s0 = x\n  dup v0.4s, v0.s[0]\n  isb\n  ret")
	if gated.Kind != VerdictTrusted || !strings.Contains(gated.Message, "system instructions on a path the system-effect model does not decide") || len(gated.SystemEffects) != 0 {
		t.Fatalf("a system instruction on the vector path must leave the body trusted, got %s: %s", gated.Kind, gated.Message)
	}

	// The gate reads either side: a machine instruction of the model, or
	// an instruction function among the Oak body's top-level statements.
	unit, errs := ParseUnit("v.oakasm", "sync: () -> () = {\n  isb\n  ret\n}\n")
	if len(errs) != 0 {
		t.Fatal(errs)
	}
	spec, err := parseSignatureWithBody("sync: () -> () = {\n  arm64.isb()\n}")
	if err != nil {
		t.Fatal(err)
	}
	fence, err := parseSignatureWithBody("sync: () -> () = {\n  atomic_fence_acquire()\n}")
	if err != nil {
		t.Fatal(err)
	}
	if !hasSystemEffects(unit.Functions[0], nil) || !hasSystemEffects(nil, spec.Body) || !hasSystemEffects(nil, fence.Body) {
		t.Fatal("a system instruction on either side must mark the body")
	}
	plain, errs := ParseUnit("v.oakasm", "id: (x: u64) -> u64 = {\n  bind x0 = x\n  ret\n}\n")
	if len(errs) != 0 {
		t.Fatal(errs)
	}
	if hasSystemEffects(plain.Functions[0], nil) {
		t.Fatal("a body without system instructions must not be marked")
	}
}

func TestValidSystemEffects(t *testing.T) {
	valid := []string{"msr daifset, #2", "msr hcr_el2", "dsb ish", "tlbi vmalls12e1is", "isb", "eret"}
	if !ValidSystemEffects(VerdictProven, valid) || !ValidSystemEffects(VerdictTrusted, nil) || !ValidSystemEffects(VerdictProven, nil) {
		t.Fatal("the verifier's own event names on a proof must be valid")
	}
	for _, kind := range []VerdictKind{VerdictTrusted, VerdictWitnessed, VerdictMismatch} {
		if ValidSystemEffects(kind, valid) {
			t.Fatalf("a %s verdict must not carry proven system effects", kind)
		}
	}
	for _, name := range []string{"", "add x0, x1", "mrs cntvct_el0", "isb\nproven", "msr HCR_EL2", strings.Repeat("isb ", 20)} {
		if ValidSystemEffects(VerdictProven, []string{name}) {
			t.Fatalf("%q must not be a valid system effect name", name)
		}
	}
}
