package compiler

import (
	"os/exec"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/diagnostic"
)

// An index or value that calls, into an owned-array field of a span
// element (the OS pilot's N8: `s[dom].pages[cell(i, j)] = v` in
// stage2.reset). The element address used to be computed first, spilled
// around the `bl`, and reloaded — without the region fact the checker
// held before the call, so the store was refused ("memory operands go
// through the declared sp frame or a bound span base"). Operands that
// call are now evaluated before the place. Native exit == C exit.
const nativeCallIndexProgram = `
entries: u32 = 8

Dom: type = struct { pages: [64]u64, entry_count: [8]u32, root: u64, flags: u32 }

pub cell: (t: u32, i: u32): u32 = t * entries + i
pub count_of: (t: u32): u32 = t * u32(3) + u32(1)

reset: (s: [*]Dom, dom: u32): u32 {
  dom < len(s) ? {
    i: u32 = u32(0)
    while i < u32(8) {
      j: u32 = u32(0)
      while j < entries {
        s[dom].pages[cell(i, j)] = u64(cell(i, j))
        j = j + u32(1)
      }
      s[dom].entry_count[u32(i)] = count_of(i)
      i = i + u32(1)
    }
    s[dom].root = u64(7)
    s[dom].flags
  } | { u32(1) }
}

sum: (s: [*]Dom, dom: u32): u64 {
  dom < len(s) ? {
    s[dom].pages[cell(u32(3), u32(2))] + u64(s[dom].entry_count[u32(5)]) + s[dom].root
  } | { u64(0) }
}

main: (): i32 {
  doms: [2]Dom
  doms[u32(1)].flags = u32(9)
  a: u32 = reset(span(&doms), u32(1))
  b: u64 = sum(span(&doms), u32(1))
  // a = 9; b = 26 + 16 + 7 = 49; 58
  i32_bits_u32(a + u32_trunc_u64(b))
}
`

func TestE2ENativeCallIndex(t *testing.T) {
	requireArm64Host(t)
	var infos []string
	comp := New().WithSource("call_index.oak", nativeCallIndexProgram).WithNativeBodies().WithNativeAsm().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
		if d.Source == "native" {
			infos = append(infos, d.Message)
		}
	})
	_, code, abnormal := buildAndRunFrom(t, "native_call_index", comp)
	joined := strings.Join(infos, "\n")
	if abnormal || code != 58 {
		t.Fatalf("native: exit = (%d, abnormal=%v), want 58\n%s", code, abnormal, joined)
	}
	for _, fn := range []string{"reset", "sum"} {
		if !strings.Contains(joined, "asm unit "+fn+":") {
			t.Errorf("%s must lower natively with a calling index; diagnostics:\n%s", fn, joined)
		}
	}
	if _, code, abnormal := buildAndRunFrom(t, "native_call_index_c", New().WithSource("call_index.oak", nativeCallIndexProgram)); abnormal || code != 58 {
		t.Fatalf("C backend: exit = (%d, abnormal=%v), want 58", code, abnormal)
	}
}

// The receiver's call executes once before the RHS. A scalar row number
// survives the RHS call, and the fresh bounds check restores the region.
func TestNativeStoreCapturesCallingReceiver(t *testing.T) {
	const source = `
Row: type = struct { words: [2]u32, tag: u32 }
phase: u32 = 0
pub pick: (row: u32): u32 { phase = phase + u32(1); row }
pub read_phase: (n: u32): u32 = phase + n
pub write_word: (rows: [*]Row, row: u32): () {
  rows[pick(row)].words[1] = read_phase(4)
}
pub write_field: (rows: [*]Row, row: u32): () {
  rows[pick(row)].tag = read_phase(4)
}
main: (): i32 {
  rows: [2]Row
  write_word(span(&rows), 1)
  write_field(span(&rows), 0)
  assert(phase == 2)
  assert(rows[1].words[1] == 5 && rows[0].tag == 6)
  assert(rows[0].words[1] == 0 && rows[1].tag == 0)
  42
}
`
	shape := nativeShapeCompilation("calling_receiver.oak", source)
	shape.options.InlineHelpers = true
	model, err := shape.Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	for _, name := range []string{"write_word", "write_field"} {
		if verdict := model.NativeVerdicts[name]; verdict.Kind != asm.VerdictProven {
			t.Fatalf("%s: %v, fallback %s", name, verdict, model.NativeFallbacks[name])
		}
	}
	// Re-evaluating the selector changes the package global even though it
	// returns the same row. The verifier must refute that machine body.
	duplicated := false
	for _, machine := range model.AsmFunctions {
		if machine.Name != "write_word" {
			continue
		}
		wrong := *machine
		wrong.Items = nil
		for _, item := range machine.Items {
			wrong.Items = append(wrong.Items, item)
			if ins, ok := item.(asm.Instruction); ok && ins.Mnemonic == "bl" && ins.Operands[0] == (asm.Symbol{Name: "pick"}) {
				wrong.Items = append(wrong.Items, ins)
				duplicated = true
			}
		}
		if got := asm.Verify(&wrong, machine.Signature, verifiedBody(machine, machine.Signature)); got.Kind != asm.VerdictMismatch {
			t.Fatalf("evaluating the row selector twice: %s (%s)", got.Kind, got.Message)
		}
	}
	if !duplicated {
		t.Fatal("missing native call to pick")
	}
	if got := interpretChecked(t, source); got != 42 {
		t.Fatalf("interpreter returned %d", got)
	}
	t.Run("ARM64", func(t *testing.T) {
		requireArm64Host(t)
		host := New().WithSource("calling_receiver.oak", source).WithNativeBodies().WithNativeAsm()
		if _, code, abnormal := buildAndRunFrom(t, "calling_receiver", host); abnormal || code != 42 {
			t.Fatalf("native exit %d, abnormal %t", code, abnormal)
		}
	})
}

// A wide selector is checked before the RHS. Once the receiver is in
// bounds, the final field-array bound comes after evaluating the RHS.
func TestNativeStoreCallingReceiverTrapOrder(t *testing.T) {
	requireArm64Host(t)
	t.Setenv("OAK_NATIVE_ONLY", "update")
	const source = `
Row: type = struct { words: [2]u32 }
pub pick: (n: u64): u64 = n
pub rhs: (ok: Bool): u32 { assert(ok); u32(1) }
pub update: (rows: [*]Row, row: u64, slot: u32): () {
  rows[pick(row)].words[slot] = rhs(false)
}
main: (): i32 {
  rows: [1]Row
  update(span(&rows), ROW, 7)
  42
}
`
	for _, test := range []struct {
		name, row string
		assertion bool
	}{{"wide receiver", "4294967296", false}, {"final index", "0", true}} {
		t.Run(test.name, func(t *testing.T) {
			comp := New().WithSource("wide_store.oak", strings.Replace(source, "ROW", test.row, 1)).WithNativeBodies().WithNativeAsm()
			comp.options.InlineHelpers = true
			model, err := comp.Check().Get()
			if err != nil {
				t.Fatal(err)
			}
			if verdict, lowered := model.NativeVerdicts["update"]; !lowered || verdict.Kind != asm.VerdictProven {
				t.Fatalf("update: %v, fallback %s", verdict, model.NativeFallbacks["update"])
			}
			binary := buildE2EBinary(t, "wide_store", comp)
			out, err := exec.Command(binary).CombinedOutput()
			if _, stopped := err.(*exec.ExitError); !stopped || strings.Contains(string(out), "assertion failed") != test.assertion {
				t.Fatalf("program returned %v with %q, want trap with assertion=%t", err, out, test.assertion)
			}
		})
	}
}

// The hosted aggregate copy preserves both calls in source order. The
// native subset must decline this shape before it can spill the address
// or move the effectful record-returning call ahead of the receiver.
func TestNativeRecordStoreCallingReceiverFallback(t *testing.T) {
	const source = `
Pair: type = struct { a: u32, b: u32 }
Row: type = struct { pairs: [2]Pair }
phase: u32 = 0
pub pick: (row: u32): u32 { phase = phase * u32(10) + u32(1); row }
pub make_pair: (n: u32): Pair {
  i: u32 = 0
  while i < n { phase = phase * u32(10) + u32(2); i = i + u32(1) }
  Pair { a: phase, b: n }
}
pub update: (rows: [*]Row, row: u32, n: u32): () {
  rows[pick(row)].pairs[0] = make_pair(n)
}
main: (): i32 {
  rows: [1]Row
  update(span(&rows), 0, 1)
  assert(phase == 12 && rows[0].pairs[0].a == 12 && rows[0].pairs[0].b == 1)
  42
}
`
	shape := nativeShapeCompilation("record_store.oak", source)
	shape.options.InlineHelpers = true
	model, err := shape.Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	if reason := model.NativeFallbacks["update"]; !strings.Contains(reason, "record-valued store") {
		t.Fatalf("expected the aggregate store fallback, got %q", reason)
	}
	if got := interpretChecked(t, source); got != 42 {
		t.Fatalf("interpreter returned %d", got)
	}
	t.Run("ARM64", func(t *testing.T) {
		requireArm64Host(t)
		host := New().WithSource("record_store.oak", source).WithNativeBodies().WithNativeAsm()
		if _, code, abnormal := buildAndRunFrom(t, "record_store", host); abnormal || code != 42 {
			t.Fatalf("mixed native exit %d, abnormal %t", code, abnormal)
		}
	})
}

// A conditional record value has effects even without calling a program
// function. An invalid final slot still observes the RHS's assertion.
func TestNativeRecordStoreRunsAssertingValueBeforeFinalBound(t *testing.T) {
	requireArm64Host(t)
	const source = `
Pair: type = struct { a: u32, b: u32 }
Row: type = struct { pairs: [2]Pair }
pub update: (rows: [*]Row, row: u32, slot: u32, n: u32): () {
  rows[row].pairs[slot] = n > 0 ? { assert(false); Pair { a: n, b: n } } | Pair { a: 0, b: 0 }
}
main: (): i32 {
  rows: [1]Row
  update(span(&rows), 0, 7, 1)
  42
}
`
	// Leave main hosted so the run observes the fallback for update itself.
	t.Setenv("OAK_NATIVE_ONLY", "update")
	comp := New().WithSource("effectful_store.oak", source).WithNativeBodies().WithNativeAsm()
	comp.options.InlineHelpers = true
	model, err := comp.Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(model.NativeFallbacks["update"], "record-valued store") {
		t.Fatalf("expected ordered aggregate fallback, got %q", model.NativeFallbacks["update"])
	}
	out, err := exec.Command(buildE2EBinary(t, "effectful_store", comp)).CombinedOutput()
	if _, trapped := err.(*exec.ExitError); !trapped || !strings.Contains(string(out), "assertion failed") {
		t.Fatalf("expected RHS assertion before final bounds check, got %v %q", err, out)
	}
}

// The verifier's trap-domain representation cannot distinguish these two
// trap orders. An ordinary build must route this explicit unit to Oak.
func TestHandwrittenRecordStoreTrapOrderUsesOak(t *testing.T) {
	requireArm64Host(t)
	const source = `
Word: type = struct { v: u32 }
pub update: (dst: [*]Word, slot: u32, n: u32): () {
  dst[slot] = n > 0 ? { assert(false); Word { v: n } } | Word { v: 0 }
}
main: (): i32 {
  words: [1]Word
  update(span(&words), 7, 1)
  42
}
`
	const unit = `update: (dst: [*]Word, slot: u32, n: u32) -> () = {
  bind x0, w1 = dst
  bind w2 = slot
  bind w3 = n
  clobber x9
  cmp w2, w1
  b.hs bounds
  cmp w3, #0
  b.ne assertion
  add x9, x0, w2, uxtw #2
  str wzr, [x9]
  ret
bounds:
  brk #1
assertion:
  brk #1
}
`
	var notes []string
	comp := New().WithSource("word.oak", source).WithAsmUnit("word.arm64.oakasm", unit).
		WithNativeAsm().WithDiagnosticSink(func(d *diagnostic.Diagnostic) { notes = append(notes, d.Message) })
	model, err := comp.Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	if len(model.AsmFunctions) != 0 || !strings.Contains(strings.Join(notes, "\n"), "using its Oak body for a record-valued store") {
		t.Fatalf("expected Oak body for update, got %d machine functions, diagnostics %v", len(model.AsmFunctions), notes)
	}
	out, err := exec.Command(buildE2EBinary(t, "word", comp)).CombinedOutput()
	if _, trapped := err.(*exec.ExitError); !trapped || !strings.Contains(string(out), "assertion failed") {
		t.Fatalf("expected RHS assertion before final bounds check, got %v %q", err, out)
	}
}
