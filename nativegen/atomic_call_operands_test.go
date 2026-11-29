package nativegen

import (
	"errors"
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
)

// A value operand of an atomic builtin that calls a program function
// (docs/spec/65-machine-memory.md section 7a). The cell's address was formed
// before the operands and so sat in a scratch register across the `bl`; the
// call spill kept its bits, and the checker refused the access through the
// reloaded register, which is no element region ("memory operands go through
// the declared sp frame or a bound span base; x10 is neither", then "read of
// w12 before any write" for the destination of the refused load). The
// address is now formed again after the last call.

// atomicCallShapes is every operand position of every atomic operation that
// takes a value, with a call in it; %[1]s is the carrier type.
var atomicCallShapes = []struct{ name, body string }{
	{"store", "atomic_store_release(cells[i], step(v))\n  atomic_load_acquire(cells[i])"},
	{"exchange", "atomic_exchange_acq_rel(cells[i], step(v))"},
	{"fetch_add", "atomic_fetch_add_seq_cst(cells[i], step(v))"},
	{"fetch_sub", "atomic_fetch_sub_relaxed(cells[i], step(v))"},
	{"fetch_and", "atomic_fetch_and_acquire(cells[i], step(v))"},
	{"fetch_or", "atomic_fetch_or_release(cells[i], step(v))"},
	{"fetch_xor", "atomic_fetch_xor_acq_rel(cells[i], step(v))"},
	{"cas_desired", "atomic_compare_exchange_acq_rel_acquire(cells[i], v, step(v))"},
	{"cas_expected", "atomic_compare_exchange_seq_cst_seq_cst(cells[i], step(v), v)"},
	{"cas_both", "atomic_compare_exchange_relaxed_relaxed(cells[i], step(v), step(step(v)))"},
	{"field_store", "atomic_store_seq_cst(cursors[i].tail, step(v))\n  atomic_load_relaxed(cursors[i].tail)"},
	{"field_fetch_add", "atomic_fetch_add_acq_rel(cursors[i].tail, step(v))"},
	{"field_cas", "atomic_compare_exchange_seq_cst_acquire(cursors[i].tail, step(v), step(v))"},
	{"address", "atomic_fetch_add_relaxed(cells[pick(i)], v)"},
	{"field_address", "atomic_exchange_seq_cst(cursors[pick(i)].tail, v)"},
}

func atomicCallSource(carrier, body string) string {
	return fmt.Sprintf(`
Cursor: type = struct { head: u64, tail: Atomic[%[1]s] }

step: (x: %[1]s): %[1]s {
  x + 1
}

pick: (x: u32): u32 {
  x
}

op: (cells: [*]Atomic[%[1]s], cursors: [*]Cursor, i: u32, v: %[1]s): %[1]s {
  %[2]s
}`, carrier, body)
}

// callFreeCellAccesses checks the shape the fix establishes: every access
// through a register goes through one written since the last call, and no
// call sits between an exclusive load and its store.
func callFreeCellAccesses(t *testing.T, body *asm.Function) {
	t.Helper()
	written := map[int]bool{}
	exclusive := false
	for _, item := range body.Items {
		ins, isIns := item.(asm.Instruction)
		if !isIns {
			continue
		}
		if ins.Mnemonic == "bl" {
			if exclusive {
				t.Errorf("a call inside the exclusive sequence:\n%s", Describe(body))
			}
			written = map[int]bool{}
			continue
		}
		for _, operand := range ins.Operands {
			mem, isMem := operand.(asm.Memory)
			if !isMem || mem.Base.Class != asm.ClassX {
				continue
			}
			if mem.Base.Num >= scratchLow && mem.Base.Num <= scratchHigh && !written[mem.Base.Num] {
				t.Errorf("%s goes through %s, which holds a value from before a call:\n%s", ins.Mnemonic, mem.Base.Text, Describe(body))
			}
		}
		switch {
		case strings.HasPrefix(ins.Mnemonic, "ldxr"), strings.HasPrefix(ins.Mnemonic, "ldaxr"):
			exclusive = true
		case strings.HasPrefix(ins.Mnemonic, "stxr"), strings.HasPrefix(ins.Mnemonic, "stlxr"):
			exclusive = false
		}
		if len(ins.Operands) > 0 && writesFirstOperand(ins.Mnemonic) {
			if dest, isReg := ins.Operands[0].(asm.Register); isReg && (dest.Class == asm.ClassX || dest.Class == asm.ClassW) {
				written[dest.Num] = true
			}
		}
	}
}

func TestAtomicOperandCallsLowerPastTheChecker(t *testing.T) {
	symbols := map[string]bool{"step": true, "pick": true}
	for _, carrier := range []string{"u8", "i16", "u32", "i32", "u64", "i64"} {
		for _, shape := range atomicCallShapes {
			t.Run(carrier+"/"+shape.name, func(t *testing.T) {
				fn, functions, records, tc := checkedFillFunction(t, atomicCallSource(carrier, shape.body), "op")
				for _, reallocate := range []bool{false, true} {
					body, err := CompileFor(Lane{Arch: asm.ArchArm64, Reallocate: reallocate}, fn, functions, records, nil, nil, tc)
					if err != nil {
						t.Fatalf("reallocate=%v: %v", reallocate, err)
					}
					text := Describe(body)
					if !strings.Contains(text, "bl step") && !strings.Contains(text, "bl pick") {
						t.Fatalf("the fixture must keep its call:\n%s", text)
					}
					if findings := asm.Check(body, fn, symbols); len(findings) != 0 {
						t.Fatalf("reallocate=%v: the checker refuses the lowering: %v\n%s", reallocate, findings, text)
					}
					callFreeCellAccesses(t, body)
				}
			})
		}
	}
}

// The reported program: a fetch-max as a compare-exchange loop whose desired
// operand is the call.
func TestAtomicCompareExchangeDesiredCall(t *testing.T) {
	const source = `
umax32: (a: u32, b: u32): u32 = a < b ? b | a

fetch_max: (cells: [*]Atomic[u32], index: u32, value: u32): u32 {
  seen: u32 = atomic_load_relaxed(cells[index])
  done: Bool = false
  while !done {
    prior: u32 = atomic_compare_exchange_acq_rel_acquire(cells[index], seen, umax32(seen, value))
    done = prior == seen
    seen = prior
  }
  seen
}`
	fn, functions, _, tc := checkedFillFunction(t, source, "fetch_max")
	body, err := CompileFor(Lane{Arch: asm.ArchArm64}, fn, functions, nil, nil, nil, tc)
	if err != nil {
		t.Fatal(err)
	}
	text := Describe(body)
	if !strings.Contains(text, "bl umax32") {
		t.Fatalf("the fixture must keep its call:\n%s", text)
	}
	if findings := asm.Check(body, fn, map[string]bool{"umax32": true}); len(findings) != 0 {
		t.Fatalf("the checker refuses the lowering: %v\n%s", findings, text)
	}
	callFreeCellAccesses(t, body)
	// The bounds check runs before the operands (the source order) and
	// again on the address the access goes through.
	call := strings.Index(text, "bl umax32")
	loop := strings.Index(text, "loop_")
	if before := strings.Count(text[loop:call], "b.hs"); before != 1 {
		t.Errorf("%d bounds checks between the loop head and the call, want 1:\n%s", before, text)
	}
	if after := strings.Count(text[call:strings.Index(text, "ldaxr")], "b.hs"); after != 1 {
		t.Errorf("%d bounds checks between the call and the exclusive load, want 1:\n%s", after, text)
	}
}

// A cell whose index is not a local the call leaves alone cannot be
// addressed again after the operand's call; the function is left to the C
// backend rather than lowered with the address held across the call.
func TestAtomicOperandCallWithUnstableIndexIsLeftToC(t *testing.T) {
	for _, body := range []string{
		"atomic_fetch_add_relaxed(cells[pick(i)], step(v))",
		"atomic_compare_exchange_seq_cst_seq_cst(cursors[pick(i)].tail, v, step(v))",
	} {
		fn, functions, records, tc := checkedFillFunction(t, atomicCallSource("u32", body), "op")
		_, err := CompileFor(Lane{Arch: asm.ArchArm64}, fn, functions, records, nil, nil, tc)
		var refusal Unsupported
		if !errors.As(err, &refusal) || !strings.Contains(refusal.Reason, "an operand that calls") {
			t.Errorf("%s: err = %v, want the lowering left to the C backend", body, err)
		}
	}
}
