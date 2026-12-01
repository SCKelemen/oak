package asm

import (
	"fmt"
	"testing"

	"github.com/SCKelemen/oak/ast"
)

// verifyViewArgumentCall verifies `get: (i: u32) -> u32 = read(view(&T), i)`
// against machine code that passes T's address with the given ABI length.
// The callee is taken at its Oak body, so its index check is the caller's
// trap obligation on both sides.
func verifyViewArgumentCall(t *testing.T, calleeDecl string, length int, tables map[string]Table) Verdict {
	t.Helper()
	const decl = "get: (i: u32) -> u32"
	source, err := parseSignatureWithBody(decl + " = read(view(&T), i)")
	if err != nil {
		t.Fatal(err)
	}
	read, err := parseSignatureWithBody(calleeDecl)
	if err != nil {
		t.Fatal(err)
	}
	body := fmt.Sprintf(` = {
  bind w0 = i
  clobber x0, x1, x2, x30
  frame 16
  sub sp, sp, #16
  str x30, [sp]
  mov w2, w0
  adrl x0, data_T
  mov w1, #%d
  bl read
  ldr x30, [sp]
  add sp, sp, #16
  ret
}`, length)
	unit, errs := ParseUnit("call.oakasm", decl+body)
	if len(errs) != 0 {
		t.Fatal(errs)
	}
	fn := unit.Functions[0]
	fn.Tables = tables
	fn.Callees = map[string]*ast.FunctionStatement{"read": read}
	if findings := Check(fn, source, map[string]bool{"read": true}); len(findings) != 0 {
		t.Fatalf("length %d: %v", length, findings)
	}
	return Verify(fn, source, source.Body)
}

// A table viewed directly in a call's argument is the callee's span whole:
// the source bound of the callee's index is the table's declared count, the
// same constant the machine passes as the ABI length. The source side reads
// the count from the declaration, never from the machine: with a shorter
// ABI length the machine callee traps on an index Oak accepts, and the
// trap-domain obligation refuses the proof.
//
// A longer ABI length was outside the obligation while the admission rule
// was one-way. The rule is two-way since 2026-11-30
// (docs/spec/94-assembler.md §8) and a longer length is refused too:
// TestTwoWayTrapDomainFabricatedTableLength.
func TestVerifyTableViewArgumentBounds(t *testing.T) {
	tables := map[string]Table{"data_T": {Size: 16, Elem: 4}}
	for _, tc := range []struct {
		length int
		proven bool
	}{{4, true}, {3, false}, {1, false}} {
		v := verifyViewArgumentCall(t, "read: (v: []u32, i: u32) -> u32 = v[i]", tc.length, tables)
		if (v.Kind == VerdictProven) != tc.proven {
			t.Errorf("ABI length %d: got %s: %s, want proven=%v", tc.length, v.Kind, v.Message, tc.proven)
		}
	}
}

// The callee's parameter name is not the table's: a parameter spelled like
// another table takes its bound from the table it aliases (T, four
// elements), not from the table of its own spelling (U, eight). The refusal
// checked here is the shorter length's; a machine that passes U's count
// traps later than the source and is refused by the converse direction.
func TestVerifyTableViewArgumentBoundIgnoresParameterSpelling(t *testing.T) {
	tables := map[string]Table{"data_T": {Size: 16, Elem: 4}, "data_U": {Size: 32, Elem: 4}}
	for _, tc := range []struct {
		length int
		proven bool
	}{{4, true}, {3, false}} {
		v := verifyViewArgumentCall(t, "read: (U: []u32, i: u32) -> u32 = U[i]", tc.length, tables)
		if (v.Kind == VerdictProven) != tc.proven {
			t.Errorf("ABI length %d: got %s: %s, want proven=%v", tc.length, v.Kind, v.Message, tc.proven)
		}
	}
}
