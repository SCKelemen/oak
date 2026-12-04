package prove

import (
	"strings"
	"testing"
)

// A negation or complement over u128 works at the checker's type of the
// operation (u128Lowerer.lowerArithmeticPrefix). A conditional under one
// is typed by its context, its arms widened one by one, and a call has its
// declared result type whatever its body's (docs/spec/20-types.md §3.1).
// The lowering took the operand's own width for both, 8 bits here, and
// decided the false claims below by word-level normalization in every
// mode while refuting the true ones. An operand of its own type keeps its
// width: `-n` over u8 is an 8-bit negation, widened after.
func TestU128OperationTakesTheCheckersWidth(t *testing.T) {
	src := `
wide: (c: Bool, n: u8, m: u8): u128 = -(c ? n | m)
wcpl: (c: Bool, n: u8, m: u8): u128 = ^(c ? n | m)
idw: (n: u8): u128 = n
own: (n: u8): u128 = -n

cond_neg_small: theorem (c: Bool, n: u8, m: u8) { wide(c, n, m) < u128(256) }
cond_neg_exact: theorem (c: Bool, n: u8, m: u8) { wide(c, n, m) == u128(0) - (c ? u128(n) | u128(m)) }
cond_cpl_small: theorem (c: Bool, n: u8, m: u8) { wcpl(c, n, m) < u128(256) }
cond_cpl_exact: theorem (c: Bool, n: u8, m: u8) { wcpl(c, n, m) == ^(c ? u128(n) | u128(m)) }
call_neg_small: theorem (n: u8, k: u128) { k != k || -idw(n) < u128(256) }
call_neg_exact: theorem (n: u8, k: u128) { k != k || -idw(n) == u128(0) - u128(n) }
call_cpl_small: theorem (n: u8, k: u128) { k != k || ^idw(n) < u128(256) }
call_cpl_exact: theorem (n: u8, k: u128) { k != k || ^idw(n) == u128(0) - u128(n) - u128(1) }
own_small: theorem (n: u8, k: u128) { k != k || own(n) < u128(256) }
own_wide: theorem (n: u8, k: u128) { k != k || own(n) == u128(0) - u128(n) }

main: (): i32 = 0
`
	want := map[string]Status{
		"cond_neg_small": Refuted, "cond_neg_exact": Decided,
		"cond_cpl_small": Refuted, "cond_cpl_exact": Decided,
		"call_neg_small": Refuted, "call_neg_exact": Decided,
		"call_cpl_small": Refuted, "call_cpl_exact": Decided,
		"own_small": Decided, "own_wide": Refuted,
	}
	model := check(t, src)
	for _, deferred := range []bool{false, true} {
		results, err := TheoremsWith(model, 0, deferred)
		if err != nil {
			t.Fatalf("deferred=%v: %v", deferred, err)
		}
		if deferred {
			results = ResolvePending(results, nil,
				func(name string) (Result, bool) { return GoDecision(model, name, "") },
				func(name string) (Result, bool) { return GoWitness(model, name) })
		}
		if len(results) != len(want) {
			t.Fatalf("deferred=%v: got %d results, want %d", deferred, len(results), len(want))
		}
		for _, r := range results {
			if r.Status != want[r.Name] {
				t.Errorf("deferred=%v %s: got %s (%s), want %s", deferred, r.Name, r.Status, r.Detail, want[r.Name])
			}
		}
	}
}

// Without the checker's record, a conditional's type under a negation is
// its context's, which the lowering cannot know: the operation is not
// lowered (asm's oakLowering.contextTyped). An operand of its own type
// still is, and a call still has its declared result type, so `-idw(n)`
// is still a 128-bit negation.
func TestU128ContextTypedOperandNeedsTheRecord(t *testing.T) {
	src := `
wide: (c: Bool, n: u8, m: u8): u128 = -(c ? n | m)
own: (n: u8): u128 = -n
idw: (n: u8): u128 = n
cond: theorem (c: Bool, n: u8, m: u8) { wide(c, n, m) == u128(0) - (c ? u128(n) | u128(m)) }
ident: theorem (n: u8, k: u128) { k != k || own(n) < u128(256) }
call: theorem (n: u8, k: u128) { k != k || -idw(n) == u128(0) - u128(n) }
main: (): i32 = 0
`
	model := check(t, src)
	functions, err := proofFunctions(model.Tree.Root)
	if err != nil {
		t.Fatal(err)
	}
	decls := declarationsOf(model.Tree.Root, model.TypeChecker)
	for name, refused := range map[string]bool{"cond": true, "ident": false, "call": false} {
		stated, callees, guards, reason := forDecider(model.TypeChecker, functions[name], functions, decls)
		if reason != "" {
			t.Fatalf("%s: %s", name, reason)
		}
		if _, reason, ok := lowerU128Theorem(stated, callees, guards, decls); !ok {
			t.Errorf("%s with the checker's record: not lowered: %s", name, reason)
		}
		bare := decls
		bare.CheckedTypes = nil
		lowered, reason, ok := lowerU128Theorem(stated, callees, guards, bare)
		switch {
		case refused && (ok || !strings.Contains(reason, u128ContextTypedReason)):
			t.Errorf("%s without the record: got ok=%v %q, want %q", name, ok, reason, u128ContextTypedReason)
		case !refused && !ok:
			t.Errorf("%s without the record: not lowered: %s", name, reason)
		case !refused:
			if _, decided := wordLevelU128Lowered(lowered); !decided {
				t.Errorf("%s without the record: the true claim is not decided at the word level", name)
			}
		}
	}
}
