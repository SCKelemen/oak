package nativegen

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
)

// The verifier's Oak-side model of an atomic (asm/atomics.go, lowerAtomic)
// against the native lowering of the same source. Three defects of the
// model made a correct lowering a reported disagreement:
//
//   - the cell path was lowered twice for a read-modify-write, so an index
//     with an effect was counted twice (`cells[next(count)]`);
//   - a store carried no bounds trap, so a guarded store whose result was
//     not otherwise read trapped "where Oak yields a value";
//   - the cell was read before the value operands ran, so an operand that
//     writes the cell left the model with the stale value.
const atomicModelSource = `
Cursor: type = struct { head: u64, tail: Atomic[u32] }

next: (count: [*]u32): u32 {
  count[0] = count[0] + 1
  count[0] - 1
}

poke: (cells: [*]Atomic[u32], i: u32, v: u32): u32 {
  atomic_store_relaxed(cells[i], v)
  v + 1
}

counted_fetch: (cells: [*]Atomic[u32], count: [*]u32, v: u32): u32 {
  atomic_fetch_add_seq_cst(cells[next(count)], v)
}

counted_exchange: (cells: [*]Atomic[u32], count: [*]u32, v: u32): u32 {
  atomic_exchange_acq_rel(cells[next(count)], v)
}

counted_cas: (cells: [*]Atomic[u32], count: [*]u32, v: u32): u32 {
  atomic_compare_exchange_seq_cst_seq_cst(cells[next(count)], v, v + 1)
}

counted_store: (cells: [*]Atomic[u32], count: [*]u32, v: u32): u32 {
  atomic_store_release(cells[next(count)], v)
  v
}

store_only: (cells: [*]Atomic[u32], v: u32): u32 {
  atomic_store_relaxed(cells[v], v)
  v
}

operand_writes_cell: (cells: [*]Atomic[u32], i: u32, v: u32): u32 {
  atomic_fetch_add_relaxed(cells[i], poke(cells, i, v))
}

field_fetch: (cursors: [*]Cursor, i: u32, v: u32): u32 {
  atomic_fetch_add_relaxed(cursors[i].tail, v)
}

field_store: (cursors: [*]Cursor, i: u32, v: u32): u32 {
  atomic_store_relaxed(cursors[i].tail, v)
  v
}

field_cas: (cursors: [*]Cursor, i: u32, v: u32): u32 {
  atomic_compare_exchange_seq_cst_seq_cst(cursors[i].tail, v, v + 1)
}
`

func TestAtomicLoweringsAgreeWithTheVerifierModel(t *testing.T) {
	for _, name := range []string{"counted_fetch", "counted_exchange", "counted_cas", "counted_store", "store_only", "operand_writes_cell"} {
		t.Run(name, func(t *testing.T) {
			fn, functions, records, tc := checkedFillFunction(t, atomicModelSource, name)
			body, err := CompileFor(Lane{Arch: asm.ArchArm64}, fn, functions, records, nil, nil, tc)
			if err != nil {
				t.Fatal(err)
			}
			if findings := asm.Check(body, fn, map[string]bool{"next": true, "poke": true}); len(findings) != 0 {
				t.Fatalf("the checker refuses the lowering: %v\n%s", findings, Describe(body))
			}
			body.Callees = functions
			if v := asm.Verify(body, fn, fn.Body); v.Kind != asm.VerdictProven {
				t.Fatalf("%s: %s\n%s", v.Kind, v.Message, Describe(body))
			}
		})
	}
}

// withoutBoundsChecks is body with every `cmp …; b.hs <trap>` pair removed:
// the lowering a backend that forgot the cell's bounds check would emit.
func withoutBoundsChecks(t *testing.T, body *asm.Function) *asm.Function {
	t.Helper()
	mutated := *body
	mutated.Items = nil
	removed := 0
	for i := 0; i < len(body.Items); i++ {
		if ins, isIns := body.Items[i].(asm.Instruction); isIns && ins.Mnemonic == "cmp" && i+1 < len(body.Items) {
			if branch, isBranch := body.Items[i+1].(asm.Instruction); isBranch && branch.Mnemonic == "b." && branch.Cond == "hs" {
				removed++
				i++
				continue
			}
		}
		mutated.Items = append(mutated.Items, body.Items[i])
	}
	if removed == 0 {
		t.Fatalf("the lowering has no bounds check to delete:\n%s", Describe(body))
	}
	return &mutated
}

// The same lowerings with the bounds check deleted, over a span element and
// over a record field of a span element. The seam checker refuses each: the
// access goes through an address that was not formed under the length
// guard. (The verifier's trap claim runs the other way — the machine traps
// only where Oak traps — and it makes no claim at all about a field cell;
// asm.TestAtomicsWithoutTheBoundsCheckAreRefusedByTheChecker.)
func TestAtomicLoweringsWithoutBoundsChecksAreRefused(t *testing.T) {
	for _, name := range []string{"counted_fetch", "counted_exchange", "counted_cas", "counted_store", "store_only", "operand_writes_cell", "field_fetch", "field_store", "field_cas"} {
		t.Run(name, func(t *testing.T) {
			fn, functions, records, tc := checkedFillFunction(t, atomicModelSource, name)
			body, err := CompileFor(Lane{Arch: asm.ArchArm64}, fn, functions, records, nil, nil, tc)
			if err != nil {
				t.Fatal(err)
			}
			mutated := withoutBoundsChecks(t, body)
			findings := asm.Check(mutated, fn, map[string]bool{"next": true, "poke": true})
			refused := false
			for _, finding := range findings {
				if strings.Contains(finding, "is neither") || strings.Contains(finding, "not a bound span base or an element of one") {
					refused = true
				}
			}
			if !refused {
				t.Fatalf("the checker must refuse the unguarded access, got %v\n%s", findings, Describe(mutated))
			}
		})
	}
}
