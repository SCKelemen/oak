package main

import (
	"context"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/SCKelemen/oak/codegen/lean"
	"github.com/SCKelemen/oak/compiler"
)

// Extract from the complete production solver package, not a copied helper.
func TestOakCNFEmissionExtraction(t *testing.T) {
	model, err := compiler.New().WithPackageDir(filepath.Join("prove", "solver")).Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	names := map[string]bool{"cache_get": true, "apply_cache_put": true, "restrict_cache_put": true, "terminal_case": true, "ite_cache_get": true, "ite_cache_put": true, "restrict_cache_key": true}
	for _, root := range []string{"solver_init", "mk", "start_high_child", "cnf_store_shift", "shift_const", "load_bits", "store_bits", "const_count", "cnf_store_literal", "cnf_emit", "cnf_emit_binary", "cnf_emit_mux", "cnf_apply", "cnf_ite", "cnf_obligation", "layout_for_clauses", "cnf_allocation_fits", "bdd_allocation_fits", "sat_allocation_fits", "sat_capacity_fits", "sat_layout"} {
		names[root] = true
	}
	extracted, err := lean.Emit(withBDDCache(t, model.Tree.Root), model.TypeChecker, "Oak.CNFEmission", names)
	if err != nil {
		t.Fatal(err)
	}
	if strings.Contains(extracted, "sorry") {
		t.Fatal("CNF emission extraction contains sorry")
	}
	path := filepath.Join("spec", "lean", "Oak", "CNFEmissionExtracted.lean")
	if os.Getenv("OAK_LEAN_EXTRACT_UPDATE") == "1" {
		if err := os.WriteFile(path, []byte(extracted), 0644); err != nil {
			t.Fatal(err)
		}
	}
	committed, err := os.ReadFile(path)
	if err != nil || string(committed) != extracted {
		t.Fatalf("CNF emission extraction drift (%v); regenerate with OAK_LEAN_EXTRACT_UPDATE=1", err)
	}
}

// Exercise the actual emitter with bounded buffers, including wrapped values
// which the old addition-based capacity check admitted.
func TestOakCNFEmissionCompiled(t *testing.T) {
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Fatal("C compiler required for CNF emission regression")
	}
	dir := t.TempDir()
	files, err := filepath.Glob(filepath.Join("prove", "solver", "*.oak"))
	if err != nil {
		t.Fatal(err)
	}
	for _, path := range files {
		if filepath.Base(path) == "main.oak" {
			continue
		}
		contents, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(dir, filepath.Base(path)), contents, 0600); err != nil {
			t.Fatal(err)
		}
	}
	var source strings.Builder
	source.WriteString(`package main
case: (used: u32, capacity: u32, n: u32, expected: []u32): () {
 mem: [96]u32
 i: u32 = 0
 while i < len(mem) { mem[i] = u32(1000) + i; i = i + 1 }
 mem[1] = 0
 mem[4] = used
 mem[5] = 7
 l: Layout = Layout { cap: 0, var_at: 0, low_at: 0, high_at: 0,
   unique_at: 0, umask: 0, cache_at: 0, cmask: 0, stack_at: 0,
   stack_cap: 0, bits_at: 0, selects_at: 0, select_cap: 0,
   state_at: 0, clauses_at: 32, clauses_cap: capacity, total: 96 }
 b: u32 = n >= 2 ? { u32(5) } | { NONE }
 c: u32 = n >= 3 ? { u32(8) } | { NONE }
 cnf_emit(l, span(&mem), u32(2), b, c)
 i = 0
 while i < len(mem) { assert(mem[i] == expected[i]); i = i + 1 }
}
// Two literal rows followed by a binary row exercise both branches of cnf_lower.
check_literal_rows: (): () {
 l: Layout = layout_for_clauses(u32(8), u32(4), u32(128))
 mem: [16384]u32
 assert(l.total <= len(mem))
 p: [33]u32
 p[0] = 3
 p[2] = 1
 p[3] = 8
 p[8] = KIND_CONST
 p[10] = 1
 p[14] = 1
 p[16] = KIND_CONST
 p[24] = KIND_BINARY
 p[25] = BOP_OR
 p[27] = 1
 p[28] = 1
 p[32] = 2
 values: [8]u64 = [8]u64{0, 1, 255, 2147483648, 4294967296,
                            9223372036854775808, 11936128518282651045, 18446744073709551615}
 w: u32 = 1
 while w <= u32(64) {
   p[18] = w
   p[26] = w
   sample: u32 = 0
   while sample < len(values) {
     word: u64 = values[sample]
     p[22] = u32_trunc_u64(word)
     p[23] = u32_trunc_u64(word >> u64(32))
     i: u32 = 0
     while i < u32(256) { mem[l.bits_at+i] = u32(100)+i; i = i+u32(1) }
     verdict: u32 = (word & u64(1)) != u64(0) ? { CNF_PROVEN } | { CNF_REFUTED }
     assert(cnf_lower(l, span(&mem), view(&p)) == verdict)
     i = u32(0)
     while i < u32(256) {
       row: u32 = i / u32(64)
       lane: u32 = i % u32(64)
       expected: u32 = i == u32(0) ? { u32(1) } | {
         (row == u32(1) || row == u32(2)) && lane < w ? { u32_trunc_u64((word >> u64(lane)) & u64(1)) } | { u32(100)+i }
       }
       assert(mem[l.bits_at+i] == expected)
       i = i + u32(1)
     }
     sample = sample + u32(1)
   }
   w = w + u32(1)
 }
}
// The externally packed count may exceed its declared lane width. Exercise
// the decoder's existing full 64-bit modulo and dirty inactive source lanes.
check_shift_rows: (): () {
 l: Layout = layout_for_clauses(u32(8), u32(4), u32(128))
 mem: [16384]u32
 p: [33]u32
 p[0] = 3
 p[2] = 1
 p[3] = 8
 p[8] = KIND_CONST
 p[14] = 2779096485
 p[15] = 2147483649
 p[16] = KIND_CONST
 p[18] = 1
 p[24] = KIND_BINARY
 p[27] = 0
 p[28] = 1
 p[32] = 2
 widths: [7]u32 = [7]u32{1,7,31,32,33,63,64}
 counts: [6]u64 = [6]u64{0,1,64,4294967296,9223372036854775809,18446744073709551615}
 s: u32 = 0
 while s < len(widths) {
   sw: u32 = widths[s]
   p[10] = sw
   w: u32 = 1
   while w <= u32(64) {
     p[26] = w
     sample: u32 = 0
     while sample < len(counts) {
       count: u64 = counts[sample]
       p[22] = u32_trunc_u64(count)
       p[23] = u32_trunc_u64(count >> u64(32))
       k: u32 = u32_trunc_u64(count % u64(w))
       op: u32 = BOP_SHL
       while op <= BOP_SHR {
         p[25] = op
         i: u32 = 0
         while i < u32(256) { mem[l.bits_at+i] = u32(1000) + i; i = i+u32(1) }
         outcome: u32 = cnf_lower(l, span(&mem), view(&p))
         ref: Bits = shift_const(load_bits(l, span(&mem), u32(0), sw, w), k, op == BOP_SHL, w)
         expected: u32 = ref.at[0] == BDD_TRUE ? { CNF_PROVEN } | { CNF_REFUTED }
         assert(outcome == expected)
         i = 0
         while i < u32(128) {
           word: u32 = i < w ? { ref.at[i] } | { u32(1128) + i }
           assert(mem[l.bits_at + u32(128) + i] == word)
           i = i + u32(1)
         }
         op = op + u32(1)
       }
       sample = sample + u32(1)
     }
     w = w + u32(1)
   }
   s = s + u32(1)
 }
}
main: (): i32 {
check_literal_rows()
check_shift_rows()
`)
	cases := 0
	for _, capacity := range []uint32{0, 7, 8, 9, 10, 11, 12, 16, 32} {
		for _, used := range []uint32{0, 1, 3, 4, 5, 8, 20, 32, 0xfffffff0, 0xfffffff6, 0xfffffff8, 0xfffffffa, 0xfffffffe, 0xffffffff} {
			for n := uint32(1); n <= 3; n++ {
				expected := make([]uint32, 96)
				for i := range expected {
					expected[i] = 1000 + uint32(i)
				}
				expected[1], expected[4], expected[5] = 0, used, 7
				fits := uint64(8)+uint64(used)+uint64(n)+1 <= uint64(capacity)
				if fits {
					at := 32 + 8 + used
					expected[at] = n
					for j, edge := range []uint32{2, 5, 8}[:n] {
						expected[int(at)+1+j] = cnfLiteralWant(edge)
					}
					expected[4], expected[5] = used+n+1, 8
				} else {
					expected[1] = 1
				}
				fmt.Fprintf(&source, "want%d: [96]u32 = [96]u32{", cases)
				for i, w := range expected {
					if i > 0 {
						source.WriteString(",")
					}
					fmt.Fprint(&source, w)
				}
				fmt.Fprintf(&source, "}\ncase(%d, %d, %d, view(&want%d))\n", used, capacity, n, cases)
				cases++
			}
		}
	}
	// The guard is also checked near the full UInt32 limit without allocating
	// fictitious multi-gigabyte buffers or executing an invalid layout.
	for _, used := range []uint32{0, 0xfffffff0, 0xfffffff4, 0xfffffff5, 0xfffffff6, 0xfffffff7, 0xffffffff} {
		for _, n := range []uint32{0, 1, 2, 3, 4, 0xffffffff} {
			for _, cap := range []uint32{0, 12, 0xfffffffe, 0xffffffff} {
				want := n >= 1 && n <= 3 && uint64(8)+uint64(used)+uint64(n)+1 <= uint64(cap)
				fmt.Fprintf(&source, "assert(cnf_clause_fits(%d, %d, %d) == %t)\n", used, n, cap, want)
			}
		}
	}
	source.WriteString("0\n}\n")
	if err := os.WriteFile(filepath.Join(dir, "main.oak"), []byte(source.String()), 0600); err != nil {
		t.Fatal(err)
	}
	generated, err := compiler.New().WithPackageDir(dir).EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	cpath, bin := filepath.Join(dir, "emit.c"), filepath.Join(dir, "emit")
	if err := os.WriteFile(cpath, []byte(generated), 0600); err != nil {
		t.Fatal(err)
	}
	ctx, cancel := context.WithTimeout(t.Context(), 2*time.Minute)
	defer cancel()
	if out, err := exec.CommandContext(ctx, cc, "-std=c99", "-O1", "-o", bin, cpath, "-lm").CombinedOutput(); err != nil {
		t.Fatalf("cc: %v\n%s", err, out)
	}
	if out, err := exec.CommandContext(ctx, bin).CombinedOutput(); err != nil {
		t.Fatalf("emitter: %v\n%s", err, out)
	}
	t.Logf("checked all 96 words after %d production emissions, 168 guard boundaries, and 5376 packed constant shifts", cases)
}

func TestOakCNFEmissionLean(t *testing.T) {
	lake, err := exec.LookPath("lake")
	if err != nil {
		if os.Getenv("OAK_REQUIRE_LRAT_BINDING_LEAN") != "" {
			t.Fatal("lake required for CNF emission proof")
		}
		t.Skip("lake unavailable; formal CI requires CNF emission proof")
	}
	var contract strings.Builder
	contract.WriteString(`import Oak.CNFEmission
import Oak.CNFTermBits
import Oak.CNFShift
open Oak.CNFEmission
example (used n capacity : UInt32) (fuel : Nat) :
    cnf_clause_fits used n capacity fuel = some true ↔
      1 ≤ n.toNat ∧ n.toNat ≤ 3 ∧ 8 + used.toNat + n.toNat + 1 ≤ capacity.toNat :=
  fits_iff used n capacity fuel
example (l : Layout) (mem : Array UInt32) (a b c : UInt32) (fuel : Nat)
    (h : cnf_clause_fits (used l mem) (arity b c) l.clauses_cap fuel = some false) :
    cnf_emit l mem a b c fuel = some ((), mem.setIfInBounds (l.state_at + STATE_EXCEEDED).toNat 1) :=
  refused l mem a b c fuel h
example (l : Layout) (mem out : Array UInt32) (a b c : UInt32) (fuel : Nat)
    (accepted : cnf_clause_fits (used l mem) (arity b c) l.clauses_cap fuel = some true)
    (region : l.clauses_at.toNat + l.clauses_cap.toNat < 4294967296)
    (capacity : l.clauses_at.toNat + l.clauses_cap.toNat ≤ mem.size)
    (separate : l.state_at.toNat + 6 ≤ l.clauses_at.toNat)
    (run : cnf_emit l mem a b c fuel = some ((), out))
    (valid : ∀ e ∈ edges a b c, 2 ≤ e) (assignment : Oak.RupCheck.Assignment) :
    Oak.RupCheck.SatisfiesClause assignment
      ((readPayload out (l.clauses_at.toNat + 8 + (used l mem).toNat)
        (edges a b c).length).map Oak.LRATRUP.decodeWord) ↔
      ∃ e ∈ edges a b c, Oak.CNFLiteral.edgeValue assignment e = true :=
  production_clause l mem out a b c fuel accepted region capacity separate run valid assignment
example (u n cap count : UInt32) (fuel : Nat)
    (h : cnf_clause_fits u n cap fuel = some true) (hc : count ≤ u) :
    (u + n + 1).toNat = u.toNat + n.toNat + 1 ∧ (count + 1).toNat = count.toNat + 1 :=
  counters_no_wrap u n cap count fuel h hc
example (l : Layout) (mem out : Array UInt32) (a b c : UInt32) (fuel k : Nat)
    (h : cnf_clause_fits (used l mem) (arity b c) l.clauses_cap fuel = some true)
    (region : l.clauses_at.toNat + l.clauses_cap.toNat < 4294967296)
    (run : cnf_emit l mem a b c fuel = some ((), out))
    (outside : k < l.clauses_at.toNat + 8 + (used l mem).toNat ∨
      l.clauses_at.toNat + 8 + (used l mem).toNat + 1 + (edges a b c).length ≤ k)
    (notUsed : (l.state_at + STATE_CLAUSES_USED).toNat ≠ k)
    (notCount : (l.state_at + STATE_CLAUSE_COUNT).toNat ≠ k) :
    out.getD k 0 = mem.getD k 0 :=
  production_frame l mem out a b c fuel k h region run outside notUsed notCount
-- This is the prior overflow admission; the revised production guard refuses.
example : decide (((4294967290 : UInt32) + 1 + 1 + 8) ≤ 16) = true := by decide +kernel
example : cnf_clause_fits 4294967290 1 16 0 = some false := by decide +kernel
-- Dirty input padding and inactive destination lanes have distinct values.
private def shiftMem : Array UInt32 := (Array.range 192).map (fun i => (100+i).toUInt32)
example : ((cnf_store_shift default shiftMem 1 0 2 4 1 true 5).map (fun r => r.2.extract 64 69)) =
  some #[0,100,101,0,168] := by decide +kernel
example : ((cnf_store_shift default shiftMem 1 0 2 4 1 false 5).map (fun r => r.2.extract 64 69)) =
  some #[101,0,0,0,168] := by decide +kernel
example : ((cnf_store_shift default shiftMem 1 0 64 1 0 false 2).map (fun r => r.2.extract 64 66)) =
  some #[100,165] := by decide +kernel
`)
	for _, used := range []uint32{0, 0xfffffff0, 0xfffffff4, 0xfffffff5, 0xfffffff6, 0xfffffff7, 0xffffffff} {
		for _, n := range []uint32{0, 1, 2, 3, 4, 0xffffffff} {
			for _, cap := range []uint32{0, 12, 0xfffffffe, 0xffffffff} {
				want := n >= 1 && n <= 3 && uint64(8)+uint64(used)+uint64(n)+1 <= uint64(cap)
				fmt.Fprintf(&contract, "example : cnf_clause_fits %d %d %d 0 = some %t := by decide +kernel\n", used, n, cap, want)
			}
		}
	}

	names := []string{"fits_iff", "refused", "emitted_exact", "writeWords_size", "writeWords_outside", "writeWords_read", "addresses_exact", "edges_length", "production_record", "production_clause", "counters_no_wrap", "production_frame"}
	qualified := make([]string, 0, len(names)+3)
	for _, name := range names {
		qualified = append(qualified, "CNFEmission."+name)
	}
	qualified = append(qualified, "CNFTermBits.cursor_next", "CNFTermBits.packed_digit", "CNFTermBits.store_literal_frame",
		"CNFShift.publish", "CNFShift.materialized", "CNFShift.both_operands", "CNFShift.count_mod", "CNFShift.from_table", "CNFShift.constructed")
	for _, name := range qualified {
		fmt.Fprintf(&contract, "#print axioms Oak.%s\n", name)
	}
	path := filepath.Join(t.TempDir(), "CNFEmissionContract.lean")
	if err := os.WriteFile(path, []byte(contract.String()), 0600); err != nil {
		t.Fatal(err)
	}
	ctx, cancel := context.WithTimeout(t.Context(), 3*time.Minute)
	defer cancel()
	for _, args := range [][]string{{"build", "Oak.CNFEmission", "Oak.CNFTermBits", "Oak.CNFShift"}, {"env", "lean", path}} {
		cmd := exec.CommandContext(ctx, lake, args...)
		cmd.Dir = filepath.Join("spec", "lean")
		out, err := cmd.CombinedOutput()
		if err != nil {
			t.Fatalf("CNF emission proof: %v\n%s", err, out)
		}
		if args[0] != "env" {
			continue
		}
		if err := cnfAxiomAudit(string(out), "Oak", qualified); err != nil {
			t.Fatalf("%v\n%s", err, out)
		}
	}
}
