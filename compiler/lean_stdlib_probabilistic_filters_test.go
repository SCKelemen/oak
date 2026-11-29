package compiler

import (
	"fmt"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// TestLeanProbabilisticFiltersFaithful runs the committed Lean extraction of
// probabilistic/filters (spec/lean/Oak/Stdlib/ProbabilisticFiltersExtracted.lean)
// and the compiled Oak package on one corpus of operation traces and
// requires both to agree with the Go models of
// e2e_stdlib_probabilistic_filters_test.go: every outcome and the complete
// final storage of each trace. The drift test says the committed extraction
// is current; this says it computes what the compiled code computes, which
// is what the theorems of ProbabilisticFilters*Laws.lean rest on. It is a
// scoped correspondence test in the manner of lean_stdlib_bytes_copy_test.go:
// it builds only the extraction module, so it does not need the whole Lean
// library. It skips without a Lean toolchain.
func TestLeanProbabilisticFiltersFaithful(t *testing.T) {
	skipInShort(t)
	lake := findLake()
	if lake == "" {
		t.Skip("lake not found (PATH or ~/.elan/bin); the faithfulness check needs the Lean toolchain")
	}
	root, err := filepath.Abs(filepath.Join("..", "spec", "lean"))
	if err != nil {
		t.Fatal(err)
	}
	rng := rand.New(rand.NewSource(20261129))

	var lean strings.Builder
	lean.WriteString(`import Oak.Stdlib.ProbabilisticFiltersExtracted
open Oak.Stdlib.ProbabilisticFilters

set_option maxRecDepth 65536

def fuel : Nat := 200000

def errCode (e : Error) : Nat :=
  match e with
  | .InvalidConfig => 1
  | .StorageTooSmall => 2
  | .Incompatible => 3
  | .NotPresent => 4
  | .Full => 5
  | .ScratchTooSmall => 6
  | .ConstructionFailed => 7

def code (r : Result_Bool_Error) : Nat :=
  match r with
  | .Ok true => 1
  | .Ok false => 0
  | .Err e => 16 + errCode e

def countCode (r : Result_u32_Error) : Nat :=
  match r with
  | .Ok n => n.toNat
  | .Err e => 1000000 + errCode e

def showNats (xs : List Nat) : String :=
  String.join (xs.map (fun v => " " ++ toString v))

`)
	var want []string
	var names []string

	// The five dynamic filters: one random trace each, run through the
	// compiled package (against the model, byte for byte) and through the
	// extraction.
	type dynamic struct {
		tag, cell, leanCell, cfgType, cfg, leanCfg, prefix string
		length                                             int
		model                                              func() pfModel
		removes                                            bool
		ops                                                int
	}
	cases := []dynamic{
		{"bloom", "u64", "UInt64", "filters.Bloom", "filters.Bloom { words: u32(3), probes: u32(5), seed: u64(11) }", "({ words := 3, probes := 5, seed := 11 } : Bloom)", "bloom", 3, func() pfModel { return newPfBloom(3, 5, 11) }, false, 120},
		{"blocked", "u64", "UInt64", "filters.Blocked", "filters.Blocked { blocks: u32(2), seed: u64(12) }", "({ blocks := 2, seed := 12 } : Blocked)", "blocked", 16, func() pfModel { return newPfBlocked(2, 12) }, false, 120},
		{"counting", "u64", "UInt64", "filters.Counting", "filters.Counting { words: u32(2), probes: u32(3), seed: u64(13) }", "({ words := 2, probes := 3, seed := 13 } : Counting)", "counting", 2, func() pfModel { return newPfCounting(2, 3, 13) }, true, 260},
		{"cuckoo", "u64", "UInt64", "filters.Cuckoo", "filters.Cuckoo { buckets: u32(4), kicks: u32(6), seed: u64(14) }", "({ buckets := 4, kicks := 6, seed := 14 } : Cuckoo)", "cuckoo", 5, func() pfModel { return newPfCuckoo(4, 6, 14) }, true, 300},
		{"quotient", "u16", "UInt16", "filters.Quotient", "filters.Quotient { qbits: u32(4), rbits: u32(3), seed: u64(15) }", "({ qbits := 4, rbits := 3, seed := 15 } : Quotient)", "quotient", 18, func() pfModel { return newPfQuotient(4, 3, 15) }, true, 300},
	}
	for _, c := range cases {
		s := &pfScript{cell: c.cell, length: c.length, cfgType: c.cfgType, cfg: c.cfg, prefix: c.prefix}
		plan := c.model()
		var live []uint64
		for i := 0; i < c.ops; i++ {
			r := rng.Intn(10)
			switch {
			case r < 4 || len(live) == 0:
				key := rng.Uint64() % 48
				if plan.add(key) < pfErr {
					live = append(live, key)
				}
				s.op(0, key)
			case r < 6 && c.removes:
				at := rng.Intn(len(live))
				key := live[at]
				live = append(live[:at], live[at+1:]...)
				plan.remove(key)
				s.op(2, key)
			case r < 7 && c.removes:
				// A key the model says is absent: NotPresent, nothing changes.
				if key := 1000 + rng.Uint64()%1000; plan.contains(key) == pfOkFalse {
					plan.remove(key)
					s.op(2, key)
				}
			default:
				s.op(1, rng.Uint64()%64)
			}
		}
		// Compiled Oak against the model.
		kinds, keys := append([]byte(nil), s.kinds...), append([]uint64(nil), s.keys...)
		pfRun(t, "pf_faithful_"+c.tag, s, c.model(), nil)
		// The extraction against the model: outcomes, then the final storage.
		fmt.Fprintf(&lean, "def ops_%s : List (Nat × UInt64) := [", c.tag)
		for i, kind := range kinds {
			if i > 0 {
				lean.WriteString(", ")
			}
			fmt.Fprintf(&lean, "(%d, %d)", kind, keys[i])
		}
		lean.WriteString("]\n\n")
		fmt.Fprintf(&lean, "def run_%[1]s : String :=\n  let cfg := %[2]s\n  let final := ops_%[1]s.foldl (fun (acc : Array %[3]s × List Nat) (op : Nat × UInt64) =>\n    match op.1 with\n    | 0 => match %[4]s_add acc.1 cfg op.2 fuel with\n      | some (r, st) => (st, code r :: acc.2)\n      | none => (acc.1, 999 :: acc.2)\n", c.tag, c.leanCfg, c.leanCell, c.prefix)
		if c.removes {
			fmt.Fprintf(&lean, "    | 2 => match %s_remove acc.1 cfg op.2 fuel with\n      | some (r, st) => (st, code r :: acc.2)\n      | none => (acc.1, 999 :: acc.2)\n", c.prefix)
		}
		fmt.Fprintf(&lean, "    | _ => match %[4]s_contains acc.1 cfg op.2 fuel with\n      | some r => (acc.1, code r :: acc.2)\n      | none => (acc.1, 999 :: acc.2)) (Array.replicate %[5]d (0 : %[3]s), ([] : List Nat))\n  \"%[1]s\" ++ showNats final.2.reverse ++ \" |\" ++ showNats (final.1.toList.map (fun v => v.toNat))\n\n", c.tag, c.leanCfg, c.leanCell, c.prefix, c.length)
		names = append(names, "run_"+c.tag)
		want = append(want, c.tag+pfTraceLine(c.model(), kinds, keys))
	}

	// Xor: a build that peels, with queries of stored and other keys, and a
	// build over a duplicate key, which must fail and leave the pattern.
	xorKeys := make([]uint64, 15)
	for i := range xorKeys {
		xorKeys[i] = rng.Uint64()
	}
	const block = 17
	seed := uint64(0)
	for {
		if _, ok := pfXorBuild(block, seed, xorKeys); ok {
			break
		}
		seed++
	}
	probes := append(append([]uint64(nil), xorKeys...), 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12)
	duplicate := append(append([]uint64(nil), xorKeys[:6]...), xorKeys[2])
	for _, x := range []struct {
		tag, leanCell string
		bits          int
		keys          []uint64
	}{
		{"xor8", "UInt8", 8, xorKeys}, {"xor16", "UInt16", 16, xorKeys}, {"xor8dup", "UInt8", 8, duplicate}, {"xor16dup", "UInt16", 16, duplicate},
	} {
		pattern := uint64(0x5A)
		if x.bits == 16 {
			pattern = 0x5A5A
		}
		literal := func(values []uint64) string {
			var b strings.Builder
			b.WriteString("#[")
			for i, v := range values {
				if i > 0 {
					b.WriteString(", ")
				}
				fmt.Fprint(&b, v)
			}
			b.WriteString("]")
			return b.String()
		}
		fmt.Fprintf(&lean, "def run_%[1]s : String :=\n  let cfg : Xor := { block := %[2]d, seed := %[3]d }\n  let keys : Array UInt64 := %[4]s\n  let probes : List UInt64 := %[5]s.toList\n  match xor%[6]d_build (Array.replicate %[7]d %[8]d) cfg keys (Array.replicate %[9]d 0) fuel with\n  | some (r, st, _) => \"%[1]s \" ++ toString (countCode r) ++ showNats (st.toList.map (fun v => v.toNat)) ++ \" |\" ++\n      showNats (probes.map (fun k => match xor%[6]d_contains st cfg k fuel with | some q => code q | none => 999))\n  | none => \"%[1]s none\"\n\n",
			x.tag, block, seed, literal(x.keys), literal(probes), x.bits, 3*block, pattern, 9*block+2*len(x.keys))
		names = append(names, "run_"+x.tag)
		mask := uint64(1)<<x.bits - 1
		cells := make([]uint64, 3*block)
		for i := range cells {
			cells[i] = pattern
		}
		line := x.tag
		if solution, ok := pfXorBuild(block, seed, x.keys); ok {
			line += fmt.Sprintf(" %d", len(x.keys))
			for i := range cells {
				cells[i] = solution[i] & mask
			}
		} else {
			line += fmt.Sprintf(" %d", 1000000+pfConstructionFailed)
		}
		for _, v := range cells {
			line += fmt.Sprintf(" %d", v)
		}
		line += " |"
		for _, k := range probes {
			line += fmt.Sprintf(" %d", pfBool(pfXorContains(cells, block, seed, mask, k)))
		}
		want = append(want, line)
	}
	// Binary fuse: the same two shapes with the reference geometry.
	fuseLength, fuseCount := pfFuseGeometry(uint32(len(xorKeys)))
	fuseCells := (fuseCount + 2) * fuseLength
	fuseIndexes := func(h uint64) [3]uint32 { return pfFuseIndexes(fuseLength, fuseCount, h) }
	fuseSeed := uint64(0)
	for {
		if _, ok := pfPeel(fuseCells, fuseIndexes, fuseSeed, xorKeys); ok {
			break
		}
		fuseSeed++
	}
	for _, x := range []struct {
		tag  string
		bits int
		keys []uint64
	}{
		{"fuse8", 8, xorKeys}, {"fuse16", 16, xorKeys}, {"fuse8dup", 8, duplicate}, {"fuse16dup", 16, duplicate},
	} {
		pattern := uint64(0x5A)
		if x.bits == 16 {
			pattern = 0x5A5A
		}
		literal := func(values []uint64) string {
			var b strings.Builder
			b.WriteString("#[")
			for i, v := range values {
				if i > 0 {
					b.WriteString(", ")
				}
				fmt.Fprint(&b, v)
			}
			b.WriteString("]")
			return b.String()
		}
		fmt.Fprintf(&lean, "def run_%[1]s : String :=\n  let cfg : Fuse := { segment_length := %[2]d, segment_count := %[3]d, seed := %[4]d }\n  let keys : Array UInt64 := %[5]s\n  let probes : List UInt64 := %[6]s.toList\n  match fuse%[7]d_build (Array.replicate %[8]d %[9]d) cfg keys (Array.replicate %[10]d 0) fuel with\n  | some (r, st, _) => \"%[1]s \" ++ toString (countCode r) ++ showNats (st.toList.map (fun v => v.toNat)) ++ \" |\" ++\n      showNats (probes.map (fun k => match fuse%[7]d_contains st cfg k fuel with | some q => code q | none => 999))\n  | none => \"%[1]s none\"\n\n",
			x.tag, fuseLength, fuseCount, fuseSeed, literal(x.keys), literal(probes), x.bits, fuseCells, pattern, 3*int(fuseCells)+2*len(x.keys))
		names = append(names, "run_"+x.tag)
		mask := uint64(1)<<x.bits - 1
		cells := make([]uint64, fuseCells)
		for i := range cells {
			cells[i] = pattern
		}
		line := x.tag
		if solution, ok := pfPeel(fuseCells, fuseIndexes, fuseSeed, x.keys); ok {
			line += fmt.Sprintf(" %d", len(x.keys))
			for i := range cells {
				cells[i] = solution[i] & mask
			}
		} else {
			line += fmt.Sprintf(" %d", 1000000+pfConstructionFailed)
		}
		for _, v := range cells {
			line += fmt.Sprintf(" %d", v)
		}
		line += " |"
		for _, k := range probes {
			line += fmt.Sprintf(" %d", pfBool(pfFuseContains(cells, fuseLength, fuseCount, fuseSeed, mask, k)))
		}
		want = append(want, line)
	}
	lean.WriteString("def main : IO Unit := do\n")
	for _, name := range names {
		fmt.Fprintf(&lean, "  IO.println %s\n", name)
	}

	if dump := os.Getenv("OAK_FAITHFUL_DUMP"); dump != "" {
		_ = os.MkdirAll(dump, 0o755)
		_ = os.WriteFile(filepath.Join(dump, "probabilistic_filters.lean"), []byte(lean.String()), 0o644)
	}
	build := exec.Command(lake, "build", "Oak.Stdlib.ProbabilisticFiltersExtracted")
	build.Dir = root
	if out, err := build.CombinedOutput(); err != nil {
		t.Fatalf("lake build: %v\n%s", err, out)
	}
	driver := filepath.Join(t.TempDir(), "probabilistic_filters.lean")
	if err := os.WriteFile(driver, []byte(lean.String()), 0o644); err != nil {
		t.Fatal(err)
	}
	run := exec.Command(lake, "env", "lean", "--run", driver)
	run.Dir = root
	out, err := run.CombinedOutput()
	if err != nil {
		t.Fatalf("lake env lean --run: %v\n%s", err, out)
	}
	got := strings.Split(strings.TrimRight(string(out), "\n"), "\n")
	if len(got) != len(want) {
		t.Fatalf("the extraction printed %d lines, want %d:\n%s", len(got), len(want), out)
	}
	for i := range want {
		if got[i] != want[i] {
			t.Errorf("case %s differs\n  extraction: %s\n  model:      %s", names[i], got[i], want[i])
		}
	}
}

// pfTraceLine is the line the Lean driver prints for a trace: the outcome
// of every add, contains and remove, then the storage cells.
func pfTraceLine(m pfModel, kinds []byte, keys []uint64) string {
	var b strings.Builder
	for i, kind := range kinds {
		switch kind {
		case 0:
			fmt.Fprintf(&b, " %d", m.add(keys[i]))
		case 1:
			fmt.Fprintf(&b, " %d", m.contains(keys[i]))
		case 2:
			fmt.Fprintf(&b, " %d", m.remove(keys[i]))
		}
	}
	b.WriteString(" |")
	image := m.image()
	width := 8
	if _, quotient := m.(*pfQuotient); quotient {
		width = 2
	}
	for i := 0; i+width <= len(image); i += width {
		var v uint64
		for j := width - 1; j >= 0; j-- {
			v = v<<8 | uint64(image[i+j])
		}
		fmt.Fprintf(&b, " %d", v)
	}
	return b.String()
}
