package compiler

import (
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
)

// Exercise the projected API through the verified linker's complete callee
// check. In each 17-byte chunk "aba" starts in the last active SIMD lane
// and "bab" at the remaining scalar position. Two more matches cross the join.
func TestE2EVerifiedLiteralStream(t *testing.T) {
	requireArm64Host(t)
	if runtime.GOOS != "darwin" && runtime.GOOS != "linux" {
		t.Skip("requires an ARM64 executable format supported by the Oak linker")
	}
	const source = `package main
Hits: literals = { "aba", "bab" }
chunk: [17]u8 = [97, 98, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 97, 98, 97, 98]
main: (): u32 {
  state: [1]LiteralsCarry = [hits_carry()]
  first: u32 = hits_feed(span(&state), view(&chunk))
  second: u32 = hits_feed(span(&state), view(&chunk))
  first * u32(10) + second
}
`
	image, err := New().WithSource("stream.oak", source).WithVerifiedProfile().EmitExecutable().Get()
	if err != nil {
		t.Fatal(err)
	}
	path := filepath.Join(t.TempDir(), "stream")
	if err := os.WriteFile(path, image, 0o755); err != nil {
		t.Fatal(err)
	}
	if _, hits, abnormal := runE2EBinary(t, path); abnormal || hits != 24 {
		t.Fatalf("stream returned %d, abnormal %v, want 24 (two matches then four)", hits, abnormal)
	}
}

// TestE2ENativeLiteralsVerdicts pins the verifier's verdicts on the
// literal scanner's kernel (stdlib/literals.oak): `verify_first` and
// `verify_count`, whose bodies read a frame array at the loop's index and
// call `literal_at` inside a nested loop, are proven by coupling their
// three loops, and `build`, whose loop body asserts and stores through
// its table span, is proven with the memory it writes
// (docs/spec/94-assembler.md §8, "The literal scanner's kernel").
func TestE2ENativeLiteralsVerdicts(t *testing.T) {
	requireArm64Host(t)
	src, err := os.ReadFile("../stdlib/literals.oak")
	if err != nil {
		t.Skip(err)
	}
	var infos []string
	comp := New().WithSource("literals.oak", string(src)+"\nmain: (): u32 = u32(0)\n").WithNativeBodies().WithNativeAsm().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
		if d.Source == "native" {
			infos = append(infos, d.Message)
		}
	})
	if _, err := comp.EmitNative(HostObjectFormat()).Get(); err != nil {
		t.Fatalf("compilation failed: %v", err)
	}
	joined := strings.Join(infos, "\n")
	if !strings.Contains(joined, "asm unit candidate_at: proven equal to its Oak body at the bit level") {
		t.Errorf("the masked literal comparison must be proven; diagnostics:\n%s", joined)
	}
	for _, fn := range []string{"verify_first_neon_abi", "verify_count_neon_abi"} {
		if !strings.Contains(joined, "asm unit "+fn+": proven equal to its Oak body at the bit level — 3 nested data-dependent loops coupled inductively") {
			t.Errorf("%s must be proven by loop coupling; diagnostics:\n%s", fn, joined)
		}
	}
	if !strings.Contains(joined, "asm unit build: proven equal to its Oak body at the bit level — 2 data-dependent loops coupled inductively") || !strings.Contains(joined, "and the span memory it writes (tables)") {
		t.Errorf("build must be proven with the memory it writes; diagnostics:\n%s", joined)
	}
	if !strings.Contains(joined, "asm unit verify_first_neon_abi: proven") || strings.Contains(joined, "verify_first_neon_abi: proven equal to its Oak body at the bit level — 3 nested data-dependent loops coupled inductively (l↔r17, found↔r16, j↔r14, found↔r16, k↔k, same↔same), 0 concrete inputs") {
		t.Errorf("verify_first must be proven with witnesses (vector lanes and long spans); diagnostics:\n%s", joined)
	}
	if !strings.Contains(joined, "asm unit tail_possible: proven equal to its Oak body") {
		t.Errorf("the scalar tail filter must be proven; diagnostics:\n%s", joined)
	}
	if !strings.Contains(joined, "asm unit longest: proven") {
		t.Errorf("longest must be proven; diagnostics:\n%s", joined)
	}
	if !strings.Contains(joined, "asm unit joined_count: proven equal to its Oak body at the bit level — 2 nested data-dependent loops coupled inductively") {
		t.Errorf("the crossing count must be proven for all overlaps and remaining bytes; diagnostics:\n%s", joined)
	}
	if !strings.Contains(joined, "asm unit crossings: proven equal to its Oak body at the bit level — 3 nested data-dependent loops coupled inductively") ||
		!strings.Contains(joined, "asm unit boundary_possible: proven equal to its Oak body at the bit level") {
		t.Errorf("the boundary filter and the crossing search over the whole set must be proven; diagnostics:\n%s", joined)
	}
	carryProven := false
	for _, info := range infos {
		if strings.Contains(info, "asm unit copy_suffix: proven equal to its Oak body at the bit level — 2 data-dependent loops coupled inductively") && strings.Contains(info, "(all 9 result chunks)") {
			carryProven = true
		}
	}
	if !carryProven {
		t.Errorf("the verifier must prove both copy loops and the entire returned carry; diagnostics:\n%s", joined)
	}
	// classify takes ten vectors: the ninth and tenth arrive on the stack
	// (the vector class of asm.LayoutArguments), and its straight-line body
	// is proven on both halves; its callers, which pass thirteen vectors
	// beside their spans, are lowered natively too.
	if !strings.Contains(joined, "asm unit classify_neon_abi: proven equal to its Oak body at the bit level (128-bit vector result, both halves)") {
		t.Errorf("classify must be proven on both halves; diagnostics:\n%s", joined)
	}
	// Count scans the bulk once per group. Find keeps the earliest
	// position across all groups before advancing to another step.
	for _, tc := range []struct{ fn, loops string }{
		{"count_tail_block", "4"}, {"count", "13"}, {"find_from", "32"}, {"step_first_neon_abi", "13"},
	} {
		if !strings.Contains(joined, "asm unit "+tc.fn+": proven equal to its Oak body at the bit level — "+tc.loops+" nested data-dependent loops coupled inductively") {
			t.Errorf("%s must be proven by coupling its %s loops; diagnostics:\n%s", tc.fn, tc.loops, joined)
		}
	}
	for _, fn := range []string{"feed_prepared", "feed"} {
		proven := false
		for _, info := range infos {
			if strings.Contains(info, "asm unit "+fn+": proven equal to its Oak body at the bit level") &&
				strings.Contains(info, "and the span memory it writes (c.have, c.tail)") {
				proven = true
			}
		}
		if !proven {
			t.Errorf("%s must be proven with both fields of the next carry; diagnostics:\n%s", fn, joined)
		}
	}
	if strings.Contains(joined, "left to the C backend") {
		t.Errorf("every function of the module must be taken by the native backend; diagnostics:\n%s", joined)
	}
}
