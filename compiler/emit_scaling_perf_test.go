package compiler

import (
	"fmt"
	"strings"
	"testing"
)

func scalingChainProgram(n int) string {
	var b strings.Builder
	b.WriteString("fx0: (x: u64): u64 = x * u64(3) + u64(1)\n")
	for i := 1; i < n; i++ {
		fmt.Fprintf(&b, `fx%d: (x: u64): u64 {
  acc: u64 = x
  i: u32 = u32(0)
  while i < u32(4) {
    acc = acc * u64(%d) + u64(i)
    i = i + u32(1)
  }
  acc > u64(%d) ? acc ^ fx%d(x) | acc + u64(%d)
}
`, i, uint64(6364136223846793005)+2*uint64(i), i, i-1, i)
	}
	fmt.Fprintf(&b, "main: (): i32 {\n  r: u64 = fx%d(u64(7))\n  (r & u64(1)) == u64(0) ? 0 | 1\n}\n", n-1)
	return b.String()
}

func scalingFlatProgram(n int) string {
	var b strings.Builder
	for i := 0; i < n; i++ {
		fmt.Fprintf(&b, `fx%d: (x: u64): u64 {
  acc: u64 = x
  i: u32 = u32(0)
  while i < u32(4) {
    acc = acc * u64(%d) + u64(i)
    i = i + u32(1)
  }
  acc > u64(%d) ? acc ^ x | acc + u64(%d)
}
`, i, uint64(6364136223846793005)+2*uint64(i), i, i)
	}
	fmt.Fprintf(&b, "main: (): i32 {\n  r: u64 = fx0(u64(7)) + fx%d(u64(9))\n  (r & u64(1)) == u64(0) ? 0 | 1\n}\n", n-1)
	return b.String()
}

func scalingSpanProgram(n int) string {
	var b strings.Builder
	b.WriteString("P: type = struct { a: u64, b: u32 }\n")
	for i := 0; i < n; i++ {
		fmt.Fprintf(&b, `g%d: (src: []u8, p: P): u64 {
  acc: u64 = p.a + u64(%d)
  at: u32 = u32(0)
  while at < len(src) {
    acc = (acc ^ u64(src[at])) * u64(1099511628211)
    at = at + u32(1)
  }
  acc + u64(p.b)
}
`, i, i)
	}
	b.WriteString("main: (): i32 {\n  data: [4]u8 = [u8(1), u8(2), u8(3), u8(4)]\n  src: []u8 = view(&data)\n  p: P = P { a: u64(1), b: u32(2) }\n")
	fmt.Fprintf(&b, "  r: u64 = g0(src, p) + g%d(src, p)\n  (r & u64(1)) == u64(0) ? 0 | 1\n}\n", n-1)
	return b.String()
}

func scalingLeafNoLoopProgram(n int) string {
	var b strings.Builder
	for i := 0; i < n; i++ {
		fmt.Fprintf(&b, `fx%d: (x: u64): u64 {
  acc: u64 = x * u64(%d) + u64(%d)
  acc > u64(%d) ? acc ^ x | acc + u64(%d)
}
`, i, uint64(6364136223846793005)+2*uint64(i), i, i, i)
	}
	fmt.Fprintf(&b, "main: (): i32 {\n  r: u64 = fx0(u64(7)) + fx%d(u64(9))\n  (r & u64(1)) == u64(0) ? 0 | 1\n}\n", n-1)
	return b.String()
}

// scalingMultiRoundLeafProgram pairs n independent leaf helpers with a 5-deep
// helper chain so inlineHelpers must run 5+ rounds while leaving the n
// unrelated functions untouched.
func scalingMultiRoundLeafProgram(n int) string {
	var b strings.Builder
	for i := 0; i < n; i++ {
		fmt.Fprintf(&b, "leaf%d: (x: u64): u64 = x * u64(%d) + u64(%d)\n", i, uint64(3+2*i), i)
	}
	b.WriteString(`h0: (x: u64): u64 = x + u64(1)
h1: (x: u64): u64 = h0(x) + u64(2)
h2: (x: u64): u64 = h1(x) + u64(3)
h3: (x: u64): u64 = h2(x) + u64(4)
h4: (x: u64): u64 = h3(x) + u64(5)
main: (): i32 {
  r: u64 = h4(u64(7)) + leaf0(u64(9))
  (r & u64(1)) == u64(0) ? 0 | 1
}
`)
	return b.String()
}

type inlineWorkStats struct {
	callSiteScans   uint64
	candidateChecks uint64
	callerScopes    uint64
}

func emitCWithInlineStats(t *testing.T, src string) (string, inlineWorkStats) {
	t.Helper()
	beforeScans := inlineCallSiteScans.Load()
	beforeCands := inlineCandidateChecks.Load()
	beforeScopes := inlineCallerScopesBuilt.Load()
	code, err := New().WithSource("scaling.oak", src).EmitC().Get()
	if err != nil {
		t.Fatalf("EmitC failed: %v", err)
	}
	if code == "" {
		t.Fatal("EmitC returned empty output")
	}
	return code, inlineWorkStats{
		callSiteScans:   inlineCallSiteScans.Load() - beforeScans,
		candidateChecks: inlineCandidateChecks.Load() - beforeCands,
		callerScopes:    inlineCallerScopesBuilt.Load() - beforeScopes,
	}
}

// TestEmitScalingLinearInDeclarations holds finding F2 of the v1 readiness
// review (docs/notes/v1-review-2026-11/performance.md, work item PERF-2):
// post-check inlining and emission work must scale linearly in the number of
// top-level declarations, including across multi-round leaf chains.
func TestEmitScalingLinearInDeclarations(t *testing.T) {
	for _, shape := range []struct {
		name                 string
		program              func(int) string
		maxConstCandidates   uint64
		maxConstCallerScopes uint64
	}{
		{"flat", scalingFlatProgram, 2, 0},
		{"span", scalingSpanProgram, 2, 0},
		{"chain", scalingChainProgram, 0, 1},
		{"leaf", scalingLeafNoLoopProgram, 2, 1},
		{"multi_round_leaf", scalingMultiRoundLeafProgram, 12, 6},
	} {
		t.Run(shape.name, func(t *testing.T) {
			_, small := emitCWithInlineStats(t, shape.program(500))
			_, large := emitCWithInlineStats(t, shape.program(2000))
			t.Logf("N=500: scans=%d cands=%d scopes=%d | N=2000: scans=%d cands=%d scopes=%d (scans %.2fx)",
				small.callSiteScans, small.candidateChecks, small.callerScopes,
				large.callSiteScans, large.candidateChecks, large.callerScopes,
				float64(large.callSiteScans)/float64(small.callSiteScans))

			if small.callSiteScans == 0 {
				t.Fatal("inlineCallSiteScans recorded 0: counter is not counting")
			}
			if 10*large.callSiteScans > 44*small.callSiteScans {
				t.Fatalf("callSiteScans(2000) = %d exceeds 4.4 x callSiteScans(500) = %d", large.callSiteScans, small.callSiteScans)
			}
			if shape.maxConstCandidates > 0 {
				if large.candidateChecks > shape.maxConstCandidates {
					t.Fatalf("candidateChecks(2000) = %d, want <= %d (uncalled/unchanged functions should not be re-analyzed)", large.candidateChecks, shape.maxConstCandidates)
				}
			} else if 10*large.candidateChecks > 44*small.candidateChecks {
				t.Fatalf("candidateChecks(2000) = %d exceeds 4.4 x candidateChecks(500) = %d", large.candidateChecks, small.candidateChecks)
			}
			if large.callerScopes > shape.maxConstCallerScopes {
				t.Fatalf("callerScopes(2000) = %d, want <= %d (callers without active candidate calls should not build scopes)", large.callerScopes, shape.maxConstCallerScopes)
			}
		})
	}
}

// TestInlineHelpersIncrementalMultiRound verifies that the incremental
// round-by-round inliner flattens multi-level helper chains identically to a
// full rescan without missing any calls or over-inlining across kernels.
func TestInlineHelpersIncrementalMultiRound(t *testing.T) {
	code, stats := emitCWithInlineStats(t, scalingMultiRoundLeafProgram(40))
	if stats.candidateChecks > 12 {
		t.Fatalf("candidateChecks = %d, want <= 12 for 40 unrelated helpers + 5-deep chain", stats.candidateChecks)
	}
	// main should have flattened h4 -> h3 -> h2 -> h1 -> h0 and leaf0 completely,
	// leaving no calls to oak_h0..oak_h4 or oak_leaf0 inside oak_main.
	mainIdx := strings.LastIndex(code, "i32 oak_main(")
	if mainIdx < 0 {
		t.Fatalf("emitted C missing oak_main definition:\n%s", code)
	}
	mainBody := code[mainIdx:]
	for _, callee := range []string{"oak_h0(", "oak_h1(", "oak_h2(", "oak_h3(", "oak_h4(", "oak_leaf0("} {
		if strings.Contains(mainBody, callee) {
			t.Fatalf("expected %s to be fully inlined into oak_main, got:\n%s", callee, mainBody)
		}
	}
}

func BenchmarkEmitScalingCheck(b *testing.B) {
	for _, shape := range []struct {
		name string
		gen  func(int) string
	}{
		{"flat", scalingFlatProgram},
		{"span", scalingSpanProgram},
		{"chain", scalingChainProgram},
		{"leaf", scalingLeafNoLoopProgram},
		{"multi_round_leaf", scalingMultiRoundLeafProgram},
	} {
		for _, n := range []int{500, 2000, 4000, 8000} {
			src := shape.gen(n)
			b.Run(fmt.Sprintf("%s_%d", shape.name, n), func(b *testing.B) {
				b.ReportAllocs()
				for b.Loop() {
					if _, err := New().WithSource("bench.oak", src).Check().Get(); err != nil {
						b.Fatal(err)
					}
				}
			})
		}
	}
}

func BenchmarkEmitScalingEmitC(b *testing.B) {
	for _, shape := range []struct {
		name string
		gen  func(int) string
	}{
		{"flat", scalingFlatProgram},
		{"span", scalingSpanProgram},
		{"chain", scalingChainProgram},
		{"leaf", scalingLeafNoLoopProgram},
		{"multi_round_leaf", scalingMultiRoundLeafProgram},
	} {
		for _, n := range []int{500, 2000, 4000, 8000} {
			src := shape.gen(n)
			b.Run(fmt.Sprintf("%s_%d", shape.name, n), func(b *testing.B) {
				b.ReportAllocs()
				for b.Loop() {
					if _, err := New().WithSource("bench.oak", src).EmitC().Get(); err != nil {
						b.Fatal(err)
					}
				}
			})
		}
	}
}
