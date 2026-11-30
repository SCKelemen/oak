package compiler

import (
	"fmt"
	"strings"
	"testing"
	"time"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/nativegen"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

func generateBranchingCallChain(n int) string {
	var b strings.Builder
	b.WriteString("fn_0: (x: u64): u64 {\n")
	b.WriteString("  y: u64 = x + u64(1)\n")
	b.WriteString("  y > u64(100000) ? y - u64(100000) | y\n")
	b.WriteString("}\n\n")
	for i := 1; i < n; i++ {
		fmt.Fprintf(&b, "fn_%d: (x: u64): u64 {\n", i)
		fmt.Fprintf(&b, "  y: u64 = fn_%d(x) + u64(%d)\n", i-1, i+1)
		b.WriteString("  y > u64(100000) ? y - u64(100000) | y\n")
		b.WriteString("}\n\n")
	}
	fmt.Fprintf(&b, "main: (): i32 {\n  i32_bits_u32(u32_trunc_u64(fn_%d(u64(7)) & u64(127)))\n}\n", n-1)
	return b.String()
}

func generateArithmeticCallChain(n int) string {
	var b strings.Builder
	b.WriteString("fn_0: (x: u64): u64 = x * u64(3) + u64(1)\n")
	for i := 1; i < n; i++ {
		fmt.Fprintf(&b, "fn_%d: (x: u64): u64 = fn_%d(x) + u64(%d)\n", i, i-1, i)
	}
	fmt.Fprintf(&b, "main: (): i32 {\n  i32_bits_u32(u32_trunc_u64(fn_%d(u64(7)) & u64(127)))\n}\n", n-1)
	return b.String()
}

func generateDiamondCallDAG(depth int) string {
	var b strings.Builder
	b.WriteString("fn_0: (x: u64): u64 = x * u64(3) + u64(1)\n")
	for i := 1; i < depth; i++ {
		fmt.Fprintf(&b, "fn_%d: (x: u64): u64 {\n", i)
		fmt.Fprintf(&b, "  a: u64 = fn_%d(x)\n", i-1)
		fmt.Fprintf(&b, "  b: u64 = fn_%d(x + u64(1))\n", i-1)
		fmt.Fprintf(&b, "  (a ^ b) + u64(%d)\n", i)
		b.WriteString("}\n")
	}
	fmt.Fprintf(&b, "main: (): i32 {\n  i32_bits_u32(u32_trunc_u64(fn_%d(u64(7)) & u64(127)))\n}\n", depth-1)
	return b.String()
}

// TestNativeCallChainLinearScaling is the regression gate for compiler-pipeline
// F8 and native-arm64 F4: native verification of deep branching call chains,
// arithmetic call chains, and diamond call DAGs must prove every body in linear
// time without super-polynomial BDD or term-expansion blow-up.
func TestNativeCallChainLinearScaling(t *testing.T) {
	requireArm64Host(t)

	compileAndVerify := func(t *testing.T, name, src string, wantCount int) time.Duration {
		t.Helper()
		start := time.Now()
		model, err := New().
			WithSource(name+".oak", src).
			WithNativeBodies().
			WithNativeAsm().
			WithVerifyFresh().
			Check().Get()
		elapsed := time.Since(start)
		if err != nil {
			t.Fatalf("%s compile failed after %v: %v", name, elapsed, err)
		}
		if len(model.NativeFallbacks) != 0 {
			t.Fatalf("%s unexpected fallbacks: %v", name, model.NativeFallbacks)
		}
		if len(model.NativeVerdicts) != wantCount {
			t.Fatalf("%s verdicts = %d, want %d", name, len(model.NativeVerdicts), wantCount)
		}
		for fnName, v := range model.NativeVerdicts {
			if v.Kind != asm.VerdictProven {
				t.Fatalf("%s function %s verdict = %s (%s), want proven", name, fnName, v.Kind, v.Message)
			}
		}
		t.Logf("%s: elapsed=%v verdicts=%d (all proven)", name, elapsed, len(model.NativeVerdicts))
		return elapsed
	}

	t20 := compileAndVerify(t, "branching_20", generateBranchingCallChain(20), 21)
	t40 := compileAndVerify(t, "branching_40", generateBranchingCallChain(40), 41)
	t60 := compileAndVerify(t, "branching_60", generateBranchingCallChain(60), 61)
	t100 := compileAndVerify(t, "branching_100", generateBranchingCallChain(100), 101)

	// Previously branching_40 took ~39s (33x slower than branching_20) and lost
	// proofs past depth 37, and branching_60 jumped 7.9x from depth 50.
	if t100 > 15*time.Second {
		t.Fatalf("branching_100 took %v (expected linear time well under 15s)", t100)
	}
	if t20 > 0 && t60 > t20*10+2*time.Second {
		t.Fatalf("non-linear growth from branching_20 (%v) to branching_60 (%v)", t20, t60)
	}
	_ = t40

	compileAndVerify(t, "arith_60", generateArithmeticCallChain(60), 61)
	compileAndVerify(t, "arith_100", generateArithmeticCallChain(100), 101)
	compileAndVerify(t, "diamond_25", generateDiamondCallDAG(25), 26)
}

// TestNativeVerdictCacheMerkleKeyScalingAndEquivalence checks that Merkle
// per-callee digest hashing matches unshared keying byte-for-byte on deep call
// chains and mutually recursive cycles, invalidates on any transitive callee
// edit, and ignores unrelated edits.
func TestNativeVerdictCacheMerkleKeyScalingAndEquivalence(t *testing.T) {
	parseFuncs := func(src string) map[string]*ast.FunctionStatement {
		t.Helper()
		p := parser.New(layout.New(scanner.New(src)))
		prog := p.ParseProgram()
		if errs := p.Errors(); len(errs) != 0 {
			t.Fatalf("parse: %v", errs)
		}
		fns := map[string]*ast.FunctionStatement{}
		for _, stmt := range prog.Statements {
			if fn, ok := stmt.(*ast.FunctionStatement); ok && fn.Name != nil {
				fns[fn.Name.Value] = fn
			}
		}
		return fns
	}

	buildChain := func(leafDelta, unrelatedDelta int) string {
		var b strings.Builder
		fmt.Fprintf(&b, "fn_0: (x: u64): u64 = x + u64(%d)\n", leafDelta)
		for i := 1; i < 80; i++ {
			fmt.Fprintf(&b, "fn_%d: (x: u64): u64 = fn_%d(x) + u64(%d)\n", i, i-1, i)
		}
		fmt.Fprintf(&b, "unrelated: (x: u64): u64 = x + u64(%d)\n", unrelatedDelta)
		return b.String()
	}

	digest := strings.Repeat("b", 64)
	base := parseFuncs(buildChain(1, 1))
	fnStrings := make(map[string]string, len(base))
	for name, fn := range base {
		fnStrings[name] = fn.String()
	}
	direct, calleeDigests := buildCalleeDigestGraph(base, fnStrings)

	// Shared precomputed Merkle keys must equal unshared keys byte-for-byte
	// across the entire chain.
	for _, idx := range []int{0, 1, 10, 40, 79} {
		name := fmt.Sprintf("fn_%d", idx)
		fn := base[name]
		machine := &asm.Function{Name: name, Arch: asm.ArchArm64, Signature: fn}
		want := verdictCacheKeyFor(digest, machine, fn, base, "")
		got := verdictCacheKeyWithDigests(digest, nativegen.Describe(machine), fnStrings[name], direct[name], fnStrings, calleeDigests, machine, fn, base, "")
		if got != want {
			t.Fatalf("%s: shared Merkle key %s != unshared %s", name, got, want)
		}
	}

	// Changing fn_0 must invalidate fn_79's key; changing unrelated must not.
	leafChanged := parseFuncs(buildChain(2, 1))
	unrelatedChanged := parseFuncs(buildChain(1, 999))
	topMachine := &asm.Function{Name: "fn_79", Arch: asm.ArchArm64, Signature: base["fn_79"]}
	keyBase := verdictCacheKeyFor(digest, topMachine, base["fn_79"], base, "")
	topMachine.Signature = leafChanged["fn_79"]
	keyLeafChanged := verdictCacheKeyFor(digest, topMachine, leafChanged["fn_79"], leafChanged, "")
	topMachine.Signature = unrelatedChanged["fn_79"]
	keyUnrelatedChanged := verdictCacheKeyFor(digest, topMachine, unrelatedChanged["fn_79"], unrelatedChanged, "")
	if keyBase == keyLeafChanged {
		t.Fatal("editing transitive leaf fn_0 did not change fn_79 verdict cache key")
	}
	if keyBase != keyUnrelatedChanged {
		t.Fatal("editing unrelated function changed fn_79 verdict cache key")
	}

	// Mutual recursion SCCs must produce identical shared/unshared digests and
	// invalidate callers when any SCC member or external dependency changes.
	cycleSrc := func(bConst, leafConst int) string {
		return fmt.Sprintf(`
leaf: (x: u32): u32 = x + u32(%d)
even: (n: u32): u32 = n == u32(0) ? leaf(n) | odd(n - u32(1))
odd: (n: u32): u32 = n == u32(0) ? u32(%d) | even(n - u32(1))
caller: (n: u32): u32 = even(n)
`, leafConst, bConst)
	}
	c1 := parseFuncs(cycleSrc(0, 1))
	c1Strings := map[string]string{}
	for name, fn := range c1 {
		c1Strings[name] = fn.String()
	}
	c1Direct, c1Digests := buildCalleeDigestGraph(c1, c1Strings)
	cMachine := &asm.Function{Name: "caller", Arch: asm.ArchArm64, Signature: c1["caller"]}
	wantC1 := verdictCacheKeyFor(digest, cMachine, c1["caller"], c1, "")
	gotC1 := verdictCacheKeyWithDigests(digest, nativegen.Describe(cMachine), c1Strings["caller"], c1Direct["caller"], c1Strings, c1Digests, cMachine, c1["caller"], c1, "")
	if gotC1 != wantC1 {
		t.Fatalf("cyclic SCC shared key %s != unshared %s", gotC1, wantC1)
	}
	c2 := parseFuncs(cycleSrc(1, 1))
	cMachine.Signature = c2["caller"]
	if verdictCacheKeyFor(digest, cMachine, c2["caller"], c2, "") == wantC1 {
		t.Fatal("editing mutual-recursion member odd did not change caller verdict key")
	}
	c3 := parseFuncs(cycleSrc(0, 2))
	cMachine.Signature = c3["caller"]
	if verdictCacheKeyFor(digest, cMachine, c3["caller"], c3, "") == wantC1 {
		t.Fatal("editing external leaf reachable from mutual-recursion cycle did not change caller verdict key")
	}
}
