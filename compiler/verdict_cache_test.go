package compiler

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

func TestNativeBodySelection(t *testing.T) {
	for _, raw := range []string{"shard:", "shard:1", "shard:0/0", "shard:8/8", "shard:-1/8", "shard:0/8,add"} {
		if _, err := nativeBodySelection(raw); err == nil {
			t.Errorf("accepted invalid selection %q", raw)
		}
	}
	for _, raw := range []string{"test_module.add_one", nativeUnitName("test_module.add_one")} {
		selects, err := nativeBodySelection("sub," + raw)
		if err != nil || !selects("sub") || !selects("test_module.add_one") || selects("add") {
			t.Fatalf("explicit selection %q: %v", raw, err)
		}
	}
	for _, name := range []string{"main", "cnf_emit_mux", "cnf_emit_binary", "test_module.add_one", "test__add_uone"} {
		owners := 0
		for i := 0; i < 8; i++ {
			selects, err := nativeBodySelection(fmt.Sprintf("shard:%d/8", i))
			if err != nil {
				t.Fatal(err)
			}
			if selects(name) {
				owners++
			}
		}
		if owners != 1 {
			t.Errorf("%q belongs to %d shards", name, owners)
		}
	}
}

// The verdict cache (compiler/verdict_cache.go): a second build of the same
// program takes every verdict from the cache; a change to a callee's body
// re-verifies the callee and its callers and no other body; WithVerifyFresh
// bypasses the cache. The program carries a unique constant so that every
// run of this test starts cold whatever the cache holds.
func TestVerdictCache(t *testing.T) {
	requireArm64Host(t)
	stamp := fmt.Sprintf("%d", time.Now().UnixNano()%1000000007)
	program := func(incBody string) string {
		return "STAMP: u32 = u32(" + stamp + ")\n" +
			"inc: (a: u32) -> u32 = " + incBody + "\n" +
			"twice: (a: u32) -> u32 = inc(a) + inc(a)\n" +
			"other: (a: u32) -> u32 = a * u32(3)\n" +
			"main: (): i32 { assert(twice(u32(1)) > u32(0))\n  assert(other(u32(1)) == u32(3))\n  0 }\n"
	}
	tally := func(t *testing.T, source string, fresh bool) (fromCache, verified int, verdicts map[string]string, native map[string]asm.Verdict) {
		t.Helper()
		verdicts = map[string]string{}
		comp := New().WithSource("cache.oak", source).WithNativeBodies()
		if fresh {
			comp = comp.WithVerifyFresh()
		}
		comp = comp.WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
			if d.Source != "native" {
				return
			}
			if n, _ := fmt.Sscanf(d.Message, "native backend: %d of %d verdicts from the verdict cache", &fromCache, &verified); n == 2 {
				return
			}
			if strings.HasPrefix(d.Message, "native backend: asm unit ") {
				rest := strings.TrimPrefix(d.Message, "native backend: asm unit ")
				if colon := strings.IndexByte(rest, ':'); colon > 0 {
					verdicts[rest[:colon]] = rest
				}
			}
		})
		model, err := comp.Check().Get()
		if err != nil {
			t.Fatalf("compile: %v", err)
		}
		return fromCache, verified, verdicts, model.NativeVerdicts
	}
	cold, total, first, firstNative := tally(t, program("a + u32(1)"), false)
	if cold != 0 || total < 3 {
		t.Fatalf("a cold build must verify every body itself, got %d of %d from the cache", cold, total)
	}
	warm, again, second, secondNative := tally(t, program("a + u32(1)"), false)
	if warm != total || again != total {
		t.Fatalf("a second build of the same program must take every verdict from the cache, got %d of %d", warm, again)
	}
	t.Run("shards warm an unrestricted build", func(t *testing.T) {
		// An empty proof-cache directory of the shards' own, named as CI
		// names it (docs/spec/115-tooling.md §3.2).
		t.Setenv("OAKPROOFCACHE", t.TempDir())
		t.Setenv("OAK_VERIFY_CACHE", "")
		verified := 0
		for shard := 0; shard < 2; shard++ {
			t.Setenv("OAK_NATIVE_ONLY", fmt.Sprintf("shard:%d/2", shard))
			hits, count, _, _ := tally(t, program("a + u32(1)"), false)
			if hits != 0 || count == 0 {
				t.Fatalf("shard %d: %d of %d cached", shard, hits, count)
			}
			verified += count
		}
		t.Setenv("OAK_NATIVE_ONLY", "")
		hits, count, _, _ := tally(t, program("a + u32(1)"), false)
		if hits != total || count != total || verified != total {
			t.Fatalf("shards verified %d candidates; unrestricted build reused %d of %d, want %d", verified, hits, count, total)
		}
	})
	for name, verdict := range first {
		if second[name] != verdict {
			t.Errorf("%s: the cached verdict differs:\n  %s\n  %s", name, verdict, second[name])
		}
	}
	for label, verdicts := range map[string]map[string]asm.Verdict{"cold": firstNative, "warm": secondNative} {
		if got := strings.Join(verdicts["twice"].Callees, ","); got != "inc" {
			t.Fatalf("%s twice dependency metadata = %q, want inc", label, got)
		}
	}
	closureInput := make(map[string]asm.Verdict, len(secondNative))
	for name, verdict := range secondNative {
		closureInput[name] = verdict
	}
	inc := closureInput["inc"]
	inc.Kind = asm.VerdictTrusted
	closureInput["inc"] = inc
	if got := provenRestingOnUnproven(closureInput)["twice"]; got != "inc" {
		t.Fatalf("warm cached caller did not retain verified-profile closure: twice via %q", got)
	}
	// A change to inc's body invalidates inc, its caller twice, and main
	// (which reaches inc through twice); other keeps its key.
	changed, changedTotal, _, _ := tally(t, program("a + u32(2)"), false)
	if changedTotal != total || changed != 1 {
		t.Fatalf("after a callee change exactly the bodies reaching it must be re-verified, got %d of %d from the cache", changed, changedTotal)
	}
	fresh, freshTotal, _, _ := tally(t, program("a + u32(2)"), true)
	if fresh != 0 || freshTotal != total {
		t.Fatalf("WithVerifyFresh must bypass the cache, got %d of %d", fresh, freshTotal)
	}
}

func TestVerdictCacheRoundTripsDependencies(t *testing.T) {
	dir := t.TempDir()
	key := strings.Repeat("a", 64)
	want := asm.Verdict{
		Kind:    asm.VerdictProven,
		Message: "proof line one\nproof line two",
		Callees: []string{"leaf", "unicodeλ"},
		Rules:   []string{"rotate_spelling", "high_product"},
		// The label of a proof under the system-effect model survives the
		// cache: without it the verified profile would admit the body.
		SystemEffects: []string{"msr daifset, #2", "msr hcr_el2", "isb"},
	}
	functions := map[string]*ast.FunctionStatement{
		"leaf":     {},
		"unicodeλ": {},
	}
	storeVerdict(dir, key, want)
	got, ok := cachedVerdict(dir, key, functions)
	if !ok || got.Kind != want.Kind || got.Message != want.Message ||
		strings.Join(got.Callees, "\x00") != strings.Join(want.Callees, "\x00") ||
		strings.Join(got.Rules, "\x00") != strings.Join(want.Rules, "\x00") || !got.Beyond() ||
		strings.Join(got.SystemEffects, "\x00") != strings.Join(want.SystemEffects, "\x00") {
		t.Fatalf("cached verdict = %#v, %v; want %#v, true", got, ok, want)
	}
	got.Callees[0] = "mutated"
	again, ok := cachedVerdict(dir, key, functions)
	if !ok || again.Callees[0] != "leaf" {
		t.Fatalf("cache returned aliased dependency storage: %#v, %v", again, ok)
	}
}

func TestVerdictCacheRejectsMalformedDependencyRecords(t *testing.T) {
	dir := t.TempDir()
	functions := map[string]*ast.FunctionStatement{"leaf": {}}
	withKey := func(key, tmpl string) string {
		return strings.ReplaceAll(tmpl, "$KEY", key)
	}
	cases := []struct {
		name string
		data string
	}{
		{name: "legacy v1", data: "1\nlegacy proof"},
		{name: "wrong version", data: `{"version":4,"key":"$KEY","kind":1,"message":"proof","callees":[],"rules":[],"system_effects":[]}`},
		{name: "missing key", data: `{"version":5,"kind":1,"message":"proof","callees":[],"rules":[],"system_effects":[]}`},
		{name: "wrong key", data: `{"version":5,"key":"0000000000000000000000000000000000000000000000000000000000000000","kind":1,"message":"proof","callees":[],"rules":[],"system_effects":[]}`},
		{name: "missing callees", data: `{"version":5,"key":"$KEY","kind":1,"message":"proof","rules":[],"system_effects":[]}`},
		{name: "null callees", data: `{"version":5,"key":"$KEY","kind":1,"message":"proof","callees":null,"rules":[],"system_effects":[]}`},
		{name: "invalid kind", data: `{"version":5,"key":"$KEY","kind":9,"message":"proof","callees":[],"rules":[],"system_effects":[]}`},
		{name: "empty callee", data: `{"version":5,"key":"$KEY","kind":1,"message":"proof","callees":[""],"rules":[],"system_effects":[]}`},
		{name: "duplicate callee", data: `{"version":5,"key":"$KEY","kind":1,"message":"proof","callees":["leaf","leaf"],"rules":[],"system_effects":[]}`},
		{name: "unknown callee", data: `{"version":5,"key":"$KEY","kind":1,"message":"proof","callees":["other"],"rules":[],"system_effects":[]}`},
		{name: "unknown field", data: `{"version":5,"key":"$KEY","kind":1,"message":"proof","callees":[],"rules":[],"system_effects":[],"proof":true}`},
		{name: "trailing data", data: `{"version":5,"key":"$KEY","kind":1,"message":"proof","callees":[],"rules":[],"system_effects":[]} false`},
		{name: "truncated", data: `{"version":5,"key":"$KEY","kind":1`},
		{name: "missing rules", data: `{"version":5,"key":"$KEY","kind":1,"message":"proof","callees":[],"system_effects":[]}`},
		{name: "null rules", data: `{"version":5,"key":"$KEY","kind":1,"message":"proof","callees":[],"rules":null,"system_effects":[]}`},
		{name: "unknown rule", data: `{"version":5,"key":"$KEY","kind":1,"message":"proof","callees":[],"rules":["no_such_rule"],"system_effects":[]}`},
		{name: "duplicate rule", data: `{"version":5,"key":"$KEY","kind":1,"message":"proof","callees":[],"rules":["high_product","high_product"],"system_effects":[]}`},
		// A proof under the system-effect model must keep its label: an
		// entry that does not state the list, or states one no verifier
		// run could have produced, is not read.
		{name: "missing system effects", data: `{"version":5,"key":"$KEY","kind":1,"message":"proof","callees":[],"rules":[]}`},
		{name: "null system effects", data: `{"version":5,"key":"$KEY","kind":1,"message":"proof","callees":[],"rules":[],"system_effects":null}`},
		{name: "unknown system effect", data: `{"version":5,"key":"$KEY","kind":1,"message":"proof","callees":[],"rules":[],"system_effects":["add x0, x1"]}`},
		{name: "empty system effect", data: `{"version":5,"key":"$KEY","kind":1,"message":"proof","callees":[],"rules":[],"system_effects":[""]}`},
		{name: "system effects on a trusted verdict", data: `{"version":5,"key":"$KEY","kind":0,"message":"trusted","callees":[],"rules":[],"system_effects":["isb"]}`},
	}
	for i, test := range cases {
		t.Run(test.name, func(t *testing.T) {
			key := fmt.Sprintf("%064x", i+1)
			if err := os.WriteFile(filepath.Join(dir, key+".verdict"), []byte(withKey(key, test.data)), 0o600); err != nil {
				t.Fatal(err)
			}
			if verdict, ok := cachedVerdict(dir, key, functions); ok {
				t.Fatalf("malformed cache record was accepted: %#v", verdict)
			}
		})
	}
	// The control: the well-formed record these mutate is read, so each
	// rejection above is for its own defect.
	control := fmt.Sprintf("%064x", len(cases)+1)
	if err := os.WriteFile(filepath.Join(dir, control+".verdict"), []byte(withKey(control, `{"version":5,"key":"$KEY","kind":1,"message":"proof","callees":["leaf"],"rules":[],"system_effects":["isb"]}`)), 0o600); err != nil {
		t.Fatal(err)
	}
	if verdict, ok := cachedVerdict(dir, control, functions); !ok || len(verdict.SystemEffects) != 1 || verdict.SystemEffects[0] != "isb" {
		t.Fatalf("the well-formed cache record was not read: %#v, %v", verdict, ok)
	}
	// Copying a valid verdict file under another key's filename must be rejected.
	renamed := fmt.Sprintf("%064x", len(cases)+2)
	raw, err := os.ReadFile(filepath.Join(dir, control+".verdict"))
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, renamed+".verdict"), raw, 0o600); err != nil {
		t.Fatal(err)
	}
	if verdict, ok := cachedVerdict(dir, renamed, functions); ok {
		t.Fatalf("cross-key renamed verdict file was accepted: %#v", verdict)
	}
	if verdict, ok := cachedVerdict(dir, "../escape", functions); ok {
		t.Fatalf("unsafe cache key was accepted: %#v", verdict)
	}
}

// A copied compiler on another runner must be able to reuse the same
// candidate evidence, even when its extraction timestamp differs.
func TestVerdictCacheKeySurvivesExecutableCopy(t *testing.T) {
	p := parser.New(layout.New(scanner.New("root: (x: u32): u32 = x\n")))
	root := p.ParseProgram().Statements[0].(*ast.FunctionStatement)
	machine := &asm.Function{Name: "root", Arch: asm.ArchArm64, Signature: root}
	key := verdictCacheKey(machine, root, map[string]*ast.FunctionStatement{"root": root}, "")
	if !validVerdictCacheKey(key) {
		t.Fatalf("missing compiler identity in key %q", key)
	}
	if expected := os.Getenv("OAK_TEST_COPIED_VERDICT_KEY"); expected != "" {
		if key != expected {
			t.Fatalf("copied compiler produced key %s, want %s", key, expected)
		}
		return
	}
	exe, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	image, err := os.ReadFile(exe)
	if err != nil {
		t.Fatal(err)
	}
	copyPath := filepath.Join(t.TempDir(), filepath.Base(exe))
	if err := os.WriteFile(copyPath, image, 0700); err != nil {
		t.Fatal(err)
	}
	stamp := time.Unix(123456789, 0)
	if err := os.Chtimes(copyPath, stamp, stamp); err != nil {
		t.Fatal(err)
	}
	cmd := exec.CommandContext(t.Context(), copyPath, "-test.run", "^TestVerdictCacheKeySurvivesExecutableCopy$")
	cmd.Env = append(os.Environ(), "OAK_TEST_COPIED_VERDICT_KEY="+key)
	if output, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("copied executable: %v\n%s", err, output)
	}
}

func TestVerdictCacheKeyIncludesMachineOnlyCalleeBodies(t *testing.T) {
	functionMap := func(rootBody, helperBody string) (map[string]*ast.FunctionStatement, *ast.FunctionStatement) {
		source := "root: (x: u32): u32 = " + rootBody + "\nhelper: (x: u32): u32 = " + helperBody + "\n"
		p := parser.New(layout.New(scanner.New(source)))
		program := p.ParseProgram()
		if errs := p.Errors(); len(errs) != 0 {
			t.Fatal(errs)
		}
		functions := map[string]*ast.FunctionStatement{}
		for _, statement := range program.Statements {
			if function, ok := statement.(*ast.FunctionStatement); ok {
				functions[function.Name.Value] = function
			}
		}
		return functions, functions["root"]
	}

	before, rootBefore := functionMap("x", "x + u32(1)")
	after, rootAfter := functionMap("x", "x + u32(2)")
	machine := &asm.Function{
		Name:      "root",
		Arch:      asm.ArchArm64,
		Signature: rootBefore,
		Items: []asm.Item{
			asm.Instruction{Mnemonic: "bl", Operands: []asm.Operand{asm.Symbol{Name: "helper"}}},
		},
	}
	beforeKey := verdictCacheKey(machine, rootBefore, before, "")
	machine.Signature = rootAfter
	afterKey := verdictCacheKey(machine, rootAfter, after, "")
	if beforeKey == afterKey {
		t.Fatal("machine-only scalar callee did not contribute its source identity to the cache key")
	}

	vectorFunctionMap := func(helperBody string) (map[string]*ast.FunctionStatement, *ast.FunctionStatement) {
		source := "root: (x: u32): u32 = x\ndouble: (v: simd.U8x16): simd.U8x16 = " + helperBody + "\n"
		p := parser.New(layout.New(scanner.New(source)))
		program := p.ParseProgram()
		if errs := p.Errors(); len(errs) != 0 {
			t.Fatal(errs)
		}
		functions := map[string]*ast.FunctionStatement{}
		for _, statement := range program.Statements {
			if function, ok := statement.(*ast.FunctionStatement); ok {
				functions[function.Name.Value] = function
			}
		}
		return functions, functions["root"]
	}
	vectorBefore, vectorRootBefore := vectorFunctionMap("simd.add_u8x16(v, v)")
	vectorAfter, vectorRootAfter := vectorFunctionMap("simd.sub_u8x16(v, v)")
	vectorSymbol := "double" + asm.VectorEntrySuffix(asm.ArchArm64)
	vectorMachine := &asm.Function{
		Name:      "root",
		Arch:      asm.ArchArm64,
		Signature: vectorRootBefore,
		Items: []asm.Item{
			asm.Instruction{Mnemonic: "bl", Operands: []asm.Operand{asm.Symbol{Name: vectorSymbol}}},
		},
	}
	vectorBeforeKey := verdictCacheKey(vectorMachine, vectorRootBefore, vectorBefore, "")
	vectorMachine.Signature = vectorRootAfter
	vectorAfterKey := verdictCacheKey(vectorMachine, vectorRootAfter, vectorAfter, "")
	if vectorBeforeKey == vectorAfterKey {
		t.Fatal("machine-only vector callee did not contribute its source identity to the cache key")
	}

	before, rootBefore = functionMap("x", "x + u32(1)")
	after, rootAfter = functionMap("x", "x + u32(2)")
	_, rewritten := functionMap("helper(x)", "x")
	machine = &asm.Function{Name: "root", Arch: asm.ArchArm64, Signature: rootBefore, Body: rewritten.Body}
	beforeKey = verdictCacheKey(machine, rootBefore, before, "")
	machine.Signature = rootAfter
	afterKey = verdictCacheKey(machine, rootAfter, after, "")
	if beforeKey == afterKey {
		t.Fatal("a callee reachable only from the verified rewritten body did not contribute to the cache key")
	}
}

// The key covers the lowering metadata the verifier reads from the
// asm.Function: the system capability, the result slot, aggregate globals
// (including their size), extern bindings, folded constants, constant
// tables, and frame objects. A change to any one of them makes a cached
// verdict unreachable for the changed unit.
func TestVerdictCacheKeyCoversLoweringMetadata(t *testing.T) {
	p := parser.New(layout.New(scanner.New("root: (x: u32): u32 = x\n")))
	program := p.ParseProgram()
	if errs := p.Errors(); len(errs) != 0 {
		t.Fatal(errs)
	}
	root := program.Statements[0].(*ast.FunctionStatement)
	functions := map[string]*ast.FunctionStatement{"root": root}
	base := func() *asm.Function {
		return &asm.Function{
			Name:      "root",
			Arch:      asm.ArchArm64,
			Signature: root,
			Globals: map[string]asm.Global{
				"g": {Type: "[4]u32", Aggregate: true, Size: 16},
			},
		}
	}
	key := func(machine *asm.Function) string {
		return verdictCacheKeyFor("compiler-digest", machine, root, functions, "")
	}
	baseline := key(base())
	if baseline == "" || key(base()) != baseline {
		t.Fatal("the verdict cache key is empty or not deterministic")
	}
	tests := []struct {
		name   string
		mutate func(*asm.Function)
	}{
		{name: "system", mutate: func(fn *asm.Function) { fn.System = true }},
		{name: "result slot", mutate: func(fn *asm.Function) { fn.ResultSlot = "result" }},
		{name: "aggregate global size", mutate: func(fn *asm.Function) {
			fn.Globals["g"] = asm.Global{Type: "[4]u32", Aggregate: true, Size: 32}
		}},
		{name: "aggregate global flag", mutate: func(fn *asm.Function) {
			fn.Globals["g"] = asm.Global{Type: "[4]u32", Aggregate: false, Size: 16}
		}},
		{name: "extern", mutate: func(fn *asm.Function) {
			fn.Externs = map[string]*ast.FunctionStatement{"host": root}
		}},
		{name: "constant", mutate: func(fn *asm.Function) {
			fn.Constants = map[string]asm.Constant{"C": {Type: "u32", Value: 7}}
		}},
		{name: "table", mutate: func(fn *asm.Function) {
			fn.Tables = map[string]asm.Table{"data_t": {Size: 16, Elem: 4}}
		}},
		{name: "frame object", mutate: func(fn *asm.Function) {
			fn.FrameObjects = []asm.FrameObject{{Offset: 0, Size: 16}}
		}},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			machine := base()
			test.mutate(machine)
			if got := key(machine); got == baseline {
				t.Fatalf("changing %s did not change the verdict cache key", test.name)
			}
		})
	}
}

func TestVerdictCacheMachineCalleesAgreeWithStrictResolver(t *testing.T) {
	parse := func(source string) map[string]*ast.FunctionStatement {
		p := parser.New(layout.New(scanner.New(source)))
		program := p.ParseProgram()
		if errs := p.Errors(); len(errs) != 0 {
			t.Fatal(errs)
		}
		functions := map[string]*ast.FunctionStatement{}
		for _, statement := range program.Statements {
			if function, ok := statement.(*ast.FunctionStatement); ok {
				functions[function.Name.Value] = function
			}
		}
		return functions
	}
	versions := func() (map[string]*ast.FunctionStatement, map[string]*ast.FunctionStatement) {
		before := parse("root: (x: u32): u32 = x\nhelper: (x: u32): u32 = x + u32(1)\ndouble: (v: simd.U8x16): simd.U8x16 = simd.add_u8x16(v, v)\n")
		after := parse("root: (x: u32): u32 = x\nhelper: (x: u32): u32 = x + u32(2)\ndouble: (v: simd.U8x16): simd.U8x16 = simd.sub_u8x16(v, v)\n")
		return before, after
	}
	for _, arch := range []string{asm.ArchArm64, asm.ArchRV64} {
		arch := arch
		t.Run(arch, func(t *testing.T) {
			activeSuffix := asm.VectorEntrySuffix(arch)
			oppositeSuffix := asm.VectorEntrySuffix(asm.ArchArm64)
			if arch == asm.ArchArm64 {
				oppositeSuffix = asm.VectorEntrySuffix(asm.ArchRV64)
			}
			tests := []struct {
				name   string
				symbol string
				mutate func(map[string]*ast.FunctionStatement)
			}{
				{name: "canonical scalar", symbol: "helper"},
				{name: "active vector", symbol: "double" + activeSuffix},
				{name: "unsuffixed vector", symbol: "double"},
				{name: "scalar suffix", symbol: "helper" + activeSuffix},
				{name: "opposite suffix", symbol: "double" + oppositeSuffix},
				{name: "alias", symbol: "alias", mutate: func(functions map[string]*ast.FunctionStatement) {
					functions["alias"] = functions["helper"]
				}},
				{name: "key name mismatch", symbol: "helper", mutate: func(functions map[string]*ast.FunctionStatement) {
					functions["helper"] = functions["double"]
				}},
				{name: "suffixed shadow", symbol: "double" + activeSuffix, mutate: func(functions map[string]*ast.FunctionStatement) {
					functions["double"+activeSuffix] = functions["helper"]
				}},
			}
			for _, test := range tests {
				t.Run(test.name, func(t *testing.T) {
					before, after := versions()
					if test.mutate != nil {
						test.mutate(before)
						test.mutate(after)
					}
					_, resolved := asm.ResolveNativeCallee(arch, test.symbol, before)
					mnemonic := "bl"
					if arch == asm.ArchRV64 {
						mnemonic = "call"
					}
					machine := &asm.Function{
						Name:      "root",
						Arch:      arch,
						Signature: before["root"],
						Items: []asm.Item{
							asm.Instruction{Mnemonic: mnemonic, Operands: []asm.Operand{asm.Symbol{Name: test.symbol}}},
						},
					}
					beforeKey := verdictCacheKey(machine, before["root"], before, "")
					machine.Signature = after["root"]
					afterKey := verdictCacheKey(machine, after["root"], after, "")
					if changed := beforeKey != afterKey; changed != resolved {
						t.Fatalf("cache dependency changed = %v, strict resolver = %v", changed, resolved)
					}
				})
			}
		})
	}
}
