package compiler

import (
	"fmt"
	"runtime"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/nativegen"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/opt"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/typechecker"
)

const parallelNativeDeterminismSource = `
pub mix_a: (x: u64, y: u64): u64 {
  p: u64 = x * y
  (p + x) ^ ((p >> u64(7)) | (p << u64(57)))
}

pub mix_b: (a: u64, b: u64): u64 {
  d: u64 = b | u64(1)
  q: u64 = a / d
  r: u64 = a - q * d
  (q * d + r) ^ (a * d)
}

pub sum_slice: (xs: []u32): u32 {
  acc: u32 = u32(0)
  i: u32 = u32(0)
  while i < len(xs) {
    acc = acc + xs[i]
    i = i + u32(1)
  }
  acc
}

pub xor_slice: (xs: []u64, seed: u64): u64 {
  acc: u64 = seed
  i: u32 = u32(0)
  while i < len(xs) {
    acc = (acc ^ xs[i]) + u64(3)
    i = i + u32(1)
  }
  acc
}

pub clamp_u32: (x: u32, lo: u32, hi: u32): u32 {
  x < lo ? { return lo }
  x > hi ? { return hi }
  x
}

pub main: (): i32 {
  a: [4]u32 = [4]u32{ 1, 2, 3, 4 }
  b: [4]u64 = [4]u64{ 5, 6, 7, 8 }
  r1: u64 = mix_a(u64(3), u64(5))
  r2: u64 = mix_b(r1, u64(11))
  r3: u32 = sum_slice(view(&a))
  r4: u64 = xor_slice(view(&b), r2)
  r5: u32 = clamp_u32(r3, u32(2), u32(100))
  (r4 ^ u64(r5)) == u64(0) ? { return 1 }
  0
}
`

func TestLowerNativeBodiesParallelDeterministicAndRaceFree(t *testing.T) {
	requireArm64Host(t)
	runAt := func(procs int) (names []string, verdicts map[string]asm.VerdictKind, fallbacks map[string]string, diagOrder []string, reportFuncs []string) {
		prev := runtime.GOMAXPROCS(procs)
		defer runtime.GOMAXPROCS(prev)

		var diags []string
		model, err := New().
			WithSource("parallel_det.oak", parallelNativeDeterminismSource).
			WithNativeBodies().
			WithNativeAsm().
			WithVerifyFresh().
			WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
				if d.Source == "native" {
					diags = append(diags, d.Message)
				}
			}).
			Check().Get()
		if err != nil {
			t.Fatal(err)
		}
		names = make([]string, len(model.AsmFunctions))
		for i, fn := range model.AsmFunctions {
			names[i] = fn.Name
		}
		verdicts = make(map[string]asm.VerdictKind, len(model.NativeVerdicts))
		for name, v := range model.NativeVerdicts {
			verdicts[name] = v.Kind
		}
		fallbacks = make(map[string]string, len(model.NativeFallbacks))
		for name, reason := range model.NativeFallbacks {
			fallbacks[name] = reason
		}
		// Normalize diagnostic text to the function/category prefix so order and
		// verdict kind are checked deterministically even if BDD order races pick
		// different node counts on unrelated proofs.
		for _, msg := range diags {
			if idx := strings.Index(msg, " ("); idx >= 0 && strings.Contains(msg, "BDD nodes") {
				msg = msg[:idx]
			}
			diagOrder = append(diagOrder, msg)
		}
		reportFuncs = make([]string, 0, len(model.Optimizations.Remarks))
		for _, remark := range model.Optimizations.Remarks {
			reportFuncs = append(reportFuncs, remark.Function+":"+remark.Transform+":"+remark.Kind.String())
		}
		return names, verdicts, fallbacks, diagOrder, reportFuncs
	}

	wantNames, wantVerdicts, wantFallbacks, wantDiags, wantReportFuncs := runAt(1)
	if len(wantNames) < 5 {
		t.Fatalf("expected at least 5 natively lowered functions, got %v", wantNames)
	}
	for name, kind := range wantVerdicts {
		if kind != asm.VerdictProven {
			t.Fatalf("expected %s to be proven, got %s", name, kind)
		}
	}

	for iter := 0; iter < 3; iter++ {
		gotNames, gotVerdicts, gotFallbacks, gotDiags, gotReportFuncs := runAt(4)
		if fmt.Sprint(gotNames) != fmt.Sprint(wantNames) {
			t.Fatalf("iter %d: AsmFunctions order diverged:\ngot:  %v\nwant: %v", iter, gotNames, wantNames)
		}
		if fmt.Sprint(gotVerdicts) != fmt.Sprint(wantVerdicts) {
			t.Fatalf("iter %d: verdicts diverged:\ngot:  %v\nwant: %v", iter, gotVerdicts, wantVerdicts)
		}
		if fmt.Sprint(gotFallbacks) != fmt.Sprint(wantFallbacks) {
			t.Fatalf("iter %d: fallbacks diverged:\ngot:  %v\nwant: %v", iter, gotFallbacks, wantFallbacks)
		}
		if fmt.Sprint(gotDiags) != fmt.Sprint(wantDiags) {
			t.Fatalf("iter %d: diagnostics order diverged:\ngot:\n%s\nwant:\n%s", iter, strings.Join(gotDiags, "\n"), strings.Join(wantDiags, "\n"))
		}
		if fmt.Sprint(gotReportFuncs) != fmt.Sprint(wantReportFuncs) {
			t.Fatalf("iter %d: report functions diverged: got %v, want %v", iter, gotReportFuncs, wantReportFuncs)
		}
	}
}

func TestSharedMaterializationAndVerdictKeysMatchUnshared(t *testing.T) {
	src := `
helper: (x: u32): u32 = x + u32(1)
extra: (x: u32): u32 = x + u32(2)
root: (x: u32): u32 = helper(x)
`
	p := parser.New(layout.New(scanner.New(src)))
	prog := p.ParseProgram()
	if errs := p.Errors(); len(errs) != 0 {
		t.Fatal(errs)
	}
	tc := typechecker.NewWithPlatformSizes(object.NewEnvironment(), 64, 64)
	tc.CheckProgram(prog)
	functions := map[string]*ast.FunctionStatement{}
	for _, stmt := range prog.Statements {
		if fn, ok := stmt.(*ast.FunctionStatement); ok && fn.Name != nil {
			functions[fn.Name.Value] = fn
		}
	}
	globals := map[string]asm.Global{"g": {Type: "u64", Bits: 64}}
	aggregates := map[string]*ast.VariableDeclaration{}
	tables := map[string]nativegen.GlobalArray{"t": {Symbol: "data_t", Elem: "u8", Length: 4}}
	constants := map[string]asm.Constant{"K": {Type: "u32", Value: 7}}
	declarations := "Thing: type = A\n"
	fp := tc.NativeLoweringFingerprint()

	lane := nativegen.Lane{
		Arch:       asm.ArchArm64,
		Globals:    globals,
		Aggregates: aggregates,
		Tables:     tables,
	}
	unshared := &nativeDriver{
		source:       functions["root"],
		functions:    functions,
		records:      map[string]*ast.RecordLiteral{},
		adts:         map[string]*ast.ADTType{},
		constants:    constants,
		tc:           tc,
		declarations: declarations,
	}
	sharedState := newNativeMaterializationShared(functions, unshared.records, unshared.adts, constants, globals, aggregates, tables, declarations, fp)
	shared := &nativeDriver{
		source:        functions["root"],
		functions:     functions,
		records:       unshared.records,
		adts:          unshared.adts,
		constants:     constants,
		tc:            tc,
		tcFingerprint: fp,
		programKey:    sharedState.programKey,
		shared:        sharedState,
		declarations:  declarations,
	}

	wantMat, err := unshared.MaterializationKey(opt.Identity(lane))
	if err != nil {
		t.Fatal(err)
	}
	gotMat, err := shared.MaterializationKey(opt.Identity(lane))
	if err != nil {
		t.Fatal(err)
	}
	if gotMat != wantMat {
		t.Fatalf("shared MaterializationKey %s != unshared %s", gotMat, wantMat)
	}

	// Mutating lane.Globals to a distinct map must NOT reuse stale laneTail.
	altLane := lane
	altLane.Globals = map[string]asm.Global{"g": {Type: "u32", Bits: 32}}
	wantAlt, err := unshared.MaterializationKey(opt.Identity(altLane))
	if err != nil {
		t.Fatal(err)
	}
	gotAlt, err := shared.MaterializationKey(opt.Identity(altLane))
	if err != nil {
		t.Fatal(err)
	}
	if gotAlt != wantAlt || gotAlt == wantMat {
		t.Fatalf("modified lane Globals key mismatch: got=%s want=%s orig=%s", gotAlt, wantAlt, wantMat)
	}

	// Verify verdictCacheKeyWith matches verdictCacheKeyFor byte-for-byte,
	// including when machine code calls a callee not referenced in source.
	machine := &asm.Function{
		Name:      "root",
		Arch:      asm.ArchArm64,
		Signature: functions["root"],
		Items: []asm.Item{
			asm.Instruction{Mnemonic: "bl", Operands: []asm.Operand{asm.Symbol{Name: "extra"}}},
			asm.Instruction{Mnemonic: "ret"},
		},
	}
	digest := strings.Repeat("a", 64)
	wantVerdict := verdictCacheKeyFor(digest, machine, functions["root"], functions, declarations)
	gotVerdict := verdictCacheKeyWith(
		digest,
		shared.describe(machine),
		shared.sourceString(),
		shared.baseReachedCallees(),
		sharedState.fnStrings,
		machine,
		functions["root"],
		functions,
		declarations,
	)
	if gotVerdict != wantVerdict {
		t.Fatalf("cached verdictCacheKeyWith %s != verdictCacheKeyFor %s", gotVerdict, wantVerdict)
	}
}
