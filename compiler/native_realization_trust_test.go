package compiler

import (
	"regexp"
	"strconv"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// functionNamed finds a top-level function of a checked program.
func functionNamed(t *testing.T, program *ast.Program, name string) *ast.FunctionStatement {
	t.Helper()
	for _, stmt := range program.Statements {
		if fn, isFunction := stmt.(*ast.FunctionStatement); isFunction && fn.Name != nil && fn.Name.Value == name {
			return fn
		}
	}
	t.Fatalf("no function %s", name)
	return nil
}

// What licenses a realization (compiler/native_realize.go): two verdicts
// about one lowered body, each proven for every operand, each either
// decided in this compilation or read from the verdict cache under a key
// that holds the compiler's digest, the lowered assembly, the text of the
// body it was judged against, and the bodies that body can reach. These
// tests hold the two ways that could go wrong: a cache entry outliving the
// body it was decided for, and an equality that is only witnessed.

const realizationCachedProgram = `
pub ones: (v: u32): u32 {
  a: u32 = v - ((v >> 1) & 0x55555555)
  b: u32 = (a & 0x33333333) + ((a >> 2) & MASK)
  c: u32 = (b + (b >> 4)) & 0x0F0F0F0F
  (c * 0x01010101) >> 24
}

pub uses: (v: u32): u32 = ones(v) + u32(1)

main: (): i32 = 0
`

// lowerWithInfos lowers a program natively and returns the lane's report.
func lowerWithInfos(t *testing.T, name, text string) (*SemanticModel, string) {
	t.Helper()
	var infos []string
	comp := nativeShapeCompilation(name, text).WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
		if d.Source == "native" {
			infos = append(infos, d.Message)
		}
	})
	model, err := comp.SemanticModel().Get()
	if err != nil {
		t.Fatalf("native lowering: %v\n%s", err, strings.Join(infos, "\n"))
	}
	return model, strings.Join(infos, "\n")
}

// fromCache reads the lane's tally of verdicts read from the cache.
func fromCache(t *testing.T, infos string) (cached, total int) {
	t.Helper()
	match := regexp.MustCompile(`(\d+) of (\d+) verdicts from the verdict cache`).FindStringSubmatch(infos)
	if match == nil {
		t.Fatalf("no verdict cache tally:\n%s", infos)
	}
	cached, _ = strconv.Atoi(match[1])
	total, _ = strconv.Atoi(match[2])
	return cached, total
}

// A realization read from the verdict cache is the one decided for this
// body: the same program lowers again entirely from the cache and is
// realized the same way, and the program with one constant of the body
// changed finds no entry for its two questions, decides them afresh, and is
// not realized. The caller follows: it holds the instruction only while the
// callee is realized.
func TestNativeRealizationCacheFollowsTheBody(t *testing.T) {
	t.Setenv("OAKPROOFCACHE", t.TempDir())
	t.Setenv("OAK_VERIFY_CACHE", "")
	exact := strings.ReplaceAll(realizationCachedProgram, "MASK", "0x33333333")
	changed := strings.ReplaceAll(realizationCachedProgram, "MASK", "0x33333331")

	mnemonics := func(model *SemanticModel, name string) string {
		for _, fn := range model.AsmFunctions {
			if fn.Name == name {
				return strings.Join(nativeMnemonics(fn), " ")
			}
		}
		t.Fatalf("%s was not lowered natively", name)
		return ""
	}

	first, infos := lowerWithInfos(t, "cached.oak", exact)
	if cached, _ := fromCache(t, infos); cached != 0 {
		t.Fatalf("a fresh cache held %d verdicts", cached)
	}
	if !strings.Contains(infos, "native backend: ones is realized as arm64.cnt32(v)") {
		t.Fatalf("ones was not realized:\n%s", infos)
	}
	if got := mnemonics(first, "uses"); !strings.Contains(got, "cnt") || strings.Contains(got, "bl") {
		t.Errorf("uses must hold the count and no call: %s", got)
	}

	// The same program again: every verdict, the realization's two among
	// them, is read from the cache, and the result is the same.
	second, infos := lowerWithInfos(t, "cached.oak", exact)
	if cached, total := fromCache(t, infos); cached != total || total == 0 {
		t.Errorf("%d of %d verdicts came from the cache, want all", cached, total)
	}
	if !strings.Contains(infos, "native backend: ones is realized as arm64.cnt32(v)") {
		t.Errorf("ones was not realized from the cache:\n%s", infos)
	}
	if search := regexp.MustCompile(`realization search: (\d+) of (\d+) verdicts from the verdict cache`).FindStringSubmatch(infos); search == nil || search[1] != search[2] || search[1] == "0" {
		t.Errorf("the realization's two verdicts must come from the cache: %v", search)
	}
	if mnemonics(second, "ones") != mnemonics(first, "ones") || mnemonics(second, "uses") != mnemonics(first, "uses") {
		t.Errorf("the cached lowering differs from the first")
	}

	// One constant of the body changed, the cache still full of the exact
	// body's verdicts: nothing in it licenses a realization of this body.
	third, infos := lowerWithInfos(t, "cached.oak", changed)
	if search := regexp.MustCompile(`realization search: (\d+) of (\d+) verdicts from the verdict cache`).FindStringSubmatch(infos); search == nil || search[1] != "0" {
		t.Errorf("no verdict about the changed body may come from the cache: %v", search)
	}
	if strings.Contains(infos, "ones is realized as") {
		t.Fatalf("the changed body was realized from a stale entry:\n%s", infos)
	}
	if got := mnemonics(third, "ones"); strings.Contains(got, "cnt") {
		t.Errorf("the changed body lowers to a population count: %s", got)
	}
	if got := mnemonics(third, "uses"); strings.Contains(got, "cnt") || !strings.Contains(got, "bl") {
		t.Errorf("the changed body's caller must call it: %s", got)
	}
	for _, name := range []string{"ones", "uses"} {
		if verdict := third.NativeVerdicts[name]; verdict.Kind != asm.VerdictProven {
			t.Errorf("%s: %s", name, verdict.Message)
		}
	}
}

// nativeWitnessedOnlyProgram computes the high word of a 64-bit product by
// a sum that is correct and is not the by-parts sum the verifier spells
// `umulh`: the three partial carries are added in one step. It equals
// UMULH for every operand; the verifier cannot prove that (a 64-bit
// multiplier is beyond the diagrams) and only witnesses it.
const nativeWitnessedOnlyProgram = `
pub top3: (p: u64, q: u64): u64 {
  pl: u64 = p & 0xFFFFFFFF
  ph: u64 = p >> 32
  ql: u64 = q & 0xFFFFFFFF
  qh: u64 = q >> 32
  hl: u64 = ph * ql
  lh: u64 = pl * qh
  carry: u64 = ((hl & 0xFFFFFFFF) + (lh & 0xFFFFFFFF) + ((pl * ql) >> 32)) >> 32
  ph * qh + (hl >> 32) + (lh >> 32) + carry
}

pub uses3: (p: u64, q: u64): u64 = top3(p, q) ^ p

main: (): i32 {
  assert(top3(u64(18446744073709551600), u64(1311768467463790321)) == u64(1311768467463790319))
  assert(top3(u64(18446744073709551615), u64(18446744073709551615)) == u64(18446744073709551614))
  42
}
`

// An equality the verifier only witnesses licenses nothing. `umulh` agrees
// with top3 on every witness input and is its value for every operand, yet
// the verdict of `umulh` against top3's body is evidence and not proof: the
// function is not realized, its body lowers as written, and its caller
// calls it.
func TestNativeWitnessedEqualityDoesNotRealize(t *testing.T) {
	model, infos := lowerWithInfos(t, "witnessed.oak", nativeWitnessedOnlyProgram)
	if strings.Contains(infos, "top3 is realized as") {
		t.Fatalf("top3 was realized on a witnessed equality:\n%s", infos)
	}
	var top3, uses3 *asm.Function
	for _, fn := range model.AsmFunctions {
		switch fn.Name {
		case "top3":
			top3 = fn
		case "uses3":
			uses3 = fn
		}
	}
	if top3 == nil || uses3 == nil {
		t.Fatalf("top3 and uses3 must lower natively:\n%s", infos)
	}
	if got := strings.Join(nativeMnemonics(top3), " "); strings.Contains(got, "umulh") {
		t.Errorf("top3 lowers to umulh: %s", got)
	}
	if got := strings.Join(nativeMnemonics(uses3), " "); strings.Contains(got, "umulh") || !strings.Contains(got, "bl") {
		t.Errorf("uses3 must call top3: %s", got)
	}

	// The equality that would have licensed it, asked directly: `umulh`
	// against top3's body is witness-checked, not proven and not refuted.
	body := functionNamed(t, model.Tree.Root, "top3")
	unit, errs := asm.ParseUnit("umulh.oakasm", "top3: (p: u64, q: u64) -> u64 = {\n  bind x0 = p\n  bind x1 = q\n  umulh x0, x0, x1\n  ret\n}\n")
	if len(errs) != 0 {
		t.Fatal(errs)
	}
	verdict := asm.Verify(unit.Functions[0], body, body.Body)
	if verdict.Kind != asm.VerdictWitnessed {
		t.Errorf("umulh against top3 is %s, want witness-checked: %s", verdict.Kind, verdict.Message)
	}
}

// keyFunctions parses top-level functions for the key test below.
func keyFunctions(t *testing.T, source string) map[string]*ast.FunctionStatement {
	t.Helper()
	parsed := parser.New(layout.New(scanner.New(source)))
	program := parsed.ParseProgram()
	if len(parsed.Errors()) != 0 {
		t.Fatal(parsed.Errors())
	}
	functions := map[string]*ast.FunctionStatement{}
	for _, stmt := range program.Statements {
		if fn, isFunction := stmt.(*ast.FunctionStatement); isFunction && fn.Name != nil {
			functions[fn.Name.Value] = fn
		}
	}
	return functions
}

// The verdict cache's key of a body (nativeDriver.verdictKey) covers the
// body as written and the realization in force, on top of the compiler's
// digest and the lowered assembly: a verdict decided with a callee standing
// as one expression is not read where the callee stands as another or as
// written, and a realized function's own verdict follows both its body and
// its realization. The drivers are built as lowerNativeBodies builds them,
// with the pass's shared spellings.
func TestNativeVerdictKeyCoversTheRealizationInForce(t *testing.T) {
	written := keyFunctions(t, "ones: (v: u32): u32 = (v & u32(1)) + ((v >> 1) & u32(1))\nuses: (v: u32): u32 = ones(v) + u32(1)\n")
	realization := keyFunctions(t, "ones: (v: u32): u32 = arm64.cnt32(v)\n")["ones"]
	other := keyFunctions(t, "ones: (v: u32): u32 = arm64.cnt32(v & u32(3))\n")["ones"]
	rewritten := keyFunctions(t, "ones: (v: u32): u32 = (v & u32(1)) + ((v >> 1) & u32(3))\n")["ones"]
	lowered := &asm.Function{Name: "f", Arch: asm.ArchArm64}
	driver := func(source, reference *ast.FunctionStatement, realized bool, ones *ast.FunctionStatement) *nativeDriver {
		functions := map[string]*ast.FunctionStatement{"ones": ones, "uses": written["uses"]}
		shared := newNativeMaterializationShared(functions, nil, nil, nil, nil, nil, nil, "", "")
		return &nativeDriver{source: source, reference: reference, realized: realized, functions: functions, shared: shared}
	}
	keys := map[string]string{}
	add := func(name string, d *nativeDriver, compiler string) {
		t.Helper()
		key := d.verdictKey(compiler, lowered)
		if !validVerdictCacheKey(key) {
			t.Fatalf("%s: no key", name)
		}
		for earlier, seen := range keys {
			if seen == key {
				t.Errorf("%s and %s share a verdict key", name, earlier)
			}
		}
		keys[name] = key
	}
	uses := written["uses"]
	// A caller: the callee as written, as one realization, as another.
	add("caller, callee as written", driver(uses, uses, false, written["ones"]), "c1")
	add("caller, callee realized", driver(uses, uses, false, realization), "c1")
	add("caller, callee realized otherwise", driver(uses, uses, false, other), "c1")
	add("caller, callee realized, another compiler", driver(uses, uses, false, realization), "c2")
	// The realized function itself: its body as written and its realization.
	add("realized", driver(realization, written["ones"], true, realization), "c1")
	add("realized otherwise", driver(other, written["ones"], true, other), "c1")
	add("realized, body rewritten", driver(realization, rewritten, true, realization), "c1")
	add("as written", driver(written["ones"], written["ones"], false, written["ones"]), "c1")
	// The key is a function of those inputs alone.
	if again := driver(uses, uses, false, realization).verdictKey("c1", lowered); again != keys["caller, callee realized"] {
		t.Error("the same inputs gave two keys")
	}
}
