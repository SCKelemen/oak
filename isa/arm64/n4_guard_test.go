package arm64

import (
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm/census"
)

// N4 Enforcement Guard (docs/notes/v1-roadmap-2026-12/instruction-models.md row N4):
//
// Parses the production verifier's four A64 step functions (`step`, `stepISA`,
// `stepFloat`, `stepVector`) and `verifiableOps` table directly from
// `../../asm/verify.go`, `../../asm/isa_semantics.go`,
// `../../asm/verify_float.go`, and `../../asm/verify_vector.go` (read-only!),
// cross-references them against the committed darwin/arm64 & linux/arm64
// emitted-instruction censuses, and asserts that 100% of census-emitted A64
// mnemonics handled by `asm`'s verifier have full decode + encode + semantics
// coverage in `isa/arm64/`.

type asmStepMnemonics struct {
	bySource map[string]map[string]bool // function name -> mnemonic -> true
	all      map[string][]string        // mnemonic -> sorted list of step functions handling it
}

func collectAsmStepMnemonics(t *testing.T) asmStepMnemonics {
	t.Helper()
	fset := token.NewFileSet()
	parseGo := func(rel string) *ast.File {
		t.Helper()
		f, err := parser.ParseFile(fset, rel, nil, 0)
		if err != nil {
			t.Fatalf("parse %s: %v", rel, err)
		}
		return f
	}

	out := asmStepMnemonics{
		bySource: map[string]map[string]bool{
			"verifiableOps": {},
			"step":          {},
			"stepISA":       {},
			"stepFloat":     {},
			"stepVector":    {},
		},
		all: map[string][]string{},
	}

	add := func(src, mn string) {
		if mn == "" {
			return
		}
		out.bySource[src][mn] = true
	}

	// Helper: check whether an expression refers to the instruction's mnemonic
	// (`instr.Mnemonic` or local variable `name` bound to `instr.Mnemonic`).
	isMnemonicExpr := func(expr ast.Expr, alias string) bool {
		switch e := expr.(type) {
		case *ast.SelectorExpr:
			if id, ok := e.X.(*ast.Ident); ok && id.Name == "instr" && e.Sel.Name == "Mnemonic" {
				return true
			}
		case *ast.Ident:
			if alias != "" && e.Name == alias {
				return true
			}
		}
		return false
	}

	extractStringLit := func(expr ast.Expr) (string, bool) {
		bl, ok := expr.(*ast.BasicLit)
		if !ok || bl.Kind != token.STRING {
			return "", false
		}
		s, err := strconv.Unquote(bl.Value)
		if err != nil {
			return "", false
		}
		return s, true
	}

	// Walk a step function body collecting every mnemonic compared in `switch`
	// case clauses or `==` checks against `instr.Mnemonic` / `alias`.
	collectFromFunc := func(file *ast.File, funcName, alias, bucket string) {
		found := false
		for _, decl := range file.Decls {
			fn, ok := decl.(*ast.FuncDecl)
			if !ok || fn.Name == nil || fn.Name.Name != funcName || fn.Body == nil {
				continue
			}
			found = true
			ast.Inspect(fn.Body, func(n ast.Node) bool {
				switch node := n.(type) {
				case *ast.SwitchStmt:
					if isMnemonicExpr(node.Tag, alias) && node.Body != nil {
						for _, stmt := range node.Body.List {
							cc, ok := stmt.(*ast.CaseClause)
							if !ok {
								continue
							}
							for _, expr := range cc.List {
								if s, ok := extractStringLit(expr); ok {
									add(bucket, s)
								}
							}
						}
					}
				case *ast.BinaryExpr:
					if node.Op == token.EQL || node.Op == token.NEQ {
						if isMnemonicExpr(node.X, alias) {
							if s, ok := extractStringLit(node.Y); ok {
								add(bucket, s)
							}
						} else if isMnemonicExpr(node.Y, alias) {
							if s, ok := extractStringLit(node.X); ok {
								add(bucket, s)
							}
						}
					}
				}
				return true
			})
		}
		if !found {
			t.Fatalf("N4 guard could not find function %q in asm source", funcName)
		}
	}

	// 1. asm/verify.go: verifiableOps map + func step
	verifyFile := parseGo(filepath.Join("..", "..", "asm", "verify.go"))
	foundVerifiableOps := false
	for _, decl := range verifyFile.Decls {
		gd, ok := decl.(*ast.GenDecl)
		if !ok || gd.Tok != token.VAR {
			continue
		}
		for _, spec := range gd.Specs {
			vs, ok := spec.(*ast.ValueSpec)
			if !ok {
				continue
			}
			for i, id := range vs.Names {
				if id.Name != "verifiableOps" || i >= len(vs.Values) {
					continue
				}
				cl, ok := vs.Values[i].(*ast.CompositeLit)
				if !ok {
					continue
				}
				foundVerifiableOps = true
				for _, elt := range cl.Elts {
					kv, ok := elt.(*ast.KeyValueExpr)
					if !ok {
						continue
					}
					if s, ok := extractStringLit(kv.Key); ok {
						add("verifiableOps", s)
					}
				}
			}
		}
	}
	if !foundVerifiableOps {
		t.Fatal("N4 guard could not locate verifiableOps in asm/verify.go")
	}
	collectFromFunc(verifyFile, "step", "", "step")

	// 2. asm/isa_semantics.go: func stepISA (`name := instr.Mnemonic`)
	isaFile := parseGo(filepath.Join("..", "..", "asm", "isa_semantics.go"))
	collectFromFunc(isaFile, "stepISA", "name", "stepISA")

	// 3. asm/verify_float.go: func (x *pathExecutor) stepFloat
	floatFile := parseGo(filepath.Join("..", "..", "asm", "verify_float.go"))
	collectFromFunc(floatFile, "stepFloat", "", "stepFloat")

	// 4. asm/verify_vector.go: func (x *pathExecutor) stepVector
	vecFile := parseGo(filepath.Join("..", "..", "asm", "verify_vector.go"))
	collectFromFunc(vecFile, "stepVector", "", "stepVector")

	// Merge into `all`.
	for src, mns := range out.bySource {
		for mn := range mns {
			out.all[mn] = append(out.all[mn], src)
		}
	}
	for mn := range out.all {
		sort.Strings(out.all[mn])
	}
	return out
}

// checkN4Coverage enforces that every census-emitted A64 mnemonic handled by
// `asm`'s verifier step functions has a decode + encode + semantics entry in
// `isa/arm64`. Returns a list of diagnostic failures (empty iff 100% covered).
func checkN4Coverage(
	stepMns asmStepMnemonics,
	censusMnemonics map[string]bool,
	spec *Spec,
	modeled map[string]ModeledMnemonicEntry,
) []string {
	var failures []string
	sortedCensus := make([]string, 0, len(censusMnemonics))
	for mn := range censusMnemonics {
		sortedCensus = append(sortedCensus, mn)
	}
	sort.Strings(sortedCensus)

	for _, mn := range sortedCensus {
		sources, handledByAsm := stepMns.all[mn]
		if !handledByAsm {
			continue
		}
		entry, ok := modeled[mn]
		if !ok {
			failures = append(failures, "N4 VIOLATION: census-emitted A64 mnemonic "+mn+
				" is handled in asm/verify ("+strings.Join(sources, ", ")+
				") but has NO entry in isa/arm64 ModeledMnemonics()")
			continue
		}
		if entry.Class == ClassUnknown {
			failures = append(failures, "N4 VIOLATION: mnemonic "+mn+" maps to ClassUnknown in isa/arm64")
		}
		if _, hasFn := spec.Funcs[entry.OakSemantics]; !hasFn {
			failures = append(failures, "N4 VIOLATION: mnemonic "+mn+
				" claims Oak semantics function "+entry.OakSemantics+
				" which is MISSING from isa/arm64 Oak sources")
		}
	}
	return failures
}

func TestN4NoUnmodeledEmittedA64MnemonicInAsmVerifier(t *testing.T) {
	spec, err := Model()
	if err != nil {
		t.Fatalf("Model(): %v", err)
	}
	stepMns := collectAsmStepMnemonics(t)
	modeled := ModeledMnemonics()

	// Sanity-check that AST extraction actually populated all 5 buckets.
	for bucket, minWant := range map[string]int{
		"verifiableOps": 10,
		"step":          20,
		"stepISA":       40,
		"stepFloat":     15,
		"stepVector":    15,
	} {
		if got := len(stepMns.bySource[bucket]); got < minWant {
			t.Fatalf("N4 AST extractor collected only %d mnemonics from %s (want >= %d)", got, bucket, minWant)
		}
	}

	// Load BOTH committed tier-1 AArch64 censuses (darwin/arm64 + linux/arm64).
	censusMnemonics := map[string]bool{}
	censusFormsByMn := map[string][]census.Form{}
	for _, fname := range []string{"darwin-arm64.txt", "linux-arm64.txt"} {
		path := filepath.Join("..", "..", "asm", "census", fname)
		raw, err := os.ReadFile(path)
		if err != nil {
			t.Fatalf("read %s: %v", path, err)
		}
		lines, err := census.Parse(path, raw)
		if err != nil {
			t.Fatalf("parse %s: %v", path, err)
		}
		for _, l := range lines {
			censusMnemonics[l.Form.Mnemonic] = true
			censusFormsByMn[l.Form.Mnemonic] = append(censusFormsByMn[l.Form.Mnemonic], l.Form)
		}
	}

	// 1. Core N4 assertion: 100% of census-emitted mnemonics handled in
	// asm/{verify,isa_semantics,verify_float,verify_vector}.go are modeled in isa/arm64!
	if failures := checkN4Coverage(stepMns, censusMnemonics, spec, modeled); len(failures) != 0 {
		for _, msg := range failures {
			t.Error(msg)
		}
		t.Fatalf("N4 enforcement guard failed with %d unmodeled census-emitted A64 mnemonic(s)", len(failures))
	}

	// 2. Mechanical decode + encode verification via Go's DecodeWord/EncodeInsn
	// for EVERY SINGLE census form of EVERY census-emitted mnemonic (all 89)!
	labels := map[string]int64{"L": 16}
	verifiedForms := 0
	for mn, forms := range censusFormsByMn {
		// Also assert every census-emitted mnemonic (including branches/loads/stores/svc)
		// has a ModeledMnemonics() entry whose Oak semantic function exists in isa/arm64!
		entry, ok := modeled[mn]
		if !ok {
			t.Errorf("census-emitted mnemonic %q missing from isa/arm64 ModeledMnemonics()", mn)
			continue
		}
		if _, hasFn := spec.Funcs[entry.OakSemantics]; !hasFn {
			t.Errorf("census-emitted mnemonic %q references missing Oak function %q", mn, entry.OakSemantics)
		}
		for _, form := range forms {
			for _, asmLine := range instantiateCensusForm(form) {
				word := assembleWord(t, asmLine, 0, labels)
				dec, ok := DecodeWord(word)
				if !ok {
					t.Errorf("N4 decode failure for census form %q (%q, word=%#08x)", form, asmLine, word)
					continue
				}
				reenc, ok := EncodeInsn(dec)
				if !ok || reenc != word {
					t.Errorf("N4 encode round-trip failure for census form %q (%q): got %#08x (ok=%v), want %#08x",
						form, asmLine, reenc, ok, word)
				}
			}
			verifiedForms++
		}
	}

	// Count intersection & non-census summary for transparent reporting.
	intersection := 0
	nonCensusModeled := 0
	var nonCensusUnmodeled []string
	for mn := range stepMns.all {
		if censusMnemonics[mn] {
			intersection++
		} else if _, ok := modeled[mn]; ok {
			nonCensusModeled++
		} else {
			nonCensusUnmodeled = append(nonCensusUnmodeled, mn)
		}
	}
	sort.Strings(nonCensusUnmodeled)

	// 3. Negative self-test of the N4 guard itself: injecting an unmodeled
	// emitted A64 mnemonic MUST fail loudly!
	fakeCensus := map[string]bool{"__n4_fake_emitted_insn": true}
	fakeStep := asmStepMnemonics{
		all: map[string][]string{"__n4_fake_emitted_insn": {"step"}},
	}
	negFailures := checkN4Coverage(fakeStep, fakeCensus, spec, modeled)
	if len(negFailures) != 1 || !strings.Contains(negFailures[0], "N4 VIOLATION") {
		t.Fatalf("N4 negative self-test failed to reject unmodeled mnemonic: got %v", negFailures)
	}

	// Also verify injecting a real non-census asm mnemonic (e.g. "adc" if present)
	// into census triggers N4 failure when not in ModeledMnemonics().
	if _, hasADC := stepMns.all["adc"]; hasADC {
		if _, adcModeled := modeled["adc"]; !adcModeled {
			adcFailures := checkN4Coverage(stepMns, map[string]bool{"adc": true}, spec, modeled)
			if len(adcFailures) != 1 || !strings.Contains(adcFailures[0], "adc") {
				t.Fatalf("N4 guard failed to flag unmodeled mnemonic 'adc' when added to census: %v", adcFailures)
			}
		}
	}

	t.Logf("N4 guard passed: parsed %d unique mnemonics from asm/{verify,isa_semantics,verify_float,verify_vector}.go (verifiableOps=%d, step=%d, stepISA=%d, stepFloat=%d, stepVector=%d); 100%% of %d/%d census-emitted verifier mnemonics AND %d/%d total census mnemonics (%d form instances) modeled & round-tripped in isa/arm64 (+ %d non-census asm mnemonics also modeled; %d non-census-only)",
		len(stepMns.all),
		len(stepMns.bySource["verifiableOps"]),
		len(stepMns.bySource["step"]),
		len(stepMns.bySource["stepISA"]),
		len(stepMns.bySource["stepFloat"]),
		len(stepMns.bySource["stepVector"]),
		intersection, intersection,
		len(censusMnemonics), len(censusMnemonics), verifiedForms,
		nonCensusModeled, len(nonCensusUnmodeled))
}
