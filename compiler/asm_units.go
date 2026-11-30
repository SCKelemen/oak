package compiler

import (
	"fmt"
	"github.com/SCKelemen/oak/semir"
	"maps"
	"slices"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/lsp"
	"github.com/SCKelemen/oak/nativegen"
	"github.com/SCKelemen/oak/target"
)

// CodeMissingDefinition reports a function declared without a definition
// that no asm unit provides a body for (docs/spec/94-assembler.md section
// 2): a declaration without a body is legal only as the interface of an asm
// unit. It printed `OAK-0000`, which is not a code. The other reports of the
// stitcher have no code of their own and print the fallback of the compiler
// family (docs/spec/15-diagnostics.md section 2.1).
const CodeMissingDefinition = "OAK-C0401"

// stitchAsmUnits parses the compilation's `.oakasm` units, pairs each unit
// function with the source's definition-less declaration of the same name
// (marking it AsmBacked), and runs the assembler's seam checker
// (docs/spec/94-assembler.md). Every failure is an error-severity
// diagnostic in the "asm" phase: a body-less declaration with no unit, a
// unit function with no declaration, a signature mismatch, or any checker
// finding rejects the compilation.
func (comp Compilation) stitchAsmUnits(root *ast.Program) ([]*asm.Function, map[string]asm.Verdict, []*diagnostic.Diagnostic) {
	var diagnostics []*diagnostic.Diagnostic
	verdicts := map[string]asm.Verdict{}
	report := func(format string, args ...interface{}) {
		diagnostics = append(diagnostics, diagnostic.NewDiagnostic(lsp.Range{}, "asm", fmt.Sprintf(format, args...)))
	}

	declarations := map[string]*ast.FunctionStatement{}
	fallbacks := map[string]*ast.FunctionStatement{}
	// realizations maps a function named in a dispatch slot to the slot's
	// feature: a realization exists only on the feature's architecture
	// (docs/spec/93-simd.md section 6), so a unit of another lane than the
	// target's is not missing a body there — the slot is inert.
	realizations := map[string]semir.CPUFeature{}
	symbols := map[string]bool{}
	records := map[string]*ast.RecordLiteral{}
	adts := map[string]*ast.ADTType{}
	templates := map[string]*ast.ADTType{}
	for _, stmt := range root.Statements {
		// A record type declaration (one record-literal variant): the
		// checker binds records at the boundary by their placed size.
		if adt, isADT := stmt.(*ast.ADTType); isADT && adt.Name != nil {
			if len(adt.TypeParams) > 0 {
				templates[adt.Name.Value] = adt
				continue
			}
			if literal, isRecord := recordShape(adt); isRecord {
				records[adt.Name.Value] = literal
			} else {
				adts[adt.Name.Value] = adt
			}
			continue
		}
		fn, ok := stmt.(*ast.FunctionStatement)
		if !ok || fn.Name == nil || fn.ExternSymbol != "" || len(fn.TypeParams) > 0 || fn.Receiver != nil {
			if ok && fn.Name != nil {
				symbols[fn.Name.Value] = true
			}
			continue
		}
		symbols[fn.Name.Value] = true
		for _, slot := range fn.Dispatch {
			if feature, known := semir.LookupCPUFeature(slot.Feature); known {
				realizations[slot.Realization] = feature
			}
		}
		if fn.Body == nil {
			declarations[fn.Name.Value] = fn
		} else {
			fallbacks[fn.Name.Value] = fn
		}
	}

	// A unit names a function as the program does. A function the root
	// declares under a builtin's name carries an internal spelling
	// (compiler/builtin_shadow.go): a unit calls it by either, since both
	// have one C symbol (codegen.CFunctionName), and a unit that realizes
	// it takes the internal spelling, as a library's unit takes its
	// package's (attachStdlibAsmUnits).
	var shadowed []string
	for name := range symbols {
		if user, isShadowed := ast.BuiltinShadowed(name); isShadowed && !symbols[user] {
			shadowed = append(shadowed, user)
		}
	}
	for _, user := range shadowed {
		symbols[user] = true
	}

	var functions []*asm.Function
	seen := map[string]string{}
	for _, unitText := range comp.options.AsmUnits {
		unit, errs := asm.ParseUnit(unitText.Path, unitText.Text)
		for _, err := range errs {
			report("%v", err)
		}
		if unit == nil {
			continue
		}
		for _, fn := range unit.Functions {
			if internal := ast.BuiltinShadowName(fn.Name); declarations[internal] != nil || fallbacks[internal] != nil {
				fn.Name = internal
			}
			// One function, one unit per lane: an arm64 and an rv64 unit
			// may both realize a signature (the target picks), two units of
			// one lane may not.
			if previous, duplicate := seen[fn.Name+"@"+fn.Arch]; duplicate {
				report("%s: asm function %s is also defined in %s (one function, one unit per lane)", unitText.Path, fn.Name, previous)
				continue
			}
			seen[fn.Name+"@"+fn.Arch] = unitText.Path
			decl, declared := declarations[fn.Name]
			if !declared {
				// A declaration WITH a body is the Oak fallback: the asm
				// realizes the same signature on its lane, the body elsewhere.
				if fallback, hasFallback := fallbacks[fn.Name]; hasFallback {
					decl = fallback
					fn.Fallback = true
				} else {
					report("%s: asm function %s has no Oak declaration", unitText.Path, fn.Name)
					continue
				}
			}
			// A unit of another lane than the target's does not apply
			// (docs/spec/94-assembler.md §9): with an Oak fallback body the
			// body compiles as an ordinary function; without one the build
			// has no realization for the target and fails closed here.
			if lane := comp.options.Target.AsmArch(); fn.Arch != lane {
				if fn.Fallback {
					diagnostics = append(diagnostics, diagnostic.NewInformation(lsp.Range{}, "asm", fmt.Sprintf("asm unit %s is %s; target %s compiles its Oak body", fn.Name, fn.Arch, comp.options.Target)))
					continue
				}
				if feature, isRealization := realizations[fn.Name]; isRealization && feature.Arch != string(comp.options.Target.Arch) {
					// A dispatch realization for a feature of another
					// architecture: the slot never selects it on this target and
					// the backend emits it under the feature's architecture
					// guard, so the declaration is realized — elsewhere.
					decl.AsmBacked = true
					decl.AsmArch = fn.Arch
					diagnostics = append(diagnostics, diagnostic.NewInformation(lsp.Range{}, "asm", fmt.Sprintf("asm unit %s is %s, the realization of the %s slot; target %s has no such feature and dispatches to its default", fn.Name, fn.Arch, feature.Name, comp.options.Target)))
					continue
				}
				report("%s: asm unit %s is %s, but the target is %s and the declaration has no Oak fallback body", unitText.Path, fn.Name, fn.Arch, comp.options.Target)
				continue
			}
			decl.AsmBacked = true
			decl.AsmArch = fn.Arch
			fn.Composites = nativegen.Composites(records, adts)
			fn.Records, fn.ADTs = records, adts
			findings := asm.Check(fn, decl, symbols)
			for _, finding := range findings {
				report("%s: %s", unitText.Path, finding)
			}
			if len(findings) == 0 && fn.Arch == asm.ArchRV64 {
				// The processor's extensions decide the lane's encodings
				// (docs/spec/94-assembler.md §9): a vector unit needs V;
				// under C the native encoding compresses, as the C
				// toolchain's assembler would for the same -mcpu, unless the
				// unit spelled option rvc or norvc itself.
				features := comp.options.Target.CPUFeatures(comp.options.CPU)
				if fn.VectorFile && !features["v"] {
					report("%s: asm unit %s uses the vector extension, which the processor lacks: build with --cpu ...+v (or an ISA string with v) — docs/spec/94-assembler.md section 9", unitText.Path, fn.Name)
					continue
				}
				if !fn.CompressedSet {
					fn.Compressed = features["c"]
				}
			}
			if len(findings) == 0 && fn.FloatFile && comp.options.Target.Freestanding() && comp.options.Target.Arch == target.ArchRiscv64 {
				// The F/D contract is LP64D; the freestanding RISC-V target
				// compiles soft-float (generic_rv64) and its object declares
				// lp64, so the unit's values would not meet the C caller's.
				report("%s: asm unit %s uses the floating-point file (LP64D), which the freestanding/riscv64 target does not carry: build for linux/riscv64, or keep the floating-point work in the Oak body (docs/spec/94-assembler.md section 9)", unitText.Path, fn.Name)
				continue
			}
			if len(findings) == 0 && fn.Fallback {
				if reason := asm.RecordStoreFallback(fn, decl); reason != "" {
					decl.AsmBacked, decl.AsmArch = false, ""
					diagnostics = append(diagnostics, diagnostic.NewInformation(lsp.Range{}, "asm", fmt.Sprintf("asm unit %s: using its Oak body for %s", fn.Name, reason)))
					continue
				}
				if name := asm.NativePrimitiveRefinement(decl, fallbacks, adts); name != "" {
					decl.AsmBacked, decl.AsmArch = false, ""
					diagnostics = append(diagnostics, diagnostic.NewInformation(lsp.Range{}, "asm", fmt.Sprintf("asm unit %s: using its Oak body because the refinement %s shadows a native primitive", fn.Name, name)))
					continue
				}
			}
			// With an Oak fallback body as the specification, verify the
			// asm against it (docs/spec/94-assembler.md §8): a definite
			// mismatch rejects; proof, evidence, and trust are reported as
			// labeled information.
			if len(findings) == 0 && fn.Fallback && decl.Body != nil {
				verdict := asm.Verify(fn, decl, decl.Body)
				verdicts[fn.Name] = verdict
				if verdict.Kind == asm.VerdictMismatch {
					report("%s: %s", unitText.Path, verdict.Message)
				} else {
					diagnostics = append(diagnostics, diagnostic.NewInformation(lsp.Range{}, "asm", verdict.Message))
				}
			} else if len(findings) == 0 {
				verdicts[fn.Name] = asm.Verdict{Kind: asm.VerdictTrusted, Message: fmt.Sprintf("asm unit %s: not verified (no Oak fallback body) — trusted per docs/spec/94-assembler.md §5", fn.Name)}
			}
			functions = append(functions, fn)
		}
	}

	// Report in name order, not map order, so the diagnostics are the same
	// on every run.
	for _, name := range slices.Sorted(maps.Keys(declarations)) {
		if declaration := declarations[name]; !declaration.AsmBacked {
			// Reported at the declaration: of the findings here it is the
			// one about a place in the Oak source and not about a unit. It
			// had no position, for the commonest cause there is, a
			// function written without its `=` and body.
			diagnostics = append(diagnostics, diagnostic.NewDiagnosticFromNodeWithCode(declaration, "asm", CodeMissingDefinition,
				fmt.Sprintf("function %s is declared without a definition and no asm unit provides its body (docs/spec/94-assembler.md)", name)))
		}
	}
	return functions, verdicts, diagnostics
}
