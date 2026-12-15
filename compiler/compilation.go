package compiler

import (
	"encoding/json"
	"errors"
	"fmt"
	"github.com/SCKelemen/oak/target"
	"path/filepath"
	"reflect"
	"sort"
	"strings"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/codegen"
	"github.com/SCKelemen/oak/codegen/lean"
	"github.com/SCKelemen/oak/codegen/metal"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/discipline"
	"github.com/SCKelemen/oak/internal/ice"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/lowering"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/source"
	"github.com/SCKelemen/oak/stdlib"
	"github.com/SCKelemen/oak/typechecker"
)

// SourceText is the source identity carried through the compiler pipeline.
type SourceText struct {
	Path string
	Text string
}

func (s SourceText) File(id source.ID) *source.File {
	return source.NewFile(id, s.Path, s.Text)
}

// Options contains target-independent compilation options. More target and
// semantic options can be added without widening every compiler phase API.
type Options struct {
	PackageName string
	// EntryFunction is the optional zero-argument i32 process entry.
	EntryFunction string
	// IntSize and PtrSize are the widths of the machine-sized types (`int`
	// and `uint`, `ptr` and `uptr`): the data model of Target
	// (docs/spec/90-backend.md §2a), which New and WithTarget set with it.
	// Only WithPlatformSizes sets them apart from the target.
	IntSize int
	PtrSize int
	// Profile selects the discipline profile (docs/spec/85-discipline.md):
	// "default" gates on error-severity diagnostics only; "strict" promotes
	// every warning (recorded unsafe assumptions, tail-recursion
	// obligations, unnecessary-code warnings) to a rejection.
	Profile string
	// AsmUnits are the `.oakasm` translation units providing bodies for
	// definition-less declarations (docs/spec/94-assembler.md).
	AsmUnits []SourceText
	// LeanFloats selects how the extraction renders f32 arithmetic
	// (docs/spec/95-extraction.md section 3): "" for Lean's Float32
	// operators, "bits" for the bit-level Oak.FloatOps operations.
	LeanFloats string
	// LineDirectives makes the C backend emit #line directives so C
	// diagnostics and debuggers attribute generated code to Oak source
	// (docs/spec/90-backend.md section 10). Off by default: the generated C
	// then stands on its own lines for backend inspection.
	LineDirectives bool
	// DebugInfo makes the #line directives' files absolute, for the DWARF
	// line tables a C compiler writes from them under -g: a debugger
	// resolves a relative name against the directory the build ran in
	// (docs/spec/90-backend.md section 10). It implies LineDirectives.
	DebugInfo bool
	// NativeAsm realizes asm units through the Oak assembler's own encoder
	// into a companion object (EmitAsmObject) instead of inline __asm__
	// text the C toolchain assembles (docs/spec/94-assembler.md §9).
	NativeAsm bool
	// Target is the platform the build is for (package target): it selects
	// the data model (IntSize, PtrSize), the assembler lane whose units
	// apply, the companion object's format, and whether the native body
	// backend (AArch64) runs. Default: the host.
	Target target.Target
	// CPU is the processor the build is for (`--cpu`, `OAKCPU`): the asm
	// lane reads its extensions — an rv64 unit that uses the vector file
	// needs V, and units compress under C (docs/spec/94-assembler.md §9).
	// Empty means the target's default processor.
	CPU string
	// LockedAtomicsAccepted records that the C build defines
	// OAK_ATOMIC_ACCEPT_LOCKED, the default profile's audited opt-out from
	// lock-free admission (docs/spec/65-machine-memory.md §6): the located
	// refusal of atomics on a RISC-V processor without the A extension
	// (CodeAtomicExtension) is then lifted too. The strict profile has no
	// opt-out and ignores it.
	LockedAtomicsAccepted bool
	// NativeBodies runs the native backend over ordinary Oak functions
	// (nativegen): every function in its subset is lowered to a checked,
	// verified asm function and realized like an asm unit; the rest keep
	// the C backend (docs/spec/94-assembler.md §9).
	NativeBodies bool
	// VerifyFresh verifies every native body anew, ignoring the verdict
	// cache and replacing its entries (compiler/verdict_cache.go): the
	// full check, for a release or a doubt about the cache.
	VerifyFresh bool
	// ElisionAudit keeps every element check the checker proved
	// unnecessary, in every backend (typechecker.SetElisionAudit;
	// `--sanitize=elision`, docs/spec/115-tooling.md section 1a).
	ElisionAudit bool
	// InlineHelpers runs the source-level inlining of private leaf helpers
	// on validated source before specialization (compiler/inline.go, docs/spec/90-backend.md
	// section 9), so the caller's extent facts prove the helper's element
	// accesses. Set by the code-emitting stages; the semantic model, the
	// Lean emitters, and the prover see the program as written.
	InlineHelpers bool
	// VerifiedProfile holds the build to the verified native profile
	// (docs/spec/94-assembler.md §9, "The verified profile"): every body
	// the program reaches is lowered natively and its verdict is proven;
	// a witnessed or trusted body, or one left to the C backend, refuses
	// the build, naming the reason. Implies NativeBodies.
	VerifiedProfile bool
	// OptReport prints the native lane's optimization report — what the
	// candidate search tried, kept, and set aside for each body, with the
	// facts that licensed it (opt.Report; docs/notes/optimizer-search-2026-09.md
	// §9) — to standard error. OAK_OPT_REPORT=1 does the same.
	OptReport bool
	// EntryReachable marks an executable build: the native backend lowers
	// and verifies only the bodies `main` (or a kernel) reaches
	// (nativegen.CallGraph.EntryReachable). The rest stay in the program,
	// so the C backend still emits them, and the Oak linker, which encodes
	// only lowered bodies, refuses an undefined symbol should a lowered body
	// name one. Off for a library, an object, or a test, whose exported or
	// named functions are entry points too. Without it an executable that
	// imports the standard library lowered and verified every library body
	// (726 for examples/stdlib_ring.oak, minutes and gigabytes of verifier
	// work for code no path executes), and the verified profile refused a
	// program for a library body it never calls.
	EntryReachable bool
}

// Compilation is the public, Roslyn-style compiler value. With* methods return
// modified copies so callers can cheaply derive configurations without hidden
// mutation between compiler phases.
type Compilation struct {
	wasmExports        []string
	source             SourceText
	options            Options
	resourceProtocols  []typechecker.ResourceProtocolDeclaration
	simulation         bool
	simulationBindings []SimulationBinding
	// Package build (compiler/modules.go): when packageDir is set, the
	// compilation loads the package directory and everything it imports
	// instead of the single source.
	packageDir   string
	includeTests bool
	moduleCache  string
	// buildSnapshot belongs to one emission or BuildInputs call.
	buildSnapshot *buildSourceSnapshot
	sessionFiles  map[string]string
	// rootFile is the file of a root package that is one file given alone
	// (WithFile, compiler/modules.go), as the command named it.
	rootFile string
	// replaces overlays `replace` directives on the root manifest in memory
	// (oak mod try, docs/spec/82-package-semver.md section 8).
	replaces map[string]string
	// overlay maps absolute file paths to in-memory contents that stand in
	// for the file on disk (the language server's open documents,
	// docs/spec/115-tooling.md section 4). Nothing is written.
	overlay map[string]string
	// diagnosticSink observes every diagnostic a stage gate sees, rejecting
	// or not — how a driver surfaces informational findings such as the
	// assembler's verification verdicts (docs/spec/94-assembler.md §8).
	diagnosticSink func(*diagnostic.Diagnostic)
	// inputObserver is told each file of the disk the compilation reads
	// while it loads its program (WithInputObserver).
	inputObserver func(InputKind, string)
	// syntaxRewrites run on the parsed tree before checking, in order: how
	// a driver adds declarations the program did not write, such as the
	// prover's protocol obligations (docs/spec/125-verification.md §2a).
	syntaxRewrites []func(*SyntaxTree) error
	// entry is the entry code a stage or a driver says the output carries
	// (compiler/entry_point.go, docs/spec/90-backend.md §3a).
	entry entryCode
	// topLevelStatements admits statements at the top level of the source,
	// which a file may not hold (compiler/top_level.go).
	topLevelStatements bool
	// sessionValue is where a session wrote the binding it wraps an
	// expression in (compiler/session_value.go).
	sessionValue *sessionValue
	// importsBeforeUse waives the unused-import rule for a session's own
	// sources, and joinedFiles the import placement rule for a source that
	// is several files joined (compiler/import_rules.go).
	importsBeforeUse bool
	joinedFiles      bool
	// generatedSource says the single source is a file oak itself wrote,
	// whose identifiers may contain the reserved sequence
	// (compiler/reserved_names.go).
	generatedSource bool
	// unrepairedNames names the passes a test runs without their repair
	// (compiler/moved_names.go). Never set by a command.
	unrepairedNames map[string]bool
	// rewritesUnheld runs the rewrites after the check without their rule
	// (compiler/rewritten_types.go), so that a test can show what the
	// check of the rewritten program then finds. Never set by a command.
	rewritesUnheld bool
	// checkedAgain makes a build check the program again, as it does
	// after a rewrite, whether or not a rule rewrote anything, and is
	// handed the tree and the two checkers once the second has accepted
	// its copy. A test holds every program it has to that check with it
	// (compiler/checked_again_test.go). Never set by a command.
	checkedAgain func(program *ast.Program, first, second *typechecker.TypeChecker)
	// codegenChecks holds the program to what the code generator lowers
	// (compiler/match_lowering.go, compiler/value_types.go,
	// docs/spec/90-backend.md §5a): set by Lower, and by WithCodegenChecks
	// for a check that generates nothing.
	codegenChecks bool
	// checkerObserver is handed each type checker the check stage makes,
	// before it checks anything. A rejection returns diagnostics and no
	// checker, so this is how a test reads what the checker recorded for a
	// program that was rejected (compiler/diagnostic_hygiene_test.go). No
	// command sets it.
	checkerObserver func(*typechecker.TypeChecker)
	// typedObserver is handed the tree every stage after the type checker
	// reads, once the checker has accepted it and before the first of them
	// runs. A test changes the tree there to learn what those stages read
	// of it (compiler/templates_of_bodies_test.go). No command sets it.
	typedObserver func(*ast.Program, *typechecker.TypeChecker)
	// names finishes the diagnostics of the check that is running: how each
	// names an instance of a generic declaration and where it places a
	// cause in the spliced library (compiler/diagnostic_names.go). A check
	// sets it for itself; gate applies it.
	names *diagnosticNames
}

// WithSyntaxRewrite returns a compilation that applies rewrite to the
// parsed tree before checking it, after any rewrite added earlier.
func (comp Compilation) WithSyntaxRewrite(rewrite func(*SyntaxTree) error) Compilation {
	comp.syntaxRewrites = append(append([]func(*SyntaxTree) error(nil), comp.syntaxRewrites...), rewrite)
	return comp
}

// WithEntryFunction selects a zero-argument i32 function as the process entry.
// An empty name keeps the conventional main entry and library behavior.
func (comp Compilation) WithEntryFunction(name string) Compilation {
	comp.options.EntryFunction = name
	return comp
}

// WithDiagnosticSink returns a compilation that reports every diagnostic
// (including informational ones that never reject) to sink.
func (comp Compilation) WithDiagnosticSink(sink func(*diagnostic.Diagnostic)) Compilation {
	comp.diagnosticSink = sink
	return comp
}

// InputKind says what a file a compilation read from the disk is to it
// (WithInputObserver).
type InputKind int

const (
	// InputSource is a source file or an assembler unit of a package the
	// program is made of.
	InputSource InputKind = iota
	// InputManifest is an oak.mod the loader consulted.
	InputManifest
	// InputLinked is an object or an archive that a `link` line of a
	// manifest names (docs/spec/83-modules.md section 4.6). The loader does
	// not read it: the C compiler links it.
	InputLinked
)

// WithInputObserver returns a compilation that tells observe the absolute
// path of every file it reads from the disk while it loads its program,
// when it reads it: the sources and the assembler units of its packages
// and the manifests it consults (ModuleInfo.SourceFiles), and, once the
// packages are loaded, the objects and archives its manifests link. A
// compilation of one text (WithSource) loads nothing and tells nothing;
// whoever read that text knows its file.
//
// A command that writes files asks what it read this way, and not by
// loading the program once more (BuildInputs): it holds the paths it is
// about to write to the files it read (docs/spec/115-tooling.md section
// 1b), and a second load would be work the first already did.
func (comp Compilation) WithInputObserver(observe func(kind InputKind, path string)) Compilation {
	comp.inputObserver = observe
	return comp
}

// LinkInputs resolves the native inputs the build's manifests declare
// (`link`, `framework`; docs/spec/83-modules.md section 4.6) by running the
// module loader. A single-source compilation has none. Callers that compile
// the emitted C pass every object and framework to the C compiler and fold
// the objects' contents into their build identity.
func (comp Compilation) LinkInputs() ([]LinkInput, error) {
	tree, err := comp.Parse().Get()
	if err != nil {
		return nil, err
	}
	if tree.Modules == nil {
		return nil, nil
	}
	return tree.Modules.Links, nil
}

// BuildInputs resolves the compilation's native link inputs together with
// every source file, manifest, package directory, and module-cache entry
// consulted while loading it.
func (comp Compilation) BuildInputs() (BuildInputs, error) {
	comp.buildSnapshot = newBuildSourceSnapshot()
	return comp.Parse().Map(comp.inputsForTree).Get()
}

func (comp Compilation) inputsForTree(tree *SyntaxTree) BuildInputs {
	var out BuildInputs
	if m := tree.Modules; m != nil {
		out = BuildInputs{
			Files:         m.SourceFiles,
			Dirs:          m.SourceDirs,
			AbsentFiles:   m.AbsentFiles,
			NoSourceDirs:  m.NoSourceDirs,
			CachedModules: m.CachedModules,
			Links:         m.Links,
			RootPackage:   m.RootPackage,
			RootModule:    m.RootModule,
		}
	} else {
		for _, input := range append([]SourceText{comp.source}, comp.options.AsmUnits...) {
			if input.Path == "" {
				continue
			}
			if abs, err := filepath.Abs(input.Path); err == nil {
				out.Files = append(out.Files, abs)
				comp.buildSnapshot.record(abs, input.Text)
			}
		}
		sort.Strings(out.Files)
	}
	if !comp.buildSnapshot.changed {
		out.FileDigests = comp.buildSnapshot.files
		out.DirFiles = comp.buildSnapshot.dirs
	}
	return out
}

// SyntaxTree is a parsed Oak source file.
type SyntaxTree struct {
	// EntryFunction is the explicitly selected process entry. Rewrites that append
	// a driver set it without changing any Oak binding in the source program.
	EntryFunction string
	Source        SourceText
	File          *source.File
	Root          *ast.Program
	// Modules carries the elaborator's facts for a package build; nil for a
	// single-source compilation.
	Modules *ModuleInfo
	// Prelude records which standard library prelude was spliced: "full"
	// (import(std)), "core" (library packages imported), or "".
	Prelude string
	// Protocols keeps the protocol declarations the lowering replaced by
	// their projections, so a later phase (the prover's liveness check)
	// can still read the declaration.
	Protocols []*ast.ProtocolDeclaration
	// CodecLayouts are the fixed layouts the binary codec derived for this
	// program (docs/spec/71-codecs.md section 22): reported as information
	// (OAK-C0101) so a header's exact bytes are visible without reading
	// the emitted C.
	CodecLayouts []CodecLayout

	// Keep semantic diagnostics from source inspection separate from parse errors.
	returnSourceDiagnostics []*diagnostic.Diagnostic

	// library is the bootstrap library text spliced into Root, when one
	// was (compiler/stdlib.go): it says which library file a line of that
	// text came from.
	library *stdlib.Splice
	// flatLibraryDeclarations are the package-scope names the spliced
	// bootstrap library declared, before any check specialized or rewrote
	// them (compiler/stdlib.go). Such a declaration is unchanged between the
	// check that accepted the program and the post-specialization validation
	// check, so canonicalizing it can only force that check.
	flatLibraryDeclarations map[string]bool
}

func (tree *SyntaxTree) entryName() string {
	if tree.EntryFunction != "" {
		return tree.EntryFunction
	}
	return "main"
}

// AppendEntry adds a generated driver and selects its entry name. Its tokens
// occupy a different semantic context from the source file, including when
// the generated driver's arithmetic and calls share its line and column.
func (tree *SyntaxTree) AppendEntry(name string, generated *ast.Program) {
	stampSemanticContext(reflect.ValueOf(generated), "<generated-entry>#"+name)
	tree.Root.Statements = append(tree.Root.Statements, generated.Statements...)
	tree.EntryFunction = name
}

// SemanticModel owns type information for a syntax tree.
type SemanticModel struct {
	Tree *SyntaxTree
	// PublicRoot preserves the package's source declarations before stdlib
	// loading and generic/row specialization rewrite the executable tree.
	// Tooling that describes the package API must project from this surface,
	// never from compiler-generated declarations.
	PublicRoot  *ast.Program
	TypeChecker *typechecker.TypeChecker
	// Diagnostics are every diagnostic the phases recorded, warnings
	// included, whether or not the profile rejected them: the recorded
	// assumptions and undischarged checks a proof-aware tool can surface.
	Diagnostics []*diagnostic.Diagnostic
	// AsmFunctions are the checked asm-unit functions the backend emits as
	// top-level assembly blocks.
	AsmFunctions []*asm.Function
	// NativeData are the constant tables the native bodies read through
	// their data symbols (docs/spec/94-assembler.md §9); the companion
	// object and the executable carry them in their read-only data.
	NativeData []asm.DataSymbol
	// NativeVerdicts are the verifier's verdicts for the natively lowered
	// bodies and explicit target-lane asm units, by Oak name. NativeFallbacks
	// names each body the native backend left to C with the reason. The
	// verified profile reads both (verifiedProfile).
	NativeVerdicts  map[string]asm.Verdict
	NativeFallbacks map[string]string
	// NativeElidedBounds holds, by Oak function name, one proof obligation
	// per elided element bounds check; NativeElidedGuards is the independent
	// count the verified profile reconciles them against. An empty set is
	// valid; an elision without a complete, matching obligation is not
	// (docs/spec/94-assembler.md §9 "Check elision").
	NativeElidedBounds map[string][]asm.ElidedBoundsClaim
	NativeElidedGuards map[string]int
	// NativeBoundsElisionsAccounted records whether each native lowering
	// accounted for every bounds check it could have elided. The verified
	// profile requires it for every native function, including functions
	// with no elisions at all.
	NativeBoundsElisionsAccounted map[string]bool
	// NativeUnreachable names the bodies an executable build did not lower
	// because its entry point does not reach them (Options.EntryReachable):
	// the C backend still emits them, the Oak linker's image holds none of
	// them, and neither the verified profile nor allNative counts them.
	NativeUnreachable map[string]bool
	// Optimizations records passed, missed, and analyzed candidates with their
	// checked basis. It is output-only: no remark can authorize a transform.
	Optimizations OptimizationReport
	// TailGroups are the tail cycles of two or more functions that the
	// discipline analysis accepted without a record, because the C backend
	// merges each into one engine (discipline.Result.TrampolineGroups). The
	// backend is given these and merges exactly these, so the analysis that
	// decides what is recorded also decides what is lowered
	// (docs/spec/85-discipline.md section 2).
	TailGroups [][]string
}

// ElidedBoundsManifestVersion identifies the JSON manifest shape.
const ElidedBoundsManifestVersion = 1

// ElidedBoundsManifest is the deterministic, JSON-exportable record of the
// proof obligations behind elided native bounds checks. Claims are sorted by
// function and source so repeated builds produce byte-identical output.
type ElidedBoundsManifest struct {
	Version int                     `json:"version"`
	Claims  []asm.ElidedBoundsClaim `json:"claims"`
}

// NewElidedBoundsManifest sorts claims into the manifest's stable order.
func NewElidedBoundsManifest(claims []asm.ElidedBoundsClaim) ElidedBoundsManifest {
	sorted := append([]asm.ElidedBoundsClaim{}, claims...)
	sort.SliceStable(sorted, func(i, j int) bool {
		a, b := sorted[i], sorted[j]
		switch {
		case a.Function != b.Function:
			return a.Function < b.Function
		case a.Source != b.Source:
			return a.Source < b.Source
		case a.Token != b.Token:
			return a.Token < b.Token
		case a.FactKind != b.FactKind:
			return a.FactKind < b.FactKind
		case a.ProofID != b.ProofID:
			return a.ProofID < b.ProofID
		case a.Proposition != b.Proposition:
			return a.Proposition < b.Proposition
		case a.Container != b.Container:
			return a.Container < b.Container
		case a.Extent != b.Extent:
			return a.Extent < b.Extent
		case a.Scope != b.Scope:
			return a.Scope < b.Scope
		case a.Provenance != b.Provenance:
			return a.Provenance < b.Provenance
		case a.Witness != b.Witness:
			return a.Witness < b.Witness
		default:
			return !a.Missing && b.Missing
		}
	})
	return ElidedBoundsManifest{Version: ElidedBoundsManifestVersion, Claims: sorted}
}

// JSON renders the manifest in its stable form.
func (m ElidedBoundsManifest) JSON() ([]byte, error) { return json.Marshal(m) }

// ElidedBoundsManifest collects every native lowering's obligations.
func (m *SemanticModel) ElidedBoundsManifest() ElidedBoundsManifest {
	if m == nil {
		return NewElidedBoundsManifest(nil)
	}
	var claims []asm.ElidedBoundsClaim
	for _, fnClaims := range m.NativeElidedBounds {
		claims = append(claims, fnClaims...)
	}
	return NewElidedBoundsManifest(claims)
}

// ElidedBoundsManifestJSON renders the manifest as JSON.
func (m *SemanticModel) ElidedBoundsManifestJSON() ([]byte, error) {
	return m.ElidedBoundsManifest().JSON()
}

// LoweredProgram is the executable-oriented AST plus its semantic model.
type LoweredProgram struct {
	Model *SemanticModel
	Root  *ast.Program
}

// New returns a compilation targeting the host platform's data model
// (LP64: 32-bit int, 64-bit pointer on 64-bit hosts; ILP32 on 32-bit;
// docs/spec/90-backend.md §2a).
func New() Compilation {
	host := target.Host()
	intBits, ptrBits := host.DataModel()
	return Compilation{
		source: SourceText{
			Path: "main.oak",
		},
		options: Options{
			PackageName: "main",
			IntSize:     intBits,
			PtrSize:     ptrBits,
			Target:      host,
		},
	}
}

// WithCPU returns a compilation for the named processor (`--cpu`).
func (comp Compilation) WithCPU(cpu string) Compilation {
	comp.options.CPU = cpu
	return comp
}

// WithLockedAtomicsAccepted returns a compilation whose C build defines
// OAK_ATOMIC_ACCEPT_LOCKED (Options.LockedAtomicsAccepted).
func (comp Compilation) WithLockedAtomicsAccepted(accepted bool) Compilation {
	comp.options.LockedAtomicsAccepted = accepted
	return comp
}

// checkAtomicAdmission is the located form of the generated C's lock-free
// assertion for the case Oak can decide: a RISC-V processor without the A
// extension (atomic_extension.go).
func (comp Compilation) checkAtomicAdmission(generator *codegen.CodeGenerator, sourcePath string) error {
	accepted := comp.options.LockedAtomicsAccepted && comp.options.Profile != "strict"
	return checkAtomicExtension(generator.AtomicCells(), sourcePath, comp.options.Target, comp.options.CPU, accepted)
}

// WithSource returns a compilation using path/text as its source.
func (comp Compilation) WithSource(path, text string) Compilation {
	comp.source = SourceText{Path: path, Text: text}
	return comp
}

// WithAsmUnit adds one `.oakasm` translation unit (docs/spec/94-assembler.md):
// its functions provide the bodies of the source's definition-less
// declarations with identical signatures.
func (comp Compilation) WithAsmUnit(path, text string) Compilation {
	comp.options.AsmUnits = append(append([]SourceText(nil), comp.options.AsmUnits...), SourceText{Path: path, Text: text})
	return comp
}

// WithLineDirectives returns a compilation whose generated C carries #line
// directives mapping functions and statements to their Oak source lines.
func (comp Compilation) WithLineDirectives() Compilation {
	comp.options.LineDirectives = true
	return comp
}

// WithDebugInfo returns a compilation whose generated C carries #line
// directives with absolute file paths, from which a C compiler run with -g
// writes DWARF line tables that name the Oak sources.
func (comp Compilation) WithDebugInfo() Compilation {
	comp.options.LineDirectives = true
	comp.options.DebugInfo = true
	return comp
}

// WithElisionAudit returns a compilation that keeps every element check
// the checker proved unnecessary (`--sanitize=elision`): a check that
// fails where a plain build elided it shows an unsound proof.
func (comp Compilation) WithElisionAudit() Compilation {
	comp.options.ElisionAudit = true
	return comp
}

// WithNativeAsm encodes asm units with the Oak assembler into a companion
// object (docs/spec/94-assembler.md §9); the emitted C keeps only their
// prototypes. Link the object of EmitAsmObject with the compiled C.
func (comp Compilation) WithNativeAsm() Compilation {
	comp.options.NativeAsm = true
	return comp
}

// WithTarget returns a compilation for the given platform
// (docs/spec/90-backend.md §2a).
func (comp Compilation) WithTarget(t target.Target) Compilation {
	comp.options.Target = t
	// The target's C data model decides the machine-sized Oak types
	// (int, uint, ptr, uptr): ILP32 on the 32-bit microcontroller
	// architectures, LP64 everywhere else.
	intBits, ptrBits := t.DataModel()
	comp.options.IntSize, comp.options.PtrSize = intBits, ptrBits
	return comp
}

// Target is the platform the compilation builds for.
func (comp Compilation) Target() target.Target { return comp.options.Target }

// WithNativeBodies lowers ordinary Oak functions through the native backend
// (nativegen) where its subset reaches, realizing them like asm units.
func (comp Compilation) WithNativeBodies() Compilation {
	comp.options.NativeBodies = true
	return comp
}

// WithEntryReachable returns a compilation built as an executable: native
// lowering and verification cover only the bodies its entry point reaches
// (Options.EntryReachable).
func (comp Compilation) WithEntryReachable() Compilation {
	comp.options.EntryReachable = true
	return comp
}

// WithVerifyFresh returns a compilation that verifies every native body
// anew, ignoring the cached verdicts and replacing them.
func (comp Compilation) WithVerifyFresh() Compilation {
	comp.options.VerifyFresh = true
	return comp
}

// WithOptReport returns a compilation that prints the native lane's
// optimization report (Options.OptReport).
func (comp Compilation) WithOptReport() Compilation {
	comp.options.OptReport = true
	return comp
}

// WithVerifiedProfile returns a compilation held to the verified native
// profile (Options.VerifiedProfile): only proven bodies link.
func (comp Compilation) WithVerifiedProfile() Compilation {
	comp.options.VerifiedProfile = true
	comp.options.NativeBodies = true
	return comp
}

// WithPackageName returns a compilation configured for packageName.
func (comp Compilation) WithPackageName(packageName string) Compilation {
	comp.options.PackageName = packageName
	return comp
}

// WithPlatformSizes returns a compilation whose machine-sized integer and
// pointer widths are the given ones instead of its target's: the REPL's
// `:intsize` and `:ptrsize`. Nothing that is built, proved, or documented
// calls it, since those widths are the target's (WithTarget); a later
// WithTarget replaces them. The type checker remains the authority for
// validating supported widths.
func (comp Compilation) WithPlatformSizes(intSize, ptrSize int) Compilation {
	comp.options.IntSize = intSize
	comp.options.PtrSize = ptrSize
	return comp
}

// WithProfile returns a compilation using the given discipline profile
// ("default" or "strict", docs/spec/85-discipline.md section 1).
func (comp Compilation) WithProfile(profile string) Compilation {
	comp.options.Profile = profile
	return comp
}

// WithLeanFloats selects the extraction's rendering of f32 arithmetic:
// "bits" for Oak.FloatOps' bit-level operations (docs/spec/95-extraction.md
// section 3), "" for Lean's operators.
func (comp Compilation) WithLeanFloats(mode string) Compilation {
	comp.options.LeanFloats = mode
	return comp
}

// WithResourceProtocols configures syntax-independent resource semantics for
// the ordinary Check pipeline. These declarations are resolved against Oak's
// checked type/callable environment; this API intentionally freezes no source
// spelling for resource protocols, consumption, or fresh authority.
func (comp Compilation) WithResourceProtocols(declarations []typechecker.ResourceProtocolDeclaration) Compilation {
	comp.resourceProtocols = cloneResourceProtocolDeclarations(declarations)
	return comp
}

// Options returns the effective compilation options.
func (comp Compilation) Options() Options {
	return comp.options
}

// Source returns the effective source.
func (comp Compilation) Source() SourceText {
	return comp.source
}

// Parse produces the syntax tree through the canonical front-end pipeline.
// Explicit braces pass through layout unchanged; indentation-delimited bodies
// become synthetic braces before the parser sees them. Both surface styles
// therefore share one parser and one AST semantics.
func (comp Compilation) Parse() Stage[*SyntaxTree] {
	if comp.packageDir != "" {
		return Value(comp.packageDir).Then(func(string) (*SyntaxTree, error) {
			ice.Enter(ice.ModuleLoad)
			return comp.parsePackageBuild()
		})
	}
	return Value(comp.source).Then(func(text SourceText) (*SyntaxTree, error) {
		ice.Enter(ice.Parse)
		// Source-decoder validation (docs/spec/70-strings.md section 8,
		// Oak.Utf8Validity): string literals inherit their validity from the
		// whole file being valid UTF-8, so invalid bytes are rejected at
		// ingestion instead of flowing byte-exact into `string` values and
		// generated C.
		if offset, ok := source.ValidateUTF8(text.Text); !ok {
			return nil, sourceEncodingError(text, offset)
		}
		file := text.File(1)
		tokens := layout.New(scanner.NewFile(file))
		p := parser.New(tokens)
		// The identifiers the file spells are read before a return is
		// lowered, as the loader reads a package's (parseSource): check
		// holds a bare source to the reserved spellings
		// (compiler/reserved_names.go).
		root, original := parseWithSourceNameChecks(p, text.Text, text.Path, !comp.generatedSource)
		if !comp.topLevelStatements {
			p.RejectTopLevelStatements(root)
		}
		if errors := syntaxErrors(p, text.Path); len(errors) != 0 {
			return nil, &DiagnosticError{Phase: syntaxPhase, Diagnostics: errors}
		}
		return &SyntaxTree{Source: text, File: file, Root: root, returnSourceDiagnostics: original}, nil
	})
}

// SyntaxTree is the Roslyn-style spelling for Parse.
func (comp Compilation) SyntaxTree() Stage[*SyntaxTree] {
	return comp.Parse()
}

// Check parses and semantically checks the source: type checking, borrow
// checking (memory safety), configured resource-authority checking, and
// discipline analysis (bounded execution) all gate compilation. Resource
// semantics enter through syntax-independent resolved declarations rather than
// a source spelling. Error-severity diagnostics always reject; in the strict
// profile, warnings (recorded unsafe assumptions, tail-recursion obligations,
// unnecessary-code warnings) reject too (85-discipline §7).
func (comp Compilation) Check() Stage[*SemanticModel] {
	return comp.check(comp.resourceProtocols)
}

func (comp Compilation) check(resourceProtocols []typechecker.ResourceProtocolDeclaration) Stage[*SemanticModel] {
	return comp.Parse().Then(func(tree *SyntaxTree) (model *SemanticModel, err error) {
		// Every diagnostic of this check is finished in one place
		// (compiler/diagnostic_names.go): at each gate, and here for
		// whatever the check returns by another way.
		comp := comp
		comp.names = &diagnosticNames{}
		defer func() { comp.names.finishResult(model, err) }()
		ice.Enter(ice.Elaborate)
		tree.EntryFunction = comp.options.EntryFunction
		if tree.Modules == nil {
			// A bare source has no loader (WithSource): the files `oak test`
			// joins, a text a tool compiles. It is one package of one text,
			// which loads no other: an import by path and a nested module
			// are refused where they stand (bareSourceDiagnostics). Its
			// declarations are one package's (docs/spec/83-modules.md
			// section 2), and a package declares a name once: the loader's
			// rule for the files of a directory, asked here of the one text
			// (compiler/redeclaration.go). A file given alone is not such a
			// source: it is loaded as its directory is (WithFile), and the
			// loader holds it to these rules and to the ones that have no
			// copy here. The source is also
			// held to the place of its imports as each file of a package is
			// (section 3.2, compiler/import_rules.go), and to the reserved
			// spellings: no identifier of the source contains `__` or ends
			// in a native ABI suffix (section 7, compiler/reserved_names.go).
			// The rules are read off the file as written, before a driver's
			// rewrites add to it: the names a rewrite generates are the
			// compiler's to spell.
			issues := bareSourceDiagnostics(tree.Root, tree.Source.Path, !comp.joinedFiles)
			issues = append(issues, redeclarationDiagnostics(tree.Root, tree.Source.Path)...)
			if !comp.joinedFiles {
				issues = append(issues, lateImportDiagnostics(tree.Root, tree.Source.Path)...)
			}
			issues = append(issues, comp.reservedNames(tree)...)
			if err := comp.gate("modules", issues, nil); err != nil {
				return nil, err
			}
		}
		for _, rewrite := range comp.syntaxRewrites {
			if err := rewrite(tree); err != nil {
				return nil, err
			}
		}
		issues := tree.returnSourceDiagnostics
		if len(issues) == 0 {
			issues = reservedIdentifierDiagnostics(tree.Root, "", false)
		}
		if err := comp.gate("source", issues, tree.Modules); err != nil {
			return nil, err
		}
		if tree.Modules == nil {
			// A bare source is the root package: its functions spelled like
			// a builtin take their internal names before any stage reads
			// the tree (compiler/builtin_shadow.go). The module loader does
			// the same for the root of a package build.
			if err := comp.gate("typecheck", shadowBuiltinFunctions(tree.Root), nil); err != nil {
				return nil, err
			}
		}
		publicSource := tree.Root
		if tree.Modules != nil && tree.Modules.Public != nil {
			publicSource = tree.Modules.Public
		}
		publicRoot, ok := cloneSyntax(reflect.ValueOf(publicSource)).Interface().(*ast.Program)
		if !ok || publicRoot == nil {
			return nil, fmt.Errorf("compiler: cannot preserve public syntax surface")
		}
		if err := loadStandardLibrary(tree); err != nil {
			return nil, err
		}
		comp.names.library = tree.library
		// Effect names are resolved on the program as written, where a
		// generic function still carries its clauses whether or not it is
		// instantiated (compiler/effect_names.go). They are reported with
		// the other effect diagnostics, after typing.
		effectNameDiagnostics, effectRows := readEffectNames(tree.Root)
		// Protocol declarations (compiler/protocols.go) project into the
		// types and functions the rest of the pipeline sees, and into the
		// resource facts checked after typing.
		protocolFacts, err := lowerProtocols(tree)
		if err != nil {
			return nil, err
		}
		// An explicit invariant's parameter order is not part of its
		// meaning: put every one in the protocol's canonical (state, data)
		// order before the prover or a tool reads it.
		NormalizeInvariantParameters(tree.Root, Protocols(tree))
		// Literals declarations (compiler/literals.go) project into the
		// scanner's tables and functions over the standard library kernel.
		if err := lowerLiterals(tree); err != nil {
			return nil, err
		}
		// Concurrent tests (compiler/concurrent.go) become one function per
		// setup, thread and check block.
		lowerConcurrent(tree)
		// Declared layout claims (compiler/layout_claims.go): a record that
		// says struct(no_padding) is measured now, so the diagnostic names
		// the padded field instead of the backend failing closed.
		if err := checkLayoutClaims(tree, comp.options); err != nil {
			return nil, err
		}
		if len(protocolFacts) != 0 {
			resourceProtocols = append(cloneResourceProtocolDeclarations(resourceProtocols), protocolFacts...)
		}
		// Type-qualified variant construction (compiler/variants.go) and
		// derived declarations (compiler/derive.go) are resolved once the
		// whole program, imports included, is in one tree.
		if err := lowerDerived(tree, comp); err != nil {
			return nil, err
		}
		if err := lowerLibrarySugar(tree); err != nil {
			return nil, err
		}
		// A qualified import binds only its alias (docs/spec/83-modules.md
		// section 3.2): a type position naming an imported package's type
		// without the qualifier names nothing (compiler/unqualified.go).
		if err := comp.gate("modules", unqualifiedTypeDiagnostics(tree), tree.Modules); err != nil {
			return nil, err
		}
		if err := lowerQualifiedVariants(tree.Root); err != nil {
			return nil, err
		}
		// The propagation form (compiler/try.go): `x: T = try e` becomes
		// the match the library writes by hand, so the checker, the borrow
		// checker, both backends, and the interpreter see one form.
		if err := lowerTry(tree.Root); err != nil {
			return nil, err
		}
		// A pass that writes a name or moves syntax that holds one says
		// what the name must mean where it lands, and the compilation holds
		// the tree every lane shares to it (compiler/moved_names.go). The
		// record is kept by a compilation held to what the code generator
		// lowers, and by no other.
		var moved *movedNames
		if comp.codegenChecks {
			moved = newMovedNames()
			moved.unrepaired = comp.unrepairedNames
		}
		// Capturing literals in the one justified shape are specialized
		// away before checking (compiler/closures.go); every other capture
		// reaches the checker and its OAK-T0401.
		specializeCapturingLiterals(tree.Root, moved)
		// What that pass wrote is held to what it meant before the inliner
		// can consume a call it misdirected (compiler/moved_names.go).
		checkMovedNames(moved.touchedFunctions(), moved)
		// A binder spelled like a function an operator is bound to is out
		// of the operator's way before anything is typed
		// (compiler/operators.go), where the literals now stand.
		unhideOperatorFunctions(tree.Root, moved)
		if comp.simulation {
			if err := checkSimulation(tree.Root, comp.simulationBindings); err != nil {
				return nil, err
			}
		}
		// Asm units pair with definition-less declarations and pass the
		// assembler's seam checker before type checking sees the program
		// (docs/spec/94-assembler.md).
		stitcher := comp
		if tree.Modules != nil && len(tree.Modules.AsmUnits) > 0 {
			// Imported library packages contribute their embedded units.
			stitcher.options.AsmUnits = append(append([]SourceText(nil), comp.options.AsmUnits...), tree.Modules.AsmUnits...)
		}
		asmFunctions, asmVerdicts, asmDiagnostics := stitcher.stitchAsmUnits(tree.Root)
		var native nativeLowering
		if err := comp.gate("asm", asmDiagnostics, tree.Modules); err != nil {
			return nil, err
		}
		// The names the program spells are read before a checker puts the
		// symbol of an instance into the tree.
		comp.names.written = writtenNames(tree.Root)
		comp.names.generated = generatedNames(tree.Root)
		// lawGate is false while the compiler establishes the declared laws on a
		// checked copy of the program, and true for every check whose output a
		// backend may consume (docs/spec/10-syntax.md section 14a).
		lawGate := false
		var lawVerdicts map[typechecker.LawKey]typechecker.LawVerdict
		newTypeChecker := func() *typechecker.TypeChecker {
			tc := typechecker.NewWithPlatformSizes(object.NewEnvironment(), comp.options.IntSize, comp.options.PtrSize)
			comp.names.observe(tc)
			if tree.Modules != nil {
				tc.SetModuleContext(tree.Modules.OpaqueTypes, tree.Modules.Packages)
				tc.SetPackageExports(tree.Modules.Exports)
				tc.SetPackageRenames(tree.Modules.Renames, tree.Modules.RootPackage)
				tc.SetSealedOpaque(tree.Modules.SealedOpaque)
				tc.SetAbstractTypes(tree.Modules.Abstract)
			}
			// The spliced bootstrap library is stamped `std` (compiler/stdlib.go)
			// and is a package of its own for scoping purposes.
			tc.AddPackagePaths("std")
			// A protocol's states and facts may index a type as phantom
			// markers (typechecker/unknown_types.go).
			tc.DeclareTypeMarkers(protocolMarkerNames(Protocols(tree)))
			tc.SetElisionAudit(comp.options.ElisionAudit)
			tc.SetLawGate(lawGate, comp.options.VerifiedProfile, lawVerdicts)
			if comp.checkerObserver != nil {
				comp.checkerObserver(tc)
			}
			// The compiled lanes' restrictions on value types apply to a
			// compilation held to what the code generator lowers, and to no
			// other (compiler/value_types.go).
			comp.holdToCompiledLanes(tc)
			return tc
		}
		checkTypes := func(tc *typechecker.TypeChecker, program *ast.Program) {
			tc.CheckProgram(program)
			if tree.Modules != nil {
				// Sealed-import member types (docs/spec/83-modules.md section 6.3).
				tc.CheckSignatureObligations(tree.Modules.Obligations)
				tc.CheckParameterObligations(tree.Modules.Parameters)
			}
		}
		// `order bounded` is the one consumer of a declared law. Establish
		// the laws before the check whose tree a backend reads; a program
		// with no bounded block needs no proof pass.
		if treeHasBoundedOrder(tree.Root) {
			lawVerdicts = comp.verifyLawVerdicts(tree, newTypeChecker, checkTypes)
			lawGate = true
		}
		// Inline a leaf only across a checked source call, after asm stitching.
		// Keep the pre-specialization syntax so caller facts can still reach
		// the unmodified helper body during checked optimization.
		var optimizations OptimizationReport
		var sourceCheck inlineSourceCheck
		if comp.options.InlineHelpers {
			ice.Enter(ice.Inline)
			optimizations, sourceCheck, err = comp.inlineCheckedCalls(tree, newTypeChecker, checkTypes, moved)
			if err != nil {
				return nil, comp.entryPointFirst(err, tree, publicRoot)
			}
		}
		ice.Enter(ice.TypeCheck)
		var tc *typechecker.TypeChecker
		var typeDiagnostics []*diagnostic.Diagnostic
		if sourceCheck.unchanged != nil {
			tree.Root, tc = sourceCheck.unchanged.Tree.Root, sourceCheck.unchanged.TypeChecker
			// The tree the lanes read is the copy the source check typed.
			moved.follow(sourceCheck.copyOf)
		} else {
			tc = newTypeChecker()
			watchInlineSeams(tc, sourceCheck.seams)
			checkTypes(tc, tree.Root)
			// An unbound name that an imported package exports is restated with
			// the qualified spelling (OAK-M0117, compiler/unqualified.go).
			explainUnqualifiedNames(tree, tc.Diagnostics())
			comp.names.finish(tc.Diagnostics())
			// After a check of the program as written, this one is read
			// for its errors alone: what else it says is said of the
			// expansion (compiler/inline_validation.go, ofSecondCheck).
			typeDiagnostics = sourceCheck.ofSecondCheck(tc.Diagnostics())
			// An error that only the expanded program has is the
			// compiler's (compiler/inline_validation.go).
			sourceCheck.refuseExpansion("the type checker", typeDiagnostics)
			if err := comp.gateTypes(tc, typeDiagnostics, tree.Modules); err != nil {
				// A variable of type `()` named main is the entry point's
				// to report (compiler/entry_point.go).
				return nil, comp.entryPointFirst(err, tree, publicRoot)
			}
			// The expanded program is typed: every inlined call still has
			// its two typed boundaries, or the compiler stops here
			// (compiler/inline_validation.go).
			checkInlineSeams(tc, sourceCheck.seams)
		}
		if comp.typedObserver != nil {
			comp.typedObserver(tree.Root, tc)
		}
		// A build that links an executable needs an entry point its entry
		// code can serve; reported here, before any backend runs
		// (compiler/entry_point.go, docs/spec/90-backend.md §3a).
		if err := comp.checkEntryPoint(tree, publicRoot, tc); err != nil {
			return nil, err
		}
		// Generic specialization happens during the first checked pass. Cheap
		// canonicalization can now use concrete bodies and authoritative Bool
		// resolutions without multiplying generic IR. A fresh checker validates
		// the rewritten monomorphic tree. The specializing checker remains the
		// semantic-fact authority: only it carries template-to-specialization
		// ownership/resource provenance, and every canonical replacement reuses
		// one of the expression nodes it already typed.
		if comp.options.InlineHelpers {
			ice.Enter(ice.Optimize)
			post, rewritten := optimizeAfterSpecialization(tree.Root, tc, comp.rewritesUnheld, tree.unchangedFlatLibraryDeclaration)
			if len(post.Remarks) != 0 || comp.checkedAgain != nil {
				if len(post.Remarks) != 0 {
					// A canonical rewrite also requires fresh loan checking.
					sourceCheck.unchanged = nil
				}
				candidate, ok := cloneSyntax(reflect.ValueOf(tree.Root)).Interface().(*ast.Program)
				if !ok || candidate == nil {
					return nil, fmt.Errorf("compiler: cannot clone the post-specialization optimization candidate")
				}
				addPostSpecializationValidationTypes(candidate, tc)
				checked := newTypeChecker()
				// The first checker took declarations out of the tree and
				// respelled nodes of it (size_of[T]() to its plain spelling,
				// a generic refinement to its instances): the validating
				// checker is told what the tree no longer says, in one
				// place (typechecker/checked_program.go).
				checked.AdoptCheckedProgram(tc)
				checkTypes(checked, candidate)
				// The program was accepted before the rewrites: a check
				// that refuses the rewritten one, or types a rewritten
				// declaration otherwise, has found the compiler wrong, and
				// the compilation stops there as the compiler's own
				// failure (compiler/rewritten_types.go).
				rewritten.hold(tc, checked, comp.names)
				if comp.checkedAgain != nil {
					comp.checkedAgain(tree.Root, tc, checked)
				}
				optimizations = mergeOptimizationReports(optimizations, post)
			}
		}
		// Operator definitions (docs/spec/10-syntax.md section 14): every
		// infix expression the checker resolved through a binding becomes
		// the plain call it denotes, so the borrow checker, discipline,
		// lowering, codegen, and the interpreter never see an operator.
		if sourceCheck.unchanged == nil {
			rewriteOperatorCalls(tree.Root, tc, moved)
		}
		// The last pass that writes a name has run, and every lane reads
		// this tree: each name a pass wrote means what the pass meant, or
		// the compiler stops here (compiler/moved_names.go). The checker
		// has put its copies of the generic functions declared in bodies
		// beside them, and their names are held to the same record.
		moved.instancesOf(tc.InstantiatedFunction)
		checkMovedNames(packageFunctions(tree.Root), moved)

		// Borrows inside packed records (compiler/packed_borrows.go): a view
		// or span over an owned array that a packed record leaves unaligned
		// for its elements is refused here, by the layout model, before any
		// backend forms the pointer.
		if err := comp.gate("layout", checkPackedBorrows(tree.Root, tc), tree.Modules); err != nil {
			return nil, err
		}

		// static_assert (compiler/static_assert.go): Oak decides every claim
		// here, with its own arithmetic and layout model, before the first
		// backend runs, so a false claim is the same diagnostic on every
		// lane and a claim that holds reaches none of them.
		if err := comp.gate("static_assert", decideStaticAsserts(tree.Root, tc), tree.Modules); err != nil {
			return nil, err
		}

		// Match shapes the code generator does not lower yet
		// (compiler/match_lowering.go): reported here, before the first
		// backend runs, so `oak vet` says what `oak build` says.
		if comp.codegenChecks {
			if err := comp.gate("patterns", checkMatchLowering(tree.Root), tree.Modules); err != nil {
				return nil, err
			}
			// Types a compiled lane cannot lay out. One that is larger than
			// the largest object of the target (compiler/type_sizes.go,
			// docs/spec/90-backend.md section 6b) and a record with a field
			// the layout model cannot place (compiler/record_layouts.go,
			// docs/spec/40-records.md section 6) are refused here, each
			// with its reason, instead of stopping the C compiler: on
			// "array is too large", or on the emitter's marker. The
			// interpreter and `oak prove` lay nothing out and do not ask.
			//
			// With them, a length a compiled lane cannot hold
			// (compiler/array_lengths.go, docs/spec/90-backend.md section
			// 6d): `len`, a view, a span or a slice of an array of more
			// elements than a u32 counts was built with the count modulo
			// 2^32. And a type declared as its own name
			// (compiler/self_named_types.go, docs/spec/90-backend.md
			// section 5), which the C backend wrote as a typedef of the
			// type to itself.
			layouts := append(checkSelfNamedTypes(tree.Root), checkTypeSizes(tree.Root, tc, comp.options.Target)...)
			layouts = append(layouts, checkRecordLayouts(tree.Root, tc)...)
			layouts = append(layouts, checkArrayLengths(tree.Root, tc)...)
			// And a type that a body declares and the program names
			// (compiler/body_types.go, docs/spec/90-backend.md section
			// 5b): the C backend emits the types of a package ahead of
			// its functions and has no place for one of a body.
			layouts = append(layouts, checkBodyTypes(tree.Root, tc)...)
			if err := comp.gate("layout", layouts, tree.Modules); err != nil {
				return nil, err
			}
		}

		// The native backend lowers the ordinary functions it reaches into
		// checked, verified asm functions beside the units
		// (docs/spec/94-assembler.md §9).
		if comp.options.NativeBodies && comp.options.Target.AsmArch() != "" {
			// The native body backend has an AArch64 and an RV64 lane
			// (nativegen): on a target without a lane every body stays with
			// the C backend.
			ice.Enter(ice.NativeLower)
			native = comp.lowerNativeBodies(tree.Root, tc, tree.entryName(), utf8Validator(tree.Modules))
			if err := comp.gate("native", native.Diagnostics, tree.Modules); err != nil {
				return nil, err
			}
			asmFunctions = append(asmFunctions, native.Functions...)
			if native.Report != nil {
				optimizations = mergeOptimizationReports(optimizations, optimizationReport(native.Report.Remarks))
			}
		}

		// Explicit units are emitted natively too. Dropping their verdicts
		// would let an unproved unit (or one without an Oak specification)
		// bypass the verified profile and its callee-dependency closure.
		if native.Verdicts == nil {
			native.Verdicts = map[string]asm.Verdict{}
		}
		if native.BoundsElisionsAccounted == nil {
			native.BoundsElisionsAccounted = map[string]bool{}
		}
		for name, verdict := range asmVerdicts {
			native.Verdicts[name] = verdict
			// A hand-written asm unit has no compiler-elided checks to
			// account for; only native lowerings can be unaccounted.
			if _, nativeLowering := native.BoundsElisionsAccounted[name]; !nativeLowering {
				native.BoundsElisionsAccounted[name] = true
			}
		}
		model = &SemanticModel{Tree: tree, PublicRoot: publicRoot, TypeChecker: tc, AsmFunctions: asmFunctions, NativeData: native.Data, NativeVerdicts: native.Verdicts, NativeFallbacks: native.Fallbacks, NativeElidedBounds: native.ElidedBounds, NativeElidedGuards: native.ElidedGuards, NativeBoundsElisionsAccounted: native.BoundsElisionsAccounted, NativeUnreachable: native.Unreachable, Optimizations: optimizations}
		model.Diagnostics = append(model.Diagnostics, sourceCheck.diagnostics...)
		model.Diagnostics = append(model.Diagnostics, typeDiagnostics...)
		model.Diagnostics = append(model.Diagnostics, codecLayoutDiagnostics(tree.CodecLayouts)...)

		ice.Enter(ice.BorrowCheck)
		if sourceCheck.unchanged == nil {
			loans := checkProgramLoans(tree.Root, tc)
			comp.names.finish(loans)
			// The second check of the two, as the type checker's above.
			borrowDiagnostics := sourceCheck.ofSecondCheck(loans)
			sourceCheck.refuseExpansion("the borrow checker", borrowDiagnostics)
			model.Diagnostics = append(model.Diagnostics, borrowDiagnostics...)
			if err := comp.gate("borrowcheck", borrowDiagnostics, tree.Modules); err != nil {
				return nil, err
			}
		}

		if len(resourceProtocols) != 0 {
			if _, _, err := comp.checkResourceProtocols(model, resourceProtocols); err != nil {
				return nil, err
			}
		}

		ice.Enter(ice.Analyze)
		analysis := discipline.AnalyzeProgramWithTypes(tree.Root, tc)
		model.TailGroups = analysis.TrampolineGroups
		disciplineDiagnostics := analysis.Diagnostics()
		model.Diagnostics = append(model.Diagnostics, disciplineDiagnostics...)
		if err := comp.gate("discipline", disciplineDiagnostics, tree.Modules); err != nil {
			return nil, err
		}
		// Effect clauses (compiler/effects.go): forbids is checked over the
		// specialized call graph, so every callee here is concrete.
		steady := map[string]string{}
		if tree.Modules != nil {
			steady = applySteadyEntries(tree.Root, tree.Modules.Steady)
		}
		effectDiagnostics := append(effectNameDiagnostics, analyzeEffects(tree.Root, steady, effectRows, tc)...)
		model.Diagnostics = append(model.Diagnostics, effectDiagnostics...)
		if err := comp.gate("effects", effectDiagnostics, tree.Modules); err != nil {
			return nil, err
		}
		// Kernels (compiler/kernels.go): held to the kernel subset in every
		// build, so the Metal emitter never meets a kernel it cannot compile.
		kernelDiagnostics := analyzeKernels(tree.Root, tc)
		model.Diagnostics = append(model.Diagnostics, kernelDiagnostics...)
		if err := comp.gate("kernels", kernelDiagnostics, tree.Modules); err != nil {
			return nil, err
		}

		// A top-level initializer that is no compile-time constant
		// (compiler/static_initializers.go): the compiled lanes run none
		// at load, so a compilation held to what the code generator lowers
		// refuses the binding. It is the last gate, as the code generator's
		// refusal was the last thing a build said: a program with another
		// error is told that one first, as before.
		if comp.codegenChecks {
			if err := comp.gate(valueTypesPhase, staticInitializerRefusals(tree.Root, tc), tree.Modules); err != nil {
				return nil, err
			}
		}

		// What the model keeps is what a command lists for a program it
		// accepts (`oak vet`, the REPL's :obligations): each thing once
		// there too, as the gates say it (compiler/diagnostic_once.go).
		model.Diagnostics = distinctDiagnostics(model.Diagnostics)
		return model, nil
	})
}

// gate rejects on error diagnostics, and on warnings too where the strict
// profile applies (zero-warning rule). Profiles are per module
// (docs/spec/85-discipline.md section 1): a warning rejects when the
// effective profile of the package owning its primary cause is strict.
func (comp Compilation) gate(phase string, diagnostics []*diagnostic.Diagnostic, info *ModuleInfo) error {
	// A sink and a rejection read the diagnostics as they will be printed.
	comp.names.finish(diagnostics)
	// A phase walks every specialization of a generic function and finds
	// what is wrong with one line of the template in each: that is one
	// diagnostic, for the sink here and in the rejection below
	// (compiler/diagnostic_once.go). Two are one as they are printed, so
	// they are compared after the names are finished.
	if comp.diagnosticSink != nil {
		for _, d := range distinctDiagnostics(diagnostics) {
			if d != nil {
				comp.diagnosticSink(d)
			}
		}
	}
	rejecting := diagnosticErrors(diagnostics)
	// Every report is judged, the repeated ones too: the list a phase
	// keeps for the semantic model holds them all until the model drops
	// the repetitions, and two reports of one line are one there only
	// while both say that the manifest admitted them.
	for _, d := range diagnostics {
		if d.Severity != diagnostic.SeverityWarning || comp.profileFor(d.Package, info) != "strict" {
			continue
		}
		if comp.admitted(d, info) {
			// The manifest accepted this assumption: it stays recorded (oak
			// vet, :obligations, :lean all still see it) and says so.
			d.Advice = append(d.Advice, diagnostic.Advice{Kind: diagnostic.AdviceNote, Message: fmt.Sprintf("admitted by oak.mod (`admit %s`); the strict profile accepts it as a stated assumption", d.Code)})
			continue
		}
		rejecting = append(rejecting, d)
	}
	if rejecting = distinctDiagnostics(rejecting); len(rejecting) != 0 {
		return &DiagnosticError{Phase: phase, Diagnostics: rejecting}
	}
	return nil
}

// admitted reports whether the module owning the diagnostic's package admits
// its code (`admit <code>` in that module's oak.mod, 85-discipline.md section
// 7). Admissions are per module, like profiles: a dependency's manifest
// speaks for its own packages, the root's for the root's. Single-source
// builds and the standard library have no manifest and admit nothing.
func (comp Compilation) admitted(d *diagnostic.Diagnostic, info *ModuleInfo) bool {
	if info == nil || d == nil {
		return false
	}
	module := info.RootModule
	if d.Package != "" && d.Package != info.RootPackage {
		if info.StandardLibrary[d.Package] {
			return false
		}
		if owner, owned := info.ModuleOf[d.Package]; owned {
			module = owner
		}
	}
	return info.ModuleAdmits[module][d.Code]
}

// profileFor resolves the discipline profile a package is judged under.
//
//   - Root-module packages, the root of a single-source build, and any
//     diagnostic whose package is unknown take the root profile: the
//     command-line/Options profile when given, else the root manifest's
//     declaration, else "default". Unknown is treated as root deliberately —
//     monomorphized clones of generic functions carry their instantiation
//     name rather than a package — so a strict root never loses a warning to
//     a missing stamp.
//   - Packages of a dependency module take that module's declared profile,
//     "default" when it declares none.
//   - The spliced bootstrap library (`std`, `testing-host`) and standard
//     library packages, which have no manifest, are judged under "default".
func (comp Compilation) profileFor(pkg string, info *ModuleInfo) string {
	rootProfile := comp.options.Profile
	if rootProfile == "" && info != nil {
		rootProfile = info.ModuleProfiles[info.RootModule]
	}
	if rootProfile == "" {
		rootProfile = "default"
	}
	switch pkg {
	case "":
		return rootProfile
	case "std", "testing-host":
		return "default"
	}
	if info == nil || pkg == info.RootPackage {
		return rootProfile
	}
	if info.StandardLibrary[pkg] {
		return "default" // no module, no manifest
	}
	if module, owned := info.ModuleOf[pkg]; owned && module != info.RootModule {
		if declared := info.ModuleProfiles[module]; declared != "" {
			return declared
		}
		return "default"
	}
	return rootProfile
}

// SemanticModel is the Roslyn-style spelling for Check.
func (comp Compilation) SemanticModel() Stage[*SemanticModel] {
	return comp.Check()
}

// Lower parses, checks, and lowers high-level operations to the core AST.
// What it returns is for the code generator, so the check holds the program
// to what the generator lowers (compiler/match_lowering.go,
// compiler/value_types.go) and lays out (compiler/record_layouts.go).
func (comp Compilation) Lower() Stage[*LoweredProgram] {
	comp.codegenChecks = true
	return comp.Check().Map(func(model *SemanticModel) *LoweredProgram {
		ice.Enter(ice.Lower)
		return &LoweredProgram{
			Model: model,
			Root:  lowering.LowerProgram(model.Tree.Root, model.TypeChecker),
		}
	})
}

// EmitC runs the current C backend through the same fluent compilation value.
func (comp Compilation) EmitC() Stage[string] {
	return comp.emitC("EmitC", nil).Map(func(out CBuildOutput) string { return out.C })
}

// HostObjectFormat is the relocatable object format of the host platform:
// Mach-O on macOS, ELF elsewhere.
func HostObjectFormat() asm.ObjectFormat { return ObjectFormat(target.Host()) }

// ObjectFormat is the relocatable object format of a target: Mach-O for
// Darwin, ELF for every other operating system and for freestanding.
func ObjectFormat(t target.Target) asm.ObjectFormat {
	if t.MachO() {
		return asm.MachO
	}
	return asm.ELF
}

// NativeOutput is the emitted C beside the companion object that realizes
// its asm units (docs/spec/94-assembler.md §9).
type NativeOutput struct {
	C      string
	Object []byte
}

// EmitNative emits the C with asm units as prototypes and the companion
// object holding their machine code, in one pass over the program.
func (comp Compilation) EmitNative(format asm.ObjectFormat) Stage[NativeOutput] {
	return comp.emitC("EmitNative", &format).Map(func(out CBuildOutput) NativeOutput { return out.NativeOutput })
}

// CBuildOutput carries the code and link inputs from one lowering of a program.
type CBuildOutput struct {
	NativeOutput
	Inputs BuildInputs
}

// EmitCBuild generates C and records the source inputs used for that emission.
// WithNativeAsm adds a companion object in the target's object format.
func (comp Compilation) EmitCBuild() Stage[CBuildOutput] {
	comp.buildSnapshot = newBuildSourceSnapshot()
	if comp.options.NativeAsm {
		format := ObjectFormat(comp.options.Target)
		return comp.emitC("EmitCBuild", &format)
	}
	return comp.emitC("EmitCBuild", nil)
}

func (comp Compilation) emitC(entry string, companion *asm.ObjectFormat) Stage[CBuildOutput] {
	if _, err := comp.requireBackend(target.BackendC, entry); err != nil {
		return Failure[CBuildOutput](err)
	}
	comp.options.InlineHelpers = true
	if companion != nil {
		comp.options.NativeAsm = true
	}
	return comp.Lower().Then(func(lowered *LoweredProgram) (CBuildOutput, error) {
		ice.Enter(ice.Codegen)
		// The verified profile is an output gate, not a property of the
		// linking lane: C emission is an output too, so hold it to the same
		// refusal before any C is produced (docs/spec/94-assembler.md §9).
		if err := comp.verifiedProfile(lowered); err != nil {
			return CBuildOutput{}, err
		}
		for _, stmt := range lowered.Root.Statements {
			if fn, ok := stmt.(*ast.FunctionStatement); ok && len(fn.TypeParams) != 0 {
				return CBuildOutput{}, fmt.Errorf("codegen: generic function %s requires supported explicit specialization", fn.Name.Value)
			}
		}
		if err := checkSectionSpellings(lowered.Root, comp.options.Target); err != nil {
			return CBuildOutput{}, err
		}
		if err := checkExportInternalNames(lowered.Root, comp.options.PackageName); err != nil {
			return CBuildOutput{}, err
		}
		generator := codegen.New(comp.options.PackageName, lowered.Model.TypeChecker)
		generator.SetEntryFunction(lowered.Model.Tree.entryName())
		generator.SetAsmFunctions(lowered.Model.AsmFunctions)
		generator.SetNativeAsm(comp.options.NativeAsm)
		generator.SetTailGroups(lowered.Model.TailGroups)
		generator.SetStrictAdmission(comp.options.Profile == "strict")
		generator.SetSourceFile(lowered.Model.Tree.Source.Path)
		generator.SetPackageDir(rootFileDir(lowered.Model.Tree))
		generator.SetLineDirectives(comp.options.LineDirectives)
		generator.SetAbsoluteLinePaths(comp.options.DebugInfo)
		if lowered.Model.Tree.Modules != nil {
			generator.SetAbstractAliases(lowered.Model.Tree.Modules.Abstract)
		}
		generator.SetUtf8Validator(utf8Validator(lowered.Model.Tree.Modules))
		// The text gives a token without an end position its range, read
		// at the token's byte offsets (codegen.getSourceLocation): the
		// fallback of a bare source. A package has no one text, and a file
		// given alone is a package (WithFile): the C of the file is the C
		// of the directory that holds only it, byte for byte, so the file
		// is given no text, as the directory has none. With it, the comment
		// above a helper the compiler derives named another place for the
		// file (`// @source: main.oak:0:23`) than for the directory
		// (`main.oak:-1:22`), neither of them one the program wrote.
		if lowered.Model.Tree.Modules == nil {
			generator.SetSourceText(lowered.Model.Tree.Source.Text)
		}
		code, err := generator.Generate(lowered.Root, lowered.Model.TypeChecker)
		if err != nil {
			return CBuildOutput{}, err
		}
		if err := comp.checkAtomicAdmission(generator, lowered.Model.Tree.Source.Path); err != nil {
			return CBuildOutput{}, err
		}
		out := CBuildOutput{NativeOutput: NativeOutput{C: code}}
		if comp.buildSnapshot != nil {
			out.Inputs = comp.inputsForTree(lowered.Model.Tree)
		}
		if companion == nil || len(lowered.Model.AsmFunctions) == 0 {
			// Nothing to assemble for this target: no companion object (an
			// empty one would still declare a machine).
			return out, nil
		}
		generator.SetNativeGlobals(asm.AddressedGlobals(lowered.Model.AsmFunctions))
		encoded, err := asm.EncodeFunctions(lowered.Model.AsmFunctions, generator.AsmSymbol)
		if err != nil {
			return CBuildOutput{}, fmt.Errorf("asm: %w", err)
		}
		object, err := asm.WriteObjectFor(comp.options.Target.AsmArch(), *companion, encoded, comp.objectOptions(nativeData(lowered.Model.NativeData, generator.CFunctionName)))
		if err != nil {
			return CBuildOutput{}, err
		}
		out.Object = object
		return out, nil
	})
}

// EmitExecutable links the program into an executable with the Oak
// assembler alone (docs/spec/94-assembler.md §9): every Oak function with
// a body must have been lowered by the native backend (the stage switches
// it on), the program must declare main and no globals, and the target
// must be a Linux or freestanding one with an assembler lane, or
// darwin/arm64. On Linux and the freestanding boards the result is a
// static ELF64 executable whose only code is the checked, encoded
// functions and the target's start stub; on darwin/arm64 it is an ad-hoc
// signed Mach-O executable whose only code is those functions, entered by
// dyld at main (asm.WriteExecutable). No C is compiled and nothing
// external links: the Mach-O names dyld and libSystem only as the loader
// and the exit path its environment provides.
func (comp Compilation) EmitExecutable() Stage[[]byte] {
	comp.options.InlineHelpers = true
	comp.options.NativeAsm = true
	comp.options.NativeBodies = true
	comp.options.EntryReachable = true // lower the selected entry and its callees
	comp.entry = entryOakStart         // the Oak linker's start code consumes the integer result register
	return comp.Lower().Then(func(lowered *LoweredProgram) ([]byte, error) {
		ice.Enter(ice.Link)
		tgt := comp.options.Target
		darwin := tgt.OS == target.OSDarwin && tgt.Arch == target.ArchArm64
		if tgt.AsmArch() == "" || (tgt.OS != target.OSLinux && !tgt.Freestanding() && !darwin) {
			return nil, fmt.Errorf("link: no native executable format for %s (linux and freestanding targets on the arm64 and rv64 lanes, and darwin/arm64)", tgt)
		}
		if err := comp.verifiedProfile(lowered); err != nil {
			return nil, err
		}
		if err := comp.allNative(lowered, true); err != nil {
			return nil, err
		}
		generator := codegen.New(comp.options.PackageName, lowered.Model.TypeChecker)
		generator.SetNativeGlobals(asm.AddressedGlobals(lowered.Model.AsmFunctions))
		encoded, err := asm.EncodeFunctions(lowered.Model.AsmFunctions, generator.AsmSymbol)
		if err != nil {
			return nil, fmt.Errorf("asm: %w", err)
		}
		return asm.WriteExecutable(encoded, asm.ExecutableOptions{OS: tgt.OS, Arch: tgt.AsmArch(), Entry: generator.CFunctionName(lowered.Model.Tree.entryName()), RV64FloatABI: comp.objectOptions(nil).RV64FloatABI, Data: nativeData(lowered.Model.NativeData, generator.CFunctionName)})
	})
}

// EmitNativeObject writes the program as one relocatable object holding
// nothing but natively lowered bodies (docs/spec/94-assembler.md §9): the
// form a freestanding module takes when its every body is in the native
// subset, so the pilot's linker sees Oak's encoded functions under their
// C symbols and no C is compiled. The same refusals as EmitExecutable
// apply (a body left to C, a global, an extern binding), except that main
// is not required: a module exports its `pub` functions.
func (comp Compilation) EmitNativeObject(format asm.ObjectFormat) Stage[[]byte] {
	comp.options.InlineHelpers = true
	comp.options.NativeAsm = true
	comp.options.NativeBodies = true
	return comp.Lower().Then(func(lowered *LoweredProgram) ([]byte, error) {
		ice.Enter(ice.Codegen)
		if err := comp.verifiedProfile(lowered); err != nil {
			return nil, err
		}
		if err := comp.allNative(lowered, false); err != nil {
			return nil, err
		}
		generator := codegen.New(comp.options.PackageName, lowered.Model.TypeChecker)
		generator.SetNativeGlobals(asm.AddressedGlobals(lowered.Model.AsmFunctions))
		encoded, err := asm.EncodeFunctions(lowered.Model.AsmFunctions, generator.AsmSymbol)
		if err != nil {
			return nil, fmt.Errorf("asm: %w", err)
		}
		options := comp.objectOptions(nativeData(lowered.Model.NativeData, generator.CFunctionName))
		if format == asm.ELF && comp.options.Target.Freestanding() {
			// The object of a freestanding module is a library its user
			// links (`oak build --link oak`): what it exports, and the
			// entry function, are the symbols other objects see; every
			// other function and table is local, so two modules with a
			// private function of one name link
			// (docs/spec/90-backend.md section 9a).
			options.Exported = codegen.ExportedSymbols(lowered.Root, comp.options.PackageName, lowered.Model.Tree.entryName())
		}
		return asm.WriteObjectFor(comp.options.Target.AsmArch(), format, encoded, options)
	})
}

// elidedBoundsRefusals checks the obligations behind elided native bounds
// checks. Each elision must carry exactly one complete claim, and the claim
// must be the typechecker's own IndexProof record for the access. A claim
// set with no elision count is also refused: the two are independent
// records, and an obligation cannot authorize an unrecorded elision.
func (m *SemanticModel) elidedBoundsRefusals() map[string]string {
	refused := map[string]string{}
	if m == nil {
		return refused
	}
	var proofs map[string]typechecker.IndexProof
	if m.TypeChecker != nil {
		proofs = m.TypeChecker.IndexProofs()
	}
	for name, count := range m.NativeElidedGuards {
		claims := m.NativeElidedBounds[name]
		if len(claims) != count {
			refused[name] = fmt.Sprintf("elided bounds checks lack proof obligations (%d elided, %d obligation(s))", count, len(claims))
			continue
		}
		for _, claim := range claims {
			if reason := elidedBoundsClaimRefusal(name, claim, proofs); reason != "" {
				refused[name] = reason
				break
			}
		}
	}
	for name, claims := range m.NativeElidedBounds {
		if _, counted := m.NativeElidedGuards[name]; counted {
			continue
		}
		if len(claims) > 0 {
			refused[name] = "elided bounds obligations have no matching elision count"
		}
	}
	return refused
}

// boundsElisionsUnaccounted names native functions whose lowering did not
// account for the bounds checks it may have elided. It is required even
// when the count and claim set are empty: a path with no elision
// instrumentation (such as the OptIR selector) cannot prove a negative.
func (m *SemanticModel) boundsElisionsUnaccounted() map[string]string {
	refused := map[string]string{}
	if m == nil {
		return refused
	}
	const reason = "native lowering does not account for bounds-check elision"
	require := func(name string) {
		if _, fallback := m.NativeFallbacks[name]; fallback {
			return
		}
		if !m.NativeBoundsElisionsAccounted[name] {
			refused[name] = reason
		}
	}
	for name := range m.NativeVerdicts {
		require(name)
	}
	for name := range m.NativeBoundsElisionsAccounted {
		require(name)
	}
	for name := range m.NativeElidedBounds {
		require(name)
	}
	for name := range m.NativeElidedGuards {
		require(name)
	}
	return refused
}

// elidedBoundsClaimRefusal is the reason one obligation is not acceptable,
// or "" when it resolves to the typechecker's proof for the access.
func elidedBoundsClaimRefusal(function string, claim asm.ElidedBoundsClaim, proofs map[string]typechecker.IndexProof) string {
	if claim.Missing {
		return "elided bounds check has no independent typechecker proof"
	}
	if claim.Function == "" || claim.Token == "" || claim.Source == "" || claim.FactKind == "" || claim.ProofID == "" ||
		claim.Proposition == "" || claim.Scope == "" || claim.Provenance == "" || claim.Witness == "" {
		return "elided bounds check has an incomplete proof obligation"
	}
	if claim.Function != function {
		return "elided bounds check proof obligation names a different function"
	}
	proof, ok := proofs[claim.ProofID]
	if !ok {
		return "elided bounds check proof obligation is not in the typechecker's proofs"
	}
	if claim.Token != proof.Token || claim.FactKind != proof.Proposition || claim.Proposition != proof.Proposition ||
		claim.Container != proof.Container || claim.Extent != proof.Extent ||
		claim.Scope != proof.Scope || claim.Source != proof.Scope || claim.Provenance != proof.Provenance ||
		claim.Witness != proof.Witness {
		return "elided bounds check proof obligation does not match the typechecker's proof"
	}
	return ""
}

// verifiedProfile holds a lowered program to the verified native profile
// when the compilation asks for it (Options.VerifiedProfile,
// docs/spec/94-assembler.md §9, "The verified profile"): every body the
// native backend lowered must carry a proven verdict, and no body may
// have stayed with the C backend. The refusal is the burn-down list —
// every reason with the bodies it holds back — so the distance to the
// profile is what the message says.
func (comp Compilation) verifiedProfile(lowered *LoweredProgram) error {
	if !comp.options.VerifiedProfile {
		return nil
	}
	// The verdicts are kept by the names the bodies have in the lowered
	// program, and the refusal is no diagnostic, which spells every name
	// the way the program wrote it where it is made: the refusal names
	// its bodies itself, each by its spelling, an instance of a generic
	// function and a function declared under a builtin's name among them,
	// and with the internal name beside it where another function of the
	// build has the spelling (printedNames). The functions of the build
	// are those of the lowered program and the bodies the lane has in its
	// tables: the ones it lowered, the ones it left, and the ones it did
	// not lower because main does not reach them.
	bodies := functionsOf(lowered.Root)
	for name := range lowered.Model.NativeVerdicts {
		bodies = append(bodies, name)
	}
	for name := range lowered.Model.NativeFallbacks {
		bodies = append(bodies, name)
	}
	for name := range lowered.Model.NativeElidedBounds {
		bodies = append(bodies, name)
	}
	for name := range lowered.Model.NativeElidedGuards {
		bodies = append(bodies, name)
	}
	for name := range lowered.Model.NativeBoundsElisionsAccounted {
		bodies = append(bodies, name)
	}
	for name := range lowered.Model.NativeUnreachable {
		bodies = append(bodies, name)
	}
	printed := printedNames(bodies)
	held := map[string][]string{}
	total := 0
	for name, verdict := range lowered.Model.NativeVerdicts {
		if verdict.Kind == asm.VerdictProven && len(verdict.SystemEffects) == 0 {
			continue
		}
		held[verdictReason(verdict)] = append(held[verdictReason(verdict)], printed(name))
		total++
	}
	// A proven verdict is relative to the callees its summaries took at
	// their Oak bodies (asm.Verdict.Callees): the body is accepted only
	// when every one of them is, to a fixpoint. The refusal names the callee
	// each such body rests on.
	for name, callee := range provenRestingOnUnproven(lowered.Model.NativeVerdicts) {
		key := "proven, resting on a callee that is not proven"
		held[key] = append(held[key], printed(name)+" (via "+printed(callee)+")")
		total++
	}
	for name, reason := range lowered.Model.NativeFallbacks {
		key := "left to the C backend: " + reason
		held[key] = append(held[key], printed(name))
		total++
	}
	// An elided native bounds check is admitted only with its obligation:
	// a complete claim whose proof is the typechecker's own record for the
	// access. No elisions at all is valid only for a lowering that accounted
	// for them; an uninstrumented path cannot prove that negative.
	for name, reason := range lowered.Model.elidedBoundsRefusals() {
		held[reason] = append(held[reason], printed(name))
		total++
	}
	for name, reason := range lowered.Model.boundsElisionsUnaccounted() {
		held[reason] = append(held[reason], printed(name))
		total++
	}
	if total == 0 {
		return nil
	}
	reasons := make([]string, 0, len(held))
	for reason := range held {
		reasons = append(reasons, reason)
	}
	sort.Slice(reasons, func(i, j int) bool {
		if len(held[reasons[i]]) != len(held[reasons[j]]) {
			return len(held[reasons[i]]) > len(held[reasons[j]])
		}
		return reasons[i] < reasons[j]
	})
	// The bodies of a reason stand in the order of the names they are
	// printed under, and the reason is spelled as a diagnostic would be.
	var out strings.Builder
	fmt.Fprintf(&out, "verified profile: %d bodies are not proven (docs/spec/94-assembler.md §9):", total)
	for _, reason := range reasons {
		names := held[reason]
		sort.Strings(names)
		fmt.Fprintf(&out, "\n  %s (%d): %s", ast.SourceSpelling(reason), len(names), strings.Join(names, ", "))
	}
	return errors.New(out.String())
}

// provenRestingOnUnproven closes the proven verdicts over their callees:
// a proven body whose summary took a callee that is not itself accepted —
// not proven, left to the C backend, or unknown to the native backend —
// is dropped, to a fixpoint, and named with the first such callee.
func provenRestingOnUnproven(verdicts map[string]asm.Verdict) map[string]string {
	accepted := map[string]bool{}
	for name, verdict := range verdicts {
		// A body proven only as system effects is held back under its
		// own reason (verifiedProfile); it is no accepted callee either.
		if verdict.Kind == asm.VerdictProven && len(verdict.SystemEffects) == 0 {
			accepted[name] = true
		}
	}
	resting := map[string]string{}
	for changed := true; changed; {
		changed = false
		for name := range accepted {
			for _, callee := range verdicts[name].Callees {
				if !accepted[callee] {
					resting[name] = callee
					delete(accepted, name)
					changed = true
					break
				}
			}
		}
	}
	return resting
}

// verdictReason is the reason a verdict short of proof gives: the text
// inside "not verified (…)" of a trusted verdict, after "evidence, not
// proof: " of a witnessed one, and the kind's name when neither is found.
func verdictReason(verdict asm.Verdict) string {
	message := verdict.Message
	switch verdict.Kind {
	case asm.VerdictProven:
		if len(verdict.SystemEffects) > 0 {
			// The order, operands and place of the system instructions are
			// proven; what they do is not, and the profile admits no such
			// trusted part.
			return "trusted: what its system instructions do (proven only as an ordered sequence of system effects)"
		}
	case asm.VerdictTrusted:
		if i := strings.Index(message, "not verified ("); i >= 0 {
			rest := message[i+len("not verified ("):]
			if j := strings.LastIndex(rest, ") — trusted"); j >= 0 {
				return "trusted: " + rest[:j]
			}
		}
		return "trusted"
	case asm.VerdictWitnessed:
		if i := strings.Index(message, "evidence, not proof: "); i >= 0 {
			rest := strings.TrimSuffix(message[i+len("evidence, not proof: "):], ")")
			return "witnessed: " + rest
		}
		return "witnessed"
	}
	return verdict.Kind.String()
}

// allNative checks that a lowered program can be realized by the Oak
// assembler alone: every function with a body lowered natively (or an asm
// unit), no globals, no extern bindings, and — when required — a main.
func (comp Compilation) allNative(lowered *LoweredProgram, requireEntry bool) error {
	var left []string
	hasEntry := false
	// A refusal names a function as the program does, as a diagnostic
	// would, and with the internal name beside the spelling where another
	// function of the program has it (printedNames).
	printed := printedNames(functionsOf(lowered.Root))
	// A constant table lives in the object's read-only data
	// (SemanticModel.NativeData); a constant scalar is folded into every
	// body that reads it (constantGlobals). Neither needs the C backend.
	nativeTables := map[string]bool{}
	for _, table := range lowered.Model.NativeData {
		nativeTables[strings.TrimPrefix(table.Name, "data_")] = true
	}
	for name := range constantGlobals(lowered.Root, lowered.Model.TypeChecker) {
		nativeTables[name] = true
	}
	for _, stmt := range lowered.Root.Statements {
		switch d := stmt.(type) {
		case *ast.FunctionStatement:
			if d.Name == nil {
				continue
			}
			if d.Name.Value == lowered.Model.Tree.entryName() && d.Receiver == nil {
				hasEntry = true
			}
			if lowered.Model.NativeUnreachable[d.Name.Value] {
				// No entry point reaches it, so the image does not hold it;
				// a lowered body that named it would leave an undefined
				// symbol, which the linker refuses.
				continue
			}
			if d.Body != nil && !d.NativeBacked && !d.AsmBacked && d.ExternSymbol == "" {
				left = append(left, printed(d.Name.Value))
			}
			if d.ExternSymbol != "" {
				return fmt.Errorf("link: %s is an extern binding to %s; a natively linked program has no C to provide it", printed(d.Name.Value), d.ExternSymbol)
			}
		case *ast.VariableDeclaration:
			if d.Name != nil && nativeTables[d.Name.Value] {
				continue
			}
			if reason, past := zeroTablePastBound(lowered.Root, d); past {
				// The reason the C backend is needed, which no lane of
				// this build can stand in for.
				return fmt.Errorf("link: the global %s is %s; it needs the C backend, and a natively linked program has none", ast.SourceSpelling(d.Name.Value), reason)
			}
			if reason, clash := tableNamedAsFunction(lowered.Root, d); clash {
				return fmt.Errorf("link: the global %s is %s; it needs the C backend, and a natively linked program has none", ast.SourceSpelling(d.Name.Value), reason)
			}
			return fmt.Errorf("link: the global %s needs the C backend; a natively linked program has none", ast.SourceSpelling(d.Name.Value))
		}
	}
	if requireEntry && !hasEntry {
		return fmt.Errorf("link: the program declares no %s", lowered.Model.Tree.entryName())
	}
	if len(left) != 0 {
		sort.Strings(left)
		return fmt.Errorf("link: %s stayed with the C backend (the native backend's diagnostics name why); a natively linked program lowers every body", strings.Join(left, ", "))
	}
	return nil
}

// nativeData names the constant tables as the object names them: under
// the same C symbol prefix the functions carry, so a body's relocation
// (renamed by asm.EncodeFunctions) reaches its table.
func nativeData(data []asm.DataSymbol, symbolFor func(string) string) []asm.DataSymbol {
	out := make([]asm.DataSymbol, 0, len(data))
	for _, table := range data {
		table.Name = symbolFor(table.Name)
		out = append(out, table)
	}
	return out
}

// objectOptions are the target facts the companion object records: a
// hosted RISC-V target links against an lp64d libc (rv64gc), a
// freestanding one against the lp64 bare-metal toolchains.
func (comp Compilation) objectOptions(data []asm.DataSymbol) asm.ObjectOptions {
	if comp.options.Target.Arch == target.ArchRiscv64 && !comp.options.Target.Freestanding() {
		return asm.ObjectOptions{RV64FloatABI: "double", Data: data}
	}
	return asm.ObjectOptions{Data: data}
}

// EmitAsmObject encodes the compilation's checked asm units with the Oak
// assembler and writes them as a relocatable object in the given format
// (docs/spec/94-assembler.md §9), under the C symbols the emitted C
// declares. A compilation without asm units yields an empty object.
func (comp Compilation) EmitAsmObject(format asm.ObjectFormat) Stage[[]byte] {
	return comp.Lower().Then(func(lowered *LoweredProgram) ([]byte, error) {
		ice.Enter(ice.Codegen)
		generator := codegen.New(comp.options.PackageName, lowered.Model.TypeChecker)
		generator.SetNativeGlobals(asm.AddressedGlobals(lowered.Model.AsmFunctions))
		encoded, err := asm.EncodeFunctions(lowered.Model.AsmFunctions, generator.AsmSymbol)
		if err != nil {
			return nil, fmt.Errorf("asm: %w", err)
		}
		return asm.WriteObjectFor(comp.options.Target.AsmArch(), format, encoded, comp.objectOptions(nativeData(lowered.Model.NativeData, generator.CFunctionName)))
	})
}

// rootFileDir is the directory of the one file of a root package given
// alone (WithFile), as the loader resolved it, and "" for any other tree:
// the directory the generated C spells the program's other files against.
func rootFileDir(tree *SyntaxTree) string {
	if tree == nil || tree.Modules == nil || tree.Modules.RootFile == "" {
		return ""
	}
	dir, err := filepath.Abs(filepath.Dir(tree.Modules.RootFile))
	if err != nil {
		return ""
	}
	return dir
}

// EmitHeader emits the C header of the program's exported surface: the
// generated C's typedefs, every declared type with its layout assertions,
// and a prototype per `pub` function (docs/spec/92-ffi.md section 2.6).
func (comp Compilation) EmitHeader() Stage[string] {
	return comp.Lower().Then(func(lowered *LoweredProgram) (string, error) {
		ice.Enter(ice.Codegen)
		generator := codegen.New(comp.options.PackageName, lowered.Model.TypeChecker)
		generator.SetSourceFile(lowered.Model.Tree.Source.Path)
		generator.SetPackageDir(rootFileDir(lowered.Model.Tree))
		if lowered.Model.Tree.Modules != nil {
			generator.SetAbstractAliases(lowered.Model.Tree.Modules.Abstract)
		}
		return generator.GenerateHeader(lowered.Root, lowered.Model.TypeChecker)
	})
}

// Both package builds and the single-source standard-library extraction
// carry the notices of the math routines they translate.
func (comp Compilation) leanOptions(tree *SyntaxTree) lean.Options {
	options := lean.Options{BitFloats: comp.options.LeanFloats == "bits"}
	notice, _, found := strings.Cut(stdlib.Packages["math"], "\n\n")
	importedMath := tree.Modules != nil && tree.Modules.StandardLibrary["math"]
	if found && (importedMath || strings.Contains(tree.Source.Text, notice)) {
		options.SourceNotice = notice
	}
	return options
}

// EmitLeanRoots extracts the named declarations and everything they reach
// (callees, the types they mention) into Lean 4 definitions under the given
// namespace (docs/spec/95-extraction.md section 4). The standard-library
// extraction uses it with a package's own declarations as roots.
func (comp Compilation) EmitLeanRoots(namespace string, roots []string) Stage[string] {
	return comp.Check().Then(func(model *SemanticModel) (string, error) {
		ice.Enter(ice.Codegen)
		names := map[string]bool{}
		for _, root := range roots {
			names[root] = true
		}
		return lean.EmitWith(model.Tree.Root, model.TypeChecker, namespace, names, comp.leanOptions(model.Tree))
	})
}

// EmitMetal compiles the program's kernels to Metal Shading Language
// (docs/spec/56-kernels.md, codegen/metal). A program without kernels
// yields an empty source.
func (comp Compilation) EmitMetal() Stage[*metal.Result] {
	return comp.Check().Then(func(model *SemanticModel) (*metal.Result, error) {
		ice.Enter(ice.Codegen)
		return metal.Emit(model.Tree.Root, model.TypeChecker)
	})
}

// EmitLean extracts the program's own declarations, and the library
// functions they call, into Lean 4 definitions under the given namespace
// (docs/spec/95-extraction.md, codegen/lean). The extraction reads the
// type-checked tree before lowering, so it sees the program as written.
func (comp Compilation) EmitLean(namespace string) Stage[string] {
	return comp.Check().Then(func(model *SemanticModel) (string, error) {
		ice.Enter(ice.Codegen)
		names := map[string]bool{}
		if model.PublicRoot != nil {
			for _, stmt := range model.PublicRoot.Statements {
				switch s := stmt.(type) {
				case *ast.FunctionStatement:
					if s.Name != nil {
						names[s.Name.Value] = true
					}
				case *ast.ADTType:
					if s.Name != nil {
						names[s.Name.Value] = true
					}
				}
			}
		} else {
			names = nil
		}
		return lean.EmitWith(model.Tree.Root, model.TypeChecker, namespace, names, comp.leanOptions(model.Tree))
	})
}
