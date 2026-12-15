package codegen

import (
	"errors"
	"fmt"
	"github.com/SCKelemen/oak/asm"
	"path/filepath"
	"sort"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/discipline"
	"github.com/SCKelemen/oak/internal/stats"
	"github.com/SCKelemen/oak/lsp"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/semir"
	"github.com/SCKelemen/oak/token"
	"github.com/SCKelemen/oak/typechecker"
)

// pendingRefinement is a refinement whose typedef is emitted with the
// types but whose guard is held until every type and helper it can name
// has a definition.
type pendingRefinement struct {
	adt   *ast.ADTType
	cName string
	tc    *typechecker.TypeChecker
}

// CodeGenerator generates C code from Oak AST
type CodeGenerator struct {
	// refinementName resolves an application of a generic refinement to
	// literals (IrqId[4]) in a re-substituted template field to its
	// specialization's name (typechecker.RefinementApplicationName).
	refinementName func(ast.Expression) (string, bool)
	// pendingRefinements are the guards waiting for the definitions their
	// predicates name (emitRefinementGuards).
	pendingRefinements []pendingRefinement
	// equalityTypes caches the aggregates whose equality functions the
	// program needs (typechecker.EqualityTypes); nil until first asked.
	equalityTypes map[string]bool
	// atomicCarriers records every Atomic[T] carrier the program declares
	// storage for, so the lock-free admission block asserts exactly those
	// (docs/spec/65-machine-memory.md §6); atomicsIncluded says whether
	// <stdatomic.h> was emitted, which the block's macros need.
	atomicCarriers  map[string]bool
	atomicsIncluded bool
	// atomicCells are the Atomic[T] type expressions those carriers were
	// read from, in emission order: the declarations a target that admits
	// no atomic is reported against (AtomicCells).
	atomicCells []ast.Expression
	// strictAdmission drops the OAK_ATOMIC_ACCEPT_LOCKED opt-out from the
	// lock-free admission block: a strict-profile build never accepts a
	// locked atomic fallback (docs/spec/85-discipline.md §7).
	strictAdmission bool
	// usesHostWrite records that the program binds the host package's
	// write shim, so the hosted definition of oak_host_write and the shim
	// are emitted (pay-for-use; every other program's C is unchanged).
	usesHostWrite bool
	// usesHostRead, usesHostArgs and usesHostEnv record the host package's
	// input, argument and environment shims, emitted the same way; only a
	// program that reads its arguments gets a main that keeps argc/argv.
	usesHostRead, usesHostArgs, usesHostEnv bool
	// usesHostEntropy records entropynative's shim (emitHostReads).
	usesHostEntropy bool
	// usesNativeClocks records timenative's clock shims (emitNativeClocks).
	usesNativeClocks bool
	// usesPages records pagesnative's page-memory shims (emitPages).
	usesPages bool
	// unsupportedLayoutDefined: OAK_UNSUPPORTED_RECORD_LAYOUT is defined
	// (emitUnsupportedRecordLayout).
	unsupportedLayoutDefined bool
	// constantContext is set while emitting C integer constant expressions
	// (file-scope initializers, static_assert), where arithmetic must stay
	// a plain operator rather than a helper call.
	constantContext bool
	// literalOnly answers which operands are built from literals alone,
	// for the operators the generator folds, and writes as a total helper
	// where they do not fold (typechecker.LiteralOnly; emitInfixExpression,
	// emitMinusOverLiterals). The generator copies an operator it
	// re-sequences and never rewrites one in place.
	literalOnly typechecker.LiteralOnly
	// inlineHelpers names the functions emitted as forced-inline helpers
	// (OAK_INLINE): private, leaf, loop-free, and short.
	entryFunction   string // Oak function called by the process entry wrapper
	inlineHelpers   map[string]bool
	asmFunctions    []*asm.Function
	nativeAsm       bool // asm units go to a companion object, not inline __asm__
	packageName     string
	sourceFile      string // Source file path for source location comments
	sourceText      string // Full source text for UTF-8 to UTF-16 conversion
	packageDir      string // The directory of the one file that sourceFile names (SetPackageDir)
	abstractAliases map[string]string
	sourceIndex     *lsp.PositionIndex
	output          strings.Builder
	bareCondition   bool // the next infix emitted is a statement condition (emitCondition)
	// launchCounter numbers the recorded test launches of a program, so
	// their temporaries never collide (codegen/launch.go).
	launchCounter int
	// utf8Validator is the standard library's UTF-8 validator under its
	// internal name, when the build carries it (SetUtf8Validator).
	utf8Validator string
	// mutatedGlobals names the top-level bindings some statement writes,
	// borrows, or addresses; the others may be C constants (globals.go).
	mutatedGlobals map[string]bool
	// forward holds the records and sums the type emission has yet to
	// define, and what waits for them (codegen/forward.go).
	forward forwardTypes
	// nativeGlobals names the globals natively lowered bodies address
	// (ast.VariableDeclaration.NativeAddressed): emitted with external
	// linkage under globalSymbol, the name AsmSymbol resolves.
	nativeGlobals    map[string]bool
	indentLevel      int
	types            map[string]bool // Track emitted types to avoid duplicates
	typeChecker      *typechecker.TypeChecker
	typeEnv          map[string]typechecker.Type // Type environment for lookups
	stringLiterals   []string                    // Track string literals to emit as static arrays
	stringLiteralMap map[string]int              // Map string value to index
	adtTypes         map[string]*ast.ADTType     // Map ADT name to AST definition
	// fieldAccessors are context-specialized .field values. Each becomes a
	// static inline C function for one concrete record layout.
	fieldAccessors map[string]*ast.FieldAccessorExpression
	// scrutineeCounter names hoisted match-scrutinee temporaries.
	scrutineeCounter int
	// seqCounter names the left-to-right sequencing temporaries
	// (codegen/sequence.go); seqTypeofFallbacks counts those whose type had
	// no C spelling; noSequence disables the pass inside a parenthesized
	// block expression, where no statement position exists.
	capturedPlaces     map[*ast.Identifier]bool
	seqCounter         int
	seqTypeofFallbacks int
	noSequence         bool
	quantifierCounter  int
	breakTarget        *sourceLoopBreak
	breakBarrier       int
	// globalTypes classifies top-level bindings (static globals) the same
	// way localTypes classifies function locals.
	globalTypes map[string]localContainer
	// targetConstants are the program's `c.const` bindings and
	// foreignHeaders the distinct headers they name, sorted. Their
	// prototypes cannot conflict with an extern binding's: every binding
	// is declared under Oak's own identifier (docs/spec/92-ffi.md sections
	// 2.3 and 2.11).
	targetConstants map[string]*typechecker.TargetConstant
	foreignHeaders  []string
	// externLabelEmitted records that the label macro of the extern
	// declarations is defined (emitExternPrototype).
	externLabelEmitted bool
	// globalErrors collects top-level initializers the backend could not
	// place in static storage; Generate reports the first (OAK-T0501 as an
	// error at emission, ml finding F19).
	globalErrors []error
	// folds is the evaluation of the unit's constant initializers
	// (codegen/global_folds.go), and foldEnv its environment, which holds
	// the values of the constant globals: an operator over literals in a
	// body is folded in it (foldLiteralOnly).
	folds   *GlobalFolds
	foldEnv *object.Environment
	// constantGlobals names the globals emitted so far with constant
	// initializers.
	constantGlobals map[string]bool
	// recordLayouts holds the resolved natural layout of each emitted
	// record type (semir.NaturalRecordLayout, the Oak.RecordLayoutRefinement
	// transliteration), for nested-record placement and layout assertions.
	recordLayouts map[string]semir.Representation
	// tailLoopFunction is set while emitting a loop-lowered self-tail-recursive
	// function: its tail self-call emits parameter rebinding plus continue.
	tailLoopFunction *ast.FunctionStatement
	// tailParamPtrs holds pointer aliases (`__oak_tail_param_i = &param`) for
	// parameters shadowed by an inner binding in a loop-lowered or trampolined
	// function, so tail rebinding updates the outer parameter slot.
	tailParamPtrs map[int]string
	// returnsVoid is set while emitting the body of a function that returns
	// nothing: a guarded match arm there ends in `return;`, since its body
	// returns no value to stop at (emitMatchReturn).
	returnsVoid bool
	// armsOpen counts the arms of matches on sum types, in return position,
	// that are open around what is being emitted (emitMatchReturn).
	armsOpen int
	// bitsGatesEmitted records that the `bits` realization gates
	// (codegen/bits_realization.go) precede the functions that test them.
	bitsGatesEmitted bool
	// scalableZero marks a unit that declares a scalable vector without a
	// value: the zero of each scalable type is then defined beside its
	// typedefs (codegen/simd.go, scalableZeroDefinitions).
	scalableZero bool
	// Trampoline lowering state (docs/spec/85-discipline.md): mutual tail
	// cycles merge into one state-machine engine so the cycle runs in one
	// frame. trampolineMember maps a member to its group's engine, which
	// names the group: trampolineGroups has the engine's members and
	// trampolineStates the type of its states (trampolineNames). tailGroup
	// maps members to their state tags while an engine body is being
	// emitted.
	programFunctions map[string]*ast.FunctionStatement
	// Processor-feature dispatch (docs/spec/93-simd.md section 6):
	// dispatchSlots maps a dispatched function to its clause,
	// realizationFeature a realization to the feature whose slot names
	// it, dispatchModes the lowering modes the program's realizations
	// need beside the baseline, and featureMode the mode of the function
	// being emitted ("" for the baseline).
	dispatchSlots      map[string][]*ast.DispatchSlot
	realizationFeature map[string]semir.CPUFeature
	dispatchModes      map[string]bool
	featureMode        string
	trampolineMember   map[string]string
	trampolineGroups   map[string][]string
	trampolineStates   map[string]string
	trampolineEmitted  map[string]bool
	tailGroup          map[string]string
	tailGroupParams    []*ast.FunctionParameter
	// givenTailGroups are the tail cycles to merge when the compile pipeline
	// supplied them (SetTailGroups, which sets tailGroupsGiven); without
	// them the generator asks the analysis itself.
	givenTailGroups [][]string
	tailGroupsGiven bool
	// tailGroupSlots is set while the engine being emitted keeps its
	// parameters in positional slots, because its members name their
	// parameters differently: a tail call between members then rebinds the
	// slots, and each member's state declares its own parameters from them
	// (emitTrampolineGroup).
	tailGroupSlots bool
	// localTypes maps in-scope names to their container kind while a
	// function body is being emitted, so element access lowers to the right
	// bounds-checked form. Unknown containers fail closed.
	localTypes map[string]localContainer
	// inCustodyWrap marks the inner emission of a custody transition call.
	inCustodyWrap bool
	sliceHelpers  map[string]string
	// foreignFnLocals maps the `c.Fn[...]` locals of the function being
	// emitted to their annotated signatures (docs/spec/92-ffi.md section
	// 2.10), so a call through one is cast to exactly that signature;
	// usesMessageSend gates the objc_msgSend declaration and the arm64
	// target guard on programs that send Objective-C messages
	// (docs/spec/92-ffi.md section 2.12).
	usesMessageSend bool
	// usesForeignFunctionAt gates the oak_fn_at helper on programs that
	// name a foreign function.
	foreignFnLocals       map[string]*ast.FunctionTypeExpression
	usesForeignFunctionAt bool
	// liftedLiterals is the C text of every typed function literal lifted
	// to a top-level function (emitFunctionLiteral); liftedCount names them
	// in emission order; liftedOffset is where the text is spliced — after
	// the prototypes, before the first definition that refers to one.
	liftedLiterals strings.Builder
	liftedCount    int
	liftedOffset   int
	// neverCarrierNamed says that the emitted C names the carrier of a
	// value of type never, neverCarrierWritten that its typedef stands
	// with the scalars, and neverCarrierOffset is where the typedef is
	// spliced when a body named the carrier and the scalars were written
	// without it (codegen/never.go).
	neverCarrierNamed   bool
	neverCarrierWritten bool
	neverCarrierOffset  int
	// neverAsWritten is the expression of type never that emitNeverFlow
	// is writing inside its form, as it is written (codegen/never.go).
	neverAsWritten ast.Expression
	// local is what the emitter keeps about the functions declared inside
	// bodies (codegen/local_functions.go).
	local localFunctionState
	// protocolTables records which protocols' transition tables (or
	// shift rows) have been emitted, so the three step functions share one.
	protocolTables map[string]bool
	// matchAliases maps the name an expression-position catch-all arm
	// binds to the scrutinee it stands for (emitInlineArmBody).
	matchAliases map[string]*matchAlias
	// lineDirectives enables #line directives before every function and
	// statement (docs/spec/90-backend.md section 10), so C diagnostics and
	// debuggers attribute generated code to the Oak source line.
	lineDirectives bool
	// absoluteLinePaths spells every #line file as an absolute path, for
	// debug information: a debugger resolves a relative name against the
	// directory the build ran in, not the package's (SetAbsoluteLinePaths).
	absoluteLinePaths bool
	// emittingBodies is set once function definitions begin: a type that
	// first appears there cannot receive a file-scope typedef any more
	// (codegen/arrays.go fails closed instead).
	emittingBodies bool
	// fnTypes maps a canonical C function-pointer declarator (with empty
	// declarator name) to its emitted file-scope typedef name (`oak_0fn_<n>`),
	// used when a function type stands inside a container ([]fn, [*]fn, [N]fn)
	// or as a function's return type.
	fnTypes map[string]string
	// libraryGlobals names the root package's top-level bindings spelled
	// like a file-scope declaration of the C library; every variable of
	// the unit with such a name is escaped (codegen/identifiers.go,
	// cVariable). typeNames is the C name of every type of the unit
	// (prepareNames). elementFragments is the fragment each element type
	// has in the names of its containers and fragmentOwners the fragments
	// in use (codegen/arrays.go, elementIdent).
	libraryGlobals   map[string]bool
	typeNames        map[string]string
	elementFragments map[string]string
	fragmentOwners   map[string]bool
	// assemblyLinked says the unit carries assembly, an asm unit or a
	// natively lowered body, which names functions by symbol: every
	// function of such a unit keeps external linkage (externalLinkage).
	assemblyLinked bool
	// boundSymbols are the symbols the program's extern bindings name. A
	// function of the program whose C name is one of them is reached
	// through the symbol, so it keeps external linkage too
	// (externalLinkage; docs/spec/92-ffi.md section 2.3).
	boundSymbols map[string]bool
	// headerItems is set while a header is written: each definition is
	// wrapped in an include guard of its own (codegen/header.go,
	// headerItem), and the parts of the prelude that belong to the object
	// and not to its surface are left out.
	headerItems bool
}

// localContainer classifies a local binding for element-access lowering.
type localContainer struct {
	kind    containerKind
	length  int64  // ownedArray only
	element string // C element type for ownedArray/view/span
	adtName string // declared ADT name for containerADT
	// elementType is the element's type expression for ownedArray, view,
	// and span, so an element that is itself a container (a row of a
	// [N][M]T grid) classifies through the same path.
	elementType ast.Expression
	// never says that the local's own type is never: it is declared as
	// the carrier, and nothing is stored in it (codegen/never.go).
	never bool
}

type containerKind int

const (
	containerUnknown containerKind = iota
	// containerBuffer is an owned foreign buffer Buffer[T]
	// (docs/spec/92-ffi.md section 2.8): the span struct {base, len}.
	containerBuffer
	containerOwnedArray
	containerView
	containerSpan
	containerString
	containerADT
)

// New creates a new code generator
func New(packageName string, tc *typechecker.TypeChecker) *CodeGenerator {
	return &CodeGenerator{
		packageName:      packageName,
		entryFunction:    "main",
		sourceFile:       "unknown.oak", // Default, can be set via SetSourceFile
		types:            make(map[string]bool),
		typeChecker:      tc,
		typeEnv:          make(map[string]typechecker.Type),
		stringLiterals:   []string{},
		stringLiteralMap: make(map[string]int),
		adtTypes:         make(map[string]*ast.ADTType),
		fieldAccessors:   make(map[string]*ast.FieldAccessorExpression),
	}
}

// SetEntryFunction selects the checked Oak function called by C main.
func (cg *CodeGenerator) SetEntryFunction(name string) { cg.entryFunction = name }

// SetSourceFile sets the source file path for source location comments
func (cg *CodeGenerator) SetSourceFile(file string) {
	cg.sourceFile = file
}

// SetPackageDir says that the source file is the one file of a root
// package given alone, and names the directory that holds it
// (compiler.Compilation.WithFile). A token of that file names it as
// SetSourceFile did, and a token of any other file of the program is
// spelled relative to the directory, as in a build of the directory.
func (cg *CodeGenerator) SetPackageDir(dir string) {
	cg.packageDir = dir
}

// SetSourceText sets the full source text for UTF-8 to UTF-16 conversion
func (cg *CodeGenerator) SetSourceText(text string) {
	cg.sourceText = text
	cg.sourceIndex = nil
}

// Generate generates C code from an Oak program
func (cg *CodeGenerator) Generate(program *ast.Program, tc *typechecker.TypeChecker) (string, error) {
	if tc != nil {
		cg.typeChecker = tc
		cg.refinementName = tc.RefinementApplicationName
	}
	cg.output.Reset()
	cg.pendingRefinements = nil
	cg.sliceHelpers = make(map[string]string)
	cg.types = make(map[string]bool)
	cg.stringLiterals = []string{}
	cg.stringLiteralMap = make(map[string]int)
	cg.recordLayouts = make(map[string]semir.Representation)
	cg.fieldAccessors = make(map[string]*ast.FieldAccessorExpression)
	cg.globalErrors = nil
	cg.bitsGatesEmitted = false
	// A function declared inside a body is a function of the unit from
	// here on (codegen/local_functions.go).
	program = cg.withLocalFunctions(program)

	// Extract package name from program
	for _, stmt := range program.Statements {
		if pkgStmt, ok := stmt.(*ast.PackageStatement); ok {
			cg.packageName = pkgStmt.Name.Value
			break
		}
	}
	cg.prepareNames(program, tc)
	// Linkage is one decision for the unit, made before the first
	// declaration of a function is written (linkage).
	cg.assemblyLinked = cg.nativeAsm || len(cg.asmFunctions) > 0 || programCarriesAssembly(program)
	cg.boundSymbols = make(map[string]bool)
	for _, stmt := range program.Statements {
		if fn, ok := stmt.(*ast.FunctionStatement); ok && fn.ExternSymbol != "" {
			cg.boundSymbols[fn.ExternSymbol] = true
		}
	}

	// Target constants and the foreign headers they need (docs/spec/92-ffi.md
	// section 2.11), before the header is emitted.
	cg.targetConstants = make(map[string]*typechecker.TargetConstant)
	cg.foreignHeaders = nil
	cg.externLabelEmitted = false
	if tc != nil {
		seen := map[string]bool{}
		for _, constant := range tc.TargetConstants() {
			cg.targetConstants[constant.Name] = constant
			if !seen[constant.Header] {
				seen[constant.Header] = true
				cg.foreignHeaders = append(cg.foreignHeaders, constant.Header)
			}
		}
		sort.Strings(cg.foreignHeaders)
	}

	// First pass: collect all string literals
	cg.collectStringLiterals(program)
	// Programs that name a foreign function at a pointer (docs/spec/92-ffi.md
	// section 2.10) get the oak_fn_at helper; no other program's C changes.
	cg.usesForeignFunctionAt = false
	cg.usesMessageSend = false
	scanCalls(program, func(library, member string) {
		if library == "c" && member == "fn_at" {
			cg.usesForeignFunctionAt = true
		}
		if library == "c" && member == "msg_send" {
			cg.usesMessageSend = true
		}
	})

	// Discipline analysis drives recursion lowering: self tail loops and
	// mutual tail trampolines (docs/spec/85-discipline.md).
	cg.programFunctions = make(map[string]*ast.FunctionStatement)
	for _, stmt := range program.Statements {
		if fn, ok := stmt.(*ast.FunctionStatement); ok && fn.Name != nil {
			if fn.Receiver == nil {
				cg.programFunctions[fn.Name.Value] = fn
			} else if identity, isMethod := methodIdentity(fn); isMethod {
				// Methods are known by the checker's Type::method identity
				// so they never shadow a function of the same bare name.
				cg.programFunctions[identity] = fn
			}
		}
	}
	cg.dispatchSlots = make(map[string][]*ast.DispatchSlot)
	cg.realizationFeature = make(map[string]semir.CPUFeature)
	cg.dispatchModes = make(map[string]bool)
	for _, stmt := range program.Statements {
		fn, ok := stmt.(*ast.FunctionStatement)
		if !ok || fn.Name == nil || fn.Receiver != nil || len(fn.Dispatch) == 0 {
			continue
		}
		cg.dispatchSlots[fn.Name.Value] = fn.Dispatch
		for _, slot := range fn.Dispatch {
			if feature, known := semir.LookupCPUFeature(slot.Feature); known {
				cg.realizationFeature[slot.Realization] = feature
				if feature.Mode != "" {
					cg.dispatchModes[feature.Mode] = true
				}
			}
		}
	}
	cg.trampolineMember = make(map[string]string)
	cg.trampolineGroups = make(map[string][]string)
	cg.trampolineStates = make(map[string]string)
	cg.trampolineEmitted = make(map[string]bool)
	// The cycles to merge are the ones the compile pipeline's gate accepted
	// without a record (SetTailGroups), so what the gate does not record
	// the backend lowers. A generator used without the pipeline asks the
	// analysis itself, with the checker's types as the gate does.
	groups := cg.givenTailGroups
	if !cg.tailGroupsGiven {
		groups = discipline.TrampolineGroups(program, tc)
	}
	// The names of the engines, in the order of the groups: each group
	// takes names no group before it took.
	trampolineTaken := make(map[string]bool)
	for _, group := range groups {
		if !cg.declaresEvery(group) {
			continue
		}
		group = inProgramOrder(group)
		engine, states := trampolineNames(group, trampolineTaken)
		cg.trampolineGroups[engine] = group
		cg.trampolineStates[engine] = states
		for _, member := range group {
			cg.trampolineMember[member] = engine
		}
	}

	// Emit header includes and type aliases
	cg.emitHeader(program)

	// Emit string literal static arrays
	cg.emitStringLiterals()

	// Emit standard library ADTs first
	cg.emitBoolADT()
	cg.emitStringEquality(tc)
	cg.emitComparisonADT()
	cg.emitAssertHelper()
	cg.emitUtf8Helper(program)
	cg.emitIntrinsicHelpers(program)
	cg.emitArgvHelper(program)
	cg.emitSimdSupport(program)
	cg.emitAtomicGlobals(program)

	// Container typedefs (and their bounds-checked index helpers) must
	// precede the functions that use them: pre-emit every view/span element
	// type appearing in parameters and local declarations, and the element
	// views of variadic parameters.

	// Emit type definitions (ADTs, records)
	// First, collect all ADT types for later lookup
	for _, stmt := range program.Statements {
		switch s := stmt.(type) {
		case *ast.ADTType:
			// A package declares a type once, and the front end refuses a
			// program that declares one twice (docs/spec/83-modules.md
			// section 2, OAK-M0103). A tree that holds two declarations of
			// one name all the same is refused here and not laid out: the
			// definition below is written once for a name, which was the
			// first declaration's, where the checker types by the last.
			if first, declared := cg.adtTypes[s.Name.Value]; declared && first != s {
				cg.globalErrors = append(cg.globalErrors, fmt.Errorf("codegen: %d:%d: the type %s is declared twice (first at %d:%d), and the C backend lays out one declaration of a name",
					s.Name.Token.Line, s.Name.Token.Column, s.Name.Value, first.Name.Token.Line, first.Name.Token.Column))
			}
			cg.adtTypes[s.Name.Value] = s
		}
	}

	// Now emit the type definitions in dependency order (codegen/mono.go):
	// records and record-template instantiations may reference each other
	// as field types (Thread holding an Idx[Thread] link, Ring[Thread, 8]
	// holding [8]Thread), so emission runs to a fixpoint — a type emits
	// once every field it needs is already placed. Generic templates are
	// never emitted; tagged-union ADTs follow the records they may carry
	// as payloads.
	cg.emitTypesInDependencyOrder(program, tc)
	cg.preEmitContainerTypes(program)
	cg.emitArrayEqualities(tc)
	cg.emitFieldAccessorHelpers()

	// Static globals come after type emission (record/ADT globals need
	// their typedefs) and before functions.
	cg.emitGlobals(program, tc)

	// Conversion helpers come after ADT emission: checked narrowing returns
	// a monomorphized Result (docs/spec/20-types.md §11.1).
	cg.emitConversionHelpers(program)
	cg.emitArithmeticHelpers(program)

	// Forward declarations: C requires declaration before use, and Oak
	// functions are order-independent.
	sliceHelperOffset := cg.output.Len()
	// Every type a body can name has a typedef by now; a wrapper typedef
	// requested past this point would land inside a function.
	cg.emittingBodies = true
	cg.emitFunctionPrototypes(program)
	cg.emitStaticAsserts(program, tc)
	cg.emitLayoutAgreement(tc)
	cg.emitAsmUnits()
	cg.emitRefinementGuards()
	cg.liftedOffset = cg.output.Len()

	// Emit function definitions
	for _, stmt := range program.Statements {
		switch s := stmt.(type) {
		case *ast.FunctionStatement:
			cg.emitFunction(s, tc)
		}
	}
	cg.emitExportWrappers(program)

	cg.emitEntryPoint()
	cg.emitAtomicAdmission()

	output := cg.output.String()
	if cg.liftedLiterals.Len() != 0 {
		output = output[:cg.liftedOffset] + "/* function literals lifted to plain functions: a literal is a code\n   pointer, never an environment (docs/spec/10-syntax.md section 3c) */\n" + cg.liftedLiterals.String() + output[cg.liftedOffset:]
	}
	if len(cg.sliceHelpers) != 0 {
		names := make([]string, 0, len(cg.sliceHelpers))
		for name := range cg.sliceHelpers {
			names = append(names, name)
		}
		sort.Strings(names)
		var helpers strings.Builder
		for _, name := range names {
			helpers.WriteString(cg.sliceHelpers[name])
		}
		output = output[:sliceHelperOffset] + helpers.String() + output[sliceHelperOffset:]
	}
	if cg.neverCarrierNamed && !cg.neverCarrierWritten && cg.neverCarrierOffset > 0 {
		// Before both splices above, so that neither moves it.
		output = output[:cg.neverCarrierOffset] + neverCarrierTypedef + output[cg.neverCarrierOffset:]
	}
	if len(cg.globalErrors) > 0 {
		// A refusal names a function as the program does
		// (ast.BuiltinShadowName).
		refusal := cg.globalErrors[0]
		if text := refusal.Error(); ast.SourceSpelling(text) != text {
			return "", errors.New(ast.SourceSpelling(text))
		}
		return "", refusal
	}
	stats.CBytes.Add(uint64(len(output)))
	return output, nil
}

// emitEntryPoint emits the process wrapper for the selected Oak function.
// Without an explicit selection, a program with no main stays library-style.
func (cg *CodeGenerator) emitEntryPoint() {
	mainFn, ok := cg.programFunctions[cg.entryFunction]
	if !ok || mainFn == nil || mainFn.Receiver != nil || len(mainFn.Parameters) != 0 {
		return
	}
	entry := cg.cFunctionName(cg.entryFunction)
	if mainFn.ExternSymbol != "" && typechecker.ValidCSymbol(mainFn.ExternSymbol) {
		entry = cg.externCallee(mainFn)
	}
	returnType := cg.parseTypeExpression(mainFn.ReturnType)
	if cg.usesHostArgs {
		// The host package reads the arguments (emitHostReads); a program
		// that never asks keeps main(void).
		cg.write("int main(int argc, char **argv) {\n")
		cg.write("#if __STDC_HOSTED__ && !defined(OAK_FREESTANDING)\n")
		cg.write("  oak_host_argc_value = argc;\n")
		cg.write("  oak_host_argv_value = argv;\n")
		cg.write("#else\n")
		cg.write("  (void)argc; (void)argv;\n")
		cg.write("#endif\n")
	} else {
		cg.write("int main(void) {" + "\n")
	}
	if len(cg.dispatchSlots) > 0 {
		// The processor probe runs once, before anything dispatched can be
		// called (docs/spec/93-simd.md section 6.1).
		cg.write("  oak_cpu_init();\n")
	}
	if returnType == "void" {
		cg.write(fmt.Sprintf("  %s();", entry) + "\n")
		cg.write("  return 0;" + "\n")
	} else {
		cg.write(fmt.Sprintf("  return (int)%s();", entry) + "\n")
	}
	cg.write("}" + "\n")
}

// collectStringLiterals collects all string literals from the program
func (cg *CodeGenerator) collectStringLiterals(program *ast.Program) {
	var collectFromExpr func(expr ast.Expression)
	var collectFromStmt func(stmt ast.Statement)
	var collectFromPattern func(pattern ast.Pattern)

	collectFromPattern = func(pattern ast.Pattern) {
		switch p := pattern.(type) {
		case *ast.LiteralPattern:
			collectFromExpr(p.Value)
		case *ast.VariantPattern:
			if p.Payload != nil {
				collectFromPattern(p.Payload)
			}
		}
	}

	collectFromExpr = func(expr ast.Expression) {
		switch e := expr.(type) {
		case *ast.FieldAccessorExpression:
			if e.ResolvedRecord != "" {
				cg.fieldAccessors[e.ResolvedRecord+"\x00"+e.Field.Value] = e
			}
		case *ast.StringLiteral:
			if _, exists := cg.stringLiteralMap[e.Value]; !exists {
				idx := len(cg.stringLiterals)
				cg.stringLiterals = append(cg.stringLiterals, e.Value)
				cg.stringLiteralMap[e.Value] = idx
			}
		case *ast.InfixExpression:
			collectFromExpr(e.Left)
			collectFromExpr(e.Right)
		case *ast.PrefixExpression:
			collectFromExpr(e.Right)
		case *ast.IndexExpression:
			collectFromExpr(e.Left)
			collectFromExpr(e.Index)
		case *ast.SliceExpression:
			collectFromExpr(e.Seq)
			if e.Low != nil {
				collectFromExpr(e.Low)
			}
			if e.High != nil {
				collectFromExpr(e.High)
			}
		case *ast.VariantExpression:
			if e.Payload != nil {
				collectFromExpr(e.Payload)
			}
		case *ast.InvocationExpression:
			collectFromExpr(e.Function)
			for _, arg := range e.Arguments {
				collectFromExpr(arg)
			}
		case *ast.MatchExpression:
			collectFromExpr(e.Scrutinee)
			for _, arm := range e.Arms {
				if arm != nil {
					collectFromPattern(arm.Pattern)
					collectFromExpr(arm.Body)
				}
			}
		case *ast.BlockExpression:
			if e.Block != nil {
				for _, st := range e.Block.Statements {
					collectFromStmt(st)
				}
			}
		case *ast.QuantifierExpression:
			if e.Body != nil {
				collectFromExpr(e.Body)
			}
		case *ast.FunctionLiteral:
			if e.Body != nil {
				collectFromStmt(e.Body)
			}
		case *ast.RecordLiteral:
			for _, fieldExpr := range e.Fields {
				collectFromExpr(fieldExpr)
			}
		case *ast.ArrayLiteral:
			for _, elem := range e.Elements {
				collectFromExpr(elem)
			}
		}
	}

	collectFromStmt = func(stmt ast.Statement) {
		switch s := stmt.(type) {
		case *ast.ExpressionStatement:
			collectFromExpr(s.Expression)
		case *ast.VariableDeclaration:
			if s.Value != nil {
				collectFromExpr(s.Value)
			}
		case *ast.WhileStatement:
			collectFromExpr(s.Condition)
			// Body is a BlockStatement, will be handled recursively
			for _, st := range s.Body.Statements {
				collectFromStmt(st)
			}
		case *ast.IfStatement:
			collectFromExpr(s.Condition)
			if s.Consequence != nil {
				collectFromStmt(s.Consequence)
			}
			if s.Alternative != nil {
				collectFromStmt(s.Alternative)
			}
		case *ast.BlockStatement:
			for _, st := range s.Statements {
				collectFromStmt(st)
			}
		case *ast.UnsafeBlock:
			// Literals inside an unsafe block (a `c.cstr("...\0")` at a
			// call through a foreign function pointer) are interned like
			// every other.
			if s.Body != nil {
				for _, st := range s.Body.Statements {
					collectFromStmt(st)
				}
			}
		case *ast.AssignmentStatement:
			collectFromExpr(s.Value)
		case *ast.IndexAssignmentStatement:
			collectFromExpr(s.Target.Left)
			collectFromExpr(s.Target.Index)
			collectFromExpr(s.Value)
		}
	}

	// Collect from all top-level statements
	for _, stmt := range program.Statements {
		switch s := stmt.(type) {
		case *ast.ADTType:
			// A refinement's predicate is emitted with the type; its
			// string literals and field accessors belong to the unit.
			collectFromExpr(s.Refinement)
		case *ast.FunctionStatement:
			collectFromExpr(s.Body)
		case *ast.ExpressionStatement:
			collectFromExpr(s.Expression)
		case *ast.VariableDeclaration:
			if s.Value != nil {
				collectFromExpr(s.Value)
			}
		case *ast.WhileStatement:
			collectFromExpr(s.Condition)
			for _, st := range s.Body.Statements {
				collectFromStmt(st)
			}
		case *ast.IfStatement:
			collectFromExpr(s.Condition)
			if s.Consequence != nil {
				collectFromStmt(s.Consequence)
			}
			if s.Alternative != nil {
				collectFromStmt(s.Alternative)
			}
		case *ast.BlockStatement:
			for _, st := range s.Statements {
				collectFromStmt(st)
			}
		}
	}
}

// emitStringLiterals emits one static array per interned string literal
// (docs/spec/90-backend.md section 8b): the bytes the scanner decoded
// (docs/spec/10-syntax.md section 2a), each spelled as a decimal constant
// the way a text_literal array is, then the NUL that c.String and c.cstr
// hand to C (docs/spec/92-ffi.md section 2.5.3). The bound is written out,
// so the array holds the `.len` bytes every use of it states, and the
// terminator, whatever a C compiler makes of the initializer.
//
// The bytes are never spelled inside a C string literal, where the C lexer
// reads them: `??!` is a trigraph in the ISO dialects before C23, so
// "what??!" was an array of six bytes under a length of seven, and "\x01"
// before "2" was once the single byte 0x12.
func (cg *CodeGenerator) emitStringLiterals() {
	if len(cg.stringLiterals) == 0 {
		return
	}
	cg.write("/* String literals */\n")
	for i, str := range cg.stringLiterals {
		var elements strings.Builder
		for j := 0; j < len(str); j++ {
			fmt.Fprintf(&elements, "%d, ", str[j])
		}
		cg.write(fmt.Sprintf("static const u8 str_lit_%d[%d] = { %s0 };\n", i, len(str)+1, elements.String()))
	}
	cg.write("\n")
}

// sourceNameLiteral spells a source file's name as a C string literal,
// quotes included: the argument a trap helper prints and the file of a
// #line directive (docs/spec/90-backend.md section 8b). Each byte stands
// for itself, except the ones that cannot: `"` and `\` are escaped, so is
// every `?`, which leaves no `??` to begin a trigraph, and the control
// characters C has a name for are written by it.
//
// That is Go's %q with every `?` escaped and with the bytes %q wrote as \x,
// \u or \U escapes left as they are. A hexadecimal escape has no length
// limit in C, so %q's \x01 before "b" was the byte 0x1b, and clang 23
// rejects every numeric escape in the file name of a #line directive.
func sourceNameLiteral(name string) string {
	var out strings.Builder
	out.WriteByte('"')
	for i := 0; i < len(name); i++ {
		switch b := name[i]; b {
		case '"', '\\', '?':
			out.WriteByte('\\')
			out.WriteByte(b)
		case '\a':
			out.WriteString(`\a`)
		case '\b':
			out.WriteString(`\b`)
		case '\f':
			out.WriteString(`\f`)
		case '\n':
			out.WriteString(`\n`)
		case '\r':
			out.WriteString(`\r`)
		case '\t':
			out.WriteString(`\t`)
		case '\v':
			out.WriteString(`\v`)
		default:
			out.WriteByte(b)
		}
	}
	out.WriteByte('"')
	return out.String()
}

// emitHeader emits the standard header with includes and type aliases
func (cg *CodeGenerator) emitHeader(program *ast.Program) {
	cg.write("/* Generated C code from Oak */\n")
	cg.usesPages = programBindsExtern(program, "oak_host_pages_map_call") || programBindsExtern(program, "oak_host_pages_unmap_call")
	if cg.usesPages {
		// MAP_ANONYMOUS and posix_memalign need more than strict -std=c99
		// shows: glibc and musl withhold them without _DEFAULT_SOURCE, the
		// macOS SDK without _DARWIN_C_SOURCE. Both precede every header,
		// and _DEFAULT_SOURCE implies the POSIX.1-2008 the clocks need.
		cg.write("#if !defined(_DEFAULT_SOURCE)\n#define _DEFAULT_SOURCE 1\n#endif\n")
		cg.write("#if defined(__APPLE__) && !defined(_DARWIN_C_SOURCE)\n#define _DARWIN_C_SOURCE 1\n#endif\n")
	}
	cg.usesNativeClocks = programBindsExtern(program, "oak_time_native_realtime_nanos") || programBindsExtern(program, "oak_time_native_monotonic_nanos")
	if cg.usesNativeClocks && len(cg.foreignHeaders) == 0 {
		// clock_gettime is POSIX: strict -std=c99 builds withhold it from
		// <time.h> unless a feature-test macro precedes the first header
		// (emitForeignHeaders defines the same one for target constants).
		cg.write("#if !defined(_POSIX_C_SOURCE) && !defined(_GNU_SOURCE) && !defined(_XOPEN_SOURCE) && !defined(_DEFAULT_SOURCE)\n#define _POSIX_C_SOURCE 200809L\n#endif\n")
	}
	cg.emitForeignHeaders()
	cg.write("#include <stdint.h>\n")
	cg.write("#include <stddef.h>\n")
	if !cg.headerItems && cg.typeChecker != nil && len(cg.typeChecker.MeasuredConstants()) > 0 {
		// The headers of the measured constants' hook (emitMeasuredInit),
		// which is written with the globals, after the program's types.
		// Every header of a unit is included before the first line that
		// comes from the program, so that a declaration and its uses are
		// read under one set of macros: a record declared before
		// <stdlib.h> and read after it had two of its fields written as
		// one where the header defines one name as the other
		// (docs/spec/90-backend.md, "C identifier mangling").
		cg.write("#if __STDC_HOSTED__ && !defined(OAK_FREESTANDING)\n#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n#include <errno.h>\n#endif\n")
	}
	if !cg.headerItems && !cg.assemblyLinked {
		// The storage class of a function nothing outside the unit names
		// (linkage). A macro, so one flag gives every function back its
		// symbol where a build needs them all: to read the assembly, or
		// for a C host that calls a private function by name.
		cg.write("/* linkage (docs/spec/90-backend.md section 9a): what the program does not\n   export is internal to this file; -DOAK_ALL_SYMBOLS keeps every function a symbol */\n")
		cg.write("#ifdef OAK_ALL_SYMBOLS\n#define OAK_PRIVATE\n#else\n#define OAK_PRIVATE static\n#endif\n")
	}
	cg.usesHostWrite = programBindsExtern(program, "oak_host_write_call")
	cg.usesHostRead = programBindsExtern(program, "oak_host_read_call")
	cg.usesHostArgs = programBindsExtern(program, "oak_host_arg_count") || programBindsExtern(program, "oak_host_arg_copy")
	cg.usesHostEnv = programBindsExtern(program, "oak_host_env_copy")
	cg.usesHostEntropy = programBindsExtern(program, "oak_host_entropy_call")
	if cg.headerItems {
		// The host boundary is the object's: a header that defined the
		// write hook would define it again in every file that includes it.
		// A header keeps the part its own helpers call, the report a
		// freestanding build makes before it traps, which defines no
		// external symbol and is the same text in every header.
		endReport := cg.headerItem()
		hostWrite := cg.usesHostWrite
		cg.usesHostWrite = false
		cg.emitHostBoundary()
		cg.usesHostWrite = hostWrite
		endReport()
	} else {
		cg.emitHostBoundary()
		cg.emitHostReads()
		cg.emitNativeClocks()
		cg.emitPages()
	}
	// <math.h> and the float helpers only when the program uses floating
	// point, so every other program stays freestanding.
	usesFloats := programUsesFloats(program)
	if usesFloats {
		// <math.h> is a hosted header; the emitted float code needs only
		// signbit from it (the transcendental functions are Oak code in the
		// standard library), so a freestanding build (docs/spec/90-backend.md
		// §2a) takes the compiler's builtin and stays free of libm.
		cg.write("#if __STDC_HOSTED__ && !defined(OAK_FREESTANDING)\n#include <math.h>\n#else\n#ifndef signbit\n#define signbit(x) __builtin_signbit(x)\n#endif\n#ifndef isnan\n#define isnan(x) __builtin_isnan(x)\n#endif\n#ifndef isinf\n#define isinf(x) __builtin_isinf(x)\n#endif\n#ifndef isfinite\n#define isfinite(x) __builtin_isfinite(x)\n#endif\n#endif\n")
		cg.write("#include <float.h>\n")
		// Every operation rounds to its own type: no excess intermediate
		// precision (docs/spec/20-types.md section 11.3.3). A target that
		// evaluates in wider registers (x87) fails the build instead of
		// silently changing results.
		cg.write("#if FLT_EVAL_METHOD != 0\n#error \"Oak floating point requires FLT_EVAL_METHOD == 0: every operation rounds to its own type\"\n#endif\n")
		// Floating-point semantics are part of Oak's semantics, not of the
		// C compiler's optimization level: no contraction of a * b + c into
		// an fma, ever (docs/spec/20-types.md section 11.3.3, 90-backend.md
		// 7a). Clang honors the standard pragma; gcc does not implement it
		// (and warns under -Wunknown-pragmas), but never contracts in strict
		// ISO mode, and the drivers pass -ffp-contract=off besides.
		cg.write("#if defined(__clang__)\n#pragma STDC FP_CONTRACT OFF\n#endif\n")
	}
	cg.write("\n")

	// Emit primitive type aliases
	if !cg.headerItems {
		cg.write("/* the test host's launch recorder (docs/spec/110-testing.md, \"Launch targets\"): defined by the oak test harness */\n")
		cg.write("extern void oak_test_host_launch_begin(const char *kernel, uint32_t grid);\n")
		cg.write("extern void oak_test_host_launch_arg(const char *name, const char *kind, const char *element, const void *base, uint32_t bytes);\n")
		cg.write("extern void oak_test_host_launch_out(const char *name, const void *base, uint32_t bytes);\n")
		cg.write("extern void oak_test_host_launch_end(void);\n")
	}
	endScalars := cg.headerItem()
	cg.write("typedef uint8_t  u8;\n")
	if programReturnsNever(program) && !cg.headerItems {
		// The uninhabited bottom carrier, emitted once and only when some
		// function (Oak-bodied or asm-backed) is declared never to return.
		cg.write(neverCarrierTypedef)
		cg.neverCarrierWritten = true
	} else if !cg.headerItems {
		// A program whose functions all return can still hold a value of
		// type never: a binding of a match whose arms are all ruled out,
		// a function declared in a body. The carrier is written here when
		// a body names it (codegen/never.go).
		cg.neverCarrierOffset = cg.output.Len()
	}
	cg.write("typedef uint16_t u16;\n")
	cg.write("typedef uint32_t u32;\n")
	cg.write("typedef uint64_t u64;\n")
	// u128 is the compiler's 128-bit unsigned integer (docs/spec/20-types.md
	// section 11): 16 bytes at 16-byte alignment on every LP64 ABI. A C
	// compiler without one leaves the name undefined, so a program that
	// uses u128 fails to compile there rather than narrowing.
	cg.write("#if defined(__SIZEOF_INT128__)\ntypedef unsigned __int128 u128;\n#endif\n")
	cg.write("\n")
	cg.write("typedef int8_t   i8;\n")
	cg.write("typedef int16_t i16;\n")
	cg.write("typedef int32_t i32;\n")
	cg.write("typedef int64_t i64;\n")
	cg.write("\n")
	cg.write("typedef u8  byte;\n")
	cg.write("typedef u32 rune;   /* refined u32: docs/spec/70-strings.md section 9 */\n")
	cg.write("\n")
	cg.write("typedef float  f32; /* IEEE 754 binary32: docs/spec/20-types.md section 11.3 */\n")
	cg.write("typedef double f64; /* IEEE 754 binary64 */\n")
	cg.write("typedef uint16_t f16;  /* binary16 storage: load, store, widen, round only */\n")
	cg.write("typedef uint16_t bf16; /* bfloat16 storage */\n")
	cg.write("typedef uint8_t f8e4m3; /* OCP FP8 E4M3 storage: no infinities, NaN is S.1111.111 */\n")
	cg.write("typedef uint8_t f8e5m2; /* OCP FP8 E5M2 storage: IEEE-like */\n")
	cg.write("\n")
	endScalars()
	if programReturnsNever(program) && cg.headerItems {
		// An item of its own in a header: the scalars above are then one
		// text in every header, whatever the program declares.
		endNever := cg.headerItem()
		cg.write(neverCarrierTypedef + "\n")
		cg.neverCarrierWritten = true
		endNever()
	}
	if usesFloats {
		endFloats := cg.headerItem()
		cg.writeRaw(floatPreamble)
		endFloats()
	}
	// Emit string type definition
	defer cg.headerItem()()
	cg.write("typedef struct oak_string {\n")
	cg.indentLevel++
	cg.write("  u8* data;  /* UTF-8 bytes, not necessarily null-terminated */\n")
	cg.write("  u32 len;   /* number of bytes */\n")
	cg.indentLevel--
	cg.write("} string;\n")
	cg.write("\n")
}

// write writes a string to the output with proper indentation
// Follows C style rules: spaces inside parentheses, braces on same line
func (cg *CodeGenerator) write(s string) {
	lines := strings.Split(s, "\n")
	for i, line := range lines {
		if i > 0 {
			cg.output.WriteString("\n")
		}
		if line != "" {
			for j := 0; j < cg.indentLevel; j++ {
				cg.output.WriteString("  ")
			}
		}
		cg.output.WriteString(line)
	}
}

// writeRaw writes a string without indentation (for multi-line constructs)
func (cg *CodeGenerator) writeRaw(s string) {
	cg.output.WriteString(s)
}

// emitADTType emits C code for an ADT type definition
func (cg *CodeGenerator) emitADTType(adt *ast.ADTType, tc *typechecker.TypeChecker) {
	typeName := adt.Name.Value
	cName := cg.cTypeName(typeName)

	// Check if already emitted
	if cg.types[cName] {
		return
	}

	// Generic templates have no representation of their own; their
	// instantiations are emitted by instantiateGenericADTs.
	if len(adt.TypeParams) > 0 {
		return
	}

	// A refinement declaration is a typedef of its base and a guard
	// (typechecker/refinements.go, docs/spec/20-types.md section 12). The
	// typedef is emitted with the types; the guard waits until every type
	// and helper its predicate can name has a definition.
	if adt.Refinement != nil {
		cg.types[cName] = true
		cg.emitRefinementType(adt, cName)
		cg.pendingRefinements = append(cg.pendingRefinements, pendingRefinement{adt: adt, cName: cName, tc: tc})
		return
	}
	// A record type declaration (one record-literal variant) is a struct,
	// not a tagged union (docs/spec/40-records.md).
	if recordLit, isRecord := recordDefinitionShape(adt); isRecord {
		cg.types[cName] = true
		cg.emitRecordTypeDef(typeName, recordLit)
		cg.emitRecordEquality(typeName, cName, tc)
		return
	}

	// Emit source location comment
	loc := cg.getSourceLocation(adt.Token)
	// Use EndToken if available, otherwise fall back to last variant
	if adt.EndToken.Line > 0 {
		endLoc := cg.getSourceLocation(adt.EndToken)
		loc.EndLine = endLoc.EndLine
		loc.EndCol = endLoc.EndCol
		loc.ByteEnd = endLoc.ByteEnd
	} else if len(adt.Variants) > 0 {
		// Fallback: use last variant
		lastVariant := adt.Variants[len(adt.Variants)-1]
		if lastVariant.Literal != nil {
			if recordLit, ok := lastVariant.Literal.(*ast.RecordLiteral); ok {
				endLoc := cg.getSourceLocation(recordLit.EndToken)
				loc.EndLine = endLoc.EndLine
				loc.EndCol = endLoc.EndCol
				loc.ByteEnd = endLoc.ByteEnd
			} else {
				endLoc := cg.getSourceLocation(lastVariant.Name.Token)
				loc.EndLine = endLoc.EndLine
				loc.EndCol = endLoc.EndCol
				loc.ByteEnd = endLoc.ByteEnd
			}
		} else {
			endLoc := cg.getSourceLocation(lastVariant.Name.Token)
			loc.EndLine = endLoc.EndLine
			loc.EndCol = endLoc.EndCol
			loc.ByteEnd = endLoc.ByteEnd
		}
	}

	metadata := SourceMetadata{
		Source:     cg.formatSourceRange(loc),
		Package:    cg.packageName,
		Kind:       "ADT",
		Identifier: typeName,
	}
	cg.emitSourceLocationComment(metadata)

	// Check if this is a record type definition: Name: type = { field: Type, ... }
	// Record type definitions are parsed as ADTType with a single variant that has a record literal
	if len(adt.Variants) == 1 {
		variant := adt.Variants[0]
		if variant.Literal != nil {
			if recordLit, ok := variant.Literal.(*ast.RecordLiteral); ok {
				// This is a record type definition
				cg.emitRecordType(typeName, recordLit, tc)
				return
			}
		}
	}

	cg.types[cName] = true

	// Payload types resolve before the enum opens, so a payload that is an
	// owned array places its wrapper typedef at file scope
	// (codegen/arrays.go) rather than inside the union.
	for _, variant := range adt.Variants {
		if variant.Payload != nil {
			// A function-typed payload names its operands in the member's
			// declarator: one defined further down is named ahead of it
			// (codegen/forward.go).
			if fn, isFn := variant.Payload.(*ast.FunctionTypeExpression); isFn {
				cg.declareFunctionOperands(fn)
				continue
			}
			cg.parsePayloadType(variant.Payload)
		}
	}

	// Emit tag enum (with proper C style spacing)
	tagEnumName := fmt.Sprintf("%s_tag", cName)
	cg.write(fmt.Sprintf("typedef enum %s {\n", tagEnumName))
	cg.indentLevel++

	for i, variant := range adt.Variants {
		cg.write(fmt.Sprintf("  %s", variantTag(cName, variant.Name.Value)))
		if i < len(adt.TagValues) {
			// A representation choice recorded on the declaration (a
			// shift-DFA state type: tags are field offsets 6*i).
			cg.write(fmt.Sprintf(" = %d", adt.TagValues[i]))
		}
		if i < len(adt.Variants)-1 {
			cg.write(",")
		}
		cg.write("\n")
	}

	cg.indentLevel--
	cg.write(fmt.Sprintf("} %s;\n", tagEnumName))
	cg.write("\n")

	// Check if any variant has a payload
	hasPayload := false
	for _, variant := range adt.Variants {
		if variant.Payload != nil && !unitVariantPayload(variant) {
			hasPayload = true
			break
		}
	}

	// Emit struct. The tag is a fixed-width u32 holding the variant's
	// declaration index (the enum above names the values), so the union
	// has one shape on both sides of the C boundary (docs/spec/92-ffi.md
	// section 2.6); a C enum's width is implementation-defined.
	cg.write(cg.structOpening(cName))
	cg.indentLevel++
	cg.write("  u32 tag;\n")

	if hasPayload {
		cg.write("  union {\n")
		cg.indentLevel++
		for _, variant := range adt.Variants {
			if variant.Payload != nil && !unitVariantPayload(variant) {
				cg.write(fmt.Sprintf("    %s;\n", cg.payloadDeclaration(variant.Payload, cIdent(variant.Name.Value))))
			}
		}
		cg.indentLevel--
		cg.write("  } payload;\n")
	}

	cg.indentLevel--
	cg.write(cg.structClosing(cName, ""))
	cg.write("\n")
	cg.emitUnionLayout(typeName, cName, adt)
	cg.defined(cName)

	// Emit constructors
	for _, variant := range adt.Variants {
		cg.emitADTConstructor(cName, variant, adt.ZeroInit)
	}
	cg.emitADTEquality(typeName, cName, tc)
}

// emitRefinementType emits the typedef of a refinement: values carry the
// base representation everywhere (docs/spec/20-types.md section 12). The
// guard is emitted separately, after the definitions its predicate names.
func (cg *CodeGenerator) emitRefinementType(adt *ast.ADTType, cName string) {
	base := cg.parsePayloadType(adt.Variants[0].Payload)
	cg.write(fmt.Sprintf("typedef %s %s;\n", base, cName))
}

// emitRefinementGuards writes the construction guards. Every refinement
// gets a prototype first, so a predicate may construct another refinement
// whatever the order of the definitions. The guards themselves follow the
// types, globals and helpers their predicates name.
func (cg *CodeGenerator) emitRefinementGuards() {
	for _, pending := range cg.pendingRefinements {
		base := cg.parsePayloadType(pending.adt.Variants[0].Payload)
		cg.write(fmt.Sprintf("static inline %s oak_refine_%s( %s value );\n",
			pending.cName, pending.cName, base))
	}
	for _, pending := range cg.pendingRefinements {
		base := cg.parsePayloadType(pending.adt.Variants[0].Payload)
		saved := cg.output
		cg.output = strings.Builder{}
		// The predicate's `value` is the guard's parameter, whatever else the
		// program calls value: bound like a local, it is not read as a
		// function of that name.
		unbind := cg.bindMatchContainer("value", pending.adt.Variants[0].Payload)
		cg.emitExpressionFragment(pending.adt.Refinement, pending.tc)
		unbind()
		predicate := cg.output.String()
		cg.output = saved
		cg.write(fmt.Sprintf("static inline %s oak_refine_%s( %s value ) { if ( !( %s ) ) { __builtin_trap(); } return value; }\n\n",
			pending.cName, pending.cName, base, predicate))
	}
}

// equalityTerm is the C expression comparing two values of typ held in l
// and r: the operator for scalars, the generated function for aggregates
// (typechecker/equality.go states which types have one).
func (cg *CodeGenerator) equalityTerm(typ typechecker.Type, l, r string) string {
	switch t := typ.(type) {
	case *typechecker.UnitType:
		return "oak_Bool_True"
	case *typechecker.ADTType:
		return fmt.Sprintf("oak_eq_%s( %s, %s )", cg.cTypeName(t.Name), l, r)
	case *typechecker.NarrowedADTVariantType:
		return fmt.Sprintf("oak_eq_%s( %s, %s )", cg.cTypeName(t.ADTName), l, r)
	case *typechecker.RecordType:
		if t.Name != "" {
			return fmt.Sprintf("oak_eq_%s( %s, %s )", cg.cTypeName(t.Name), l, r)
		}
	case *typechecker.StringType:
		return fmt.Sprintf("oak_eq_string( %s, %s )", l, r)
	case *typechecker.ArrayType:
		if !t.IsSlice && !t.IsSpan {
			return fmt.Sprintf("%s( %s, %s )", cg.arrayEquality(t), l, r)
		}
	}
	return fmt.Sprintf("( %s == %s )", l, r)
}

// arrayEquality names the equality function of an owned array type,
// emitting it the first time it is asked for (arrayEqualityName).
func (cg *CodeGenerator) arrayEquality(array *typechecker.ArrayType) string {
	element := cg.parseTypeExpression(typeExpressionOf(array.ElementType))
	return cg.arrayEqualityName(element, array.Length)
}

// emitArrayEqualities emits the equality function of every owned array
// type the program compares with == or != directly
// (docs/spec/30-adts-patterns.md section 14), at file scope and ahead of
// every body: C has no place for a function inside the function that
// first compares two arrays. An array a sum type or record holds gets its
// function with the aggregate's (emitRecordEquality, emitADTEquality).
func (cg *CodeGenerator) emitArrayEqualities(tc *typechecker.TypeChecker) {
	if tc == nil {
		return
	}
	for _, array := range tc.EqualityArrays() {
		cg.arrayEquality(array)
	}
}

// equalityHelper names the C function an == or != at expr calls: the
// compared sum type's or record's, the string's, or the owned array's
// (typechecker/equality.go records which). False for scalar operands,
// which the C operator compares.
func (cg *CodeGenerator) equalityHelper(expr *ast.InfixExpression, tc *typechecker.TypeChecker) (string, bool) {
	if tc == nil {
		return "", false
	}
	if name, isAggregate := tc.EqualityType(expr.Token); isAggregate {
		if name == "string" {
			return "oak_eq_string", true
		}
		return "oak_eq_" + cg.cTypeName(name), true
	}
	if array, isArray := tc.EqualityArray(expr.Token); isArray {
		return cg.arrayEquality(array), true
	}
	return "", false
}

// typeExpressionOf spells a checked scalar type as the AST the C type
// mapping reads; the equality functions need it for array elements only.
func typeExpressionOf(typ typechecker.Type) ast.Expression {
	if primitive, isPrimitive := typ.(*typechecker.PrimitiveType); isPrimitive {
		if spelled, ok := checkedTypeExpression(primitive); ok {
			return spelled
		}
	}
	return &ast.Identifier{Value: typ.String()}
}

// equalityNeeded is the set of aggregates the program compares, closed
// under nesting; only those get an equality function, so a type the
// checker refused to compare never references a helper that does not
// exist.
func (cg *CodeGenerator) equalityNeeded(tc *typechecker.TypeChecker) map[string]bool {
	if cg.equalityTypes == nil {
		cg.equalityTypes = tc.EqualityTypes()
	}
	return cg.equalityTypes
}

// emitADTEquality emits the equality function of a concrete sum type:
// tags first, then the payload of the shared variant.
func (cg *CodeGenerator) emitADTEquality(typeName, cName string, tc *typechecker.TypeChecker) {
	if tc == nil || !cg.equalityNeeded(tc)[typeName] {
		return
	}
	variants, ok := tc.ADTVariants(typeName)
	if !ok {
		return
	}
	// The payload terms resolve before the function opens: a payload that
	// is an owned array asks for its own equality function, which is
	// emitted where it is first asked for, and that must be file scope.
	var cases []string
	for _, variant := range variants {
		if variant.Payload == nil {
			continue
		}
		if _, isUnit := variant.Payload.(*typechecker.UnitType); isUnit {
			continue
		}
		cases = append(cases, fmt.Sprintf("    case %s: return %s;\n", variantTag(cName, variant.Name),
			cg.equalityTerm(variant.Payload, "a.payload."+cIdent(variant.Name), "b.payload."+cIdent(variant.Name))))
	}
	cg.write(fmt.Sprintf("static inline Bool oak_eq_%s( %s a, %s b ) {\n", cName, cName, cName))
	cg.write("  if ( a.tag != b.tag ) { return oak_Bool_False; }\n")
	cg.write("  switch ( a.tag ) {\n")
	for _, line := range cases {
		cg.write(line)
	}
	cg.write("    default: return oak_Bool_True;\n")
	cg.write("  }\n")
	cg.write("}\n\n")
}

// emitStringEquality emits the string equality the program compares
// with, when it compares strings at all (typechecker/equality.go records
// the comparison): the lengths first, then the bytes, never a read past
// the shorter operand (docs/spec/70-strings.md).
func (cg *CodeGenerator) emitStringEquality(tc *typechecker.TypeChecker) {
	if tc == nil || !cg.equalityNeeded(tc)["string"] {
		return
	}
	cg.write("static inline Bool oak_eq_string( string a, string b ) {\n")
	cg.write("  if ( a.len != b.len ) { return oak_Bool_False; }\n")
	cg.write("  for ( u32 i = 0; i < a.len; i++ ) { if ( a.data[i] != b.data[i] ) { return oak_Bool_False; } }\n")
	cg.write("  return oak_Bool_True;\n")
	cg.write("}\n\n")
}

// emitRecordEquality emits the equality function of a declared record:
// every field in declaration order.
func (cg *CodeGenerator) emitRecordEquality(typeName, cName string, tc *typechecker.TypeChecker) {
	if tc == nil || !cg.equalityNeeded(tc)[typeName] {
		return
	}
	order, fields, ok := tc.RecordFields(typeName)
	if !ok {
		return
	}
	// The field terms resolve before the function opens, as the payload
	// terms of a sum type do (emitADTEquality): the equality function of
	// an owned array field is emitted where it is first asked for.
	terms := make([]string, 0, len(order))
	for _, field := range order {
		terms = append(terms, cg.equalityTerm(fields[field], "a."+cIdent(field), "b."+cIdent(field)))
	}
	cg.write(fmt.Sprintf("static inline Bool oak_eq_%s( %s a, %s b ) {\n", cName, cName, cName))
	for _, term := range terms {
		cg.write(fmt.Sprintf("  if ( !%s ) { return oak_Bool_False; }\n", term))
	}
	cg.write("  return oak_Bool_True;\n")
	cg.write("}\n\n")
}

// An explicitly declared unit argument must be evaluated, but contributes
// no bytes to the variant representation.
func unitVariantPayload(variant *ast.ADTVariant) bool {
	id, ok := variant.Payload.(*ast.Identifier)
	return ok && id.Value == "()"
}

// emitADTConstructor emits a constructor function for an ADT variant
func (cg *CodeGenerator) emitADTConstructor(typeName string, variant *ast.ADTVariant, zeroInit bool) {
	variantName := variant.Name.Value
	funcName := variantConstructor(typeName, variantName)

	// Emit source location comment for constructor
	loc := cg.getSourceLocation(variant.Token)
	metadata := SourceMetadata{
		Source:     cg.formatSourceRange(loc),
		Package:    cg.packageName,
		Kind:       "constructor",
		Identifier: fmt.Sprintf("%s::%s", typeName, variantName),
	}
	cg.emitSourceLocationComment(metadata)

	if unitVariantPayload(variant) {
		// Unit-producing C calls have type void. A comma expression runs
		// the argument once and constructs the tag-only value.
		cg.write(fmt.Sprintf("#define %s(oak__unit_arg) ((void)(oak__unit_arg), (%s){ .tag = %s })\n\n",
			funcName, typeName, variantTag(typeName, variantName)))
		return
	}

	// C style: space inside parentheses
	cg.write(fmt.Sprintf("static inline %s %s( ", typeName, funcName))
	if variant.Payload != nil {
		cg.write(cg.payloadDeclaration(variant.Payload, "value"))
	}
	cg.write(" ) {\n")
	cg.indentLevel++

	if zeroInit {
		// Every byte of the value is initialized (ADTType.ZeroInit): a
		// lowered protocol step reads payload members the tag does not
		// select and must find defined bytes there.
		cg.write(fmt.Sprintf("  %s res = {0};\n", typeName))
	} else {
		cg.write(fmt.Sprintf("  %s res;\n", typeName))
	}
	cg.write(fmt.Sprintf("  res.tag = %s;\n", variantTag(typeName, variantName)))
	if variant.Payload != nil {
		cg.write(fmt.Sprintf("  res.payload.%s = value;\n", cIdent(variantName)))
	}
	cg.write("  return res;\n")

	cg.indentLevel--
	cg.write("}\n")
	cg.write("\n")
}

// beginNativeFallback opens the conditional for a body supplied by assembly
// on the selected architecture. The caller closes it after that definition.
func (cg *CodeGenerator) beginNativeFallback(fn *ast.FunctionStatement) bool {
	if fn.AsmBacked || fn.NativeBacked {
		// The Oak fallback body realizes the signature where the asm unit
		// (or the natively lowered body) does not apply: another
		// architecture than the unit's lane, or the portable lowering.
		arch := fn.AsmArch
		if arch == "" {
			arch = asm.ArchArm64 // the lane is recorded by the stitcher and the native backend; AArch64 is the default lane
		}
		cond := asm.ArchCondition(arch)
		if fn.NativeBacked && vectorContract(fn) {
			cg.emitVectorShim(fn, arch)
			cond = vectorEntryCondition(arch) // the fallback body serves where the entry's types do not
		}
		cg.write(fmt.Sprintf("#if !(%s) || defined(OAK_PORTABLE_INTRINSICS)\n", cond))
		return true
	}

	return false
}

// emitFunction emits C code for a function or method
func (cg *CodeGenerator) emitFunction(fn *ast.FunctionStatement, tc *typechecker.TypeChecker) {
	// Extern bindings have no Oak body; their foreign declaration was
	// emitted with the prototypes (docs/spec/92-ffi.md section 2.3).
	// Asm-backed declarations have their body emitted as an assembly
	// block beside the prototypes (docs/spec/94-assembler.md).
	if fn.ExternSymbol != "" || fn.Body == nil {
		return
	}
	stats.CFunctions.Add(1)
	if engine, isMember := cg.trampolineMember[fn.Name.Value]; fn.Receiver == nil && isMember {
		if !cg.trampolineEmitted[engine] {
			cg.trampolineEmitted[engine] = true
			cg.emitTrampolineGroup(engine, cg.trampolineStates[engine], cg.trampolineGroups[engine], tc)
		}
		return
	}
	// An operation of the standard library `bits` package with a proved
	// builtin form (codegen/bits_realization.go): the family gates precede
	// the first such definition, outside any lane condition, so every
	// later definition sees them.
	bitsBuiltin, hasBitsBuiltin := bitsRealizationFor(fn, func(name string) *ast.FunctionStatement { return cg.programFunctions[name] })
	if hasBitsBuiltin && !cg.bitsGatesEmitted {
		cg.bitsGatesEmitted = true
		cg.writeRaw(bitsRealizationGates)
	}
	if cg.beginNativeFallback(fn) {
		defer cg.write("#endif\n")
	}
	// A function declared inside a body sees the names that were in scope
	// there, and its own (codegen/local_functions.go).
	defer cg.enterLocalFunction(fn)()

	funcName := fn.Name.Value
	cFuncName := cg.cFunctionName(funcName)
	// A realization named in a dispatch slot (docs/spec/93-simd.md section
	// 6) exists only on its feature's architecture, where the baseline
	// guarantees the feature or the program can dispatch to it; it carries
	// the feature's function attribute and is lowered in the feature's
	// mode, so its scalable values and helpers are the feature's own
	// beside the baseline's in one translation unit.
	attribute := ""
	if feature, isRealization := cg.realizationFeature[funcName]; isRealization && fn.Receiver == nil {
		cg.write(fmt.Sprintf("#if (%s) && (defined(%s) || %s)\n", dispatchArchCondition(feature.Arch), feature.BaselineMacro, dispatchMacro(feature)))
		cg.featureMode = feature.Mode
		attribute = feature.Attribute + " "
		defer func() {
			cg.featureMode = ""
			cg.write("#endif\n")
		}()
	}
	if fn.Receiver != nil {
		// A method is emitted under its Type::method identity with the
		// receiver as its first C parameter; the name is mangled
		// injectively so two types' methods, or a method and a function
		// of a similar spelling, never share a C symbol.
		identity, isMethod := methodIdentity(fn)
		if !isMethod {
			cg.write("OAK_UNSUPPORTED_RECEIVER_TYPE;\n")
			return
		}
		funcName = identity
		typeName, method, _ := strings.Cut(identity, "::")
		cFuncName = cg.cMethodName(typeName, method)
	}

	// A dispatched function (docs/spec/93-simd.md section 6) is emitted as
	// its meaning — the body, under a private name — followed by the
	// public wrapper that selects a realization or calls the meaning.
	slots, dispatched := cg.dispatchSlots[funcName]
	dispatched = dispatched && fn.Receiver == nil
	publicName := cFuncName
	if dispatched {
		cFuncName = publicName + "__meaning"
		defer cg.emitDispatchWrapper(fn, slots, publicName, cFuncName)
	}

	// Build Oak function signature
	signature := cg.buildFunctionSignature(fn)

	// Emit source location comment
	loc := cg.getSourceLocation(fn.Token)
	// Use EndToken if available
	if fn.EndToken.Line > 0 {
		endLoc := cg.getSourceLocation(fn.EndToken)
		loc.EndLine = endLoc.EndLine
		loc.EndCol = endLoc.EndCol
		loc.ByteEnd = endLoc.ByteEnd
	} else {
		// Fallback: estimate from body (shouldn't happen if parser is correct)
		loc.EndLine = loc.Line
		loc.EndCol = loc.Column
		loc.ByteEnd = loc.ByteStart
	}

	metadata := SourceMetadata{
		Source:     cg.formatSourceRange(loc),
		Package:    cg.packageName,
		Kind:       "function",
		Identifier: funcName,
		Signature:  signature,
	}
	cg.emitSourceLocationComment(metadata)

	// Determine return type
	returnType := "void"
	if fn.ReturnType != nil {
		returnType = cg.resultCType(fn.ReturnType)
	}

	// Emit function signature (C style: space inside parentheses)
	cg.emitLineDirective(fn.Token)
	linkage := cg.linkage(fn)
	if dispatched {
		linkage = "static inline "
	}
	cg.write(fmt.Sprintf("%s%s%s %s( ", linkage, attribute, returnType, cFuncName))

	// If method, add receiver as first parameter
	if fn.Receiver != nil {
		receiverType := cg.parseTypeExpression(fn.Receiver.Type)
		receiverName := cg.cVariable(fn.Receiver.Name.Value)
		cg.write(fmt.Sprintf("%s %s", receiverType, receiverName))
		if len(fn.Parameters) > 0 {
			cg.write(", ")
		}
	}

	// Emit parameters. An owned-array parameter is a wrapper-struct value
	// (codegen/arrays.go): C's by-value passing is the copy the language
	// specifies, so a store in the callee never reaches the caller.
	for i, param := range fn.Parameters {
		if param.Variadic {
			// The body sees a read-only view of the caller-owned argument
			// array (docs/spec/10-syntax.md, variadic parameters).
			viewType := cg.emitViewType(cg.elementCType(param.Type))
			cg.write(fmt.Sprintf("%s %s", viewType, cg.cVariable(param.Name.Value)))
		} else {
			cg.write(cg.cParameter(param.Type, param.Name.Value))
		}
		if i < len(fn.Parameters)-1 {
			cg.write(", ")
		}
	}

	cg.write(" ) {\n")
	cg.indentLevel++

	cg.foreignFnLocals = nil
	cg.localTypes = cg.buildLocalTypes(fn)
	defer func() { cg.localTypes = nil; cg.foreignFnLocals = nil }()

	// A projected protocol step function has a compiler-known lowering
	// (docs/spec/90-backend.md section 14): the table or shift-DFA body
	// replaces the Oak body, which remains the meaning for the interpreter
	// and the Lean extraction.
	if fn.Lowering != nil {
		cg.emitProtocolLoweringBody(fn)
		cg.indentLevel--
		cg.write("}\n")
		cg.endLineMapping()
		cg.write("\n")
		return
	}

	// The builtin form where its gate holds, the Oak body otherwise
	// (docs/spec/74-bits.md section 3).
	if hasBitsBuiltin {
		cg.emitBitsRealizationOpen(bitsBuiltin, returnType)
	}

	cg.emitShortStreamCopy(fn)
	cg.emitSliceMove(fn)

	// Self tail recursion compiles to a loop (docs/spec/85-discipline.md):
	// the tail self-call becomes parameter rebinding plus continue, so the
	// frame is reused and stack depth stays constant.
	// A function declared inside a body calls itself by the name the
	// program gave it (writtenFunction).
	written := cg.writtenFunction(fn)
	lowered := discipline.SelfTailLoop(written)
	if lowered {
		cg.tailLoopFunction = written
		cg.tailParamPtrs = cg.emitTailParamAliases(fn.Parameters, fn.Body)
		cg.write("  while (1) {\n")
	}

	// Emit function body (can be expression or block)
	savedVoid, savedArms := cg.returnsVoid, cg.armsOpen
	cg.returnsVoid, cg.armsOpen = returnType == "void", 0
	cg.emitFunctionBody(fn.Body, tc)
	cg.returnsVoid, cg.armsOpen = savedVoid, savedArms

	if lowered {
		if returnType == "void" {
			cg.write("  return;\n")
		}
		cg.write("  }\n")
		cg.tailLoopFunction = nil
		cg.tailParamPtrs = nil
	}
	if hasBitsBuiltin {
		cg.emitBitsRealizationClose()
	}

	cg.indentLevel--
	cg.write("}\n")
	cg.endLineMapping()
	cg.write("\n")
}

// emitBoolMatchReturn emits a Bool condition match in return position as a
// C `if` with both branches in return position.
//
// One branch is not nested: it stands after the `if`, at the depth of the
// `if`. The branch inside the braces never runs into it: in a function that
// returns a value it ends in a return, a tail continue or a trap on every
// path (leaves), and in a function that returns nothing it is given a
// `return;`, which is what running off the end of a branch in return
// position does there.
//
// That is what an early return is (docs/spec/10-syntax.md section 2e): the
// parser puts the statements after `c ? { return e }` into the branch that
// did not return, so a run of guard clauses, flat as it is written, reaches
// the emitter as a conditional in the second branch of a conditional, as
// deep as the run is long. Written with an `else` for each, 3,000 of them
// were 3,000 nested braces, and the C compiler stopped at its limit on
// those (docs/spec/90-backend.md section 15a) for a program `oak vet` had
// accepted.
//
// The branch that stands after the `if` is the second, unless it is the
// first that goes on (continues) and the second that only leaves: the
// statements after `ok ? { } | { return e }` are in the first branch, and
// the `if` then tests the condition's negation.
//
// The statements of the branch that is not nested are declared in the
// block the `if` stands in. No name of theirs is declared there already: a
// branch is a scope inside that block, and a binding never repeats a name
// that is in scope (OAK-T1003; docs/spec/15-diagnostics.md section 2).
//
// scoped says the conditional is the last statement of the block being
// emitted (emitStatement). The scope table then belongs to that block,
// which puts it back when it ends, and nothing reads it between this
// conditional and that end: the branch that is not nested declares its
// names in it, as its C declarations stand in that block. A table copied
// for each of them was a copy of every name in scope for every guard
// clause, the square of a function's length in memory.
func (cg *CodeGenerator) emitBoolMatchReturn(condition, trueBody, falseBody ast.Expression, tc *typechecker.TypeChecker, scoped bool) {
	inside, after, negated := cg.tailBranches(trueBody, falseBody)
	leaves := cg.leaves(inside)
	cg.write("  if ( ")
	if negated {
		cg.output.WriteString("!( ")
		cg.emitCondition(condition, tc)
		cg.output.WriteString(" )")
	} else {
		cg.emitCondition(condition, tc)
	}
	cg.output.WriteString(" ) {\n")
	cg.indentLevel++
	cg.emitFunctionBody(inside, tc)
	if !leaves && cg.returnsVoid {
		cg.write("  return;\n")
		leaves = true
	}
	cg.indentLevel--
	if leaves {
		cg.write("  }\n")
		cg.emitTail(after, tc, scoped)
		return
	}
	// A branch of a function that returns a value whose last statement
	// yields none: the checker accepts it only where control does not come
	// back, and the emitter does not rely on that.
	cg.write("  } else {\n")
	cg.indentLevel++
	cg.emitFunctionBody(after, tc)
	cg.indentLevel--
	cg.write("  }\n")
}

// emitTail emits a body in return position where nothing follows it in
// the block being emitted: the branch of a conditional that stands after
// the `if`, the arm of a match that stands after its guards. It is
// emitFunctionBody, except that the statements of a block are emitted in
// the scope table of the block around them when that table is theirs to
// use (scoped; emitBoolMatchReturn).
func (cg *CodeGenerator) emitTail(body ast.Expression, tc *typechecker.TypeChecker, scoped bool) {
	if !scoped {
		cg.emitFunctionBody(body, tc)
		return
	}
	if block, ok := body.(*ast.BlockExpression); ok && block.Block != nil {
		cg.emitBlockStatements(block.Block, tc, true)
		return
	}
	cg.emitLineDirective(lineToken(body))
	cg.emitTailExpression(body, tc, true)
}

// tailBranches decides which branch of a conditional in return position
// stands inside the braces of the `if` and which after it, and whether the
// `if` tests the negation (emitBoolMatchReturn).
func (cg *CodeGenerator) tailBranches(trueBody, falseBody ast.Expression) (inside, after ast.Expression, negated bool) {
	if cg.continues(trueBody) && !cg.continues(falseBody) && (cg.returnsVoid || cg.leaves(falseBody)) {
		return falseBody, trueBody, true
	}
	return trueBody, falseBody, false
}

// continues reports a body in return position that ends in another
// conditional or match: what the lowering of an early return, or of `try`,
// makes of the statements that follow one.
func (cg *CodeGenerator) continues(body ast.Expression) bool {
	for {
		switch e := body.(type) {
		case *ast.MatchExpression:
			return true
		case *ast.BlockExpression:
			if e.Block == nil || len(e.Block.Statements) == 0 {
				return false
			}
			last := e.Block.Statements[len(e.Block.Statements)-1]
			for {
				nested, isBlock := last.(*ast.BlockStatement)
				if !isBlock || len(nested.Statements) == 0 {
					break
				}
				last = nested.Statements[len(nested.Statements)-1]
			}
			statement, isExpression := last.(*ast.ExpressionStatement)
			if !isExpression || statement.Discard {
				return false
			}
			body = statement.Expression
		default:
			return false
		}
	}
}

// leaves reports whether the C emitted for a body in return position
// (emitFunctionBody) never runs into the statement after it: every path
// through it ends in a `return`, in the `continue` of a tail call, or in a
// trap. It follows the emitter's own cases and answers false where it does
// not know.
func (cg *CodeGenerator) leaves(body ast.Expression) bool {
	if block, ok := body.(*ast.BlockExpression); ok && block.Block != nil {
		return cg.blockLeaves(block.Block)
	}
	return cg.expressionLeaves(body)
}

// blockLeaves is leaves for a block whose last statement is in return
// position (emitBlockStatement, emitStatement).
func (cg *CodeGenerator) blockLeaves(block *ast.BlockStatement) bool {
	if len(block.Statements) == 0 {
		return false
	}
	switch last := block.Statements[len(block.Statements)-1].(type) {
	case *ast.ExpressionStatement:
		if last.Discard {
			return false
		}
		if call, isCall := last.Expression.(*ast.InvocationExpression); isCall {
			if builtinCall(call, "test_launch") {
				return false
			}
		}
		return cg.expressionLeaves(last.Expression)
	case *ast.BlockStatement:
		return cg.blockLeaves(last)
	}
	return false
}

// expressionLeaves is leaves for an expression in return position
// (emitExpression).
func (cg *CodeGenerator) expressionLeaves(expr ast.Expression) bool {
	switch e := expr.(type) {
	case *ast.BlockExpression:
		if e.Block != nil {
			return cg.blockLeaves(e.Block)
		}
	case *ast.MatchExpression:
		if trueBody, falseBody, isBool := e.BoolBranches(); isBool {
			// emitBoolMatchReturn: in a function that returns nothing the
			// branch inside the braces is given its return.
			inside, after, _ := cg.tailBranches(trueBody, falseBody)
			return (cg.returnsVoid || cg.leaves(inside)) && cg.leaves(after)
		}
		if cg.returnsVoid {
			return false
		}
		// emitMatchReturn, or the match as the value of a return: each arm
		// is in return position, and after the guards stands a trap.
		for _, arm := range e.Arms {
			if arm == nil || !cg.leaves(arm.Body) {
				return false
			}
		}
		return true
	}
	if !cg.returnsVoid {
		// `return e;`, or the continue of a tail call.
		return true
	}
	// In a function that returns nothing the expression is a statement,
	// unless it is a tail call the function was lowered to continue with.
	call, isCall := expr.(*ast.InvocationExpression)
	if !isCall {
		return false
	}
	if cg.tailLoopFunction != nil && discipline.SelfCall(cg.tailLoopFunction, call) {
		return true
	}
	if cg.tailGroup != nil {
		_, isMember := cg.tailGroup[discipline.Callee(call)]
		return isMember
	}
	return false
}

// emitMatchReturn emits a lowerable-shape match (identifier scrutinee,
// literal/wildcard patterns) in return position as guarded statements. Arm
// bodies are emitted in return position themselves, so nested matches,
// returns, and loop/trampoline tail continues all compose.
//
// Each arm of a sum type is a block under its guard, which is where its
// binding is declared. The statements after `o ? .None => { return e } |
// .Some(v) => { }`, and after `x := try f()`, are in the arm that went on
// (docs/spec/10-syntax.md sections 2d and 2e), so a run of them is an arm
// in an arm, as deep as the run is long. Past maxArmNesting arms inside one
// another the last arm of a match stands after the guards, at their depth
// (armStandsAfter): the guards before it leave, so what reaches it is its
// own tag, and any other is the trap the match ends in. scoped is
// emitBoolMatchReturn's.
func (cg *CodeGenerator) emitMatchReturn(match *ast.MatchExpression, tc *typechecker.TypeChecker, scoped bool) {
	for i, arm := range match.Arms {
		switch pattern := arm.Pattern.(type) {
		case *ast.LiteralPattern:
			cg.write("  if ( ")
			cg.emitLiteralPatternTest(match.Scrutinee, pattern.Value, tc)
			cg.output.WriteString(" ) {\n")
			cg.emitMatchArmReturn(arm.Body, tc)
			cg.endVoidArm()
			cg.write("  }\n")
			continue
		case *ast.VariantPattern:
			// Guard strictly on the tag; the payload union is read only
			// under the matching guard.
			info := cg.localContainerOf(match.Scrutinee)
			if info.kind != containerADT {
				// The type checker's recorded instantiation covers
				// scrutinees the local-type table cannot classify
				// (typechecker/mono.go).
				if mangled, resolved := tc.MatchResolution(match); resolved {
					info = localContainer{kind: containerADT, adtName: mangled}
				} else {
					cg.write("  OAK_UNSUPPORTED_MATCH_SCRUTINEE;\n")
					return
				}
			}
			adt := cg.adtTypes[info.adtName]
			cName := cg.cTypeName(info.adtName)
			variantName := pattern.Variant.Value
			after := cg.armStandsAfter(match, i)
			declare := "    "
			if after {
				// Not this arm's tag: no arm matched, which exhaustiveness
				// rules out, and the fail-stop is the one below the guards.
				declare = "  "
				cg.write("  if ( !( ")
			} else {
				cg.write("  if ( ")
			}
			cg.emitExpressionFragment(match.Scrutinee, tc)
			cg.output.WriteString(".tag == " + variantTag(cName, variantName))
			cg.emitPayloadLiteralGuard(arm, adt, pattern, match.Scrutinee, tc)
			if after {
				cg.output.WriteString(" ) ) {\n")
				cg.write("    __builtin_trap(); /* unreachable: exhaustive match */\n")
				cg.write("  }\n")
			} else {
				cg.output.WriteString(" ) {\n")
			}
			restorePayload := func() {}
			if binding, ok := pattern.Payload.(*ast.BindingPattern); ok && binding.Name != nil {
				binder := "OAK_UNKNOWN_PAYLOAD " + cg.cVariable(binding.Name.Value)
				unit := false
				for _, variant := range adt.Variants {
					if variant.Name.Value == variantName && variant.Payload != nil {
						binder, unit = cg.payloadBinder(variant.Payload, cg.cVariable(binding.Name.Value))
						restorePayload = cg.bindMatchContainer(binding.Name.Value, variant.Payload)
					}
				}
				if unit {
					cg.write(fmt.Sprintf("%su8 %s = 0;\n", declare, cg.cVariable(binding.Name.Value)))
				} else {
					cg.write(fmt.Sprintf("%s%s = ", declare, binder))
					cg.emitExpressionFragment(match.Scrutinee, tc)
					cg.output.WriteString(fmt.Sprintf(".payload.%s;\n", cIdent(variantName)))
				}
			}
			if after {
				cg.emitTail(arm.Body, tc, scoped)
				restorePayload()
				return
			}
			cg.armsOpen++
			cg.emitMatchArmReturn(arm.Body, tc)
			cg.armsOpen--
			cg.endVoidArm()
			restorePayload()
			cg.write("  }\n")
			continue
		}
		// Wildcard or catch-all binding: unconditional; later arms are
		// unreachable by exhaustiveness analysis.
		if catchAllName(arm.Pattern) != "" {
			cg.write("  {\n")
			restore := cg.emitCatchAllBinding(arm.Pattern, match.Scrutinee, tc)
			cg.emitMatchArmReturn(arm.Body, tc)
			restore()
			cg.write("  }\n")
			return
		}
		cg.emitMatchArmReturn(arm.Body, tc)
		return
	}
	// Exhaustiveness is checked upstream; if control ever falls through the
	// guards, that impossibility is a fail-stop, never undefined behavior.
	cg.write("  __builtin_trap(); /* unreachable: exhaustive match */\n")
}

// maxArmNesting is the number of arms of matches on sum types, in return
// position, that the emitted C nests inside one another before the last arm
// of a match stands after its guards (emitMatchReturn). Each is one block
// of C, and a C compiler has a limit on those (docs/spec/90-backend.md
// section 15a): the constant is far under it, and far over what a function
// nests by hand, so the C of such a function is what it was.
const maxArmNesting = 64

// armStandsAfter reports whether arm i of a match in return position is
// emitted after the guards and not under one of its own: it is the last
// arm, maxArmNesting arms are open around it, every arm before it leaves
// (so nothing runs into it), and its binding repeats no name in scope,
// since it is declared in the block the guards stand in.
func (cg *CodeGenerator) armStandsAfter(match *ast.MatchExpression, i int) bool {
	if cg.armsOpen < maxArmNesting || i != len(match.Arms)-1 {
		return false
	}
	pattern, isVariant := match.Arms[i].Pattern.(*ast.VariantPattern)
	if !isVariant {
		return false
	}
	if binding, binds := pattern.Payload.(*ast.BindingPattern); binds && binding.Name != nil && cg.isLocalName(binding.Name.Value) {
		return false
	}
	if cg.returnsVoid {
		// Each guarded arm ends in a return (endVoidArm).
		return true
	}
	for _, arm := range match.Arms[:i] {
		if arm == nil || !cg.leaves(arm.Body) {
			return false
		}
	}
	return true
}

// endVoidArm ends a guarded arm of a match in return position inside a
// function that returns nothing. A value arm returns its value; a unit
// arm's statements fall through, which ran the arms after the matching one
// (a wildcard's body as well) and then reached the unreachable trap.
func (cg *CodeGenerator) endVoidArm() {
	if cg.returnsVoid {
		cg.write("    return;\n")
	}
}

// emitPayloadLiteralGuard adds a variant arm's payload test to its tag
// guard: `.Some(true)` matches only a Some whose payload is true. A payload
// that is a binding or a wildcard tests nothing more; any other nested
// pattern is an error, since guarding on the tag alone took the arm for
// every payload.
func (cg *CodeGenerator) emitPayloadLiteralGuard(arm *ast.MatchArm, adt *ast.ADTType, pattern *ast.VariantPattern, scrutinee ast.Expression, tc *typechecker.TypeChecker) {
	path := ".payload." + cIdent(pattern.Variant.Value)
	if !cg.emitPayloadGuardAt(adt, pattern, scrutinee, path, tc) {
		cg.refuseNestedPayload(arm, pattern)
	}
}

// emitPayloadGuardAt adds a variant pattern's payload tests to the guard,
// with scrutinee+path spelling the payload: a literal is compared there, and
// a nested variant tests its own tag and then its payload, recursively
// (`.Some(.Some(true))` tests both tags and the Bool). Testing the outer tag
// alone ran the arm for every inner value. It reports false, emitting
// nothing more, for a payload the guard cannot express: a binding under a
// nested variant.
func (cg *CodeGenerator) emitPayloadGuardAt(adt *ast.ADTType, pattern *ast.VariantPattern, scrutinee ast.Expression, path string, tc *typechecker.TypeChecker) bool {
	switch payload := pattern.Payload.(type) {
	case nil, *ast.BindingPattern, *ast.WildcardPattern:
		return true
	case *ast.LiteralPattern:
		cg.output.WriteString(" && ")
		cg.emitLiteralPatternTestWith(func() {
			cg.emitExpressionFragment(scrutinee, tc)
			cg.output.WriteString(path)
		}, payload.Value, tc)
		return true
	case *ast.VariantPattern:
		inner := cg.variantPayloadCType(adt, pattern.Variant.Value)
		innerADT := cg.adtByCType(inner)
		if inner == "" || innerADT == nil {
			return false
		}
		if binding, binds := payload.Payload.(*ast.BindingPattern); binds && binding.Name != nil && binding.Name.Value != "_" {
			return false
		}
		cg.output.WriteString(" && ")
		cg.emitExpressionFragment(scrutinee, tc)
		cg.output.WriteString(fmt.Sprintf("%s.tag == %s", path, variantTag(inner, payload.Variant.Value)))
		return cg.emitPayloadGuardAt(innerADT, payload, scrutinee, path+".payload."+cIdent(payload.Variant.Value), tc)
	}
	return false
}

// emitLiteralPatternTest tests a value against a pattern literal: a string
// by its contents (the string equality the checker recorded), anything else
// with ==, which compared two string structs before.
func (cg *CodeGenerator) emitLiteralPatternTest(value ast.Expression, literal ast.Expression, tc *typechecker.TypeChecker) {
	cg.emitLiteralPatternTestWith(func() { cg.emitExpressionFragment(value, tc) }, literal, tc)
}

// emitLiteralPatternTestWith is emitLiteralPatternTest with the tested
// value written by emitValue (a payload path under a scrutinee).
func (cg *CodeGenerator) emitLiteralPatternTestWith(emitValue func(), literal ast.Expression, tc *typechecker.TypeChecker) {
	if _, isString := literal.(*ast.StringLiteral); isString {
		cg.output.WriteString("oak_eq_string( ")
		emitValue()
		cg.output.WriteString(", ")
		cg.emitExpressionFragment(literal, tc)
		cg.output.WriteString(" )")
		return
	}
	emitValue()
	cg.output.WriteString(" == ")
	cg.emitExpressionFragment(literal, tc)
}

// adtByCType finds the sum type declaration spelled as a C type name.
func (cg *CodeGenerator) adtByCType(cType string) *ast.ADTType {
	for name, adt := range cg.adtTypes {
		if cg.cTypeName(name) == cType {
			return adt
		}
	}
	return nil
}

// payloadFree reports a nested variant pattern's payload that binds and
// tests nothing.
func payloadFree(pattern ast.Pattern) bool {
	switch p := pattern.(type) {
	case nil, *ast.WildcardPattern:
		return true
	case *ast.BindingPattern:
		return p.Name == nil || p.Name.Value == "_"
	}
	return false
}

// variantPayloadCType is the C type of a variant's payload, "" when the
// variant has none or the declaration is unknown.
func (cg *CodeGenerator) variantPayloadCType(adt *ast.ADTType, variant string) string {
	if adt == nil {
		return ""
	}
	for _, v := range adt.Variants {
		if v.Name != nil && v.Name.Value == variant && v.Payload != nil {
			return cg.parsePayloadType(v.Payload)
		}
	}
	return ""
}

// refuseNestedPayload reports a payload pattern the C backend does not
// lower: a binding or a test under a nested variant.
func (cg *CodeGenerator) refuseNestedPayload(arm *ast.MatchArm, pattern *ast.VariantPattern) {
	cg.globalErrors = append(cg.globalErrors, fmt.Errorf("codegen: %d:%d: the pattern %s nests a pattern inside a payload, which the C backend does not lower yet; bind the payload and match it in its own arm", arm.Token.Line, arm.Token.Column, pattern.String()))
}

// catchAllName is the name a catch-all arm binds (`| other => ...`), or ""
// for a wildcard and for `_`, which binds nothing.
func catchAllName(pattern ast.Pattern) string {
	if binding, ok := pattern.(*ast.BindingPattern); ok && binding.Name != nil && binding.Name.Value != "_" {
		return binding.Name.Value
	}
	return ""
}

// emitCatchAllBinding declares the name a catch-all arm binds: a copy of
// the scrutinee, of the checker's recorded type, visible to the arm body
// alone (docs/spec/30-adts-patterns.md). It returns the restore function
// for the local-type table. Before this, the arm read an undeclared C
// identifier.
func (cg *CodeGenerator) emitCatchAllBinding(pattern ast.Pattern, scrutinee ast.Expression, tc *typechecker.TypeChecker) func() {
	name := catchAllName(pattern)
	if name == "" {
		return func() {}
	}
	if ident, isIdent := scrutinee.(*ast.Identifier); isIdent && ident.Value == name {
		// `k ? 0 => 2 | k => k + 1`: the name already holds the scrutinee's
		// value. Declaring it again would read the new, uninitialized C
		// local (`i32 k = k;`).
		return func() {}
	}
	cType, container := cg.checkedCType(scrutinee, tc)
	if known := cg.localContainerOf(scrutinee); known.kind != containerUnknown {
		container = known
		if known.kind == containerADT && known.adtName != "" {
			cType = cg.cTypeName(known.adtName)
		}
	}
	cg.write(fmt.Sprintf("    %s %s = ", cType, cg.cVariable(name)))
	cg.emitExpressionFragment(scrutinee, tc)
	cg.output.WriteString(";\n")
	if cg.localTypes == nil {
		cg.localTypes = make(map[string]localContainer)
	}
	previous, existed := cg.localTypes[name]
	cg.localTypes[name] = container
	return func() {
		if existed {
			cg.localTypes[name] = previous
		} else {
			delete(cg.localTypes, name)
		}
	}
}

// checkedCType is an expression's C type from the checker's recorded type,
// with its local-container class; __typeof__ when the type has no C
// spelling, as for sequenced temporaries (sequenceTemporary).
func (cg *CodeGenerator) checkedCType(expr ast.Expression, tc *typechecker.TypeChecker) (string, localContainer) {
	var checked typechecker.Type
	if tc != nil {
		if tok, positioned := ast.ExpressionToken(expr); positioned {
			checked, _ = tc.ExpressionTypeAt(tok)
		}
		if checked == nil && tc.Env() != nil {
			checked = tc.Env().CheckedExpressionType(expr)
		}
	}
	if typeExpr, ok := checkedTypeExpression(checked); ok {
		return cg.parseTypeExpression(typeExpr), cg.classifyContainer(typeExpr)
	}
	if generic, isGeneric := checked.(*typechecker.GenericType); isGeneric {
		if typeExpr, ok := typechecker.ArgumentSpelling(generic); ok {
			if cType := cg.parseTypeExpression(typeExpr); cType != "void" {
				return cType, cg.classifyContainer(typeExpr)
			}
		}
	}
	return fmt.Sprintf("__typeof__( %s )", cg.fragmentText(expr, tc)), localContainer{kind: containerUnknown}
}

// Keep simple value arms in their existing expression form. A compound arm
// or a nested match needs statements; C99 has no block-valued expression.
func (cg *CodeGenerator) emitMatchArmReturn(body ast.Expression, tc *typechecker.TypeChecker) {
	if block, ok := body.(*ast.BlockExpression); ok && block.Block != nil {
		statements := block.Block.Statements
		compound := len(statements) != 1
		if len(statements) == 1 {
			if expr, ok := statements[0].(*ast.ExpressionStatement); ok {
				if expr.Discard {
					compound = true
				} else {
					switch expr.Expression.(type) {
					case *ast.MatchExpression, *ast.BlockExpression:
						compound = true
					case *ast.InvocationExpression:
						compound = cg.tailLoopFunction != nil || cg.tailGroup != nil || cg.returnsVoid
					}
				}
			} else {
				compound = true
			}
		}
		if compound {
			cg.emitFunctionBody(body, tc)
			return
		}
	}
	cg.emitExpression(body, tc)
}

// A non-identifier scrutinee is evaluated once. An identifier shadowed by
// a payload also needs a temporary because a C local is already in scope
// in its own initializer.
func (cg *CodeGenerator) prepareADTMatch(match *ast.MatchExpression, tc *typechecker.TypeChecker) *ast.MatchExpression {
	if tc == nil {
		return match
	}
	mangled, resolved := tc.MatchResolution(match)
	if !resolved || cg.adtTypes[mangled] == nil {
		return match
	}
	if id, ok := match.Scrutinee.(*ast.Identifier); ok && !match.BindsPayload(id.Value) {
		return match
	}
	tmp := fmt.Sprintf("oak__scrutinee_%d", cg.scrutineeCounter)
	cg.scrutineeCounter++
	cg.write(fmt.Sprintf("  %s %s = ", cg.cTypeName(mangled), cIdent(tmp)))
	cg.emitExpressionFragment(match.Scrutinee, tc)
	cg.output.WriteString(";\n")
	if cg.localTypes == nil {
		cg.localTypes = map[string]localContainer{}
	}
	cg.localTypes[tmp] = localContainer{kind: containerADT, adtName: mangled}
	hoisted := *match
	hoisted.Scrutinee = &ast.Identifier{Token: lineToken(match.Scrutinee), Value: tmp}
	return &hoisted
}

// emitMatchStatement emits a statement-position match (side-effecting
// arms) as tag-guarded statement blocks — the same structure as
// emitMatchReturn with bodies in statement position. Produced by the
// lowering hoist for value matches and by statement-position ADT matches.
func (cg *CodeGenerator) emitMatchStatement(match *ast.MatchExpression, tc *typechecker.TypeChecker) {
	cg.emitMatchBranches(match, tc, func(body ast.Expression) {
		if block, ok := body.(*ast.BlockExpression); ok && block.Block != nil {
			cg.emitBlockStatement(block.Block, tc, false)
		} else {
			cg.emitStatementExpression(body, tc)
		}
	})
}

// maxChainedArms is the number of arms of one match that the emitted C
// chains: an `else if` for each in a statement, a conditional operator for
// each in an expression. A C compiler reads either chain by recursion, one
// level for each link (docs/spec/90-backend.md section 15a), so a match
// with more arms is emitted as statements that stand side by side
// (emitMatchBranches), and is never one C expression (sequencer.sequence).
const maxChainedArms = 256

// emitMatchBranches selects one arm and supplies its lexical payload bindings.
//
// The arms are an `if` and an `else if` for each arm after it. A match of
// more than maxChainedArms arms is not chained: each guarded arm is an `if`
// of its own that ends in a jump past the last arm, so the arms stand side
// by side however many there are, and a later guard is still evaluated only
// when no arm before it matched.
func (cg *CodeGenerator) emitMatchBranches(match *ast.MatchExpression, tc *typechecker.TypeChecker, emitBody func(ast.Expression)) {
	if scrutinee := cg.sequence(match.Scrutinee, tc); scrutinee != match.Scrutinee {
		sequenced := *match
		sequenced.Scrutinee = scrutinee
		match = &sequenced
	}
	// Nested statement matches can reach codegen without IfStatement lowering.
	// Evaluate a Boolean condition once, before either arm can mutate its inputs.
	if _, _, isBool := match.BoolBranches(); isBool {
		cg.emitBoolBranches(match, tc, emitBody, false)
		return
	}
	if cg.captureMatchScrutinee(match) {
		prepared := *match
		prepared.Scrutinee = cg.hoist(match.Scrutinee, match.Scrutinee, tc)
		match = &prepared
	}
	match = cg.prepareADTMatch(match, tc)
	guarded := false
	// join is the label after the last arm of a match whose arms are not
	// chained.
	join := ""
	if len(match.Arms) > maxChainedArms {
		join = fmt.Sprintf("oak__join_%d", cg.seqCounter)
		cg.seqCounter++
		defer func() { cg.write(fmt.Sprintf("%s: ;\n", join)) }()
	}
	emitGuard := func() {
		if guarded && join == "" {
			cg.write("  else if ( ")
		} else {
			cg.write("  if ( ")
		}
		guarded = true
	}
	endArm := func() {
		if join != "" {
			cg.write(fmt.Sprintf("    goto %s;\n", join))
		}
		cg.write("  }\n")
	}
	for _, arm := range match.Arms {
		switch pattern := arm.Pattern.(type) {
		case *ast.LiteralPattern:
			emitGuard()
			cg.emitLiteralPatternTest(match.Scrutinee, pattern.Value, tc)
			cg.output.WriteString(" ) {\n")
			cg.indentLevel++
			emitBody(arm.Body)
			cg.indentLevel--
			endArm()
			continue
		case *ast.VariantPattern:
			info := cg.localContainerOf(match.Scrutinee)
			if info.kind != containerADT {
				if mangled, resolved := tc.MatchResolution(match); resolved {
					info = localContainer{kind: containerADT, adtName: mangled}
				} else {
					cg.write("  OAK_UNSUPPORTED_MATCH_SCRUTINEE;\n")
					return
				}
			}
			adt := cg.adtTypes[info.adtName]
			cName := cg.cTypeName(info.adtName)
			variantName := pattern.Variant.Value
			emitGuard()
			cg.emitExpressionFragment(match.Scrutinee, tc)
			cg.output.WriteString(".tag == " + variantTag(cName, variantName))
			cg.emitPayloadLiteralGuard(arm, adt, pattern, match.Scrutinee, tc)
			cg.output.WriteString(" ) {\n")
			restorePayload := func() {}
			if binding, ok := pattern.Payload.(*ast.BindingPattern); ok && binding.Name != nil {
				binder := "OAK_UNKNOWN_PAYLOAD " + cg.cVariable(binding.Name.Value)
				unit := false
				for _, variant := range adt.Variants {
					if variant.Name.Value == variantName && variant.Payload != nil {
						binder, unit = cg.payloadBinder(variant.Payload, cg.cVariable(binding.Name.Value))
						restorePayload = cg.bindMatchContainer(binding.Name.Value, variant.Payload)
					}
				}
				if unit {
					cg.write(fmt.Sprintf("    u8 %s = 0;\n", cg.cVariable(binding.Name.Value)))
				} else {
					cg.write(fmt.Sprintf("    %s = ", binder))
					cg.emitExpressionFragment(match.Scrutinee, tc)
					cg.output.WriteString(fmt.Sprintf(".payload.%s;\n", cIdent(variantName)))
				}
			}
			cg.indentLevel++
			emitBody(arm.Body)
			cg.indentLevel--
			restorePayload()
			endArm()
			continue
		}
		// A fallback executes only when no preceding arm matched. A
		// catch-all that names the scrutinee declares it in its own block.
		block := guarded || catchAllName(arm.Pattern) != ""
		if guarded && join == "" {
			cg.write("  else {\n")
		} else if block {
			cg.write("  {\n")
		}
		restore := cg.emitCatchAllBinding(arm.Pattern, match.Scrutinee, tc)
		if block {
			cg.indentLevel++
		}
		emitBody(arm.Body)
		restore()
		if block {
			cg.indentLevel--
			cg.write("  }\n")
		}
		return
	}
	// Every arm was guarded and none was a fallback. Exhaustiveness is
	// checked upstream, so the trailing branch is unreachable; emitting it
	// makes the C data flow total (a binding assigned in every arm is
	// assigned on every path the C compiler can see, so -Wall stays clean)
	// and turns the impossible fallthrough into a fail-stop, never UB.
	if guarded && join != "" {
		cg.write("  __builtin_trap(); /* unreachable: exhaustive match */\n")
	} else if guarded {
		cg.write("  else { __builtin_trap(); /* unreachable: exhaustive match */ }\n")
	}
}

// emitBoolBranches writes a Bool conditional as a C `if` and one of its
// arms as the `else`. A false arm that is itself a Bool conditional is
// emitted as an `else if` chain: the else block would contain only that
// one `if` (with or without its own else), and a brace around every level
// of a right-nested conditional is a brace the C compiler counts
// (docs/spec/90-backend.md section 15a). A condition that needs
// sequencing keeps its block: the temporaries are statements, and C has
// no place for them between `else` and `if`.
//
// chained says the caller has already written `else ` on the current
// line, so the `if` starts there instead of on an indented line.
func (cg *CodeGenerator) emitBoolBranches(match *ast.MatchExpression, tc *typechecker.TypeChecker, emitBody func(ast.Expression), chained bool) {
	trueBody, falseBody, _ := match.BoolBranches()
	if chained {
		cg.output.WriteString("if ( ")
	} else {
		cg.write("  if ( ")
	}
	cg.emitCondition(match.Scrutinee, tc)
	cg.output.WriteString(" ) {\n")
	cg.indentLevel++
	emitBody(trueBody)
	cg.indentLevel--
	if nested, ok := cg.flattenableElse(falseBody, tc); ok {
		cg.write("  } else ")
		cg.emitBoolBranches(nested, tc, emitBody, true)
		return
	}
	cg.write("  } else {\n")
	cg.indentLevel++
	emitBody(falseBody)
	cg.indentLevel--
	cg.write("  }\n")
}

// flattenableElse reports whether body is a Bool conditional whose C is
// exactly one `if` statement and can follow an `else` on the same line.
func (cg *CodeGenerator) flattenableElse(body ast.Expression, tc *typechecker.TypeChecker) (*ast.MatchExpression, bool) {
	match, ok := body.(*ast.MatchExpression)
	if !ok {
		return nil, false
	}
	if _, _, isBool := match.BoolBranches(); !isBool {
		return nil, false
	}
	// Sequencing the condition emits statements; they belong inside the
	// braces of an `else`, where the conditional is evaluated, and not
	// before the `if` of an `else if`.
	if cg.needsSequencing(match.Scrutinee, tc) {
		return nil, false
	}
	return match, true
}

// isLocalName reports whether name is a local (parameter or binding) of the
// function being emitted, which shadows a root function of the same name.
func (cg *CodeGenerator) isLocalName(name string) bool {
	_, isLocal := cg.localTypes[name]
	return isLocal
}

// Match payloads are scoped locals too. Preserve their declared container
// shape so record array fields keep bounds-checked indexing in each arm.
func (cg *CodeGenerator) bindMatchContainer(name string, typ ast.Expression) func() {
	if cg.localTypes == nil {
		cg.localTypes = make(map[string]localContainer)
	}
	previous, existed := cg.localTypes[name]
	cg.localTypes[name] = cg.classifyContainer(typ)
	return func() {
		if existed {
			cg.localTypes[name] = previous
		} else {
			delete(cg.localTypes, name)
		}
	}
}

// preEmitContainerTypes emits the view/span typedefs and their index helpers
// for every container type expression in the program, so later per-function
// emission never writes a typedef mid-function.
func (cg *CodeGenerator) preEmitContainerTypes(program *ast.Program) {
	var emit func(typeExpr ast.Expression)
	emit = func(typeExpr ast.Expression) {
		switch t := typeExpr.(type) {
		case *ast.FunctionTypeExpression:
			for _, parameter := range t.Parameters {
				emit(parameter)
			}
			emit(t.Return)
		case *ast.IndexExpression:
			info := cg.classifyContainer(t)
			switch info.kind {
			case containerView:
				cg.emitViewType(info.element)
			case containerSpan, containerBuffer:
				cg.emitSpanType(info.element)
			case containerOwnedArray:
				// Resolving the spelling places the wrapper typedef (and
				// the typedefs of nested element arrays) at file scope; an
				// inline view(&owner) or span(&owner) of the array — the
				// source of a view_as — needs the element's view and span
				// structs at file scope too.
				cg.parseTypeExpression(t)
				// Scalar elements included: a first `view(&owner)` nested in
				// an expression used to place the struct's typedef inside
				// that expression, which is not C.
				cg.emitViewType(info.element)
				cg.emitSpanType(info.element)
			}
		}
	}
	// A layout builtin names a type as well (docs/spec/40-records.md section
	// 6b). The checker took its bracket out of the tree, so the walk below
	// does not see it: an array, view or span it asks about is defined
	// here, from the answered queries.
	if cg.typeChecker != nil {
		for _, entry := range cg.typeChecker.AnsweredLayoutQueries() {
			if entry.Query.Type != nil {
				emit(entry.Query.Type)
			}
		}
	}
	walkTypePositions(program, emit, func(call *ast.InvocationExpression) {
		// A scalar cast can be an operand with no result type annotation.
		// Place its result descriptor before a function first names it.
		if cg.typeChecker == nil {
			return
		}
		id, ok := builtinCallee(call)
		if !ok {
			return
		}
		if id.Value == "view" || id.Value == "span" {
			// An inline projection, e.g. len(view(&owner)), may be the
			// only use of []T or [*]T in a program that declares only
			// the owner. Both spellings name their result type through
			// the checker, whether the argument is a name or &owner.
			typ, _ := cg.typeChecker.ExpressionTypeAt(call.Token)
			if array, ok := typ.(*typechecker.ArrayType); ok {
				element, known := checkedTypeExpression(array.ElementType)
				if !known {
					element, known = typechecker.ArgumentSpelling(array.ElementType)
				}
				if known {
					if id.Value == "view" {
						cg.emitViewType(cg.elementCType(element))
					} else {
						cg.emitSpanType(cg.elementCType(element))
					}
				}
			}
			return
		}
		if id.Value != "view_as" && id.Value != "span_as" {
			return
		}
		if cast, found := cg.typeChecker.ReinterpretationAt(call.Token); found {
			if id.Value == "view_as" {
				cg.emitViewType(cg.scalarCastElement(cast))
			} else {
				cg.emitSpanType(cg.scalarCastElement(cast))
			}
		}
	}, func(result ast.Expression) {
		// A function type that is a result is named here, at file scope,
		// before any prototype writes it (resultCType).
		cg.resultCType(result)
	}, func(literal *ast.ArrayLiteral) {
		if cg.typeChecker == nil {
			return
		}
		typ, ok := cg.typeChecker.ExpressionTypeAt(literal.Token)
		if !ok {
			return
		}
		typeExpr, ok := checkedTypeExpression(typ)
		if ok {
			emit(typeExpr)
		}
	})
	for _, stmt := range program.Statements {
		fn, isFunction := stmt.(*ast.FunctionStatement)
		if !isFunction {
			continue
		}
		for _, param := range fn.Parameters {
			if param.Variadic {
				cg.emitViewType(cg.elementCType(param.Type))
			}
		}
	}
}

// classifyContainer analyzes a type expression for element-access lowering.
func (cg *CodeGenerator) classifyContainer(typeExpr ast.Expression) localContainer {
	switch t := typeExpr.(type) {
	case *ast.Identifier:
		if t.Value == "string" {
			return localContainer{kind: containerString}
		}
		// A name the checker reads as a builtin type is that type where a
		// type is written, whatever the program declares under it
		// (docs/spec/20-types.md section 11.0c), and a builtin scalar is
		// no container. Asked for a declaration of the name first, a
		// local annotated `u64` beside `u64: type = u8 where value > 5`
		// was classed as the refinement, and the name a match bound to it
		// was declared with the refinement's C type: a byte for a value
		// of 64 bits, on every lane, where both provers decide the value
		// (requests note, D70).
		if typechecker.BuiltinType(t.Value) {
			return localContainer{kind: containerUnknown}
		}
		if _, isADT := cg.adtTypes[t.Value]; isADT {
			return localContainer{kind: containerADT, adtName: t.Value}
		}
	case *ast.IndexExpression:
		if base, ok := t.Left.(*ast.Identifier); ok && base.Value == "Str" {
			return localContainer{kind: containerString}
		}
		if element, isBuffer := bufferElementSyntax(t); isBuffer {
			return localContainer{kind: containerBuffer, element: cg.parseTypeExpression(element), elementType: element}
		}
		if mangled, isGeneric := cg.genericAnnotationName(t); isGeneric {
			return localContainer{kind: containerADT, adtName: mangled}
		}
		switch index := t.Index.(type) {
		case *ast.IntegerLiteral:
			return localContainer{
				kind:        containerOwnedArray,
				length:      index.Value,
				element:     cg.elementCType(t.Left),
				elementType: t.Left,
			}
		case *ast.Identifier:
			if index.Value == "" {
				return localContainer{kind: containerView, element: cg.elementCType(t.Left), elementType: t.Left}
			}
			if index.Value == "*" {
				return localContainer{kind: containerSpan, element: cg.elementCType(t.Left), elementType: t.Left}
			}
		}
	}
	return localContainer{kind: containerUnknown}
}

// buildLocalTypes indexes a function's parameters and local declarations for
// element-access lowering.
func (cg *CodeGenerator) buildLocalTypes(fn *ast.FunctionStatement) map[string]localContainer {
	table := make(map[string]localContainer)
	for _, param := range fn.Parameters {
		if param.Name == nil {
			continue
		}
		if param.Variadic {
			table[param.Name.Value] = localContainer{
				kind:    containerView,
				element: cg.elementCType(param.Type),
			}
			continue
		}
		table[param.Name.Value] = cg.classifyContainer(param.Type)
	}
	var walkStmt func(stmt ast.Statement)
	var walkExpr func(expr ast.Expression)
	walkStmt = func(stmt ast.Statement) {
		switch s := stmt.(type) {
		case *ast.VariableDeclaration:
			if s.Name != nil && s.Type != nil {
				table[s.Name.Value] = cg.classifyContainer(s.Type)
				// A `c.Fn[...]` local names a foreign function pointer
				// (docs/spec/92-ffi.md section 2.10); calls through it are
				// lowered as a cast to the annotated signature. Names are
				// unique within a function (no redeclaration), so the
				// annotation is looked up by name at the call.
				if fnExpr, isCFn := typechecker.CFnTypeExpression(s.Type); isCFn {
					if cg.foreignFnLocals == nil {
						cg.foreignFnLocals = make(map[string]*ast.FunctionTypeExpression)
					}
					cg.foreignFnLocals[s.Name.Value] = fnExpr
				}
			}
		case *ast.WhileStatement:
			if s.Body != nil {
				for _, inner := range s.Body.Statements {
					walkStmt(inner)
				}
			}
		case *ast.BlockStatement:
			for _, inner := range s.Statements {
				walkStmt(inner)
			}
		case *ast.UnsafeBlock:
			if s.Body != nil {
				for _, inner := range s.Body.Statements {
					walkStmt(inner)
				}
			}
		case *ast.ExpressionStatement:
			walkExpr(s.Expression)
		}
	}
	walkExpr = func(expr ast.Expression) {
		if block, ok := expr.(*ast.BlockExpression); ok && block.Block != nil {
			for _, inner := range block.Block.Statements {
				walkStmt(inner)
			}
		}
	}
	if fn.Body != nil {
		walkExpr(fn.Body)
		if inv, ok := fn.Body.(*ast.InvocationExpression); ok {
			_ = inv
		}
	}
	return table
}

// localContainerOf resolves the container represented by an expression.
// Unknown receivers stay unsupported.
func (cg *CodeGenerator) localContainerOf(expr ast.Expression) localContainer {
	if info := cg.spelledContainerOf(expr); info.kind != containerUnknown {
		return info
	}
	// What the spelling does not say, the checker did: it gave the
	// expression a type, the type a temporary that held it would be
	// declared with (temporaryType). A conditional, a match or a block has
	// no spelling to read a container off, and neither has a call through
	// a function value or a string literal. Indexed, sliced, measured or
	// stored through where it stands, each was an unknown container, and
	// the access was written as a name the C compiler stops on
	// (OAK_UNSUPPORTED_INDEX_TARGET, OAK_UNSUPPORTED_LEN_TARGET) for a
	// program `oak vet` accepts.
	return cg.checkedContainerOf(expr)
}

// spelledContainerOf reads the container off the way an expression is
// written: a name, a literal with its type, a borrow or a derivation of
// one, a call to a function of the program, an element, a field.
func (cg *CodeGenerator) spelledContainerOf(expr ast.Expression) localContainer {
	// A typed list literal is the container its shape states: `[]T{ ... }`
	// a view of its own storage, `[N]T{ ... }` an owned array. A bare
	// literal that no context typed arrives here as the first: the
	// lowering gives it the view the checker made of it
	// (docs/spec/90-backend.md section 6a). Measured or indexed where it
	// stands (`len([a, b])`, `[a, b][i]`), it was an unknown container.
	if literal, ok := expr.(*ast.ArrayLiteral); ok && literal.Type != nil {
		return cg.classifyContainer(literal.Type)
	}
	if call, ok := expr.(*ast.InvocationExpression); ok {
		if id, ok := builtinCallee(call); ok {
			switch id.Value {
			case "str_from_utf8":
				return localContainer{kind: containerString}
			case "str_bytes":
				return localContainer{kind: containerView, element: "u8"}
			case "subslice":
				if len(call.Arguments) == 3 {
					// subslice returns its receiver's view or span type, including
					// when the descriptor flows directly to len or another access.
					info := cg.localContainerOf(call.Arguments[0])
					if info.kind == containerView || info.kind == containerSpan {
						return info
					}
					return localContainer{kind: containerUnknown}
				}
			case "view_as", "span_as":
				if cg.typeChecker != nil {
					if cast, found := cg.typeChecker.ReinterpretationAt(call.Token); found {
						kind := containerView
						if id.Value == "span_as" {
							kind = containerSpan
						}
						return localContainer{kind: kind, element: cg.scalarCastElement(cast)}
					}
				}
			}
		}
		// An inline borrow construction (`view(&x)`, `span(&x)`) classifies as
		// the view or span of x's element type, so slicing or measuring it in
		// expression position lowers through the same checked helpers a named
		// view uses.
		if id, ok := builtinCallee(call); ok && (id.Value == "view" || id.Value == "span") && len(call.Arguments) == 1 {
			if source := ast.ViewedSpan(call); source != nil {
				inner := cg.localContainerOf(source)
				if inner.kind == containerSpan {
					return localContainer{kind: containerView, element: inner.element}
				}
			}
			if prefix, ok := call.Arguments[0].(*ast.PrefixExpression); ok && prefix.Operator == "&" {
				inner := cg.localContainerOf(prefix.Right)
				if inner.kind == containerOwnedArray || inner.kind == containerBuffer {
					kind := containerView
					if id.Value == "span" {
						kind = containerSpan
					}
					return localContainer{kind: kind, element: inner.element, elementType: inner.elementType}
				}
			}
		}
		if isCoreSlice(call) {
			info := cg.localContainerOf(call.Arguments[0])
			switch info.kind {
			case containerOwnedArray:
				return localContainer{kind: containerView, element: info.element, elementType: info.elementType}
			case containerView, containerSpan:
				return info
			}
			return localContainer{kind: containerUnknown}
		}
		if isCoreIndex(call) {
			return cg.localContainerOf(&ast.IndexExpression{Left: call.Arguments[0], Index: call.Arguments[1]})
		}
		// A call to a program function classifies by its declared return
		// type: a region-indexed function returning a view
		// (docs/spec/50-borrowing.md section 8c) is indexed like the view.
		if id, ok := declaredCallee(call); ok && cg.programFunctions != nil {
			if fn, declared := cg.programFunctions[id.Value]; declared && fn.ReturnType != nil {
				if info := cg.classifyContainer(fn.ReturnType); info.kind != containerUnknown {
					return info
				}
			}
		}
	}
	if index, ok := expr.(*ast.IndexExpression); ok && !index.Dot {
		base := cg.localContainerOf(index.Left)
		if base.kind == containerOwnedArray || base.kind == containerView || base.kind == containerSpan {
			// An element that is itself a container (a row of a [N][M]T
			// grid, a view of arrays) classifies by its declared type.
			if base.elementType != nil {
				if element := cg.classifyContainer(base.elementType); element.kind != containerUnknown {
					return element
				}
			}
			if name, exists := cg.declaredTypeNamed(base.element); exists {
				return localContainer{kind: containerADT, adtName: name}
			}
		}
	}
	// Record-field access paths resolve through the record's declared
	// field type: ring.buffer classifies as the [N]T it was declared as.
	if access, isAccess := expr.(*ast.IndexExpression); isAccess && access.Dot {
		base := cg.localContainerOf(access.Left)
		fieldIdent, isIdent := access.Index.(*ast.Identifier)
		if base.kind == containerADT && isIdent {
			if recordDecl, known := cg.adtTypes[base.adtName]; known {
				if recordLit, isRecord := recordDefinitionShape(recordDecl); isRecord {
					if fieldType, declared := recordLit.Fields[fieldIdent.Value]; declared {
						return cg.classifyContainer(fieldType)
					}
				}
			}
		}
		return localContainer{kind: containerUnknown}
	}
	ident, ok := expr.(*ast.Identifier)
	if !ok {
		return localContainer{kind: containerUnknown}
	}
	if cg.localTypes != nil {
		if info, isLocal := cg.localTypes[ident.Value]; isLocal && info.kind != containerUnknown {
			return info
		}
	}
	// Static globals: no-shadowing makes the fallback unambiguous.
	if info, isGlobal := cg.globalTypes[ident.Value]; isGlobal {
		return info
	}
	return localContainer{kind: containerUnknown}
}

// checkedContainerOf classifies an expression by the type the checker
// recorded for it: for the node, and for a node the lowering or the
// sequencing pass rebuilt, at its token, as a temporary's type is found.
//
// The type is spelled as the declaration of a binding of that type would
// spell it, and classified as that declaration is. An element that is a
// function type or an instance of a generic sum has no spelling among the
// names a temporary is declared with (checkedTypeExpression); it takes the
// one an inferred callable's signature has (callableTypeExpression), so a
// conditional of `[2](u16) -> u16` arrays is the array it is.
func (cg *CodeGenerator) checkedContainerOf(expr ast.Expression) localContainer {
	tc := cg.typeChecker
	if expr == nil || tc == nil || tc.Env() == nil {
		return localContainer{kind: containerUnknown}
	}
	checked := tc.Env().CheckedExpressionType(expr)
	if checked == nil {
		if tok, positioned := ast.ExpressionToken(expr); positioned {
			checked, _ = tc.ExpressionTypeAt(tok)
		}
	}
	if checked == nil {
		return localContainer{kind: containerUnknown}
	}
	typeExpr, ok := callableTypeExpression(checked)
	if !ok {
		return localContainer{kind: containerUnknown}
	}
	return cg.classifyContainer(typeExpr)
}

// declaredTypeNamed finds the declared type whose C name is cName: the
// inverse of cTypeName over the program's types, for an element known only
// by its C spelling.
func (cg *CodeGenerator) declaredTypeNamed(cName string) (string, bool) {
	if !strings.HasPrefix(cName, "oak_") {
		return "", false
	}
	for name := range cg.adtTypes {
		if cg.cTypeName(name) == cName {
			return name, true
		}
	}
	return "", false
}

// primitiveCasts maps primitive constructor names to their C cast targets.
var primitiveCasts = map[string]string{
	"u8": "u8", "u16": "u16", "u32": "u32", "u64": "u64", "u128": "u128",
	"i8": "i8", "i16": "i16", "i32": "i32", "i64": "i64",
	"byte": "u8", "rune": "u32",
	// f64(x: f32) is the one implicit floating-point move, an exact
	// widening; f32(literal) types the literal (docs/spec/20-types.md 11.3.4).
	"f32": "f32", "f64": "f64",
}

// emitCoreIndex lowers core_index(seq, i) to the bounds-checked access for
// the container kind (docs/spec/50-borrowing.md: out-of-range access is
// never undefined behavior). Unknown containers fail closed with a marker
// the C compiler rejects.
func (cg *CodeGenerator) emitCoreIndex(call *ast.InvocationExpression, tc *typechecker.TypeChecker) {
	seq, index := call.Arguments[0], call.Arguments[1]
	info := cg.localContainerOf(seq)
	// A proven access (typechecker/extents.go) needs no runtime check: the
	// fact that bounds it dominates this position.
	if tc != nil && tc.IndexProven(call.Token) {
		switch info.kind {
		case containerView, containerSpan:
			cg.output.WriteString("( ")
			cg.emitExpressionFragment(seq, tc)
			cg.output.WriteString(" ).base[ ")
			cg.emitExpressionFragment(index, tc)
			cg.output.WriteString(" ]")
			return
		case containerOwnedArray:
			cg.emitExpressionFragment(seq, tc)
			cg.output.WriteString(".v[ ")
			cg.emitExpressionFragment(index, tc)
			cg.output.WriteString(" ]")
			return
		}
	}
	if (info.kind == containerView || info.kind == containerSpan) && strings.HasPrefix(info.element, "oak_") {
		// A record element is read in place — the checked index selects
		// the element, and the field read that follows reads through it —
		// never returned by value from a helper: a 400 KiB state record
		// behind a span is one live instance, not a copy per read (the OS
		// pilot's R1; docs/spec/50-borrowing.md section 8e).
		if _, named := seq.(*ast.Identifier); !named {
			// A view or span that is not a name (`pick(v)[i].x`) is
			// evaluated once, into a checked element pointer. Spelled for
			// the base and again for the length, the check and the read
			// saw two different views (docs/spec/10-syntax.md section 3d).
			cg.output.WriteString("(*" + cg.elementAtHelper(info) + "( ")
			cg.emitExpressionFragment(seq, tc)
			cg.output.WriteString(", (u64)( ")
			cg.emitExpressionFragment(index, tc)
			cg.output.WriteString(" ) ))")
			return
		}
		cg.output.WriteString("( ")
		cg.emitExpressionFragment(seq, tc)
		cg.output.WriteString(" ).base[ oak_lv_idx( (u64)( ")
		cg.emitExpressionFragment(index, tc)
		cg.output.WriteString(" ), (u64)( ( ")
		cg.emitExpressionFragment(seq, tc)
		cg.output.WriteString(" ).len ) ) ]")
		return
	}
	switch info.kind {
	case containerView:
		cg.output.WriteString(fmt.Sprintf("oak_view_index_%s( ", cg.elementIdent(info.element)))
		cg.emitExpressionFragment(seq, tc)
		cg.output.WriteString(", (u64)( ")
		cg.emitExpressionFragment(index, tc)
		cg.output.WriteString(" ) )")
	case containerSpan:
		cg.output.WriteString(fmt.Sprintf("oak_span_index_%s( ", cg.elementIdent(info.element)))
		cg.emitExpressionFragment(seq, tc)
		cg.output.WriteString(", (u64)( ")
		cg.emitExpressionFragment(index, tc)
		cg.output.WriteString(" ) )")
	case containerOwnedArray:
		if strings.HasPrefix(info.element, "oak_") {
			// Keep the aggregate element in place. oak_lv_idx checks the
			// index before a subsequent indexing operation or field read.
			cg.emitExpressionFragment(seq, tc)
			cg.output.WriteString(fmt.Sprintf(".v[ oak_lv_idx( (u64)( "))
			cg.emitExpressionFragment(index, tc)
			cg.output.WriteString(fmt.Sprintf(" ), %d ) ]", info.length))
			return
		}
		cg.output.WriteString("oak_0index( ")
		if _, isLiteral := seq.(*ast.ArrayLiteral); isLiteral {
			// oak_0index is a macro, and the braces of a compound literal
			// do not group its commas for the preprocessor.
			cg.output.WriteString("( ")
			cg.emitExpressionFragment(seq, tc)
			cg.output.WriteString(" )")
		} else {
			cg.emitExpressionFragment(seq, tc)
		}
		cg.output.WriteString(fmt.Sprintf(".v, %d, (u64)( ", info.length))
		cg.emitExpressionFragment(index, tc)
		cg.output.WriteString(" ) )")
	default:
		cg.output.WriteString("OAK_UNSUPPORTED_INDEX_TARGET")
	}
}

// emitBorrowConstruction lowers view(&owner) / span(&owner) to a struct
// literal over the owned array's storage with its static length. Unknown
// owners fail closed.
func (cg *CodeGenerator) emitBorrowConstruction(kind string, call *ast.InvocationExpression, tc *typechecker.TypeChecker) {
	if source := ast.ViewedSpan(call); source != nil {
		info := cg.localContainerOf(source)
		if info.kind == containerSpan {
			cg.output.WriteString("(" + cg.emitViewType(info.element) + "){ ")
			cg.emitExpressionFragment(source, tc)
			cg.output.WriteString(".base, ")
			cg.emitExpressionFragment(source, tc)
			cg.output.WriteString(".len }")
			return
		}
	}
	prefix, ok := call.Arguments[0].(*ast.PrefixExpression)
	if !ok || prefix.Operator != "&" {
		cg.output.WriteString("OAK_UNSUPPORTED_BORROW_SOURCE")
		return
	}
	info := cg.localContainerOf(prefix.Right)
	if info.kind != containerOwnedArray && info.kind != containerBuffer {
		cg.output.WriteString("OAK_UNSUPPORTED_BORROW_SOURCE")
		return
	}
	structName := ""
	if kind == "view" {
		structName = cg.emitViewType(info.element)
	} else {
		structName = cg.emitSpanType(info.element)
	}
	if info.kind == containerBuffer {
		// A buffer is already a {base, len} pair (docs/spec/92-ffi.md
		// section 2.8): the borrow copies the pointer and the count.
		cg.output.WriteString(fmt.Sprintf("(%s){ ( ", structName))
		cg.emitExpressionFragment(prefix.Right, tc)
		cg.output.WriteString(" ).base, ( ")
		cg.emitExpressionFragment(prefix.Right, tc)
		cg.output.WriteString(" ).len }")
		return
	}
	cg.output.WriteString(fmt.Sprintf("(%s){ ", structName))
	cg.emitExpressionFragment(prefix.Right, tc)
	cg.output.WriteString(fmt.Sprintf(".v, %d }", info.length))
}

// emitLen lowers len(x): static length for owned arrays, the len field for
// views, spans, and strings.
func (cg *CodeGenerator) emitLen(call *ast.InvocationExpression, tc *typechecker.TypeChecker) {
	seq := call.Arguments[0]
	info := cg.localContainerOf(seq)
	switch info.kind {
	case containerOwnedArray:
		if _, local := seq.(*ast.Identifier); local {
			cg.output.WriteString(fmt.Sprintf("%d", info.length))
		} else {
			// The result is static, but the operand may call, mutate or trap.
			cg.output.WriteString("((void)(")
			cg.emitExpressionFragment(seq, tc)
			cg.output.WriteString(fmt.Sprintf("), %d)", info.length))
		}
	case containerView, containerSpan, containerString, containerBuffer:
		cg.output.WriteString("((u32)( ")
		cg.emitExpressionFragment(seq, tc)
		cg.output.WriteString(" ).len)")
	default:
		cg.output.WriteString("OAK_UNSUPPORTED_LEN_TARGET")
	}
}

// programReturnsNever reports whether any function declares the never
// result — the pay-for-use condition for the bottom carrier typedef.
func programReturnsNever(program *ast.Program) bool {
	for _, stmt := range program.Statements {
		if fn, ok := stmt.(*ast.FunctionStatement); ok && fn.ReturnType != nil && fn.ReturnType.String() == "never" {
			return true
		}
	}
	return false
}

// emitLayoutBuiltin emits size_of/align_of/offset_of over the real emitted
// type, address_of as the code symbol's address, and static_assert as a
// compile-time check (a negative array size in a sizeof type is a C
// constraint violation, so a false condition fails the build). Reports
// whether the invocation was one of these.
//
// Oak decides every static_assert before this backend runs
// (compiler/static_assert.go, docs/spec/40-records.md section 6b). A claim
// that holds is removed, or left as `static_assert(true)` where its
// statement yields its block's value, so the C compiler never evaluates a
// claim's arithmetic; the numbers the claim read are asserted separately
// (emitLayoutAgreement). Only a pipeline that runs this emitter without
// that stage hands the C compiler a claim to check.
func (cg *CodeGenerator) emitLayoutBuiltin(ident *ast.Identifier, e *ast.InvocationExpression, tc *typechecker.TypeChecker) bool {
	switch ident.Value {
	case "address_of":
		if len(e.Arguments) != 1 {
			return false
		}
		target, ok := e.Arguments[0].(*ast.Identifier)
		if !ok {
			return false
		}
		cg.output.WriteString(fmt.Sprintf("((u64)(uintptr_t)&%s)", cg.functionSymbol(target.Value)))
		return true
	case "static_assert":
		if len(e.Arguments) != 1 {
			return false
		}
		cg.output.WriteString("((void)sizeof(char[ (")
		cg.emitConstantExpression(e.Arguments[0], tc)
		cg.output.WriteString(") ? 1 : -1 ]))")
		return true
	case "size_of", "align_of", "offset_of":
		query, ok := tc.LayoutQueryAt(ident.Token)
		if !ok {
			cg.output.WriteString("OAK_UNRESOLVED_LAYOUT_QUERY")
			return true
		}
		typeName := query.TypeName
		switch {
		case query.Type != nil:
			// An array, a view, a span, an atomic cell: the C type this
			// backend gives the type wherever a declaration names it.
			typeName = cg.parseTypeExpression(query.Type)
		case query.Record:
			typeName = cg.cTypeName(query.TypeName)
		default:
			// A name of the target's width (int, uint, ptr, uptr) is no
			// type of C. The query is written through the fixed-width
			// name the checker reads it as, which is how the layout model
			// answers it (compiler/layout_queries.go, primitive) and how
			// this backend writes the type wherever a declaration names
			// it, so the built program returns what a static_assert
			// decides. A name the table of field representations holds is
			// a typedef of the support code and is written as it is.
			if _, placed := semir.FieldRepresentations[query.TypeName]; !placed {
				if fixed := tc.FixedWidthName(query.TypeName); fixed != "" {
					typeName = fixed
				}
			}
		}
		switch query.Kind {
		case "size_of":
			cg.output.WriteString(fmt.Sprintf("((u32)sizeof(%s))", typeName))
		case "align_of":
			cg.output.WriteString(fmt.Sprintf("((u32)_Alignof(%s))", typeName))
		case "offset_of":
			cg.output.WriteString(fmt.Sprintf("((u32)offsetof(%s, %s))", typeName, cIdent(query.Field)))
		}
		return true
	}
	return false
}

// emitConstantExpression emits an expression that C must accept as an
// integer constant expression: arithmetic stays a plain operator there.
func (cg *CodeGenerator) emitConstantExpression(expr ast.Expression, tc *typechecker.TypeChecker) {
	previous := cg.constantContext
	cg.constantContext = true
	cg.emitExpressionFragment(expr, tc)
	cg.constantContext = previous
}

// emitStaticAsserts emits top-level static_assert statements as typedef
// assertions once every type and global they may mention exists. The Check
// stage removes every top-level claim it decided (compiler/static_assert.go),
// so none reaches here through it.
func (cg *CodeGenerator) emitStaticAsserts(program *ast.Program, tc *typechecker.TypeChecker) {
	count := 0
	for _, stmt := range program.Statements {
		exprStmt, ok := stmt.(*ast.ExpressionStatement)
		if !ok {
			continue
		}
		call, ok := exprStmt.Expression.(*ast.InvocationExpression)
		if !ok || len(call.Arguments) != 1 {
			continue
		}
		if !builtinCall(call, "static_assert") {
			continue
		}
		if count == 0 {
			cg.write("/* static_assert: the C compiler ratifies each layout claim */\n")
		}
		cg.write(fmt.Sprintf("typedef char oak_static_assert_%d[ (", count))
		cg.emitConstantExpression(call.Arguments[0], tc)
		cg.write(") ? 1 : -1 ];\n")
		count++
	}
	if count > 0 {
		cg.write("\n")
	}
}

// SetAsmFunctions supplies the checked asm-unit functions to emit.
func (cg *CodeGenerator) SetAsmFunctions(functions []*asm.Function) {
	cg.asmFunctions = functions
}

// SetNativeAsm selects the native realization of asm units: the Oak
// assembler encodes them into a companion object and the C keeps only
// their prototypes (docs/spec/94-assembler.md §9).
// SetStrictAdmission makes the lock-free admission block unconditional: the
// strict profile's zero-warning posture extends to the C build, which then
// cannot accept a locked atomic fallback with OAK_ATOMIC_ACCEPT_LOCKED
// (docs/spec/65-machine-memory.md §6, 85-discipline.md §7).
func (cg *CodeGenerator) SetStrictAdmission(strict bool) {
	cg.strictAdmission = strict
}

func (cg *CodeGenerator) SetNativeAsm(native bool) {
	cg.nativeAsm = native
}

// SetTailGroups names the tail cycles to merge into one engine each: the
// groups the discipline analysis found on the checked tree
// (discipline.Result.TrampolineGroups), which the compile pipeline's gate
// accepted without recording OAK-D0102. The generator merges exactly these.
// Deciding again on the lowered tree could come to another answer: lowering
// copies the expressions it rewrites, the checker's types are recorded for
// the originals, and a call through a compound callee whose type is lost
// reaches every function of its arity that is used as a value. A cycle
// joined that way to functions that never reach it was left as calls, with
// nothing recorded (docs/spec/85-discipline.md section 2).
func (cg *CodeGenerator) SetTailGroups(groups [][]string) {
	cg.givenTailGroups = groups
	cg.tailGroupsGiven = true
}

// declaresEvery reports whether the program being emitted declares every
// member of a tail group as a package function.
func (cg *CodeGenerator) declaresEvery(group []string) bool {
	for _, member := range group {
		if fn := cg.programFunctions[member]; fn == nil || fn.Receiver != nil {
			return false
		}
	}
	return len(group) != 0
}

// CFunctionName is the C symbol of an Oak function in this package — the
// name the companion object defines and its relocations reference.
func (cg *CodeGenerator) CFunctionName(oakName string) string {
	return cg.cFunctionName(oakName)
}

// emitAsmUnits emits every asm-unit function as a top-level assembly block
// under the C symbol its Oak prototype declared (docs/spec/94-assembler.md).
func (cg *CodeGenerator) emitAsmUnits() {
	if len(cg.asmFunctions) == 0 {
		return
	}
	if cg.nativeAsm {
		for _, fn := range cg.asmFunctions {
			if _, isRealization := cg.realizationFeature[fn.Name]; isRealization {
				fn.Inert = true
			}
			cg.write(asm.EmitCExtern(fn, cg.cFunctionName(fn.Name)))
		}
		return
	}
	cg.write(asm.CPrelude)
	cg.write("\n")
	for _, fn := range cg.asmFunctions {
		if _, isRealization := cg.realizationFeature[fn.Name]; isRealization {
			fn.Inert = true
		}
		cg.write(asm.EmitCWithTables(fn, cg.cFunctionName(fn.Name), cg.AsmSymbol, func(symbol string) string {
			return cg.globalSymbol(asm.TableName(symbol))
		}))
	}
}

// emitFunctionPrototypes forward-declares every top-level function so calls
// are order-independent in the emitted C.
// inlineHelperLines bounds the source span of a forced-inline helper.
const inlineHelperLines = 12

// computeInlineHelpers decides which functions are emitted as forced-inline
// helpers (docs/spec/90-backend.md section 9): private (not pub), named,
// non-generic, non-method, with an Oak body, calling no user function,
// containing no loop, and at most inlineHelperLines long. Exported and
// extern/asm-backed functions keep external linkage.
func (cg *CodeGenerator) computeInlineHelpers(program *ast.Program) {
	cg.inlineHelpers = make(map[string]bool)
	valueUses := functionValueUses(program)
	functions := make(map[string]*ast.FunctionStatement)
	for _, stmt := range program.Statements {
		if fn, ok := stmt.(*ast.FunctionStatement); ok && fn.Name != nil && fn.Receiver == nil {
			functions[fn.Name.Value] = fn
		}
	}
	for name, fn := range functions {
		if fn.Receiver != nil || fn.ExternSymbol != "" || fn.AsmBacked || fn.NativeBacked || fn.Body == nil ||
			fn.Exported || len(fn.TypeParams) > 0 || name == cg.entryFunction || valueUses[name] {
			continue
		}
		// A function declared inside a body is in this list under the
		// emitter's name, and the program names it where it stands
		// (codegen/local_functions.go). A use of it as a value is
		// recorded under that name, and GCC refuses to inline a call
		// through a pointer to a forced-inline function.
		if written, local := cg.local.written[fn]; local && valueUses[written.Name.Value] {
			continue
		}
		// A function an extern binding names by its C name is called
		// through its symbol, and a forced-inline helper has none.
		if cg.boundSymbols[cg.cFunctionName(name)] {
			continue
		}
		if fn.EndToken.Line <= 0 || fn.EndToken.Line-fn.Token.Line > inlineHelperLines {
			continue
		}
		if _, isMember := cg.trampolineMember[name]; isMember {
			continue
		}
		// A dispatch realization carries its feature's target attribute,
		// and GCC refuses to force a target-specific function inline into a
		// caller without the feature ("target specific option mismatch";
		// Clang accepts it), so the dispatch wrapper calls it instead.
		if _, isRealization := cg.realizationFeature[name]; isRealization {
			continue
		}
		if discipline.InlineHelperShape(fn, functions) {
			cg.inlineHelpers[name] = true
		}
	}
	// The derived JSON readers' hot helpers (compiler/codec_decode.go) are
	// forced inline wherever they are compiled in: the integer scanner and
	// its word arithmetic, whitespace skipping, the value boundary test,
	// and the decoded-key comparison sit inside every derived record
	// reader's loop, and a call there costs more than their bodies
	// (docs/spec/71-codecs.md section 19). They are exported and some
	// contain loops, so the shape rule above would not pick them.
	for _, name := range codecHotHelpers {
		fn := functions[name]
		if fn == nil || fn.Body == nil || fn.Receiver != nil || fn.ExternSymbol != "" || fn.AsmBacked ||
			fn.NativeBacked || len(fn.TypeParams) > 0 || valueUses[name] || cg.boundSymbols[cg.cFunctionName(name)] {
			continue
		}
		if _, isMember := cg.trampolineMember[name]; isMember {
			continue
		}
		if _, isRealization := cg.realizationFeature[name]; isRealization {
			continue
		}
		cg.inlineHelpers[name] = true
	}
}

// codecHotHelpers are the standard library functions the derived JSON
// record readers call on their hot path (stdlib/json.oak).
var codecHotHelpers = []string{
	"json_scan_integer", "json_non_digit_mask", "json_word_value", "json_non_digit_mask32", "json_word_value32", "json_digits_at",
	"json_skip_space", "json_value_boundary", "json_key_decoded_equal",
}

// linkage returns the storage-class prefix for a function's prototype and
// definition (docs/spec/90-backend.md section 9a). A function is a symbol
// of the object only when something names it by that symbol: an exported
// function, the entry function, any function of a unit that carries
// assembly, or one an extern binding of the program names (externalLinkage).
// Every other function is OAK_PRIVATE, which is `static`,
// so two Oak objects with a private function of one name link; and a
// forced-inline helper is OAK_INLINE, `static inline` with the
// always-inline attribute: every call inlines at every optimization level.
func (cg *CodeGenerator) linkage(fn *ast.FunctionStatement) string {
	if fn.Receiver == nil && cg.inlineHelpers[fn.Name.Value] {
		return "OAK_INLINE "
	}
	if cg.externalLinkage(fn) {
		return ""
	}
	return "OAK_PRIVATE "
}

// externalLinkage reports whether a function's definition is a symbol other
// objects link against (docs/spec/90-backend.md section 9a,
// docs/spec/92-ffi.md section 2.9):
//
//   - a `pub` function of the root package without an export marker, which
//     is exported under its C name. A function with a marker is exported by
//     its wrapper (emitExportWrappers) and is itself internal. The core
//     prelude is spliced into the root's statements and is no part of the
//     root's surface, and neither is an imported package;
//   - the entry function: the start code of a freestanding image calls it
//     by its symbol, past the C `main` that wraps it;
//   - every function of a unit that carries assembly: an asm unit or a
//     natively lowered body is assembled apart from the C text and names
//     the functions it calls, and the ones it defines, by symbol;
//   - a function whose C name an extern binding of the program names: the
//     binding's declaration reaches it through the symbol, by an assembler
//     label, and not through the C identifier (docs/spec/92-ffi.md section
//     2.3).
func (cg *CodeGenerator) externalLinkage(fn *ast.FunctionStatement) bool {
	if cg.assemblyLinked {
		return true
	}
	if fn == nil || fn.Name == nil || fn.Receiver != nil || len(fn.TypeParams) != 0 {
		return false
	}
	if fn.Name.Value == cg.entryFunction || cg.boundSymbols[cg.cFunctionName(fn.Name.Value)] {
		return true
	}
	return rootExport(fn) && fn.ExportSymbol == ""
}

// ExportedSymbols are the symbols of the program other objects link
// against when one object holds all of it and no C wraps it (the Oak
// assembler's object, compiler.EmitNativeObject): the root package's `pub`
// functions and the entry function, under their C names
// (docs/spec/92-ffi.md section 2.9, docs/spec/90-backend.md section 9a).
// The object defines no forwarding function for an `export("symbol")`
// marker, so a marked function is reached by its own C name there, from
// whichever package declares it.
func ExportedSymbols(program *ast.Program, packageName, entry string) map[string]bool {
	exported := map[string]bool{}
	if program == nil {
		return exported
	}
	for _, stmt := range program.Statements {
		fn, ok := stmt.(*ast.FunctionStatement)
		if !ok || fn.Name == nil || fn.Receiver != nil {
			continue
		}
		if rootExport(fn) || fn.ExportSymbol != "" || fn.Name.Value == entry {
			exported[cSymbol(packageName, fn.Name.Value)] = true
		}
	}
	return exported
}

// programCarriesAssembly reports whether a body of the program is realized
// by assembly: an asm-backed declaration or a natively lowered function.
func programCarriesAssembly(program *ast.Program) bool {
	for _, stmt := range program.Statements {
		if fn, ok := stmt.(*ast.FunctionStatement); ok && (fn.AsmBacked || fn.NativeBacked) {
			return true
		}
	}
	return false
}

// rootExport reports whether a function is a `pub` function the root
// package itself declares: not one of an imported package, whose names the
// elaborator mangled, and not one of the standard prelude, whose tokens
// carry the prelude's package (compiler/stdlib.go).
func rootExport(fn *ast.FunctionStatement) bool {
	if fn == nil || fn.Name == nil || !fn.Exported || fn.Receiver != nil || fn.ExternSymbol != "" || len(fn.TypeParams) != 0 {
		return false
	}
	if _, _, mangled := modules.Demangle(fn.Name.Value); mangled {
		return false
	}
	return !strings.HasPrefix(fn.Token.SemanticContext, "std#") && !strings.HasPrefix(fn.Name.Token.SemanticContext, "std#")
}

func (cg *CodeGenerator) emitFunctionPrototypes(program *ast.Program) {
	cg.computeInlineHelpers(program)
	emitted := false
	for _, stmt := range program.Statements {
		fn, ok := stmt.(*ast.FunctionStatement)
		if !ok || fn.Name == nil {
			continue
		}
		cName := cg.cFunctionName(fn.Name.Value)
		if fn.Receiver != nil {
			identity, isMethod := methodIdentity(fn)
			if !isMethod {
				continue
			}
			typeName, method, _ := strings.Cut(identity, "::")
			cName = cg.cMethodName(typeName, method)
		}
		if !emitted {
			// A sanitized build defines OAK_INLINE without always_inline so
			// each Oak function keeps its own frame and line in a report
			// (toolchain.Sanitizers.CompileFlags).
			if cg.assemblyLinked {
				// Assembly may call a helper by its symbol, so the definition
				// is emitted whether or not the C calls it: C99 extern inline.
				cg.write("/* forward declarations; OAK_INLINE marks private leaf helpers the C\n   compiler must inline at every optimization level (the external\n   definition is still emitted: C99 extern inline) */\n")
				cg.write("#ifndef OAK_INLINE\n#define OAK_INLINE extern inline __attribute__((always_inline))\n#endif\n")
			} else {
				cg.write("/* forward declarations; OAK_PRIVATE marks a function nothing outside this\n   file names, and OAK_INLINE a private leaf helper the C compiler must\n   inline at every optimization level */\n")
				cg.write("#ifndef OAK_INLINE\n#ifdef OAK_ALL_SYMBOLS\n#define OAK_INLINE extern inline __attribute__((always_inline))\n#else\n#define OAK_INLINE static inline __attribute__((always_inline))\n#endif\n#endif\n")
			}
			emitted = true
		}
		// An extern binding declares the foreign symbol it asserts
		// (docs/spec/92-ffi.md section 2.3) instead of an Oak prototype.
		if fn.ExternSymbol != "" {
			cg.emitExternPrototype(fn)
			continue
		}
		returnType := cg.resultCType(fn.ReturnType)
		attribute := ""
		if feature, isRealization := cg.realizationFeature[fn.Name.Value]; isRealization && fn.Receiver == nil {
			cg.write(fmt.Sprintf("#if (%s) && (defined(%s) || %s)\n", dispatchArchCondition(feature.Arch), feature.BaselineMacro, dispatchMacro(feature)))
			attribute = feature.Attribute + " "
		}
		cg.write(fmt.Sprintf("%s%s%s %s( ", cg.linkage(fn), attribute, returnType, cName))
		if fn.Receiver != nil {
			cg.write(cg.cParameter(fn.Receiver.Type, fn.Receiver.Name.Value))
			if len(fn.Parameters) > 0 {
				cg.write(", ")
			}
		} else if len(fn.Parameters) == 0 {
			cg.write("void")
		}
		for i, param := range fn.Parameters {
			if param.Variadic {
				viewType := cg.emitViewType(cg.elementCType(param.Type))
				cg.write(fmt.Sprintf("%s %s", viewType, cg.cVariable(param.Name.Value)))
			} else {
				cg.write(cg.cParameter(param.Type, param.Name.Value))
			}
			if i < len(fn.Parameters)-1 {
				cg.write(", ")
			}
		}
		cg.write(" );\n")
		if attribute != "" {
			cg.write("#endif\n")
		}
		if fn.NativeBacked && vectorContract(fn) {
			cg.emitVectorEntryPrototype(fn)
		}
		// An explicit C ABI export is a second entry point with the
		// declared symbol (docs/spec/92-ffi.md section 2.9).
		if fn.ExportSymbol != "" {
			cg.write(fmt.Sprintf("%s %s( %s );\n", returnType, fn.ExportSymbol, cg.cParameterList(fn)))
		}
	}
	if emitted {
		cg.write("\n")
	}
}

// cParameterList spells a free function's parameters as a C parameter list
// (`void` when there are none), the way the prototype and definition do:
// owned arrays as wrapper structs, a variadic tail as a read-only view.
func (cg *CodeGenerator) cParameterList(fn *ast.FunctionStatement) string {
	if len(fn.Parameters) == 0 {
		return "void"
	}
	parts := make([]string, 0, len(fn.Parameters))
	for _, param := range fn.Parameters {
		if param.Variadic {
			viewType := cg.emitViewType(cg.elementCType(param.Type))
			parts = append(parts, fmt.Sprintf("%s %s", viewType, cg.cVariable(param.Name.Value)))
		} else {
			parts = append(parts, cg.cParameter(param.Type, param.Name.Value))
		}
	}
	return strings.Join(parts, ", ")
}

// emitExportWrappers defines every explicit C ABI export
// (docs/spec/92-ffi.md section 2.9) as a forwarding function under its
// declared symbol: the Oak-internal definition keeps the elaborator's name
// for Oak callers, and the wrapper, one call the C compiler inlines, is the
// stable symbol a C consumer links. The type checker has already rejected
// symbols that are not C identifiers or that collide (OAK-F0108/F0109); the
// backend re-checks the grammar before emitting.
func (cg *CodeGenerator) emitExportWrappers(program *ast.Program) {
	emitted := false
	for _, stmt := range program.Statements {
		fn, ok := stmt.(*ast.FunctionStatement)
		if !ok || fn.Name == nil || fn.ExportSymbol == "" || fn.Receiver != nil || fn.ExternSymbol != "" || len(fn.TypeParams) != 0 {
			continue
		}
		if !typechecker.ValidCSymbol(fn.ExportSymbol) {
			cg.write(fmt.Sprintf("OAK_UNSUPPORTED_EXPORT_SYMBOL /* %q */\n", fn.ExportSymbol))
			continue
		}
		if !emitted {
			cg.write("/* C ABI exports (docs/spec/92-ffi.md section 2.9): stable symbols forwarding to the Oak definitions */\n")
			emitted = true
		}
		returnType := "void"
		if fn.ReturnType != nil {
			returnType = cg.resultCType(fn.ReturnType)
		}
		args := make([]string, 0, len(fn.Parameters))
		for _, param := range fn.Parameters {
			args = append(args, cg.cVariable(param.Name.Value))
		}
		cg.write(fmt.Sprintf("%s %s( %s ) {\n", returnType, fn.ExportSymbol, cg.cParameterList(fn)))
		if returnType == "void" {
			cg.write(fmt.Sprintf("  %s( %s );\n}\n", cg.cFunctionName(fn.Name.Value), strings.Join(args, ", ")))
		} else {
			cg.write(fmt.Sprintf("  return %s( %s );\n}\n", cg.cFunctionName(fn.Name.Value), strings.Join(args, ", ")))
		}
	}
	if emitted {
		cg.write("\n")
	}
}

// variadicCallee reports whether name is a known variadic function.
func (cg *CodeGenerator) variadicCallee(name string) (*ast.FunctionStatement, bool) {
	fn, ok := cg.programFunctions[name]
	if !ok || fn == nil || len(fn.Parameters) == 0 {
		return nil, false
	}
	last := fn.Parameters[len(fn.Parameters)-1]
	if last == nil || !last.Variadic {
		return nil, false
	}
	return fn, true
}

// emitVariadicCall lowers a call to a variadic function: fixed arguments
// pass through; the trailing arguments are materialized as a caller-owned
// stack array (a C99 compound literal, whose lifetime is the full
// expression) passed as a read-only view. No hidden allocation.
func (cg *CodeGenerator) emitVariadicCall(fn *ast.FunctionStatement, call *ast.InvocationExpression, tc *typechecker.TypeChecker) {
	fixed := len(fn.Parameters) - 1
	lastParam := fn.Parameters[fixed]
	elementType := cg.elementCType(lastParam.Type)
	cg.output.WriteString(cg.cFunctionName(fn.Name.Value))
	cg.emitVariadicArguments(fixed, elementType, call, tc)
}

// emitVariadicArguments is shared by direct and indirect calls: the C ABI
// receives one view for the tail, regardless of the source callee spelling.
func (cg *CodeGenerator) emitVariadicArguments(fixed int, elementType string, call *ast.InvocationExpression, tc *typechecker.TypeChecker) {
	viewType := cg.emitViewType(elementType)
	cg.output.WriteString("( ")
	for i := 0; i < fixed && i < len(call.Arguments); i++ {
		if i > 0 {
			cg.output.WriteString(", ")
		}
		cg.emitExpressionFragment(call.Arguments[i], tc)
	}
	if fixed > 0 {
		cg.output.WriteString(", ")
	}

	trailing := call.Arguments[min(fixed, len(call.Arguments)):]
	if len(trailing) == 0 {
		cg.output.WriteString(fmt.Sprintf("(%s){ 0, 0 }", viewType))
	} else {
		cg.output.WriteString(fmt.Sprintf("(%s){ (%s[]){ ", viewType, elementType))
		for i, arg := range trailing {
			if i > 0 {
				cg.output.WriteString(", ")
			}
			cg.emitExpressionFragment(arg, tc)
		}
		cg.output.WriteString(fmt.Sprintf(" }, %d }", len(trailing)))
	}
	cg.output.WriteString(" )")
}

// cParameter renders one C parameter declaration, using C's inside-out
// declarator syntax for owned array parameters ([N]T). In C such parameters
// decay to pointers; the explicit-cost copy semantics of 50-borrowing
// section 8 for owned aggregates is tracked as backend debt.
func (cg *CodeGenerator) cParameter(typeExpr ast.Expression, name string) string {
	name = cg.cVariable(name)
	if fn, ok := typeExpr.(*ast.FunctionTypeExpression); ok {
		return cg.cFunctionPointer(fn, name)
	}
	// An owned array is a wrapper-struct value (codegen/arrays.go): the
	// parameter is the callee's own copy, mutable like any local.
	return fmt.Sprintf("%s %s", cg.parseTypeExpression(typeExpr), name)
}

// ownedArrayParameter recognizes a fixed-length owned array type [N]T.
func ownedArrayParameter(typeExpr ast.Expression, cg *CodeGenerator) (element string, length int64, ok bool) {
	indexExpr, isIndex := typeExpr.(*ast.IndexExpression)
	if !isIndex {
		return "", 0, false
	}
	// A generic application (Ring[u8, 8]) is a record, not an array whose
	// element type happens to be indexed.
	if _, isGeneric := cg.genericAnnotationName(typeExpr); isGeneric {
		return "", 0, false
	}
	intLit, isLit := indexExpr.Index.(*ast.IntegerLiteral)
	if !isLit {
		return "", 0, false
	}
	return cg.elementCType(indexExpr.Left), intLit.Value, true
}

// cFunctionPointer renders a named C declarator for an Oak function type.
// Field accessors use ordinary function pointers: no closure environment,
// boxing, dispatch table, or allocation is introduced.
func (cg *CodeGenerator) cFunctionPointer(fn *ast.FunctionTypeExpression, name string) string {
	parameters := make([]string, 0, len(fn.Parameters))
	for _, parameter := range fn.Parameters {
		parameters = append(parameters, strings.TrimSpace(cg.cParameter(parameter, "")))
	}
	if len(parameters) == 0 {
		parameters = append(parameters, "void")
	}
	if result, nested := fn.Return.(*ast.FunctionTypeExpression); nested {
		return cg.cFunctionPointer(result, fmt.Sprintf("(*%s)(%s)", name, strings.Join(parameters, ", ")))
	}
	return fmt.Sprintf("%s (*%s)(%s)", cg.parseTypeExpression(fn.Return), name, strings.Join(parameters, ", "))
}

func (cg *CodeGenerator) fieldAccessorCName(record, field string) string {
	return fmt.Sprintf("oak_field_%s_%s", cg.cTypeName(record), cSpelling(field))
}

// emitFieldAccessorHelpers materializes each context-specialized accessor
// as a tiny typed function. Sorting keeps generated C deterministic.
func (cg *CodeGenerator) emitFieldAccessorHelpers() {
	keys := make([]string, 0, len(cg.fieldAccessors))
	for key := range cg.fieldAccessors {
		keys = append(keys, key)
	}
	sort.Strings(keys)
	if len(keys) == 0 {
		return
	}
	cg.write("/* context-specialized Elm field accessors */\n")
	for _, key := range keys {
		accessor := cg.fieldAccessors[key]
		recordDecl := cg.adtTypes[accessor.ResolvedRecord]
		record, ok := recordDefinitionShape(recordDecl)
		if !ok {
			cg.write("OAK_UNRESOLVED_FIELD_ACCESSOR_RECORD;\n")
			continue
		}
		fieldType, found := record.Fields[accessor.Field.Value]
		if !found {
			cg.write("OAK_UNRESOLVED_FIELD_ACCESSOR_FIELD;\n")
			continue
		}
		cg.write(fmt.Sprintf("static inline %s %s(%s value) { return value.%s; }\n",
			cg.parseTypeExpression(fieldType),
			cg.fieldAccessorCName(accessor.ResolvedRecord, accessor.Field.Value),
			cg.cTypeName(accessor.ResolvedRecord),
			cIdent(accessor.Field.Value)))
	}
	cg.write("\n")
}

// programDefinesFunction reports whether the merged program declares a
// function under the given (package-internal) name.
func programDefinesFunction(program *ast.Program, name string) bool {
	if program == nil {
		return false
	}
	for _, stmt := range program.Statements {
		if fn, isFn := stmt.(*ast.FunctionStatement); isFn && fn.Name != nil && fn.Name.Value == name {
			return true
		}
	}
	return false
}

// runtimeBuiltins maps Oak builtins to the C runtime helpers emitted with
// every compilation unit.
var runtimeBuiltins = map[string]string{
	"assert":        "oak_assert",        // 85-discipline section 5: never elided
	"is_valid_utf8": "oak_is_valid_utf8", // 70-strings: Oak.Utf8Validity brackets
}

// emitUtf8Helper emits the zero-allocation UTF-8 validator behind
// is_valid_utf8 and str_from_utf8. In a module build the loader has pulled
// in the standard library's utf8 package whenever the program reaches
// either (compiler/modules.go reachesUtf8Builtin), and the helper is a call
// to the compiled utf8.valid — the vector program Oak.Utf8Blocks.program_valid
// proves decides Oak.Utf8Validity.Valid (docs/spec/70-strings.md section 8,
// 93-simd.md section 1.5). The build names that function (SetUtf8Validator):
// it is not looked up by its spelling, which a function of the program can
// have. A bare source build has no packages, so it keeps
// the C transliteration of the well-formed sequences of Oak.Utf8Validity (the
// third projection of one fact, after the Lean model and the Go ingestion
// validator). Bounds checks use u64 arithmetic so no view length can wrap
// them; the helper reads only v.len bytes and fails closed.
func (cg *CodeGenerator) emitUtf8Helper(program *ast.Program) {
	viewType := cg.emitViewType("u8")
	cg.write("/* bounds-checked owned-array indexing: out-of-range traps, never UB */\nstatic inline u64 oak_bounds_trap(void) { __builtin_trap(); return 0; }\n#define oak_0index(base, len, i) ((base)[oak_lv_idx((u64)(i), (u64)(len))])\n/* checked index in lvalue position: pool[ oak_lv_idx(i, len) ].field = v */\nstatic inline u64 oak_lv_idx(u64 i, u64 len) { if (i >= len) { __builtin_trap(); } return i; }\n\n/* checked shifts: a count reaching the operand width traps, never UB\n   (docs/spec/10-syntax.md section 3b); constant counts fold the check away */\n#define OAK_SHIFT_HELPERS(T, W) \\\n  static inline T oak_shl_##T(T v, T n) { if (n >= W) { __builtin_trap(); } return (T)(v << n); } \\\n  static inline T oak_shr_##T(T v, T n) { if (n >= W) { __builtin_trap(); } return (T)(v >> n); }\nOAK_SHIFT_HELPERS(u8, 8u) OAK_SHIFT_HELPERS(u16, 16u) OAK_SHIFT_HELPERS(u32, 32u) OAK_SHIFT_HELPERS(u64, 64u)\n\n/* total fixed-width arithmetic (docs/spec/20-types.md section 11.1, 90-backend.md\n   section 7): results wrap mod 2^N, computed in unsigned space so no C\n   promotion overflows; signed results come back through a union pun (defined\n   since C99 TC3). Division by zero traps; MIN / -1 wraps. Never UB. */\n#define OAK_ARITH_U(T) \\\n  static inline T oak_add_##T(T a, T b) { return (T)((u64)a + (u64)b); } \\\n  static inline T oak_sub_##T(T a, T b) { return (T)((u64)a - (u64)b); } \\\n  static inline T oak_neg_##T(T a) { return (T)(0u - (u64)a); } \\\n  static inline T oak_mul_##T(T a, T b) { return (T)((u64)a * (u64)b); } \\\n  static inline T oak_div_##T(T a, T b) { if (b == 0) { __builtin_trap(); } return (T)(a / b); } \\\n  static inline T oak_rem_##T(T a, T b) { if (b == 0) { __builtin_trap(); } return (T)(a % b); }\n#define OAK_ARITH_I(T, U, MIN) \\\n  static inline T oak_pun_##T(U bits) { union { U from; T to; } pun; pun.from = bits; return pun.to; } \\\n  static inline T oak_add_##T(T a, T b) { return oak_pun_##T((U)((u64)(U)a + (u64)(U)b)); } \\\n  static inline T oak_sub_##T(T a, T b) { return oak_pun_##T((U)((u64)(U)a - (u64)(U)b)); } \\\n  static inline T oak_neg_##T(T a) { return oak_pun_##T((U)(0u - (u64)(U)a)); } \\\n  static inline T oak_mul_##T(T a, T b) { return oak_pun_##T((U)((u64)(U)a * (u64)(U)b)); } \\\n  static inline T oak_div_##T(T a, T b) { if (b == 0) { __builtin_trap(); } if (a == MIN && b == -1) { return a; } return (T)(a / b); } \\\n  static inline T oak_rem_##T(T a, T b) { if (b == 0) { __builtin_trap(); } if (b == -1) { return 0; } return (T)(a % b); }\nOAK_ARITH_U(u8) OAK_ARITH_U(u16) OAK_ARITH_U(u32) OAK_ARITH_U(u64)\nOAK_ARITH_I(i8, u8, INT8_MIN) OAK_ARITH_I(i16, u16, INT16_MIN) OAK_ARITH_I(i32, u32, INT32_MIN) OAK_ARITH_I(i64, u64, INT64_MIN)\n#if defined(__SIZEOF_INT128__)\n/* u128: unsigned __int128 arithmetic is defined mod 2^128 by C itself; the\n   helpers keep the one shape (division by zero traps, shifts checked) */\nOAK_SHIFT_HELPERS(u128, 128u)\nstatic inline u128 oak_add_u128(u128 a, u128 b) { return a + b; }\nstatic inline u128 oak_sub_u128(u128 a, u128 b) { return a - b; }\nstatic inline u128 oak_neg_u128(u128 a) { return (u128)0 - a; }\nstatic inline u128 oak_mul_u128(u128 a, u128 b) { return a * b; }\nstatic inline u128 oak_div_u128(u128 a, u128 b) { if (b == 0) { __builtin_trap(); } return a / b; }\nstatic inline u128 oak_rem_u128(u128 a, u128 b) { if (b == 0) { __builtin_trap(); } return a % b; }\n#endif\n/* the index is evaluated once (oak_lv_idx); an index the value's call could change is evaluated before it by the sequencing pass (docs/spec/10-syntax.md section 3d) */\n#define oak_store(base, len, i, v) do { (base)[oak_lv_idx((u64)(i), (u64)(len))] = (v); } while (0)\n\n/* is_valid_utf8: Unicode Table 3-7, transliterated from Oak.Utf8Validity */\n")
	if validator := cg.utf8Validator; validator != "" && programDefinesFunction(program, validator) {
		cg.write("/* is_valid_utf8: lowered to the standard library's vector validator utf8.valid\n   (stdlib/utf8.oak), which Oak.Utf8Blocks.program_valid proves decides Oak.Utf8Validity.Valid */\n")
		// The validator is declared here, ahead of the forward declarations,
		// with the linkage its definition has (linkage).
		storage := "OAK_PRIVATE "
		for _, stmt := range program.Statements {
			if fn, isFn := stmt.(*ast.FunctionStatement); isFn && fn.Name != nil && fn.Name.Value == validator && cg.externalLinkage(fn) {
				storage = ""
			}
		}
		cg.write(fmt.Sprintf("%sBool %s( %s bytes );\n", storage, cg.cFunctionName(validator), viewType))
		cg.write(fmt.Sprintf("static inline Bool oak_is_valid_utf8(%s v) { return %s( v ); }\n\n", viewType, cg.cFunctionName(validator)))
		return
	}
	cg.write(fmt.Sprintf("static Bool oak_is_valid_utf8(%s v) {\n", viewType))
	cg.write("  u64 i = 0;\n")
	cg.write("  u64 n = (u64)v.len;\n")
	cg.write("  while (i < n) {\n")
	cg.write("    u8 b0 = v.base[i];\n")
	cg.write("    if (b0 <= 0x7F) { i += 1; continue; }\n")
	cg.write("    if (0xC2 <= b0 && b0 <= 0xDF) {\n")
	cg.write("      if (i + 1 >= n || v.base[i+1] < 0x80 || v.base[i+1] > 0xBF) { return oak_Bool_False; }\n")
	cg.write("      i += 2; continue;\n")
	cg.write("    }\n")
	cg.write("    if (b0 == 0xE0) {\n")
	cg.write("      if (i + 2 >= n || v.base[i+1] < 0xA0 || v.base[i+1] > 0xBF ||\n")
	cg.write("          v.base[i+2] < 0x80 || v.base[i+2] > 0xBF) { return oak_Bool_False; }\n")
	cg.write("      i += 3; continue;\n")
	cg.write("    }\n")
	cg.write("    if (0xE1 <= b0 && b0 <= 0xEC) {\n")
	cg.write("      if (i + 2 >= n || v.base[i+1] < 0x80 || v.base[i+1] > 0xBF ||\n")
	cg.write("          v.base[i+2] < 0x80 || v.base[i+2] > 0xBF) { return oak_Bool_False; }\n")
	cg.write("      i += 3; continue;\n")
	cg.write("    }\n")
	cg.write("    if (b0 == 0xED) {\n")
	cg.write("      if (i + 2 >= n || v.base[i+1] < 0x80 || v.base[i+1] > 0x9F ||\n")
	cg.write("          v.base[i+2] < 0x80 || v.base[i+2] > 0xBF) { return oak_Bool_False; }\n")
	cg.write("      i += 3; continue;\n")
	cg.write("    }\n")
	cg.write("    if (0xEE <= b0 && b0 <= 0xEF) {\n")
	cg.write("      if (i + 2 >= n || v.base[i+1] < 0x80 || v.base[i+1] > 0xBF ||\n")
	cg.write("          v.base[i+2] < 0x80 || v.base[i+2] > 0xBF) { return oak_Bool_False; }\n")
	cg.write("      i += 3; continue;\n")
	cg.write("    }\n")
	cg.write("    if (b0 == 0xF0) {\n")
	cg.write("      if (i + 3 >= n || v.base[i+1] < 0x90 || v.base[i+1] > 0xBF ||\n")
	cg.write("          v.base[i+2] < 0x80 || v.base[i+2] > 0xBF ||\n")
	cg.write("          v.base[i+3] < 0x80 || v.base[i+3] > 0xBF) { return oak_Bool_False; }\n")
	cg.write("      i += 4; continue;\n")
	cg.write("    }\n")
	cg.write("    if (0xF1 <= b0 && b0 <= 0xF3) {\n")
	cg.write("      if (i + 3 >= n || v.base[i+1] < 0x80 || v.base[i+1] > 0xBF ||\n")
	cg.write("          v.base[i+2] < 0x80 || v.base[i+2] > 0xBF ||\n")
	cg.write("          v.base[i+3] < 0x80 || v.base[i+3] > 0xBF) { return oak_Bool_False; }\n")
	cg.write("      i += 4; continue;\n")
	cg.write("    }\n")
	cg.write("    if (b0 == 0xF4) {\n")
	cg.write("      if (i + 3 >= n || v.base[i+1] < 0x80 || v.base[i+1] > 0x8F ||\n")
	cg.write("          v.base[i+2] < 0x80 || v.base[i+2] > 0xBF ||\n")
	cg.write("          v.base[i+3] < 0x80 || v.base[i+3] > 0xBF) { return oak_Bool_False; }\n")
	cg.write("      i += 4; continue;\n")
	cg.write("    }\n")
	cg.write("    return oak_Bool_False;\n")
	cg.write("  }\n")
	cg.write("  return oak_Bool_True;\n")
	cg.write("}\n\n")
}

// emitAssertHelper emits the always-on assertion primitive: TigerStyle
// assertions are compiled into every build mode, never elided
// (docs/spec/85-discipline.md section 5).
func (cg *CodeGenerator) emitAssertHelper() {
	cg.write("/* assert: always compiled in (docs/spec/85-discipline.md section 5) */\n")
	// A failed assertion names its Oak source position before trapping
	// (docs/spec/85-discipline.md section 5). Hosted builds print it to
	// stderr; freestanding builds (-ffreestanding, or -DOAK_FREESTANDING)
	// keep the bare trap and no libc dependency.
	cg.write("#if __STDC_HOSTED__ && !defined(OAK_FREESTANDING)\n")
	cg.write("#include <stdio.h>\n")
	cg.write("static inline void oak_assert(Bool cond, const char *file, u32 line) {\n")
	cg.write("  if (!cond) {\n")
	cg.write("    fprintf(stderr, \"oak: assertion failed at %s:%u\\n\", file, (unsigned)line);\n")
	cg.write("    __builtin_trap();\n")
	cg.write("  }\n")
	cg.write("}\n")
	cg.write("#else\n")
	cg.write("static inline void oak_assert(Bool cond, const char *file, u32 line) {\n")
	cg.write("  if (!cond) {\n")
	cg.write("    oak_report(\"assertion failed\", file, line);\n")
	cg.write("    __builtin_trap();\n")
	cg.write("  }\n")
	cg.write("}\n")
	if cg.usesForeignFunctionAt {
		// c.fn_at(p) (docs/spec/92-ffi.md section 2.10): the one check the
		// backend can make on a foreign function pointer is that it is not
		// NULL, so a call through it never dereferences NULL; the trap
		// names the Oak source position as an assertion does. Emitted only
		// for programs that use the form, so every other program's C is
		// unchanged.
		cg.write("#endif\n")
		cg.write("#if __STDC_HOSTED__ && !defined(OAK_FREESTANDING)\n")
		cg.write("static inline void *oak_fn_at(void *p, const char *file, u32 line) {\n")
		cg.write("  if (p == 0) {\n")
		cg.write("    fprintf(stderr, \"oak: c.fn_at of a NULL pointer at %s:%u\\n\", file, (unsigned)line);\n")
		cg.write("    __builtin_trap();\n")
		cg.write("  }\n")
		cg.write("  return p;\n")
		cg.write("}\n")
		cg.write("#else\n")
		cg.write("static inline void *oak_fn_at(void *p, const char *file, u32 line) {\n")
		cg.write("  if (p == 0) { oak_report(\"c.fn_at of a NULL pointer\", file, line); __builtin_trap(); }\n")
		cg.write("  return p;\n")
		cg.write("}\n")
	}
	cg.write("#endif\n\n")
	if cg.usesMessageSend {
		// c.msg_send (docs/spec/92-ffi.md section 2.12): the Objective-C
		// runtime's one dispatch entry point, declared with no prototype so
		// each call casts it to the signature the program asserts. On arm64
		// every message goes through objc_msgSend itself; other targets
		// split struct and float returns into _stret/_fpret variants the
		// form does not select, so the build fails closed there. Emitted
		// only for programs that send messages.
		cg.write("#if !defined(__aarch64__) && !defined(__arm64__)\n")
		cg.write("#error \"c.msg_send is arm64-only in this increment: other targets route struct and float returns through objc_msgSend_stret/_fpret (docs/spec/92-ffi.md section 2.12)\"\n")
		cg.write("#endif\n")
		cg.write("extern void objc_msgSend(void);\n\n")
	}
	cg.emitAssertValueHelpers()
}

// emitHostBoundary emits the freestanding host boundary (docs/spec/90-backend.md
// §2a): one weak hook, oak_host_write, that a kernel or firmware may
// define; a diagnostic that a hosted build prints to stderr reaches the
// hook as one bounded line (fd 2) and then traps as before. Without the
// hook the diagnostic path is the bare trap. The text is assembled from
// compile-time literals and the Oak source position — no format strings,
// no libc — so the block is exactly what the object can promise: the
// hook is the only foreign symbol it introduces.
func (cg *CodeGenerator) emitHostBoundary() {
	// The hook's one prototype, in both build modes: the `host` package
	// binds it with c.extern (stdlib/host.oak), and emitExternPrototype
	// defers to this declaration so the two never disagree on the
	// signature. Hosted builds define it — weak, so a harness may still
	// supply its own — over write(2) on the descriptor the caller names
	// (docs/spec/90-backend.md §2a): the result is what the host took, the
	// whole count, fewer for a short write, or negative when the write
	// failed, so a caller is never told that bytes went which did not.
	// Nothing is buffered, so a trap that follows loses nothing. EINTR is
	// retried, as in the read shim. A value that is no descriptor is
	// refused rather than narrowed onto one. What a C stream still holds
	// for descriptor 1 or 2 is flushed first, so output a program prints
	// through C keeps its place, and a failed flush is a failed write. One
	// call takes at most 1 GiB: Darwin refuses a write over INT_MAX and a
	// 32-bit ssize_t cannot report a larger count, so more is a short
	// write. write is declared under Oak's own identifier, bound to the
	// symbol by an asm label (docs/spec/92-ffi.md §2.11), not by including
	// <unistd.h>: a program may bind write, read or close itself with the
	// prototype it asserts (§2.3), and a second declaration would conflict.
	// ptrdiff_t is ssize_t's width on every hosted target.
	// Pay-for-use: a program that never imports `host` gets exactly the
	// freestanding block it always got, and no hosted definition.
	if cg.usesHostWrite {
		cg.write("/* host boundary (docs/spec/90-backend.md section 2a): the one write hook */\n")
		cg.write("#if __STDC_HOSTED__ && !defined(OAK_FREESTANDING)\n")
		cg.write("#include <errno.h>\n")
		cg.write("#include <stdio.h>\n")
		cg.write("#define OAK_HOST_LABEL__(x) #x\n#define OAK_HOST_LABEL_(x) OAK_HOST_LABEL__(x)\n#define OAK_HOST_LABEL(name) OAK_HOST_LABEL_(__USER_LABEL_PREFIX__) name\n")
		cg.write("extern ptrdiff_t oak_host_libc_write(int fd, const void *buf, size_t len) __asm__(OAK_HOST_LABEL(\"write\"));\n")
		cg.write("int64_t oak_host_write(int64_t fd, const uint8_t *buf, size_t len) __attribute__((weak));\n")
		cg.write("int64_t oak_host_write(int64_t fd, const uint8_t *buf, size_t len) {\n")
		cg.write("  if (fd < 0 || fd > 2147483647) { return -1; }\n")
		cg.write("  if ((fd == 1 && fflush(stdout) != 0) || (fd == 2 && fflush(stderr) != 0)) { return -1; }\n")
		cg.write("  if (len > (size_t)1073741824) { len = (size_t)1073741824; }\n")
		cg.write("  ptrdiff_t n;\n")
		cg.write("  do { n = oak_host_libc_write((int)fd, buf, len); } while (n < 0 && errno == EINTR);\n")
		cg.write("  return (int64_t)n;\n")
		cg.write("}\n")
		cg.write("static inline int64_t oak_host_write_call(int64_t fd, const uint8_t *buf, size_t len) { return oak_host_write(fd, buf, len); }\n")
		cg.write("#else\n")
	} else {
		cg.write("#if !__STDC_HOSTED__ || defined(OAK_FREESTANDING)\n")
	}
	cg.write("/* freestanding host boundary (docs/spec/90-backend.md section 2a): a weak\n   hook the kernel or firmware may define; diagnostics reach it, then trap */\n")
	cg.write("extern int64_t oak_host_write(int64_t fd, const uint8_t *buf, size_t len) __attribute__((weak));\n")
	cg.write("static void oak_report(const char *what, const char *file, uint32_t line) {\n")
	cg.write("  if (&oak_host_write == 0) { return; }\n")
	cg.write("  uint8_t buf[192]; size_t n = 0;\n")
	cg.write("  const char *parts[4] = { \"oak: \", what, \" at \", file };\n")
	cg.write("  for (int p = 0; p < 4; p++) { for (const char *c = parts[p]; *c != 0 && n < sizeof buf - 16; c++) { buf[n++] = (uint8_t)*c; } }\n")
	cg.write("  buf[n++] = ':';\n")
	cg.write("  uint8_t digits[10]; int d = 0;\n")
	cg.write("  do { digits[d++] = (uint8_t)('0' + line % 10u); line /= 10u; } while (line != 0u);\n")
	cg.write("  while (d > 0) { buf[n++] = digits[--d]; }\n")
	cg.write("  buf[n++] = '\\n';\n")
	cg.write("  (void)oak_host_write(2, buf, n);\n")
	cg.write("}\n")
	if cg.usesHostWrite {
		cg.write("/* the host package's entry: a host that defined no hook takes nothing */\n")
		cg.write("static inline int64_t oak_host_write_call(int64_t fd, const uint8_t *buf, size_t len) {\n")
		cg.write("  if (&oak_host_write == 0) { return 0; }\n")
		cg.write("  return oak_host_write(fd, buf, len);\n")
		cg.write("}\n")
	}
	cg.write("#endif\n")
}

// emitHostReads emits the host package's input, argument and environment
// shims (docs/spec/90-backend.md §2a), each only for a program that binds
// it. Hosted builds define them over the C library: read(2) behind a weak
// oak_host_read hook (a harness may supply its own, as for oak_host_write),
// the argc/argv main keeps, and getenv. Each copies into caller storage of
// the given capacity and returns the full length, so a caller can tell a
// truncated copy and retry; -1 means no such argument or variable. A
// freestanding build reads through the firmware's oak_host_read when it
// defines one and otherwise sees end of input, no arguments and no
// environment.
func (cg *CodeGenerator) emitHostReads() {
	if !cg.usesHostRead && !cg.usesHostArgs && !cg.usesHostEnv && !cg.usesHostEntropy {
		return
	}
	cg.write("/* host boundary reads (docs/spec/90-backend.md section 2a): input, arguments, environment */\n")
	cg.write("#if __STDC_HOSTED__ && !defined(OAK_FREESTANDING)\n")
	if cg.usesHostRead {
		cg.write("#include <errno.h>\n#include <unistd.h>\n")
		cg.write("int64_t oak_host_read(int64_t fd, uint8_t *buf, size_t len) __attribute__((weak));\n")
		cg.write("int64_t oak_host_read(int64_t fd, uint8_t *buf, size_t len) {\n")
		// As in the write hook: a value that is no descriptor is refused
		// rather than narrowed onto one.
		cg.write("  if (fd < 0 || fd > 2147483647) { return -1; }\n")
		cg.write("  if (len > (size_t)1073741824) { len = (size_t)1073741824; }\n")
		cg.write("  ssize_t n;\n")
		cg.write("  do { n = read((int)fd, buf, len); } while (n < 0 && errno == EINTR);\n")
		cg.write("  return (int64_t)n;\n")
		cg.write("}\n")
		cg.write("static inline int64_t oak_host_read_call(int64_t fd, uint8_t *buf, size_t len) { return oak_host_read(fd, buf, len); }\n")
	}
	if cg.usesHostArgs || cg.usesHostEnv {
		cg.write("#include <string.h>\n")
	}
	if cg.usesHostArgs {
		cg.write("static int oak_host_argc_value;\n")
		cg.write("static char **oak_host_argv_value;\n")
		cg.write("static inline int64_t oak_host_arg_count(void) { return oak_host_argc_value < 0 ? 0 : (int64_t)oak_host_argc_value; }\n")
		cg.write("static inline int64_t oak_host_arg_copy(int64_t index, uint8_t *buf, size_t len) {\n")
		cg.write("  if (index < 0 || index >= (int64_t)oak_host_argc_value || oak_host_argv_value == 0 || oak_host_argv_value[index] == 0) { return -1; }\n")
		cg.write("  const char *s = oak_host_argv_value[index];\n")
		cg.write("  size_t n = strlen(s);\n")
		cg.write("  if (len != 0 && n != 0) { memcpy(buf, s, n < len ? n : len); }\n")
		cg.write("  return (int64_t)n;\n")
		cg.write("}\n")
	}
	if cg.usesHostEnv {
		cg.write("#include <stdlib.h>\n")
		cg.write("static inline int64_t oak_host_env_copy(const uint8_t *name, size_t name_len, uint8_t *buf, size_t len) {\n")
		cg.write("  char key[1024];\n")
		cg.write("  if (name_len == 0 || name_len >= sizeof key || memchr(name, 0, name_len) != 0 || memchr(name, '=', name_len) != 0) { return -1; }\n")
		cg.write("  memcpy(key, name, name_len);\n")
		cg.write("  key[name_len] = 0;\n")
		cg.write("  const char *v = getenv(key);\n")
		cg.write("  if (v == 0) { return -1; }\n")
		cg.write("  size_t n = strlen(v);\n")
		cg.write("  if (len != 0 && n != 0) { memcpy(buf, v, n < len ? n : len); }\n")
		cg.write("  return (int64_t)n;\n")
		cg.write("}\n")
	}
	if cg.usesHostEntropy {
		// getentropy is POSIX.1-2024 (macOS 10.12, glibc 2.25, musl 1.1.20,
		// wasi-libc); declared here because strict -std=c99 header modes
		// withhold it. A request over 256 bytes is split, as POSIX allows
		// no more per call. A failure reports -1 and fills nothing usable.
		cg.write("extern int getentropy(void *buffer, size_t length);\n")
		cg.write("int64_t oak_host_entropy(uint8_t *buf, size_t len) __attribute__((weak));\n")
		cg.write("int64_t oak_host_entropy(uint8_t *buf, size_t len) {\n")
		cg.write("  size_t done = 0;\n")
		cg.write("  while (done < len) {\n")
		cg.write("    size_t n = len - done < 256 ? len - done : 256;\n")
		cg.write("    if (getentropy(buf + done, n) != 0) { return -1; }\n")
		cg.write("    done += n;\n")
		cg.write("  }\n")
		cg.write("  return (int64_t)done;\n")
		cg.write("}\n")
		cg.write("static inline int64_t oak_host_entropy_call(uint8_t *buf, size_t len) { return oak_host_entropy(buf, len); }\n")
	}
	cg.write("#else\n")
	if cg.usesHostEntropy {
		cg.write("extern int64_t oak_host_entropy(uint8_t *buf, size_t len) __attribute__((weak));\n")
		cg.write("static inline int64_t oak_host_entropy_call(uint8_t *buf, size_t len) {\n")
		cg.write("  if (&oak_host_entropy == 0) { return -1; }\n")
		cg.write("  return oak_host_entropy(buf, len);\n")
		cg.write("}\n")
	}
	if cg.usesHostRead {
		cg.write("extern int64_t oak_host_read(int64_t fd, uint8_t *buf, size_t len) __attribute__((weak));\n")
		cg.write("static inline int64_t oak_host_read_call(int64_t fd, uint8_t *buf, size_t len) {\n")
		cg.write("  if (&oak_host_read == 0) { return 0; }\n")
		cg.write("  return oak_host_read(fd, buf, len);\n")
		cg.write("}\n")
	}
	if cg.usesHostArgs {
		cg.write("static inline int64_t oak_host_arg_count(void) { return 0; }\n")
		cg.write("static inline int64_t oak_host_arg_copy(int64_t index, uint8_t *buf, size_t len) { (void)index; (void)buf; (void)len; return -1; }\n")
	}
	if cg.usesHostEnv {
		cg.write("static inline int64_t oak_host_env_copy(const uint8_t *name, size_t name_len, uint8_t *buf, size_t len) { (void)name; (void)name_len; (void)buf; (void)len; return -1; }\n")
	}
	cg.write("#endif\n")
}

// emitNativeClocks emits timenative's two clock shims for a program that
// binds them (docs/spec/90-backend.md §2a): nanoseconds from clock_gettime,
// whose clock ids and struct timespec the C library defines per target —
// LP64, ILP32 and wasi-libc alike — so the Oak package names no target
// constant and no boundary struct. A failed call reads as zero, as before.
// The arithmetic wraps as Oak's does. A freestanding build has no
// operating-system clock: importing timenative there is a compile error
// naming timehost, the freestanding realization.
func (cg *CodeGenerator) emitNativeClocks() {
	if !cg.usesNativeClocks {
		return
	}
	cg.write("/* native clocks (docs/spec/90-backend.md section 2a): timenative's shims */\n")
	cg.write("#if __STDC_HOSTED__ && !defined(OAK_FREESTANDING)\n")
	cg.write("#include <time.h>\n")
	cg.write("static inline int64_t oak_time_native_read(clockid_t id) {\n")
	cg.write("  struct timespec ts;\n")
	cg.write("  if (clock_gettime(id, &ts) != 0) { return 0; }\n")
	cg.write("  return (int64_t)((uint64_t)(int64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)(int64_t)ts.tv_nsec);\n")
	cg.write("}\n")
	cg.write("static inline int64_t oak_time_native_realtime_nanos(void) { return oak_time_native_read(CLOCK_REALTIME); }\n")
	cg.write("static inline int64_t oak_time_native_monotonic_nanos(void) { return oak_time_native_read(CLOCK_MONOTONIC); }\n")
	cg.write("#else\n")
	cg.write("#error \"timenative reads the operating system's clocks; a freestanding build reads time through timehost (docs/spec/90-backend.md section 2a)\"\n")
	cg.write("#endif\n")
}

// emitPages emits pagesnative's shims for a program that binds them
// (docs/spec/90-backend.md §2a): zeroed, page-aligned memory the program
// owns until it hands it back. macOS and Linux map anonymous pages (zero
// and committed lazily); wasi-libc has no mmap, so a WASI module takes
// 64 KiB-aligned memory from its allocator and zeroes it. A freestanding
// build calls the kernel's weak hooks, and fails without them. Each map
// returns NULL on failure, which oak_host_pages_ok reports to Oak, which
// cannot compare foreign pointers.
//
// The WASI shim refuses what it cannot map rather than leave the answer to
// its allocator, because the allocators zig ships do not answer a length
// near the top of the address space cleanly. The one in zig 0.16's libc
// adds the alignment to the length without a check: from 4 GiB - 64 KiB up
// the sum wraps and posix_memalign reports success for two pages. emmalloc,
// in zig 0.15's wasi-libc, compares a pointer sum that wraps and reports
// success for whatever free region it tried, and where it grows the heap
// instead it passes sbrk an increment that is negative once it reaches
// 2 GiB, on which wasi-libc's sbrk aborts. Zeroing the length that was
// asked for then runs off linear memory, or the module traps inside libc.
//
// So the shim asks for no more than PTRDIFF_MAX less three pages: what an
// allocator takes from the host for a block is the length, the alignment
// and its own bookkeeping, rounded up to whole pages, and that has to stay
// an increment sbrk can express. And it writes to a block only when the
// block is 64 KiB-aligned and ends inside linear memory; one that does not
// goes back to the allocator, which in both cases above keeps consistent
// books for the small block it really made. Both checks compare before
// they add, in size_t, so no sum is formed that could wrap and none is
// left for the C compiler to reason away: len against a constant; and the
// block's pages, len / 65536 rounded up, against the pages linear memory
// holds from the block's first, a difference the comparison before it
// keeps from wrapping.
func (cg *CodeGenerator) emitPages() {
	if !cg.usesPages {
		return
	}
	cg.write("/* page memory (docs/spec/90-backend.md section 2a): pagesnative's shims */\n")
	cg.write("#if __STDC_HOSTED__ && !defined(OAK_FREESTANDING)\n")
	cg.write("#if defined(__wasi__)\n")
	cg.write("#include <stdlib.h>\n#include <string.h>\n")
	cg.write("void *oak_host_pages_map(size_t len) __attribute__((weak));\n")
	cg.write("void *oak_host_pages_map(size_t len) {\n")
	cg.write("  void *p = 0;\n")
	cg.write("  if (len == 0 || len > (size_t)PTRDIFF_MAX - 3 * 65536) { return 0; }\n")
	cg.write("  if (posix_memalign(&p, 65536, len) != 0 || p == 0) { return 0; }\n")
	cg.write("  size_t at = (size_t)(uintptr_t)p, pages = __builtin_wasm_memory_size(0);\n")
	cg.write("  if (at % 65536 != 0 || at / 65536 > pages || len / 65536 + (len % 65536 != 0) > pages - at / 65536) { free(p); return 0; }\n")
	cg.write("  memset(p, 0, len);\n")
	cg.write("  return p;\n")
	cg.write("}\n")
	cg.write("int32_t oak_host_pages_unmap(void *p, size_t len) __attribute__((weak));\n")
	cg.write("int32_t oak_host_pages_unmap(void *p, size_t len) { (void)len; free(p); return 0; }\n")
	cg.write("#else\n")
	cg.write("#include <sys/mman.h>\n")
	cg.write("#if !defined(MAP_ANONYMOUS)\n#define MAP_ANONYMOUS MAP_ANON\n#endif\n")
	cg.write("void *oak_host_pages_map(size_t len) __attribute__((weak));\n")
	cg.write("void *oak_host_pages_map(size_t len) {\n")
	cg.write("  if (len == 0) { return 0; }\n")
	cg.write("  void *p = mmap(0, len, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);\n")
	cg.write("  return p == MAP_FAILED ? 0 : p;\n")
	cg.write("}\n")
	cg.write("int32_t oak_host_pages_unmap(void *p, size_t len) __attribute__((weak));\n")
	cg.write("int32_t oak_host_pages_unmap(void *p, size_t len) { return munmap(p, len) == 0 ? 0 : -1; }\n")
	cg.write("#endif\n")
	cg.write("#else\n")
	cg.write("extern void *oak_host_pages_map(size_t len) __attribute__((weak));\n")
	cg.write("extern int32_t oak_host_pages_unmap(void *p, size_t len) __attribute__((weak));\n")
	cg.write("#endif\n")
	cg.write("static inline void *oak_host_pages_map_call(size_t len) { if (&oak_host_pages_map == 0) { return 0; } return oak_host_pages_map(len); }\n")
	cg.write("static inline int32_t oak_host_pages_unmap_call(void *p, size_t len) { if (&oak_host_pages_unmap == 0) { return -1; } return oak_host_pages_unmap(p, len); }\n")
	cg.write("static inline int32_t oak_host_pages_ok(void *p) { return p != 0; }\n")
}

// programBindsExtern reports whether any extern binding in the program
// names the C symbol — the `host` package's `oak_host_write_call`, whose
// hosted definition and shim are emitted only for programs that import it.
func programBindsExtern(program *ast.Program, symbol string) bool {
	for _, stmt := range program.Statements {
		if fn, ok := stmt.(*ast.FunctionStatement); ok && fn.ExternSymbol == symbol {
			return true
		}
	}
	return false
}

// assertValueFormats spells each comparable operand type for the failure
// message of assert_eq/assert_ne: the C type, the printf conversion, and the
// cast that makes the conversion exact. Floats print with enough digits to
// round-trip (nine for binary32, seventeen for binary64), so the message
// identifies the exact value rather than a rounded reading of it.
var assertValueFormats = []struct{ name, ctype, format, cast string }{
	{"u8", "u8", "%llu", "(unsigned long long)"},
	{"u16", "u16", "%llu", "(unsigned long long)"},
	{"u32", "u32", "%llu", "(unsigned long long)"},
	{"u64", "u64", "%llu", "(unsigned long long)"},
	{"i8", "i8", "%lld", "(long long)"},
	{"i16", "i16", "%lld", "(long long)"},
	{"i32", "i32", "%lld", "(long long)"},
	{"i64", "i64", "%lld", "(long long)"},
	{"f32", "f32", "%.9g", "(double)"},
	{"f64", "f64", "%.17g", "(double)"},
}

// emitAssertValueHelpers emits oak_assert_eq_T / oak_assert_ne_T for every
// comparable type: the same always-on trap as oak_assert, whose hosted
// message names both values (docs/spec/85-discipline.md section 5).
func (cg *CodeGenerator) emitAssertValueHelpers() {
	cg.write("/* assert_eq / assert_ne: the failure names both values (85-discipline section 5) */\n")
	for _, f := range assertValueFormats {
		cg.write(fmt.Sprintf("static inline void oak_assert_eq_%s(%s got, %s want, const char *file, u32 line) {\n", f.name, f.ctype, f.ctype))
		cg.write("  if (!(got == want)) {\n")
		cg.write("#if __STDC_HOSTED__ && !defined(OAK_FREESTANDING)\n")
		cg.write(fmt.Sprintf("    fprintf(stderr, \"oak: assertion failed at %%s:%%u: got %s, want %s\\n\", file, (unsigned)line, %sgot, %swant);\n", f.format, f.format, f.cast, f.cast))
		cg.write("#else\n    oak_report(\"assertion failed (assert_eq; values need a hosted build)\", file, line);\n#endif\n")
		cg.write("    __builtin_trap();\n  }\n}\n")
		cg.write(fmt.Sprintf("static inline void oak_assert_ne_%s(%s got, %s want, const char *file, u32 line) {\n", f.name, f.ctype, f.ctype))
		cg.write("  if (got == want) {\n")
		cg.write("#if __STDC_HOSTED__ && !defined(OAK_FREESTANDING)\n")
		cg.write(fmt.Sprintf("    fprintf(stderr, \"oak: assertion failed at %%s:%%u: got %s, want anything but %s\\n\", file, (unsigned)line, %sgot, %swant);\n", f.format, f.format, f.cast, f.cast))
		cg.write("#else\n    oak_report(\"assertion failed (assert_ne; values need a hosted build)\", file, line);\n#endif\n")
		cg.write("    __builtin_trap();\n  }\n}\n")
	}
	// u128 has no printf conversion, so the helper writes the digits of
	// both values itself: in decimal, as every integer is named
	// (docs/spec/85-discipline.md section 5). 39 digits hold 2^128 - 1.
	// Until 2026-12-04 it printed the two halves in hexadecimal, where the
	// interpreter names the decimal value.
	const u128Digits = "    u128 values[2] = { got, want };\n" +
		"    char text[2][40];\n" +
		"    const char *shown[2];\n" +
		"    for (int side = 0; side < 2; side++) {\n" +
		"      char *digit = text[side] + 39;\n" +
		"      *digit = 0;\n" +
		"      do { *--digit = (char)('0' + (int)(values[side] % 10)); values[side] /= 10; } while (values[side] != 0);\n" +
		"      shown[side] = digit;\n" +
		"    }\n"
	cg.write("#if defined(__SIZEOF_INT128__)\n")
	cg.write("static inline void oak_assert_eq_u128(u128 got, u128 want, const char *file, u32 line) {\n")
	cg.write("  if (!(got == want)) {\n")
	cg.write("#if __STDC_HOSTED__ && !defined(OAK_FREESTANDING)\n")
	cg.write(u128Digits)
	cg.write("    fprintf(stderr, \"oak: assertion failed at %s:%u: got %s, want %s\\n\", file, (unsigned)line, shown[0], shown[1]);\n")
	cg.write("#else\n    oak_report(\"assertion failed (assert_eq; values need a hosted build)\", file, line);\n#endif\n")
	cg.write("    __builtin_trap();\n  }\n}\n")
	cg.write("static inline void oak_assert_ne_u128(u128 got, u128 want, const char *file, u32 line) {\n")
	cg.write("  if (got == want) {\n")
	cg.write("#if __STDC_HOSTED__ && !defined(OAK_FREESTANDING)\n")
	cg.write(u128Digits)
	cg.write("    fprintf(stderr, \"oak: assertion failed at %s:%u: got %s, want anything but %s\\n\", file, (unsigned)line, shown[0], shown[1]);\n")
	cg.write("#else\n    oak_report(\"assertion failed (assert_ne; values need a hosted build)\", file, line);\n#endif\n")
	cg.write("    __builtin_trap();\n  }\n}\n")
	cg.write("#endif\n")
	cg.write("static inline void oak_assert_eq_Bool(Bool got, Bool want, const char *file, u32 line) {\n")
	cg.write("  if (!(got == want)) {\n")
	cg.write("#if __STDC_HOSTED__ && !defined(OAK_FREESTANDING)\n")
	cg.write("    fprintf(stderr, \"oak: assertion failed at %s:%u: got %s, want %s\\n\", file, (unsigned)line, got ? \"true\" : \"false\", want ? \"true\" : \"false\");\n")
	cg.write("#else\n    oak_report(got ? \"assertion failed: got true, want false\" : \"assertion failed: got false, want true\", file, line);\n#endif\n")
	cg.write("    __builtin_trap();\n  }\n}\n")
	cg.write("static inline void oak_assert_ne_Bool(Bool got, Bool want, const char *file, u32 line) {\n")
	cg.write("  if (got == want) {\n")
	cg.write("#if __STDC_HOSTED__ && !defined(OAK_FREESTANDING)\n")
	cg.write("    fprintf(stderr, \"oak: assertion failed at %s:%u: got %s, want anything but %s\\n\", file, (unsigned)line, got ? \"true\" : \"false\", want ? \"true\" : \"false\");\n")
	cg.write("#else\n    oak_report(got ? \"assertion failed: got true, want anything but true\" : \"assertion failed: got false, want anything but false\", file, line);\n#endif\n")
	cg.write("    __builtin_trap();\n  }\n}\n\n")
}

// emitTrampolineGroup merges one mutual-tail cycle into a state-machine
// engine plus per-member wrappers (docs/spec/85-discipline.md): tail calls
// between members become state switches inside one frame, so the cycle
// consumes no stack.
//
// The members agree on their parameter types by position
// (discipline.TrampolineLowerable), not on their names. Where the names
// agree too, the engine's parameters carry them and every body reads them
// directly. Where they differ, the engine keeps one slot for each position,
// `__oak_slot_<i>`, and each member's state opens by declaring that member's
// parameters from the slots, so a body sees its own names and no other
// member's; a tail call between members rebinds the slots. No Oak binding
// can hide a slot (`__` is the compiler's), so the slots need none of the
// pointer aliases a shadowed parameter does.
//
// engine and stateType are the names trampolineNames chose for the group.
func (cg *CodeGenerator) emitTrampolineGroup(engine, stateType string, members []string, tc *typechecker.TypeChecker) {
	// The members are parts of the names of the engine's states, and are
	// spelled as parts (cSpelling), each by the name its own C symbol is
	// made from (programName), as trampolineNames spelled them for the
	// engine: the states of `ping[T]` and `pong[T]` at `u32` end in
	// `ping_u32` and `pong_u32`, whatever the compiler calls the two
	// instances. named are those names, for the comment above the engine.
	spelled := make(map[string]string, len(members))
	named := make([]string, len(members))
	for i, member := range members {
		named[i] = programName(member)
		spelled[member] = cSpelling(named[i])
	}
	first := cg.programFunctions[members[0]]
	returnType := cg.resultCType(first.ReturnType)
	slots := !cg.sharedParameterNames(members)

	cg.write(fmt.Sprintf("/* trampoline for mutual tail recursion: %s */\n", strings.Join(named, ", ")))
	cg.write("typedef enum {\n")
	for i, member := range members {
		separator := ","
		if i == len(members)-1 {
			separator = ""
		}
		cg.write(fmt.Sprintf("    %s_%s%s\n", engine, spelled[member], separator))
	}
	cg.write(fmt.Sprintf("} %s;\n\n", stateType))

	cg.write(fmt.Sprintf("static %s %s( %s __oak_state", returnType, engine, stateType))
	for i, param := range first.Parameters {
		name := param.Name.Value
		if slots {
			name = tailSlot(i)
		}
		cg.write(", " + cg.cParameter(param.Type, name))
	}
	cg.write(" ) {\n")
	if !slots {
		memberBodies := make([]ast.Expression, 0, len(members))
		for _, member := range members {
			if fn := cg.programFunctions[member]; fn != nil {
				memberBodies = append(memberBodies, fn.Body)
			}
		}
		cg.tailParamPtrs = cg.emitTailParamAliases(first.Parameters, memberBodies...)
	}
	cg.write("  while (1) {\n")
	cg.write("  switch (__oak_state) {\n")

	cg.tailGroup = make(map[string]string, len(members))
	for _, member := range members {
		cg.tailGroup[member] = engine + "_" + spelled[member]
	}
	cg.tailGroupParams = first.Parameters
	cg.tailGroupSlots = slots
	savedVoid := cg.returnsVoid
	cg.returnsVoid = returnType == "void"
	for _, member := range members {
		fn := cg.programFunctions[member]
		cg.localTypes = cg.buildLocalTypes(fn)
		cg.write(fmt.Sprintf("  case %s_%s: {\n", engine, spelled[member]))
		if slots {
			// The member's parameters are its own copies of the slots, as
			// the parameters of a call are copies of its arguments. The
			// body has a block of its own under them, as a function's body
			// is under its parameters.
			for i, param := range fn.Parameters {
				cg.write("  " + cg.cParameter(param.Type, param.Name.Value) + " = " + tailSlot(i) + ";\n")
			}
			cg.write("  {\n")
		}
		cg.emitFunctionBody(fn.Body, tc)
		if cg.returnsVoid {
			cg.write("  return;\n")
		}
		if slots {
			cg.write("  }\n")
		}
		cg.write("  }\n")
		cg.localTypes = nil
	}
	cg.returnsVoid = savedVoid
	cg.tailGroup = nil
	cg.tailGroupParams = nil
	cg.tailGroupSlots = false
	cg.tailParamPtrs = nil

	cg.write("  }\n")
	cg.write("  }\n")
	cg.write("}\n\n")

	// Wrappers preserve each member's public identity.
	for _, member := range members {
		fn := cg.programFunctions[member]
		guarded := cg.beginNativeFallback(fn)
		cg.write(fmt.Sprintf("%s%s %s( ", cg.linkage(fn), returnType, cg.cFunctionName(member)))
		for i, param := range fn.Parameters {
			if i > 0 {
				cg.write(", ")
			}
			cg.write(cg.cParameter(param.Type, param.Name.Value))
		}
		cg.write(" ) {\n")
		if returnType == "void" {
			cg.write(fmt.Sprintf("  %s( %s_%s", engine, engine, spelled[member]))
		} else {
			cg.write(fmt.Sprintf("  return %s( %s_%s", engine, engine, spelled[member]))
		}
		for _, param := range fn.Parameters {
			cg.write(", " + cg.cVariable(param.Name.Value))
		}
		cg.write(" );\n")
		cg.write("}\n\n")
		if guarded {
			cg.write("#endif\n")
		}
	}
}

// trampolineNames chooses the C names one tail cycle defines: its engine,
// from which the state of a member is named (engine, `_`, the member), and
// the type of its states. The engine is `oak_tramp_` and the members,
// spelled as parts and joined by `_`, and the type is the engine and
// `_state`, so the cycle of `ping` and `pong` has `oak_tramp_ping_pong`,
// `oak_tramp_ping_pong_state` and the states `oak_tramp_ping_pong_ping` and
// `oak_tramp_ping_pong_pong`. A member is spelled by the name its own C
// symbol is made from (programName), and the members come in the order of
// those names (inProgramOrder): the engine of `ping[T]` and `pong[T]` at
// `u32` is `oak_tramp_ping_u32_pong_u32`, whatever the compiler calls the
// two instances.
//
// Joining is not injective: the cycles {`a_b`, `c`} and {`a`, `b_c`} join
// to one name, and a member spelled `state` names a state as the type is
// named. taken holds the names the groups before this one defined. A group
// whose names are not all free takes them behind a `0`, then `00`, and so
// on (`oak_tramp_0a_b_c`), and a type whose name is a state's takes its
// `state` behind zeros the same way. The names of a program are a
// function of the program: the groups come in the order the analysis
// gives them (docs/spec/90-backend.md, "C identifier mangling").
func trampolineNames(members []string, taken map[string]bool) (engine, stateType string) {
	parts := make([]string, len(members))
	isPart := make(map[string]bool, len(members))
	for i, member := range members {
		parts[i] = cSpelling(programName(member))
		isPart[parts[i]] = true
	}
	states := "state"
	for isPart[states] {
		states = "0" + states
	}
	joined := strings.Join(parts, "_")
	for escape := ""; ; escape += "0" {
		engine = "oak_tramp_" + escape + joined
		stateType = engine + "_" + states
		names := []string{engine, stateType}
		for _, part := range parts {
			names = append(names, engine+"_"+part)
		}
		free := true
		for _, name := range names {
			free = free && !taken[name]
		}
		if free {
			for _, name := range names {
				taken[name] = true
			}
			return engine, stateType
		}
	}
}

// tailSlot names the engine's slot for the parameters at position i.
func tailSlot(i int) string {
	return fmt.Sprintf("__oak_slot_%d", i)
}

// sharedParameterNames reports whether every member of a trampoline group
// names its parameters as the first member does, position by position.
func (cg *CodeGenerator) sharedParameterNames(members []string) bool {
	first := cg.programFunctions[members[0]]
	for _, member := range members[1:] {
		fn := cg.programFunctions[member]
		if len(fn.Parameters) != len(first.Parameters) {
			return false
		}
		for i, param := range fn.Parameters {
			if param.Name.Value != first.Parameters[i].Name.Value {
				return false
			}
		}
	}
	return true
}

// emitTailParamAliases declares pointer aliases before a tail-call loop for
// any parameter whose name is shadowed by an inner local or pattern binding
// inside bodies, so parameter rebinding updates the outer parameter slot.
func (cg *CodeGenerator) emitTailParamAliases(params []*ast.FunctionParameter, bodies ...ast.Expression) map[int]string {
	shadowed := shadowedParameters(params, bodies...)
	if len(shadowed) == 0 {
		return nil
	}
	ptrs := make(map[int]string, len(shadowed))
	for i, param := range params {
		if !shadowed[i] || param == nil || param.Name == nil {
			continue
		}
		if _, isFn := param.Type.(*ast.FunctionTypeExpression); !isFn && cg.parseTypeExpression(param.Type) == "void" {
			continue
		}
		ptrName := fmt.Sprintf("__oak_tail_param_%d", i)
		cg.write("  " + cg.cParameterPointer(param.Type, ptrName) + fmt.Sprintf(" = &%s;\n", cg.cVariable(param.Name.Value)))
		ptrs[i] = ptrName
	}
	return ptrs
}

func (cg *CodeGenerator) cParameterPointer(typeExpr ast.Expression, ptrName string) string {
	if fn, ok := typeExpr.(*ast.FunctionTypeExpression); ok {
		return cg.cFunctionPointer(fn, "*"+ptrName)
	}
	return fmt.Sprintf("%s *%s", cg.parseTypeExpression(typeExpr), ptrName)
}

func shadowedParameters(params []*ast.FunctionParameter, bodies ...ast.Expression) map[int]bool {
	paramIdx := make(map[string]int, len(params))
	for i, p := range params {
		if p != nil && p.Name != nil {
			paramIdx[p.Name.Value] = i
		}
	}
	if len(paramIdx) == 0 {
		return nil
	}
	var shadowed map[int]bool
	mark := func(name string) {
		if name == "" || name == "_" {
			return
		}
		if idx, ok := paramIdx[name]; ok {
			if shadowed == nil {
				shadowed = make(map[int]bool)
			}
			shadowed[idx] = true
		}
	}
	var walkPattern func(ast.Pattern)
	var walkExpr func(ast.Expression)
	var walkStmt func(ast.Statement)
	walkPattern = func(pat ast.Pattern) {
		switch p := pat.(type) {
		case *ast.BindingPattern:
			if p.Name != nil {
				mark(p.Name.Value)
			}
		case *ast.VariantPattern:
			if p.Payload != nil {
				walkPattern(p.Payload)
			}
		}
	}
	walkExpr = func(expr ast.Expression) {
		switch e := expr.(type) {
		case *ast.BlockExpression:
			if e.Block != nil {
				for _, s := range e.Block.Statements {
					walkStmt(s)
				}
			}
		case *ast.MatchExpression:
			walkExpr(e.Scrutinee)
			for _, arm := range e.Arms {
				if arm != nil {
					walkPattern(arm.Pattern)
					walkExpr(arm.Body)
				}
			}
		case *ast.InvocationExpression:
			walkExpr(e.Function)
			for _, a := range e.Arguments {
				walkExpr(a)
			}
		case *ast.InfixExpression:
			walkExpr(e.Left)
			walkExpr(e.Right)
		case *ast.PrefixExpression:
			walkExpr(e.Right)
		case *ast.IndexExpression:
			walkExpr(e.Left)
			walkExpr(e.Index)
		case *ast.SliceExpression:
			walkExpr(e.Seq)
			walkExpr(e.Low)
			walkExpr(e.High)
		case *ast.ArrayLiteral:
			for _, el := range e.Elements {
				walkExpr(el)
			}
		case *ast.RecordLiteral:
			for _, f := range e.OrderedFields() {
				walkExpr(f.Value)
			}
		case *ast.VariantExpression:
			walkExpr(e.Payload)
		}
	}
	walkStmt = func(stmt ast.Statement) {
		switch s := stmt.(type) {
		case *ast.VariableDeclaration:
			if s.Name != nil {
				mark(s.Name.Value)
			}
			walkExpr(s.Value)
		case *ast.ExpressionStatement:
			walkExpr(s.Expression)
		case *ast.AssignmentStatement:
			walkExpr(s.Value)
		case *ast.IndexAssignmentStatement:
			if s.Target != nil {
				walkExpr(s.Target.Left)
				walkExpr(s.Target.Index)
			}
			walkExpr(s.Value)
		case *ast.WhileStatement:
			walkExpr(s.Condition)
			if s.Body != nil {
				for _, inner := range s.Body.Statements {
					walkStmt(inner)
				}
			}
		case *ast.IfStatement:
			walkExpr(s.Condition)
			if s.Consequence != nil {
				for _, inner := range s.Consequence.Statements {
					walkStmt(inner)
				}
			}
			if s.Alternative != nil {
				walkStmt(s.Alternative)
			}
		case *ast.BlockStatement:
			for _, inner := range s.Statements {
				walkStmt(inner)
			}
		case *ast.UnsafeBlock:
			if s.Body != nil {
				for _, inner := range s.Body.Statements {
					walkStmt(inner)
				}
			}
		}
	}
	for _, body := range bodies {
		walkExpr(body)
	}
	return shadowed
}

// emitTailGroupContinue lowers a tail call between trampoline members:
// arguments are evaluated into temporaries, the engine's parameters (or its
// slots, where the members name their parameters differently) are rebound,
// the state switches to the callee, and the loop continues in the same
// frame.
func (cg *CodeGenerator) emitTailGroupContinue(call *ast.InvocationExpression, stateTag string, tc *typechecker.TypeChecker) {
	cg.write("  {\n")
	cg.emitTailArguments(cg.tailGroupParams, call.Arguments, tc)
	cg.write(fmt.Sprintf("    __oak_state = %s;\n", stateTag))
	cg.write("    continue;\n")
	cg.write("  }\n")
}

// emitTailLoopContinue lowers a tail self-call inside a loop-lowered function:
// arguments are evaluated into temporaries first so parameter rebinding is
// order-independent, then the loop continues in the same frame.
func (cg *CodeGenerator) emitTailLoopContinue(call *ast.InvocationExpression, tc *typechecker.TypeChecker) {
	cg.write("  {\n")
	cg.emitTailArguments(cg.tailLoopFunction.Parameters, call.Arguments, tc)
	cg.write("    continue;\n")
	cg.write("  }\n")
}

// Stage all actual arguments before rebinding any parameter. The declaration
// is the same as the formal's, including the name inside a C function pointer.
func (cg *CodeGenerator) emitTailArguments(params []*ast.FunctionParameter, args []ast.Expression, tc *typechecker.TypeChecker) {
	for i, param := range params {
		if i >= len(args) {
			break
		}
		name := fmt.Sprintf("__oak_tail_%d", i)
		cg.write("    " + cg.cParameter(param.Type, name) + " = ")
		cg.emitExpressionFragment(args[i], tc)
		cg.output.WriteString(";\n")
	}
	for i, param := range params {
		if i >= len(args) {
			break
		}
		if cg.tailGroupSlots {
			cg.write(fmt.Sprintf("    %s = __oak_tail_%d;\n", tailSlot(i), i))
		} else if ptrName := cg.tailParamPtrs[i]; ptrName != "" {
			cg.write(fmt.Sprintf("    *%s = __oak_tail_%d;\n", ptrName, i))
		} else {
			cg.write(fmt.Sprintf("    %s = __oak_tail_%d;\n", cg.cVariable(param.Name.Value), i))
		}
	}
}

// emitFunctionBody emits the body of a function (expression or block)
// Note: FunctionStatement.Body is an Expression. Block bodies arrive as
// ast.BlockExpression with every statement retained; the trailing expression
// statement becomes the C return.
func (cg *CodeGenerator) emitFunctionBody(body ast.Expression, tc *typechecker.TypeChecker) {
	if block, ok := body.(*ast.BlockExpression); ok && block.Block != nil {
		cg.emitBlockStatement(block.Block, tc, true)
		return
	}
	// An expression body is the return statement's line, not the line
	// after the signature's directive.
	cg.emitLineDirective(lineToken(body))
	cg.emitExpression(body, tc)
}

// lineToken is the token whose line an expression starts on, for #line
// directives: tokenOf's shapes and the literals. A zero token has no line,
// and emitLineDirective writes nothing for it.
func lineToken(expr ast.Expression) token.Token {
	switch e := expr.(type) {
	case *ast.IntegerLiteral:
		return e.Token
	case *ast.FloatLiteral:
		return e.Token
	case *ast.StringLiteral:
		return e.Token
	case *ast.Boolean:
		return e.Token
	}
	return tokenOf(expr)
}

// emitExpression emits C code for an expression (as a return statement)
func (cg *CodeGenerator) emitExpression(expr ast.Expression, tc *typechecker.TypeChecker) {
	cg.emitTailExpression(expr, tc, false)
}

// emitTailExpression is emitExpression for an expression that may be the
// last statement of the block being emitted (scoped; emitBoolMatchReturn).
func (cg *CodeGenerator) emitTailExpression(expr ast.Expression, tc *typechecker.TypeChecker, scoped bool) {
	// A block expression in return position stays in return position: each
	// statement runs in its own lexical scope and the trailing expression
	// returns or continues a tail loop directly instead of hoisting into a
	// sequence temporary.
	if block, isBlock := expr.(*ast.BlockExpression); isBlock && block.Block != nil {
		cg.write("  {\n")
		cg.indentLevel++
		cg.emitBlockStatement(block.Block, tc, true)
		cg.indentLevel--
		cg.write("  }\n")
		return
	}
	// Left-to-right sequencing (codegen/sequence.go): a match keeps its
	// arms in return position, so only its scrutinee is sequenced here.
	if match, isMatch := expr.(*ast.MatchExpression); isMatch {
		scrutinee := cg.sequence(match.Scrutinee, tc)
		if cg.captureMatchScrutinee(match) {
			scrutinee = cg.hoist(scrutinee, match.Scrutinee, tc)
		}
		if scrutinee != match.Scrutinee {
			sequenced := *match
			sequenced.Scrutinee = scrutinee
			expr = &sequenced
		}
	} else {
		expr = cg.sequence(expr, tc)
	}
	// In a loop-lowered function, the tail self-call in return position is
	// the loop's next iteration, not a call. Which call that is, is the
	// analyzer's answer by the declaration the call reaches, never the name
	// alone: a call through a value, or one to a function that only shares
	// the name, stays a call (discipline/callee.go).
	if cg.tailLoopFunction != nil {
		if inv, ok := expr.(*ast.InvocationExpression); ok && discipline.SelfCall(cg.tailLoopFunction, inv) {
			cg.emitTailLoopContinue(inv, tc)
			return
		}
	}
	// In a trampoline engine, a tail call to any group member is a state
	// switch inside the same frame, not a call.
	if cg.tailGroup != nil {
		if inv, ok := expr.(*ast.InvocationExpression); ok {
			if stateTag, isMember := cg.tailGroup[discipline.Callee(inv)]; isMember {
				cg.emitTailGroupContinue(inv, stateTag, tc)
				return
			}
		}
	}
	// A Bool condition match in return position emits as plain C if/else —
	// the condition evaluates exactly once, and arm bodies stay in return
	// position (blocks return their trailing value; tail calls lower to
	// loop/trampoline continues). The surface is one match form; the
	// lowering is what a C author would write (docs/spec/10-syntax.md §3a).
	if match, ok := expr.(*ast.MatchExpression); ok {
		if trueBody, falseBody, isBool := match.BoolBranches(); isBool {
			cg.emitBoolMatchReturn(match.Scrutinee, trueBody, falseBody, tc, scoped)
			return
		}
	}
	// A lowerable-shape match in return position emits as guarded statements
	// so arm bodies stay in return position: value arms return, tail calls
	// inside arms lower to loop/trampoline continues. The shape decision is
	// discipline.LowerableMatchShape — the same procedure the analyzer uses.
	if match, ok := expr.(*ast.MatchExpression); ok {
		if discipline.LowerableMatchShape(match) {
			cg.emitMatchReturn(cg.prepareADTMatch(match, tc), tc, scoped)
			return
		}
		if _, isIdent := match.Scrutinee.(*ast.Identifier); !isIdent {
			if prepared := cg.prepareADTMatch(match, tc); prepared != match {
				cg.emitMatchReturn(prepared, tc, scoped)
				return
			}
		}
	}
	// Any other match on a non-identifier scrutinee hoists it into a
	// temporary, so the scrutinee is evaluated exactly once
	// (docs/spec/30-adts-patterns.md): the ternary chain re-evaluated a
	// call per arm, running its effects again and testing later arms
	// against later results. The guarded form then also declares a
	// catch-all binding (`| other => ...`). A Bool condition match was
	// handled above and evaluates its condition once.
	if match, ok := expr.(*ast.MatchExpression); ok {
		if _, isIdent := match.Scrutinee.(*ast.Identifier); !isIdent {
			tmp := fmt.Sprintf("oak__scrutinee_%d", cg.scrutineeCounter)
			cg.scrutineeCounter++
			cType, container := cg.checkedCType(match.Scrutinee, tc)
			cg.write(fmt.Sprintf("  %s %s = ", cType, cIdent(tmp)))
			cg.emitExpressionFragment(match.Scrutinee, tc)
			cg.output.WriteString(";\n")
			if cg.localTypes == nil {
				cg.localTypes = map[string]localContainer{}
			}
			cg.localTypes[tmp] = container
			hoisted := &ast.MatchExpression{
				BaseNode:  match.BaseNode,
				Token:     match.Token, // same position: resolution carries over
				Scrutinee: &ast.Identifier{Token: lineToken(match.Scrutinee), Value: tmp},
				Arms:      match.Arms,
			}
			if discipline.LowerableMatchShape(hoisted) {
				cg.emitMatchReturn(hoisted, tc, scoped)
				return
			}
			expr = hoisted
		}
	}
	if cg.returnsVoid {
		cg.write("  ")
		cg.emitExpressionFragment(expr, tc)
		cg.write(";\n")
		return
	}
	cg.write("  return ")
	cg.emitExpressionFragment(expr, tc)
	cg.write(";\n")
}

// hasCatchAllBinding reports a match with an arm that binds its scrutinee.
func hasCatchAllBinding(match *ast.MatchExpression) bool {
	for _, arm := range match.Arms {
		if catchAllName(arm.Pattern) != "" {
			return true
		}
	}
	return false
}

// emitStatementExpression emits C code for an expression used as a statement
func (cg *CodeGenerator) emitStatementExpression(expr ast.Expression, tc *typechecker.TypeChecker) {
	if match, ok := expr.(*ast.MatchExpression); ok {
		cg.emitMatchStatement(match, tc)
		return
	}
	// A record literal that names no type has no C expression: its fields
	// are the statements (record_statements.go).
	if cg.emitUntypedRecordStatement(expr, tc) {
		return
	}
	expr = cg.sequence(expr, tc)
	// A statement that has a value drops it, and the C says so with a cast
	// to void. `n == 4`, a bare `b` and `_ = f(x)` are statements of Oak
	// (whether the first two should be is the unused-result rule,
	// docs/spec/85-discipline.md section 6, and not the emitter's to
	// decide); emitted as `( n == 4 );` and `b;` they made the C compiler
	// answer a valid program with "expression result unused".
	if cg.statementHasValue(expr, tc) {
		cg.output.WriteString("(void)( ")
		cg.emitExpressionFragment(expr, tc)
		cg.output.WriteString(" )")
	} else {
		cg.emitExpressionFragment(expr, tc)
	}
	cg.write(";\n")
}

// checkedType is the type the checker recorded for an expression, nil when
// it recorded none.
func (cg *CodeGenerator) checkedType(expr ast.Expression, tc *typechecker.TypeChecker) typechecker.Type {
	if tc == nil {
		return nil
	}
	var checked typechecker.Type
	if tok, positioned := ast.ExpressionToken(expr); positioned {
		checked, _ = tc.ExpressionTypeAt(tok)
	}
	if checked == nil && tc.Env() != nil {
		checked = tc.Env().CheckedExpressionType(expr)
	}
	return checked
}

// statementHasValue reports whether an expression statement leaves a value
// behind: every expression but one of the unit type (a call made for its
// effect) or of the type never (a call that does not return). An expression
// the checker recorded no type for is taken by its form: a call is left as
// the call it is, and anything else is a value.
func (cg *CodeGenerator) statementHasValue(expr ast.Expression, tc *typechecker.TypeChecker) bool {
	switch cg.checkedType(expr, tc).(type) {
	case nil:
		_, isCall := expr.(*ast.InvocationExpression)
		return !isCall
	case *typechecker.UnitType, *typechecker.NeverType:
		return false
	}
	return true
}

// arithmeticHelpers names the prelude helper family for each total operator.
var arithmeticHelpers = map[string]string{
	"+": "oak_add", "-": "oak_sub", "*": "oak_mul", "/": "oak_div", "%": "oak_rem",
}

// emitInfixExpression emits C code for an infix expression (as fragment)
func (cg *CodeGenerator) emitInfixExpression(expr *ast.InfixExpression, tc *typechecker.TypeChecker) {
	// A statement condition (emitCondition) drops the grouping parentheses
	// of its top-level infix: `if ( a == b )`, not `if ( ( a == b ) )`,
	// which clang reports as -Wparentheses-equality. Operands group as usual.
	bare := cg.bareCondition
	cg.bareCondition = false
	if cg.emitBytePack(expr, tc) {
		return
	}
	// Equality on sum types, records, strings and owned arrays calls the
	// type's generated equality function (typechecker/equality.go records
	// the type).
	if expr.Operator == "==" || expr.Operator == "!=" {
		if helper, isAggregate := cg.equalityHelper(expr, tc); isAggregate {
			if expr.Operator == "!=" {
				cg.output.WriteString("!")
			}
			cg.output.WriteString(helper + "( ")
			cg.emitExpressionFragment(expr.Left, tc)
			cg.output.WriteString(", ")
			cg.emitExpressionFragment(expr.Right, tc)
			cg.output.WriteString(" )")
			return
		}
	}
	// Shifts route through the checked helpers (oak_shl_u32 and friends):
	// the operand width was recorded by the checker; without a record the
	// emission fails closed rather than guessing a width.
	if expr.Operator == "<<" || expr.Operator == ">>" {
		width, known := tc.ShiftWidth(expr.Token)
		if !known {
			cg.output.WriteString("OAK_UNSUPPORTED_SHIFT")
			return
		}
		if cg.constantContext {
			// A constant context (a global initializer) needs a C integer
			// constant expression: the shift is the plain operator at the
			// checked width, which the checker has already bounded.
			cg.output.WriteString(fmt.Sprintf("((u%d)( ", width))
			cg.emitExpressionFragment(expr.Left, tc)
			cg.output.WriteString(fmt.Sprintf(" ) %s ", expr.Operator))
			cg.emitExpressionFragment(expr.Right, tc)
			cg.output.WriteString(" )")
			return
		}
		helper := "oak_shl_u"
		if expr.Operator == ">>" {
			helper = "oak_shr_u"
		}
		cg.output.WriteString(fmt.Sprintf("%s%d( ", helper, width))
		cg.emitExpressionFragment(expr.Left, tc)
		cg.output.WriteString(", ")
		cg.emitExpressionFragment(expr.Right, tc)
		cg.output.WriteString(" )")
		return
	}
	// An operator over literal-only operands takes its type from context
	// and wraps in it (docs/spec/25-type-inference.md section 3a): `255 + 1`
	// beside a u8 is 0. C would compute it in int (256, and a signed
	// overflow for `2147483647 + 1`), so it is folded here, as the
	// interpreter evaluates it, to a constant of the recorded type, which
	// stays a C constant expression.
	if folded, ok := cg.foldLiteralOnly(expr, expr.Token, tc); ok {
		cg.output.WriteString(folded)
		return
	}
	// Fixed-width arithmetic routes through the total helpers (oak_add_u8
	// and friends): the checker recorded the result width. That includes an
	// operator over literal-only operands that did not fold above: one whose
	// evaluation traps (`7 / 0` and `7 % (2 - 2)` are accepted by the
	// checker), where C's own operator has no defined behavior and the
	// helper traps as the language says, and one at u128. A constant
	// context keeps the plain operator, and so does an expression the
	// checker recorded no width for.
	if helper, isArithmetic := arithmeticHelpers[expr.Operator]; isArithmetic && !cg.constantContext {
		// Floats keep the plain C operator: their rounding is fixed by the
		// FP_CONTRACT pragma and the absence of fast-math, not by a helper.
		if width, known := tc.ArithmeticType(expr.Token); known && !typechecker.IsFloatName(width) {
			cg.output.WriteString(fmt.Sprintf("%s_%s( ", helper, width))
			cg.emitExpressionFragment(expr.Left, tc)
			cg.output.WriteString(", ")
			cg.emitExpressionFragment(expr.Right, tc)
			cg.output.WriteString(" )")
			return
		}
	}
	// A comparison of one read with itself has its answer in Oak, and C
	// compilers report the comparison ("self-comparison always evaluates to
	// true"): the answer is emitted.
	if constant, decided := cg.selfComparison(expr, tc); decided {
		cg.output.WriteString(constant)
		return
	}
	// C style: space around operators, parentheses for grouping
	if !bare {
		cg.output.WriteString("( ")
	}
	cg.emitComparisonOperand(expr, expr.Left, true, tc)
	cg.output.WriteString(fmt.Sprintf(" %s ", expr.Operator))
	cg.emitComparisonOperand(expr, expr.Right, false, tc)
	if !bare {
		cg.output.WriteString(" )")
	}
}

// comparisonOperators are the operators whose result is a Bool about two
// operands of one type.
var comparisonOperators = map[string]bool{"==": true, "!=": true, "<": true, "<=": true, ">": true, ">=": true}

// integerComparisonType is the machine integer type a comparison compares
// in: the type its operands promote to, which the checker recorded
// (typechecker.recordArithmetic; docs/spec/20-types.md section 11.1). It
// reports false for a comparison of anything else.
func (cg *CodeGenerator) integerComparisonType(expr *ast.InfixExpression, tc *typechecker.TypeChecker) (string, bool) {
	if tc == nil || !comparisonOperators[expr.Operator] {
		return "", false
	}
	name, known := tc.ArithmeticType(expr.Token)
	if !known || typechecker.IsFloatName(name) {
		return "", false
	}
	return name, true
}

// emitComparisonOperand emits one operand of the plain C operator. Two
// shapes of operand are valid C that a C compiler reports all the same, and
// are spelled so that it has nothing to report:
//
//   - An operand narrower than the type the comparison is made in is
//     converted to that type explicitly. C converts it implicitly to the
//     same effect, and then reports a constant peer the narrow type cannot
//     hold: `x < u16(300)` over a u8 was `( x < ((u16)( 300 )) )`, "result
//     of comparison of constant 300 with expression of type 'u8' is always
//     true". The conversion is written only where it keeps every value of
//     the operand (integerWidens). The type the checker records for a
//     comparison is not always the wider one: beside an `i8`, a binding
//     inferred from a literal (`x := 128`, an `int`) is recorded at `i8`,
//     and a cast to it would cut 128 to -128. Such an operand is left to
//     C's own conversions, which compare the two at the wider type.
//   - A logical not on the left of a comparison or a bitwise operator is
//     parenthesized: `!a == b` was `( !( a ) == b )`, "logical not is only
//     applied to the left hand side of this comparison".
func (cg *CodeGenerator) emitComparisonOperand(expr *ast.InfixExpression, operand ast.Expression, left bool, tc *typechecker.TypeChecker) {
	if wide, isInteger := cg.integerComparisonType(expr, tc); isInteger && !cg.literalOnly.Is(operand) {
		if own, isPrimitive := cg.checkedType(operand, tc).(*typechecker.PrimitiveType); isPrimitive {
			if narrow := tc.FixedWidthName(own.Name); narrow != "" && narrow != wide && integerWidens(narrow, tc.FixedWidthName(wide)) {
				cg.output.WriteString(fmt.Sprintf("((%s)( ", wide))
				cg.emitExpressionFragment(operand, tc)
				cg.output.WriteString(" ))")
				return
			}
		}
	}
	if left && cg.startsWithLogicalNot(operand, tc) {
		switch expr.Operator {
		case "==", "!=", "<", "<=", ">", ">=", "&", "|", "^":
			cg.output.WriteString("( ")
			cg.emitExpressionFragment(operand, tc)
			cg.output.WriteString(" )")
			return
		}
	}
	cg.emitExpressionFragment(operand, tc)
}

// integerWidens reports that every value of the fixed-width integer type
// from is a value of the fixed-width integer type to, so converting an
// operand from the one to the other changes no value: the same signedness
// and no fewer bits, or an unsigned type into a signed one with more bits.
// A name that is not a fixed-width integer widens to nothing.
func integerWidens(from, to string) bool {
	fromBits, fromSigned, ok := fixedWidthShape(from)
	if !ok {
		return false
	}
	toBits, toSigned, ok := fixedWidthShape(to)
	if !ok {
		return false
	}
	if fromSigned == toSigned {
		return fromBits <= toBits
	}
	return !fromSigned && fromBits < toBits
}

// fixedWidthShape reads the width and the signedness from a fixed-width
// integer name as typechecker.FixedWidthName spells one (`u8` to `u128`,
// `i8` to `i64`).
func fixedWidthShape(name string) (bits int, signed bool, ok bool) {
	switch name {
	case "u8", "i8":
		bits = 8
	case "u16", "i16":
		bits = 16
	case "u32", "i32":
		bits = 32
	case "u64", "i64":
		bits = 64
	case "u128":
		bits = 128
	default:
		return 0, false, false
	}
	return bits, name[0] == 'i', true
}

// startsWithLogicalNot reports an operand whose C begins with `!`: a prefix
// not, and an inequality of aggregates, which is the negated call of their
// equality function.
func (cg *CodeGenerator) startsWithLogicalNot(operand ast.Expression, tc *typechecker.TypeChecker) bool {
	switch e := operand.(type) {
	case *ast.PrefixExpression:
		return e.Operator == "!"
	case *ast.InfixExpression:
		if e.Operator == "!=" {
			_, isAggregate := cg.equalityHelper(e, tc)
			return isAggregate
		}
	}
	return false
}

// selfComparison decides a comparison whose two operands are one read
// (sameRead) of a value that equals itself: a machine integer, a Bool, a
// function, a foreign integer or pointer. `x == x`, `x <= x` and `x >= x`
// are true and `x != x`, `x < x` and `x > x` are false; a float is left to
// the C operator, since NaN is not equal to itself.
func (cg *CodeGenerator) selfComparison(expr *ast.InfixExpression, tc *typechecker.TypeChecker) (string, bool) {
	if !comparisonOperators[expr.Operator] || !cg.sameRead(expr.Left, expr.Right, tc) {
		return "", false
	}
	if _, isLiteral := expr.Left.(*ast.IntegerLiteral); isLiteral {
		// Two equal integer literals are a constant expression of C as
		// they stand, and no compiler reports them.
		return "", false
	}
	if _, isInteger := cg.integerComparisonType(expr, tc); !isInteger {
		switch operand := cg.checkedType(expr.Left, tc).(type) {
		case *typechecker.BoolType, *typechecker.FunctionType:
		case *typechecker.CType:
			spelling := cg.parseTypeExpression(&ast.Identifier{Value: operand.String()})
			if strings.Contains(spelling, "float") || strings.Contains(spelling, "double") {
				return "", false
			}
		default:
			return "", false
		}
	}
	switch expr.Operator {
	case "==", "<=", ">=":
		return "oak_Bool_True", true
	}
	return "oak_Bool_False", true
}

// sameRead reports whether two operands read one thing and evaluate nothing
// else: one name, one literal, one field of a same read, or one element of
// a same read at a same index the checker proved in range, which is
// emitted as the bare subscript (emitCoreIndex). A call, a checked index
// and an operator are not reads: each is evaluated, and may trap.
func (cg *CodeGenerator) sameRead(left, right ast.Expression, tc *typechecker.TypeChecker) bool {
	switch l := left.(type) {
	case *ast.Boolean:
		r, same := right.(*ast.Boolean)
		return same && l.Value == r.Value
	case *ast.IntegerLiteral:
		r, same := right.(*ast.IntegerLiteral)
		return same && l.Value == r.Value && l.Wide == r.Wide && l.CheckedU128 == r.CheckedU128
	case *ast.Identifier:
		r, same := right.(*ast.Identifier)
		if !same || l.Value != r.Value {
			return false
		}
		// A name a catch-all arm binds is spelled as its scrutinee.
		_, aliased := cg.matchAliases[l.Value]
		return !aliased
	case *ast.IndexExpression:
		r, same := right.(*ast.IndexExpression)
		if !same || !l.Dot || !r.Dot {
			return false
		}
		lf, lNamed := l.Index.(*ast.Identifier)
		rf, rNamed := r.Index.(*ast.Identifier)
		return lNamed && rNamed && lf.Value == rf.Value && cg.sameRead(l.Left, r.Left, tc)
	case *ast.InvocationExpression:
		r, same := right.(*ast.InvocationExpression)
		if !same || !isCoreIndex(l) || !isCoreIndex(r) || tc == nil || !tc.IndexProven(l.Token) || !tc.IndexProven(r.Token) {
			return false
		}
		return cg.sameRead(l.Arguments[0], r.Arguments[0], tc) && cg.sameRead(l.Arguments[1], r.Arguments[1], tc)
	}
	return false
}

// emitCondition emits the condition of an if or while: an infix at the
// top level is written without its grouping parentheses, since the
// statement's own parentheses already hold it.
func (cg *CodeGenerator) emitCondition(expr ast.Expression, tc *typechecker.TypeChecker) {
	if _, isInfix := expr.(*ast.InfixExpression); isInfix {
		cg.bareCondition = true
	}
	cg.emitExpressionFragment(expr, tc)
	cg.bareCondition = false
}

// emitExpressionFragment emits a fragment of an expression (no return statement)
func (cg *CodeGenerator) emitExpressionFragment(expr ast.Expression, tc *typechecker.TypeChecker) {
	// An expression that does not return, where a value is expected, is
	// written with the trap and the value its position needs
	// (codegen/never.go).
	if cg.emitNeverFlow(expr, tc) {
		return
	}
	switch e := expr.(type) {
	case *ast.IntegerLiteral:
		if e.CheckedU128 {
			cg.output.WriteString(fmt.Sprintf("((u128)%dULL)", e.Magnitude()))
		} else if e.Wide {
			cg.output.WriteString(fmt.Sprintf("%dULL", e.Magnitude()))
		} else {
			cg.output.WriteString(fmt.Sprintf("%d", e.Value))
		}
	case *ast.FloatLiteral:
		cg.emitFloatLiteral(e, tc)
	case *ast.StringLiteral:
		// Emit string literal as a string struct
		idx, exists := cg.stringLiteralMap[e.Value]
		if !exists {
			// Should not happen if collectStringLiterals was called
			idx = len(cg.stringLiterals)
			cg.stringLiterals = append(cg.stringLiterals, e.Value)
			cg.stringLiteralMap[e.Value] = idx
		}
		// Create string struct: { .data = (u8*)str_lit_N, .len = LEN }
		cg.output.WriteString(fmt.Sprintf("( (string) { .data = (u8*)str_lit_%d, .len = %d } )", idx, len(e.Value)))
	case *ast.Boolean:
		if e.Value {
			cg.output.WriteString("oak_Bool_True")
		} else {
			cg.output.WriteString("oak_Bool_False")
		}
	case *ast.Identifier:
		// The name an expression-position catch-all binds reads its
		// scrutinee (emitInlineArmBody). The scrutinee's own names belong
		// to the enclosing scope, so the alias steps aside while it emits.
		if alias, aliased := cg.matchAliases[e.Value]; aliased {
			cg.restoreMatchAlias(e.Value, alias.outer)
			cg.output.WriteString("( ")
			cg.emitExpressionFragment(alias.value, tc)
			cg.output.WriteString(" )")
			cg.matchAliases[e.Value] = alias
			return
		}
		// A program function named as a value (passed to a higher-order
		// function, stored in a function-typed binding) is its C symbol. A
		// local of the same name — scope is per package, so an imported
		// package's local may share a root function's name — stays a local.
		_, isLocal := cg.localTypes[e.Value]
		if target := cg.programFunctions[e.Value]; target != nil && target.Receiver == nil && !isLocal {
			if target.ExternSymbol != "" && typechecker.ValidCSymbol(target.ExternSymbol) {
				cg.output.WriteString(cg.externCallee(target))
			} else {
				cg.output.WriteString(cg.functionSymbol(e.Value))
			}
			return
		}
		if _, isTargetConstant := cg.targetConstants[e.Value]; isTargetConstant && !isLocal {
			// A target constant's static carries a prefixed C name
			// (codegen/globals.go, docs/spec/92-ffi.md section 2.11).
			cg.output.WriteString(targetConstantCName(e.Value))
			return
		}
		cg.output.WriteString(cg.cVariable(e.Value))
	case *ast.InfixExpression:
		cg.emitInfixExpression(e, tc)
	case *ast.PrefixExpression:
		operator := e.Operator
		// Unary minus on a machine integer is total in its width: route
		// through oak_neg_<type> (the checker recorded the width) except in
		// constant contexts. A minus over literal-only operands has the
		// value the language gives it too (emitMinusOverLiterals).
		if operator == "-" && !cg.constantContext {
			if cg.emitMinusOverLiterals(e, tc) {
				return
			}
			if !cg.literalOnly.Is(e.Right) {
				if width, known := tc.ArithmeticType(e.Token); known {
					cg.output.WriteString(fmt.Sprintf("oak_neg_%s( ", width))
					cg.emitExpressionFragment(e.Right, tc)
					cg.output.WriteString(" )")
					return
				}
			}
		}
		// Oak's unary ^ (bitwise complement, Go-style) is C's ~; C's
		// unary ^ does not exist. It is applied at the type the checker
		// recorded for it, whatever type C gives its operand, and without
		// a record the emission fails closed, as a shift's does
		// (emitComplement).
		if operator == "^" {
			cg.emitComplement(e, tc)
			return
		}
		cg.output.WriteString(operator)
		cg.output.WriteString("( ")
		cg.emitExpressionFragment(e.Right, tc)
		cg.output.WriteString(" )")
	case *ast.IndexExpression:
		// Field access (the Dot mark) or array indexing — never guessed
		// from the index's shape.
		if e.Dot {
			cg.emitExpressionFragment(e.Left, tc)
			if ident, ok := e.Index.(*ast.Identifier); ok {
				cg.output.WriteString(fmt.Sprintf(".%s", cIdent(ident.Value)))
			} else {
				cg.output.WriteString(".OAK_UNSUPPORTED_FIELD")
			}
		} else {
			// Bracket indexing that reaches the fragment emitter unlowered
			// goes through the checked-lvalue helper when the container is
			// known, so element access is never unchecked.
			info := cg.localContainerOf(e.Left)
			if info.kind == containerView || info.kind == containerSpan {
				// Typed literal bodies may reach this emitter without the
				// core_index rewrite. A view is a struct, not a C pointer;
				// use the same checked access as an ordinary lowered read.
				cg.emitCoreIndex(&ast.InvocationExpression{Token: e.Token, Arguments: []ast.Expression{e.Left, e.Index}}, tc)
				return
			}
			if info.kind == containerOwnedArray {
				cg.emitExpressionFragment(e.Left, tc)
				if tc != nil && tc.IndexProven(e.Token) {
					// The checker proved the element in range
					// (typechecker/extents.go): `a[i].f = v` under `i < N`
					// selects the element directly, as a read would.
					cg.output.WriteString(".v[ ")
					cg.emitExpressionFragment(e.Index, tc)
					cg.output.WriteString(" ]")
				} else {
					cg.output.WriteString(".v[ oak_lv_idx( (u64)( ")
					cg.emitExpressionFragment(e.Index, tc)
					cg.output.WriteString(fmt.Sprintf(" ), %d ) ]", info.length))
				}
			} else {
				cg.emitExpressionFragment(e.Left, tc)
				cg.output.WriteString("[ ")
				cg.emitExpressionFragment(e.Index, tc)
				cg.output.WriteString(" ]")
			}
		}
	case *ast.VariantExpression:
		// ADT variant construction: .Ok or Status::Ok
		if e.TypeName != nil {
			// A qualified construction of a generic ADT (`Box.Full(x)` where
			// `Box[T]`) names the template, not the instantiation; the
			// checker's recorded resolution knows which instantiation it
			// was checked against, so that wins when present and the
			// spelled name is the concrete-ADT fallback.
			typeName := cg.cTypeName(e.TypeName.Value)
			if mangled, resolved := tc.VariantResolution(e); resolved && mangled != "" {
				typeName = cg.cTypeName(mangled)
			} else if template := cg.adtTypes[e.TypeName.Value]; template != nil && len(template.TypeParams) > 0 {
				// A template has no representation of its own and so no
				// constructor (emitADTType): the spelled name would call
				// a function the generated C never declares. Without a
				// recorded instance the construction fails closed by
				// name, as the shorthand does below. The checker records
				// the instance of every constructor it gives an
				// instance's type (docs/spec/30-adts-patterns.md section
				// 9.3) and refuses one that nothing determines.
				cg.output.WriteString("OAK_UNRESOLVED_VARIANT")
				return
			}
			cg.output.WriteString(variantConstructor(typeName, e.Variant.Value) + "(")
			if e.Payload != nil {
				cg.emitExpressionFragment(e.Payload, tc)
			}
			cg.output.WriteString(")")
		} else {
			// Bare variant: the type checker's recorded resolution is the
			// authority (typechecker/mono.go) — it knows which
			// instantiation this constructor was checked against. The
			// unique-name search over concrete declarations is the
			// fallback; generic templates never participate; ambiguity
			// fails closed.
			adtName := ""
			if mangled, resolved := tc.VariantResolution(e); resolved {
				adtName = mangled
			}
			if adtName == "" {
				for name, adt := range cg.adtTypes {
					if len(adt.TypeParams) > 0 {
						continue
					}
					for _, variant := range adt.Variants {
						if variant.Name.Value == e.Variant.Value {
							if adtName != "" && adtName != name {
								adtName = ""
								break
							}
							adtName = name
						}
					}
				}
			}
			if adtName == "" {
				cg.output.WriteString("OAK_UNRESOLVED_VARIANT")
				return
			}
			cg.output.WriteString(variantConstructor(cg.cTypeName(adtName), e.Variant.Value) + "(")
			if e.Payload != nil {
				cg.emitExpressionFragment(e.Payload, tc)
			}
			cg.output.WriteString(")")
		}
	case *ast.InvocationExpression:
		if isCoreIndex(e) {
			cg.emitCoreIndex(e, tc)
			return
		}
		if isCoreSlice(e) {
			if !cg.emitBorrowedSlice(e, tc) {
				cg.output.WriteString("OAK_UNSUPPORTED_SLICE_SOURCE")
			}
			return
		}
		if access, isDot := e.Function.(*ast.IndexExpression); isDot && access.Dot && e.ResolvedMethod != "" {
			// An ADT method call (docs/spec/90-backend.md): a direct call to
			// the method's C function with the receiver as the first
			// argument. No dispatch, no thunk, no allocation.
			typeName, method, _ := strings.Cut(e.ResolvedMethod, "::")
			cg.output.WriteString(cg.cMethodName(typeName, method))
			cg.output.WriteString("( ")
			cg.emitExpressionFragment(access.Left, tc)
			for _, arg := range e.Arguments {
				cg.output.WriteString(", ")
				cg.emitExpressionFragment(arg, tc)
			}
			cg.output.WriteString(" )")
			return
		}
		// A custody transition (docs/spec/92-ffi.md section 2.8.5) hands the
		// buffer over as pointer and count and yields the same buffer under
		// its new type: the foreign call is sequenced before the copy.
		if operand := cg.custodyTransitionOperand(e); operand != nil && !cg.inCustodyWrap {
			cg.inCustodyWrap = true
			cg.output.WriteString("( ")
			cg.emitExpressionFragment(e, tc)
			cg.inCustodyWrap = false
			cg.output.WriteString(", (")
			transition, _ := declaredCallee(e)
			cg.output.WriteString(cg.parseTypeExpression(cg.programFunctions[transition.Value].ReturnType))
			cg.output.WriteString("){ ( ")
			cg.emitExpressionFragment(operand, tc)
			cg.output.WriteString(" ).base, ( ")
			cg.emitExpressionFragment(operand, tc)
			cg.output.WriteString(" ).len } )")
			return
		}
		// An inbound buffer borrow (docs/spec/92-ffi.md section 2.7) is
		// spelled as an index over a library member, so it comes before the
		// generic index-call paths. A call through an element of a field
		// named `borrow`, under a binding named `c`, is spelled the same
		// way: the form is the one the type checker marked as the library's
		// (ast.CallLibrary).
		if member, element, isForeign := typechecker.ForeignBorrowCall(e); isForeign && e.CheckedBinding == ast.CallLibrary && (len(e.Arguments) == 2 || (member == "borrow_string" && len(e.Arguments) == 1)) {
			cg.emitForeignBorrow(member, element, e, tc)
			return
		}
		// A foreign function pointer named by c.fn_at(p) (docs/spec/92-ffi.md
		// section 2.10): the pointer, NULL-checked at the conversion.
		if typechecker.ForeignFunctionAtCall(e) && len(e.Arguments) == 1 {
			cg.emitForeignFunctionAt(e, tc)
			return
		}
		// A refinement's construction: the base value through its guard
		// (typechecker/refinements.go).
		if name, isRefinement := tc.RefinedConstruction(e.Token); isRefinement && len(e.Arguments) == 1 {
			if tc.RefinementDischarged(e.Token) {
				// The facts in scope proved the predicate: no guard.
				cg.output.WriteString(fmt.Sprintf("((%s)( ", cg.cTypeName(name)))
				cg.emitExpressionFragment(e.Arguments[0], tc)
				cg.output.WriteString(" ))")
				return
			}
			cg.output.WriteString(fmt.Sprintf("oak_refine_%s( ", cg.cTypeName(name)))
			cg.emitExpressionFragment(e.Arguments[0], tc)
			cg.output.WriteString(" )")
			return
		}
		// Sealed-boundary coercions are identities: the fresh abstract type is
		// a typedef alias of its underlying type (docs/spec/83-modules.md
		// section 6.3).
		if coercion, builtin := builtinCallee(e); builtin && len(e.Arguments) == 1 && coercionBuiltin(coercion.Value) {
			cg.emitExpressionFragment(e.Arguments[0], tc)
			return
		}
		if accessor, ok := e.Function.(*ast.FieldAccessorExpression); ok && len(e.Arguments) == 1 {
			cg.output.WriteString("( ")
			cg.emitExpressionFragment(e.Arguments[0], tc)
			cg.output.WriteString(" ).")
			cg.output.WriteString(cIdent(accessor.Field.Value))
			return
		}
		if cg.emitAtomicInvocation(e, tc) {
			return
		}
		// Function or method call. Runtime builtins lower to their always-on
		// helpers; calls to variadic functions bundle the trailing arguments
		// into a caller-owned stack array passed as a view.
		// Compiler-known library calls first: c conversions become explicit
		// casts, arm64 instruction functions become their helpers.
		if cg.emitLibraryCall(e, tc) {
			return
		}
		// Explicit integer conversions ({target}_{op}_{source}) lower to
		// their total two's-complement helpers.
		if cg.emitConversionCall(e, tc) {
			return
		}
		// Checked and saturating arithmetic (docs/spec/20-types.md
		// section 11.1a) lower to their overflow-detecting helpers.
		if cg.emitArithmeticCall(e, tc) {
			return
		}
		// Floating-point intrinsics lower to their correctly rounded C99
		// realizations (docs/spec/20-types.md section 11.3.8).
		if cg.emitFloatIntrinsicCall(e, tc) {
			return
		}
		if ident, ok := declaredCallee(e); ok && !cg.isLocalName(ident.Value) {
			if fn, isVariadicCallee := cg.variadicCallee(ident.Value); isVariadicCallee {
				cg.emitVariadicCall(fn, e, tc)
				return
			}
		}
		if cg.emitIndirectVariadicCall(e, tc) {
			return
		}
		if ident, isBuiltin := builtinCallee(e); isBuiltin {
			// assert_eq / assert_ne name both values on failure; the checker
			// recorded the operand type by position, which selects the
			// printing helper (docs/spec/85-discipline.md section 5).
			if (ident.Value == "assert_eq" || ident.Value == "assert_ne") && len(e.Arguments) == 2 {
				name, known := tc.ArithmeticType(ident.Token)
				if !known {
					name = "u64"
				}
				cg.output.WriteString(fmt.Sprintf("oak_%s_%s( ", ident.Value, name))
				cg.emitExpressionFragment(e.Arguments[0], tc)
				cg.output.WriteString(", ")
				cg.emitExpressionFragment(e.Arguments[1], tc)
				cg.output.WriteString(fmt.Sprintf(", %s, %d )", sourceNameLiteral(cg.tokenSourceFile(ident.Token)), ident.Token.Line))
				return
			}
			if cg.emitStringViewCall(e, tc) {
				return
			}
			if ident.Value == "len" && len(e.Arguments) == 1 {
				cg.emitLen(e, tc)
				return
			}
			if (ident.Value == "view" || ident.Value == "span") && len(e.Arguments) == 1 {
				cg.emitBorrowConstruction(ident.Value, e, tc)
				return
			}
			if (ident.Value == "view_as" || ident.Value == "span_as") && len(e.Arguments) == 1 {
				cg.emitScalarCast(ident.Value, e, tc)
				return
			}
			if ident.Value == "volatile_zero" && len(e.Arguments) == 1 {
				info := cg.localContainerOf(e.Arguments[0])
				if info.kind != containerSpan || info.element == "" {
					cg.output.WriteString("OAK_UNSUPPORTED_VOLATILE_ZERO_SOURCE")
					return
				}
				spanType := fmt.Sprintf("oak_span_%s", cg.elementIdent(info.element))
				if !cg.types[spanType] {
					cg.output.WriteString("OAK_UNSUPPORTED_VOLATILE_ZERO_TYPE")
					return
				}
				cg.sliceHelpers["00_oak_volatile_zero_bytes"] = `/* volatile_zero: optimization-resistant erasure of a writable span */
static void oak_volatile_zero_bytes(void *ptr, size_t n) {
  volatile u8 *p = (volatile u8 *)ptr;
  for (size_t i = 0; i < n; i++) {
    p[i] = 0;
  }
#if (defined(__GNUC__) || defined(__clang__)) && !defined(__wasm__)
  __asm__ volatile("" : : "r"(p) : "memory");
#endif
}

`
				helper := fmt.Sprintf("oak_volatile_zero_%s", cg.elementIdent(info.element))
				cg.sliceHelpers[helper] = fmt.Sprintf(`static inline void %s(%s s) {
  if ((size_t)s.len > SIZE_MAX / sizeof(*s.base)) { __builtin_trap(); }
  oak_volatile_zero_bytes((void *)s.base, (size_t)s.len * sizeof(*s.base));
}

`, helper, spanType)
				cg.output.WriteString(helper + "( ")
				cg.emitExpressionFragment(e.Arguments[0], tc)
				cg.output.WriteString(" )")
				return
			}
			if ident.Value == "subslice" && len(e.Arguments) == 3 {
				// subslice(v, start, n) derives a view/span of the same kind
				// (docs/spec/50-borrowing.md); the helper traps past the end.
				info := cg.localContainerOf(e.Arguments[0])
				helper := ""
				switch info.kind {
				case containerView:
					helper = fmt.Sprintf("oak_view_subslice_%s", cg.elementIdent(info.element))
				case containerSpan:
					helper = fmt.Sprintf("oak_span_subslice_%s", cg.elementIdent(info.element))
				}
				if helper == "" {
					cg.output.WriteString("OAK_UNSUPPORTED_SUBSLICE_SOURCE")
					return
				}
				cg.output.WriteString(helper + "( ")
				cg.emitExpressionFragment(e.Arguments[0], tc)
				cg.output.WriteString(", (u64)( ")
				cg.emitExpressionFragment(e.Arguments[1], tc)
				cg.output.WriteString(" ), (u64)( ")
				cg.emitExpressionFragment(e.Arguments[2], tc)
				cg.output.WriteString(" ) )")
				return
			}
			if target, isCast := primitiveCasts[ident.Value]; isCast && len(e.Arguments) == 1 {
				// f32(x) over a storage format is an exact widening through
				// its helper, never a C cast of the uint16_t carrier
				// (docs/spec/20-types.md section 11.3.1).
				if source, recorded := tc.ArithmeticType(e.Token); recorded && strings.HasPrefix(source, "widen_") {
					cg.output.WriteString(fmt.Sprintf("oak_%s( ", source))
					cg.emitExpressionFragment(e.Arguments[0], tc)
					cg.output.WriteString(" )")
					return
				}
				cg.output.WriteString(fmt.Sprintf("((%s)( ", target))
				cg.emitExpressionFragment(e.Arguments[0], tc)
				cg.output.WriteString(" ))")
				return
			}
			if cg.emitLayoutBuiltin(ident, e, tc) {
				return
			}
		}
		if signature, isSend := typechecker.MessageSendCallee(e.Function); isSend {
			// An Objective-C message send (docs/spec/92-ffi.md section
			// 2.12): objc_msgSend cast to the receiver, the selector, and
			// the bracketed signature, spelled from the extern prototype
			// table exactly as a c.Fn call is.
			cg.emitMessageSendCallee(signature)
		} else if ident, ok := builtinCallee(e); ok && !untypedCall(e) {
			// A builtin that none of the cases above took is one of the
			// two that are a call of a runtime helper, or one the backend
			// has no C for. Its name is the builtin's and is never looked
			// up in a scope: written as it stood, `uint( 5 )` was a call of
			// whatever the C scope held under `uint`, a local that holds a
			// function among them, and stopped the C compiler without one.
			// The checker refuses such a call for the compiled lanes where
			// it types it (typechecker.BuiltinWithoutLowering), so no
			// program `oak vet` accepts reaches the name written here.
			helper := runtimeBuiltins[ident.Value]
			if helper == "" {
				cg.output.WriteString("OAK_UNSUPPORTED_BUILTIN_CALL")
				return
			}
			cg.output.WriteString(helper)
		} else if ident, ok := declaredCallee(e); ok && cg.foreignFnLocals[ident.Value] != nil {
			// A call through a foreign function pointer (docs/spec/92-ffi.md
			// section 2.10): the opaque pointer cast to the annotated
			// signature, spelled from the extern prototype table.
			cg.emitForeignFunctionCallee(cg.foreignFnLocals[ident.Value], e.Function, tc)
		} else if ident, ok := builtinCallee(e); ok && runtimeBuiltins[ident.Value] != "" {
			// The same two in the arm the checker does not check, where the
			// call has no binding and is read by its spelling.
			cg.output.WriteString(runtimeBuiltins[ident.Value])
		} else if ident, ok := declaredCallee(e); ok && cg.programFunctions[ident.Value] != nil && !cg.isLocalName(ident.Value) {
			// Calls to program functions use the mangled C name; calls to
			// extern bindings use Oak's declaration of the validated
			// foreign symbol (docs/spec/92-ffi.md section 2.3). A local of the same name — a
			// function-typed parameter `step` in a package whose caller also
			// declares a root function `step` — is a call through the local.
			if target := cg.programFunctions[ident.Value]; target.ExternSymbol != "" {
				if typechecker.ValidCSymbol(target.ExternSymbol) {
					cg.output.WriteString(cg.externCallee(target))
				} else {
					cg.output.WriteString("OAK_INVALID_EXTERN_SYMBOL")
				}
			} else {
				cg.output.WriteString(cg.functionSymbol(ident.Value))
			}
		} else {
			// A call through a value: a local, a parameter or a binder that
			// holds a function, or any other expression that gives one. The
			// value is written as the program named it, and a header of the
			// unit may define that name as a function-like macro, which the
			// C preprocessor invokes wherever a parenthesis follows the name:
			// `putchar_unlocked( 5 )` wrote a byte to standard output and
			// never called the function the local held. A parenthesis around
			// the callee is the form C itself gives for this (C99 7.1.4
			// paragraph 1): no parenthesis follows the name, so no macro of
			// any header takes the call
			// (docs/spec/90-backend.md, "C identifier mangling").
			cg.output.WriteString("(")
			cg.emitExpressionFragment(e.Function, tc)
			cg.output.WriteString(")")
		}
		cg.output.WriteString("( ")
		for i, arg := range e.Arguments {
			if cg.localContainerOf(arg).kind == containerBuffer && cg.isExternCallee(e) {
				// A Buffer parameter of an extern binding is the pointer and
				// the element count (section 2.8.5).
				cg.output.WriteString("( ")
				cg.emitExpressionFragment(arg, tc)
				cg.output.WriteString(" ).base, (size_t)( ")
				cg.emitExpressionFragment(arg, tc)
				cg.output.WriteString(" ).len")
			} else if operand, isSpan := boundarySpanArgument(arg); isSpan {
				// A boundary span lowers to the pointer and the element
				// count of the view or span, for this call only
				// (docs/spec/92-ffi.md section 2.5.4). No copy, no thunk.
				cg.output.WriteString("(void *)( ")
				cg.emitExpressionFragment(operand, tc)
				cg.output.WriteString(" ).base, (size_t)( ")
				cg.emitExpressionFragment(operand, tc)
				cg.output.WriteString(" ).len")
			} else if operand, isCString := cStringArgument(arg); isCString {
				cg.emitCStringArgument(operand, arg, tc)
			} else if bytes, slots, isArgv := argvArgument(arg); isArgv {
				cg.emitArgvArgument(bytes, slots, arg, tc)
			} else if operand, isOut := outArgument(arg); isOut {
				cg.emitOutArgument(operand, tc)
			} else {
				cg.emitExpressionFragment(arg, tc)
			}
			if i < len(e.Arguments)-1 {
				cg.output.WriteString(", ")
			}
		}
		// assert carries its source position so a trap can be attributed.
		if ident, ok := builtinCallee(e); ok && ident.Value == "assert" && len(e.Arguments) == 1 {
			cg.output.WriteString(fmt.Sprintf(", %s, %d", sourceNameLiteral(cg.tokenSourceFile(ident.Token)), ident.Token.Line))
		}
		cg.output.WriteString(" )")
	case *ast.BlockExpression:
		if e.Block != nil {
			cg.emitBlockExpression(e.Block, tc)
		}
	case *ast.MatchExpression:
		// Pattern matching - this is complex, emit as a block
		cg.emitMatchExpressionInline(e, tc)
	case *ast.QuantifierExpression:
		cg.emitQuantifierExpression(e, tc)
	case *ast.ArrayLiteral:
		cg.emitArrayLiteral(e, tc)
	case *ast.RecordLiteral:
		cg.emitRecordLiteral(e, tc)
	case *ast.FieldAccessorExpression:
		if e.ResolvedRecord == "" {
			cg.output.WriteString("OAK_CONTEXTUAL_FIELD_ACCESSOR")
		} else {
			cg.output.WriteString(cg.fieldAccessorCName(e.ResolvedRecord, e.Field.Value))
		}
	case *ast.FunctionLiteral:
		// Function literal (closure) - emit as function pointer
		cg.emitFunctionLiteral(e, tc)
	default:
		cg.output.WriteString(fmt.Sprintf("/* TODO: emit expression type %T */", e))
	}
}

// emitMatchExpression emits C code for a pattern matching expression
func (cg *CodeGenerator) emitMatchExpression(expr *ast.MatchExpression, tc *typechecker.TypeChecker) {
	// Try to determine scrutinee type from type environment
	// For now, we'll infer from the pattern or use a simple heuristic
	// In a full implementation, we'd use the type checker's environment

	// Check if first pattern is a variant pattern (indicates ADT match)
	if len(expr.Arms) > 0 {
		if _, ok := expr.Arms[0].Pattern.(*ast.VariantPattern); ok {
			// This is likely an ADT match
			cg.emitADTMatch(expr, tc)
			return
		}
	}

	// Scalar match
	cg.emitScalarMatch(expr, tc)
}

// emitADTMatch emits C code for ADT pattern matching
func (cg *CodeGenerator) emitADTMatch(expr *ast.MatchExpression, tc *typechecker.TypeChecker) {
	// Infer ADT type name from first variant pattern
	typeName := "Unknown"
	var adtDef *ast.ADTType
	// The type checker's recorded scrutinee instantiation is the authority
	// (typechecker/mono.go); the variant-name scan is the fallback and
	// never considers generic templates.
	if mangled, resolved := tc.MatchResolution(expr); resolved {
		if adt, registered := cg.adtTypes[mangled]; registered {
			typeName = cg.cTypeName(mangled)
			adtDef = adt
		}
	}
	if adtDef == nil && len(expr.Arms) > 0 {
		if variantPattern, ok := expr.Arms[0].Pattern.(*ast.VariantPattern); ok {
			// Try to find the ADT type by searching through known ADT types
			variantName := variantPattern.Variant.Value
			for name, adt := range cg.adtTypes {
				if len(adt.TypeParams) > 0 {
					continue
				}
				for _, variant := range adt.Variants {
					if variant.Name.Value == variantName {
						typeName = cg.cTypeName(name)
						adtDef = adt
						break
					}
				}
				if typeName != "Unknown" {
					break
				}
			}
		}
	}
	if typeName == "Unknown" {
		typeName = "ADT" // Fallback
	}
	// C style: space inside parentheses
	cg.write(fmt.Sprintf("  %s scrutinee = ", typeName))
	cg.emitExpressionFragment(expr.Scrutinee, tc)
	cg.write(";\n")
	cg.write("\n")
	cg.write("  switch ( scrutinee.tag ) {\n")
	cg.breakBarrier++
	defer func() { cg.breakBarrier-- }()
	cg.indentLevel++

	for _, arm := range expr.Arms {
		if variantPattern, ok := arm.Pattern.(*ast.VariantPattern); ok {
			variantName := variantPattern.Variant.Value
			cg.write(fmt.Sprintf("    case %s: {\n", variantTag(typeName, variantName)))
			cg.indentLevel++

			// Extract payload if present
			if variantPattern.Payload != nil {
				// Check if payload is a binding pattern
				if bindingPattern, ok := variantPattern.Payload.(*ast.BindingPattern); ok {
					payloadName := cg.cVariable(bindingPattern.Name.Value)
					// Try to determine payload type from ADT definition
					binder, unit := cg.inferPayloadBinder(adtDef, variantName, payloadName)
					if unit {
						cg.write(fmt.Sprintf("      u8 %s = 0;\n", payloadName))
					} else {
						cg.write(fmt.Sprintf("      %s = scrutinee.payload.%s;\n", binder, cIdent(variantName)))
					}
				} else {
					// Payload is not a binding - this shouldn't happen in valid code
					cg.write("      /* payload extraction */\n")
				}
			}

			// Emit body
			cg.emitExpression(arm.Body, tc)

			cg.indentLevel--
			cg.write("    } break;\n")
		}
	}

	cg.indentLevel--
	cg.write("  }\n")
}

// emitScalarMatch emits C code for scalar pattern matching
func (cg *CodeGenerator) emitScalarMatch(expr *ast.MatchExpression, tc *typechecker.TypeChecker) {
	// Emit if/else if chain (C style: space inside parentheses)
	for i, arm := range expr.Arms {
		if i == 0 {
			cg.write("  if ( ")
		} else {
			cg.write("  } else if ( ")
		}

		// Emit pattern condition
		if literalPattern, ok := arm.Pattern.(*ast.LiteralPattern); ok {
			cg.emitExpressionFragment(expr.Scrutinee, tc)
			cg.write(" == ")
			cg.emitExpressionFragment(literalPattern.Value, tc)
		} else if _, ok := arm.Pattern.(*ast.BindingPattern); ok {
			// Binding pattern - matches anything, binds to variable
			cg.write("1")
			// In full implementation, we'd need to handle the binding
			// For now, we'll assume the variable is available in the body
		} else if _, ok := arm.Pattern.(*ast.WildcardPattern); ok {
			// Wildcard - this should be the last arm
			cg.write("1")
		}

		cg.write(" ) {\n")
		cg.indentLevel++

		// Emit body
		cg.emitExpression(arm.Body, tc)

		cg.indentLevel--
	}

	cg.write("  }\n")
}

// emitMatchExpressionInline emits pattern matching as an inline expression
// This is used when a match expression is part of a larger expression
func (cg *CodeGenerator) emitMatchExpressionInline(expr *ast.MatchExpression, tc *typechecker.TypeChecker) {
	// For inline matches, we need to create a temporary variable
	// This is a simplified version - full implementation would be more sophisticated
	cg.output.WriteString("( ")

	// Determine if ADT or scalar match
	isADT := false
	if len(expr.Arms) > 0 {
		if _, ok := expr.Arms[0].Pattern.(*ast.VariantPattern); ok {
			isADT = true
		}
	}

	if isADT {
		// A sum-type match needs tag guards and payload bindings, which a
		// C expression cannot hold. The lowering moves value matches into
		// statements and return position takes the guarded form, so one
		// reaching here has a shape nothing lowers yet, such as a nested
		// payload pattern. It used to emit a placeholder comment the C
		// compiler then rejected without naming the Oak source.
		// A match in value position inside a larger expression is moved
		// into statement form by the sequencing pass (codegen/sequence.go),
		// so what is left here is either a nested payload pattern or a
		// position with no statement to hoist to.
		if nestedPayloadPattern(expr) {
			cg.globalErrors = append(cg.globalErrors, fmt.Errorf("codegen: %d:%d: this match on a sum type nests a pattern inside a payload, which the C backend does not lower yet; bind the payload and match it in its own arm", expr.Token.Line, expr.Token.Column))
		} else {
			cg.globalErrors = append(cg.globalErrors, fmt.Errorf("codegen: %d:%d: this match on a sum type is the value of an expression the C backend has no statement position for; bind the match to a local on its own line first", expr.Token.Line, expr.Token.Column))
		}
		cg.output.WriteString("0")
	} else if trueBody, falseBody, isBool := expr.BoolBranches(); isBool {
		// Bool condition match: a plain C ternary, condition evaluated once.
		cg.output.WriteString("( ")
		cg.emitExpressionFragment(expr.Scrutinee, tc)
		cg.output.WriteString(" ) ? ")
		cg.emitExpressionFragment(trueBody, tc)
		cg.output.WriteString(" : ")
		cg.emitExpressionFragment(falseBody, tc)
	} else {
		// Scalar match - a guarded ternary chain; the final arm is the
		// unconditional else (exhaustiveness is checked upstream, so a
		// match reaching codegen always has a last arm to fall to). The
		// chain reads the scrutinee once per arm, so a scrutinee that makes
		// an effectful call cannot take this form: the lowering hoists such
		// a match out of declarations and assignments, and one deeper in an
		// expression is an error rather than a call run once per arm.
		if cg.summarize(expr.Scrutinee, tc).effectful {
			cg.globalErrors = append(cg.globalErrors, fmt.Errorf("codegen: %d:%d: this match's scrutinee calls a function and sits inside a larger expression, where C would call it once per arm; bind the scrutinee or the match to a local first", expr.Token.Line, expr.Token.Column))
			cg.output.WriteString("0")
			cg.output.WriteString(" )")
			return
		}
		for i, arm := range expr.Arms {
			last := i == len(expr.Arms)-1
			if last {
				cg.emitInlineArmBody(expr, arm, tc)
				break
			}
			cg.output.WriteString("( ")
			if literalPattern, ok := arm.Pattern.(*ast.LiteralPattern); ok {
				cg.emitLiteralPatternTest(expr.Scrutinee, literalPattern.Value, tc)
			} else {
				cg.output.WriteString("1") // wildcard
			}
			cg.output.WriteString(" ) ? ")
			cg.emitInlineArmBody(expr, arm, tc)
			cg.output.WriteString(" : ")
		}
	}

	cg.output.WriteString(" )")
}

// nestedPayloadPattern reports a sum-type match with a pattern nested inside
// a payload (`.Some(.Ok(v))`): anything but a binding, a wildcard or a
// literal there.
func nestedPayloadPattern(match *ast.MatchExpression) bool {
	for _, arm := range match.Arms {
		if variant, ok := arm.Pattern.(*ast.VariantPattern); ok {
			switch variant.Payload.(type) {
			case nil, *ast.BindingPattern, *ast.WildcardPattern, *ast.LiteralPattern:
			default:
				return true
			}
		}
	}
	return false
}

// emitInlineArmBody emits an arm of an expression-position match. A C
// expression cannot declare the name a catch-all binds, so each read of the
// name reads the scrutinee again. That is exact when the scrutinee calls
// nothing effectful and the arm cannot change what the scrutinee reads
// (inlineBindingExact). Anything else is an error that names the fix,
// never C with an undeclared identifier.
func (cg *CodeGenerator) emitInlineArmBody(match *ast.MatchExpression, arm *ast.MatchArm, tc *typechecker.TypeChecker) {
	name := catchAllName(arm.Pattern)
	if name == "" {
		cg.emitExpressionFragment(arm.Body, tc)
		return
	}
	if !cg.inlineBindingExact(match.Scrutinee, arm.Body, tc) {
		cg.globalErrors = append(cg.globalErrors, fmt.Errorf("codegen: %d:%d: the catch-all arm `%s => ...` is inside a larger expression, where C cannot declare `%s`, and its scrutinee could change before `%s` is read; bind the match to a local on its own line first", arm.Token.Line, arm.Token.Column, name, name, name))
		cg.output.WriteString("0")
		return
	}
	if cg.matchAliases == nil {
		cg.matchAliases = map[string]*matchAlias{}
	}
	outer := cg.matchAliases[name]
	cg.matchAliases[name] = &matchAlias{value: match.Scrutinee, outer: outer}
	cg.emitExpressionFragment(arm.Body, tc)
	cg.restoreMatchAlias(name, outer)
}

// matchAlias is the scrutinee an expression-position catch-all's name
// stands for, and the binding of the same name it shadows.
type matchAlias struct {
	value ast.Expression
	outer *matchAlias
}

func (cg *CodeGenerator) restoreMatchAlias(name string, alias *matchAlias) {
	if alias == nil {
		delete(cg.matchAliases, name)
	} else {
		cg.matchAliases[name] = alias
	}
}

// inlineBindingExact reports whether reading the scrutinee again at each
// use of the binding is the binding's value: the scrutinee makes no
// effectful call (it would run again), no call in the arm writes a root the
// scrutinee reads, and no effectful call in the arm runs while the
// scrutinee reads a global (codegen/sequence.go summarize).
func (cg *CodeGenerator) inlineBindingExact(scrutinee, body ast.Expression, tc *typechecker.TypeChecker) bool {
	read := cg.summarize(scrutinee, tc)
	if read.effectful {
		return false
	}
	arm := cg.summarize(body, tc)
	for root := range read.reads {
		if arm.writes[root] {
			return false
		}
	}
	return !(read.global && arm.effectful)
}

// Helper functions for name mangling and type parsing

func (cg *CodeGenerator) cTypeName(oakName string) string {
	if placed, known := cg.typeNames[oakName]; known {
		return placed
	}
	return cSymbol(cg.packageName, oakName)
}

func (cg *CodeGenerator) cFunctionName(oakName string) string {
	return CFunctionName(cg.packageName, oakName)
}

// CFunctionName is the C symbol of an Oak function compiled as part of
// packageName: oak_<name> for the main package, oak_<package>_<name>
// otherwise, escaped when the emitter owns that spelling
// (codegen/identifiers.go, cSymbol). Exports may not take one
// (compiler/export_names.go).
func CFunctionName(packageName, oakName string) string {
	return cSymbol(packageName, oakName)
}

// cMethodName mangles a method Type::method into a C symbol that no
// function's mangled name and no other method's can equal: the receiver
// type's length in decimal, the type, an underscore, the method
// (docs/spec/90-backend.md). The length prefix begins with a digit, which
// no Oak identifier can, so it cannot be a function's name; and it fixes
// where the type ends, so `A_b::c` and `A::b_c` differ. Oak.MethodMangling
// (spec/lean/Oak/MethodMangling.lean) proves the injectivity.
func (cg *CodeGenerator) cMethodName(typeName, method string) string {
	return cg.cFunctionName(fmt.Sprintf("%d%s_%s", len(typeName), typeName, method))
}

// methodIdentity is the checker's Type::method identity of a method whose
// receiver type is a plain nominal type.
func methodIdentity(fn *ast.FunctionStatement) (string, bool) {
	if fn == nil || fn.Receiver == nil || fn.Name == nil {
		return "", false
	}
	receiver, isIdent := fn.Receiver.Type.(*ast.Identifier)
	if !isIdent {
		return "", false
	}
	return receiver.Value + "::" + fn.Name.Value, true
}

func (cg *CodeGenerator) parseTypeExpression(expr ast.Expression) string {
	if ident, ok := expr.(*ast.Identifier); ok {
		switch ident.Value {
		case "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "u128", "f32", "f64", "f16", "bf16", "f8e4m3", "f8e5m2":
			return ident.Value
		case "byte", "rune":
			return primitiveCasts[ident.Value]
		case "int", "uint", "ptr", "uptr":
			if cg.typeChecker != nil {
				return cg.typeChecker.FixedWidthName(ident.Value)
			}
			return "OAK_UNSUPPORTED_TARGET_WIDTH"
		case "string":
			return "string"
		case "Bool":
			return "Bool"
		case "()":
			return "void"
		case "never":
			return cg.neverCarrier()
		default:
			// c-library boundary types carry their C spellings
			// (docs/spec/92-ffi.md section 2.1).
			if spelling, isCType := cQualifiedTypeSpelling(ident.Value); isCType {
				return spelling
			}
			// simd vector types lower to their struct typedefs
			// (docs/spec/93-simd.md section 1.4).
			if spelling, isSimd := simdQualifiedTypeSpelling(ident.Value); isSimd {
				if cg.featureMode != "" && strings.HasPrefix(spelling, "oak_scalable_") {
					// A realization's scalable values are the mode's
					// (docs/spec/93-simd.md section 6).
					spelling += modeSuffix(cg.featureMode)
				}
				return spelling
			}
			// Assume it's a type name
			return cg.cTypeName(ident.Value)
		}
	}

	// Handle array types: [N]T or []T
	// A foreign function pointer (docs/spec/92-ffi.md section 2.10) is
	// stored as an opaque pointer and cast to its signature at each call.
	if _, isCFn := typechecker.CFnTypeExpression(expr); isCFn {
		return "void *"
	}
	// The parser represents array types as IndexExpression
	if indexExpr, ok := expr.(*ast.IndexExpression); ok {
		if cType, atomic := atomicTypeC(indexExpr); atomic {
			cg.noteAtomicCarrier(indexExpr)
			return cType
		}
		// Phantom-encoded strings share one representation: every Str[E]
		// lowers to the same C string struct (docs/spec/70-strings.md).
		if base, ok := indexExpr.Left.(*ast.Identifier); ok && base.Value == "Str" {
			return "string"
		}
		// An owned foreign buffer is the span struct over its element type
		// (docs/spec/92-ffi.md section 2.8).
		if element, isBuffer := bufferElementSyntax(indexExpr); isBuffer {
			return cg.emitSpanType(cg.parseTypeExpression(element))
		}
		// Atomic cells embed as C11 _Atomic members (docs/spec/65).
		if atomicC, isAtomic := atomicTypeC(indexExpr); isAtomic {
			return atomicC
		}
		// Concrete generic-ADT annotations lower to their monomorphized
		// typedefs: Option[i32] -> oak_Option_i32 (codegen/mono.go).
		if mangled, isGeneric := cg.genericAnnotationName(indexExpr); isGeneric {
			return cg.cTypeName(mangled)
		}
		// Check if this is an array type annotation
		if intLit, ok := indexExpr.Index.(*ast.IntegerLiteral); ok {
			// Fixed-size array: [N]T is a wrapper-struct value
			// (codegen/arrays.go), never a raw C array.
			elementType := cg.elementCType(indexExpr.Left)
			return cg.arrayTypeName(elementType, intLit.Value)
		} else if marker, ok := indexExpr.Index.(*ast.Identifier); ok {
			// The parser represents []T as IndexExpression{Left: T, Index: ""}
			// and [*]T as IndexExpression{Left: T, Index: "*"}.
			elementType := cg.elementCType(indexExpr.Left)
			if marker.Value == "" {
				return cg.emitViewType(elementType)
			}
			if marker.Value == "*" {
				return cg.emitSpanType(elementType)
			}
		}
	}

	// Function pointer types in value/container positions ([]fn, [*]fn,
	// [N]fn, Buffer[fn], or a function return type) take a file-scope typedef
	// so container structs and helpers never fall through to `void`.
	if fn, ok := expr.(*ast.FunctionTypeExpression); ok {
		return cg.functionTypeName(fn)
	}

	// Handle record types: { field: Type, ... }
	if _, ok := expr.(*ast.RecordLiteral); ok {
		// This is a record type definition
		// We'll need to generate a struct type name
		// For now, return a placeholder
		return "/* record type */"
	}

	return "void"
}

// functionTypeName returns a file-scope C typedef name for a function type,
// emitting `typedef <ret> (*oak_0fn_<n>)(<params>);` the first time that
// signature is needed. Direct function parameters, locals, fields, and union
// payloads continue using cFunctionPointer directly.
func (cg *CodeGenerator) functionTypeName(fn *ast.FunctionTypeExpression) string {
	cg.declareFunctionOperands(fn)
	sig := cg.cFunctionPointer(fn, "")
	if name, ok := cg.fnTypes[sig]; ok {
		return name
	}
	if cg.emittingBodies {
		return "OAK_UNSUPPORTED_FUNCTION_TYPE_POSITION"
	}
	if cg.fnTypes == nil {
		cg.fnTypes = make(map[string]string)
	}
	name := fmt.Sprintf("oak_0fn_%d", len(cg.fnTypes))
	cg.fnTypes[sig] = name
	cg.types[name] = true
	defer cg.headerItem()()
	cg.write(fmt.Sprintf("typedef %s;\n\n", cg.cFunctionPointer(fn, name)))
	return name
}

// elementAtHelper names the checked element-pointer helper of a view or
// span of records, defining it on first use: the container is read once,
// and the element stays in place behind the pointer (a field read or
// write goes through it, never a copy of the record).
func (cg *CodeGenerator) elementAtHelper(info localContainer) string {
	// The pointer's target is qualified as the container's base is: a view's
	// element is read-only (readOnlyElementType), a span's is writable.
	kind, target := "view", readOnlyElementType(info.element)
	if info.kind == containerSpan {
		kind, target = "span", info.element
	}
	name := fmt.Sprintf("oak_%s_at_%s", kind, cg.elementIdent(info.element))
	cg.sliceHelpers[name] = fmt.Sprintf(`static inline %s *%s(oak_%s_%s value, u64 i) {
  if (i >= (u64)value.len) { __builtin_trap(); }
  return &value.base[i];
}

`, target, name, kind, cg.elementIdent(info.element))
	return name
}

// A view makes its elements read-only. For a pointer-valued element, const
// qualifies the pointer stored in the array, so indexing preserves its type.
func readOnlyElementType(element string) string {
	if strings.HasSuffix(element, "*") {
		return element + " const"
	}
	return "const " + element
}

// emitViewType emits a view type struct and returns the type name
func (cg *CodeGenerator) emitViewType(elementType string) string {
	viewTypeName := fmt.Sprintf("oak_view_%s", cg.elementIdent(elementType))

	// Check if already emitted
	if cg.types[viewTypeName] {
		return viewTypeName
	}
	cg.types[viewTypeName] = true
	// An element that is a record or a sum defined further down is named
	// ahead of its definition for the view's pointer, and the accessors
	// follow that definition (codegen/forward.go).
	if cg.forwardDeclare(elementType) {
		func() {
			defer cg.headerItem()()
			cg.writeViewStruct(viewTypeName, elementType)
		}()
		cg.afterDefinition(elementType, func() {
			defer cg.headerItem()()
			cg.writeViewAccessors(viewTypeName, elementType)
		})
		return viewTypeName
	}
	defer cg.headerItem()()
	cg.writeViewStruct(viewTypeName, elementType)
	cg.writeViewAccessors(viewTypeName, elementType)
	return viewTypeName
}

// writeViewStruct writes the struct of a view: a read-only slice.
func (cg *CodeGenerator) writeViewStruct(viewTypeName, elementType string) {
	cg.write(fmt.Sprintf("typedef struct %s {\n", viewTypeName))
	cg.indentLevel++
	cg.write(fmt.Sprintf("  %s* base;\n", readOnlyElementType(elementType)))
	cg.write("  u32       len;\n")
	cg.indentLevel--
	cg.write(fmt.Sprintf("} %s;\n", viewTypeName))
	cg.write("\n")
}

// writeViewAccessors writes the accessors of a view, which read an element
// and step the base pointer: the element type is complete here.
func (cg *CodeGenerator) writeViewAccessors(viewTypeName, elementType string) {
	// Bounds-checked element access: out-of-range is a trap, never UB
	// (docs/spec/50-borrowing.md).
	cg.write(fmt.Sprintf("static inline %s oak_view_index_%s(%s v, u64 i) {\n", elementType, cg.elementIdent(elementType), viewTypeName))
	cg.write("  if (i >= (u64)v.len) { __builtin_trap(); }\n")
	cg.write("  return v.base[i];\n")
	cg.write("}\n\n")

	if elementType == "u8" {
		// c.cstr(v) (docs/spec/92-ffi.md section 2.5.3): the view's base
		// pointer is a C string only when its last byte is NUL; the check
		// runs at the foreign call and names the Oak source position before
		// trapping, as an assertion does.
		cg.write("#if __STDC_HOSTED__ && !defined(OAK_FREESTANDING)\n#include <stdio.h>\n")
		cg.write(fmt.Sprintf("static inline const char *oak_cstr_u8(%s v, const char *file, u32 line) {\n", viewTypeName))
		cg.write("  if (v.len == 0u || v.base[v.len - 1u] != 0u) {\n")
		cg.write("    fprintf(stderr, \"oak: c.cstr view is not NUL-terminated at %s:%u\\n\", file, (unsigned)line);\n")
		cg.write("    __builtin_trap();\n  }\n  return (const char *)v.base;\n}\n#else\n")
		cg.write(fmt.Sprintf("static inline const char *oak_cstr_u8(%s v, const char *file, u32 line) {\n", viewTypeName))
		cg.write("  if (v.len == 0u || v.base[v.len - 1u] != 0u) { oak_report(\"c.cstr view is not NUL-terminated\", file, line); __builtin_trap(); }\n  return (const char *)v.base;\n}\n#endif\n\n")
		// c.borrow_string(p) (section 2.7.1): the terminator's offset,
		// counted without libc so freestanding builds stay free of it; a
		// NULL pointer is the empty string, and a length past u32 traps.
		cg.write("static inline u32 oak_cstr_len(const void *p) {\n")
		cg.write("  const unsigned char *s = (const unsigned char *)p;\n  u64 n = 0;\n  if (s == 0) { return 0u; }\n")
		cg.write("  while (s[n] != 0u) { n++; if (n > 0xFFFFFFFFull) { __builtin_trap(); } }\n  return (u32)n;\n}\n\n")
	}

	// subslice(v, start, n): the derived view is exactly n elements starting
	// at start, admitted only when start + n <= len (no overflow: both
	// comparisons stay within u64 without adding).
	cg.write(fmt.Sprintf("static inline %s oak_view_subslice_%s(%s v, u64 start, u64 n) {\n", viewTypeName, cg.elementIdent(elementType), viewTypeName))
	cg.write("  if (start > (u64)v.len || n > (u64)v.len - start) { __builtin_trap(); }\n")
	cg.write(fmt.Sprintf("  return (%s){ start == 0 ? v.base : v.base + start, (u32)n };\n", viewTypeName))
	cg.write("}\n\n")
}

// emitSpanType emits a span type struct and returns the type name
func (cg *CodeGenerator) emitSpanType(elementType string) string {
	spanTypeName := fmt.Sprintf("oak_span_%s", cg.elementIdent(elementType))

	// Check if already emitted
	if cg.types[spanTypeName] {
		return spanTypeName
	}
	cg.types[spanTypeName] = true
	// As for a view: an element defined further down is named ahead of its
	// definition, and the accessors follow it (codegen/forward.go).
	if cg.forwardDeclare(elementType) {
		func() {
			defer cg.headerItem()()
			cg.writeSpanStruct(spanTypeName, elementType)
		}()
		cg.afterDefinition(elementType, func() {
			defer cg.headerItem()()
			cg.writeSpanAccessors(spanTypeName, elementType)
		})
		return spanTypeName
	}
	defer cg.headerItem()()
	cg.writeSpanStruct(spanTypeName, elementType)
	cg.writeSpanAccessors(spanTypeName, elementType)
	return spanTypeName
}

// writeSpanStruct writes the struct of a span: a mutable slice.
func (cg *CodeGenerator) writeSpanStruct(spanTypeName, elementType string) {
	cg.write(fmt.Sprintf("typedef struct %s {\n", spanTypeName))
	cg.indentLevel++
	cg.write(fmt.Sprintf("  %s* base;\n", elementType))
	cg.write("  u32 len;\n")
	cg.indentLevel--
	cg.write(fmt.Sprintf("} %s;\n", spanTypeName))
	cg.write("\n")
}

// writeSpanAccessors writes the accessors of a span, which read and store
// an element and step the base pointer: the element type is complete here.
func (cg *CodeGenerator) writeSpanAccessors(spanTypeName, elementType string) {
	// Bounds-checked element access: out-of-range is a trap, never UB
	// (docs/spec/50-borrowing.md).
	cg.write(fmt.Sprintf("static inline %s oak_span_index_%s(%s v, u64 i) {\n", elementType, cg.elementIdent(elementType), spanTypeName))
	cg.write("  if (i >= (u64)v.len) { __builtin_trap(); }\n")
	cg.write("  return v.base[i];\n")
	cg.write("}\n\n")

	// Bounds-checked element store, symmetric with the load.
	cg.write(fmt.Sprintf("static inline void oak_span_store_%s(%s v, u64 i, %s value) {\n", cg.elementIdent(elementType), spanTypeName, elementType))
	cg.write("  if (i >= (u64)v.len) { __builtin_trap(); }\n")
	cg.write("  v.base[i] = value;\n")
	cg.write("}\n\n")

	cg.write(fmt.Sprintf("static inline %s oak_span_subslice_%s(%s v, u64 start, u64 n) {\n", spanTypeName, cg.elementIdent(elementType), spanTypeName))
	cg.write("  if (start > (u64)v.len || n > (u64)v.len - start) { __builtin_trap(); }\n")
	cg.write(fmt.Sprintf("  return (%s){ start == 0 ? v.base : v.base + start, (u32)n };\n", spanTypeName))
	cg.write("}\n\n")
}

// SourceLocation represents a location in the source code
type SourceLocation struct {
	File      string
	Line      int
	Column    int
	EndLine   int // End line (LSP-style range)
	EndCol    int // End column (LSP-style range)
	ByteStart int // UTF-8 byte offset where construct starts
	ByteEnd   int // UTF-8 byte offset where construct ends
	Package   string
}

// SourceMetadata contains structured metadata for source location comments
type SourceMetadata struct {
	Source     string // file:line:col-line:col (LSP-style range)
	Package    string
	Kind       string // ADT, function, record, constructor, etc.
	Identifier string // Name of the construct
	Signature  string // Full signature (for functions)
}

// buildFunctionSignature reconstructs the Oak function signature from AST
func (cg *CodeGenerator) buildFunctionSignature(fn *ast.FunctionStatement) string {
	var sig strings.Builder

	sig.WriteString("fn")

	// Add receiver if method
	if fn.Receiver != nil {
		sig.WriteString(" (")
		sig.WriteString(fn.Receiver.Name.Value)
		sig.WriteString(": ")
		sig.WriteString(cg.typeExpressionToString(fn.Receiver.Type))
		sig.WriteString(")")
	}

	// Function name
	sig.WriteString(" ")
	sig.WriteString(fn.Name.Value)

	// Parameters
	sig.WriteString("(")
	for i, param := range fn.Parameters {
		if i > 0 {
			sig.WriteString(", ")
		}
		sig.WriteString(param.Name.Value)
		sig.WriteString(": ")
		sig.WriteString(cg.typeExpressionToString(param.Type))
	}
	sig.WriteString(")")

	// Return type
	if fn.ReturnType != nil {
		sig.WriteString(" -> ")
		sig.WriteString(cg.typeExpressionToString(fn.ReturnType))
	}

	return sig.String()
}

// typeExpressionToString converts a type expression AST node to a string
func (cg *CodeGenerator) typeExpressionToString(expr ast.Expression) string {
	if ident, ok := expr.(*ast.Identifier); ok {
		return ident.Value
	}
	// For more complex types (arrays, records, etc.), we'd need more handling
	// For now, return a placeholder
	return "/* type */"
}

// emitSourceLocationComment emits a structured C comment with source location metadata
func (cg *CodeGenerator) emitSourceLocationComment(metadata SourceMetadata) {
	cg.write("// @source: " + metadata.Source + "\n")
	cg.write("// @package: " + metadata.Package + "\n")
	cg.write("// @kind: " + metadata.Kind + "\n")
	// A function declared under a builtin's name is named as the program
	// names it (ast.BuiltinShadowName).
	if metadata.Identifier != "" {
		cg.write("// @identifier: " + ast.SourceSpelling(metadata.Identifier) + "\n")
	}
	if metadata.Signature != "" {
		cg.write("// @signature: " + ast.SourceSpelling(metadata.Signature) + "\n")
	}
}

// SetLineDirectives enables or disables #line directives in the output.
func (cg *CodeGenerator) SetLineDirectives(enabled bool) {
	cg.lineDirectives = enabled
}

// SetAbsoluteLinePaths spells #line files as absolute paths, for debug
// information (docs/spec/90-backend.md section 10).
func (cg *CodeGenerator) SetAbsoluteLinePaths(enabled bool) {
	cg.absoluteLinePaths = enabled
}

// emitLineDirective writes `#line N "file"` for a token of the compiled
// source, when directives are enabled. Spliced standard-library syntax
// (SemanticContext "std") is not from that file and is left unattributed;
// a specialization's tokens are the template's and map to it.
func (cg *CodeGenerator) emitLineDirective(tok token.Token) {
	if !cg.lineDirectives || tok.Line <= 0 || tok.SemanticContext == "std" {
		return
	}
	cg.output.WriteString(fmt.Sprintf("#line %d %s\n", tok.Line, sourceNameLiteral(cg.lineFile(tok))))
}

// endLineMapping hands the lines after a function back to generated code:
// without it the C that follows (export wrappers, the C entry point) would
// count on from the function's last Oak line. The file "<autogenerated>"
// names code with no Oak source, as Go's DWARF does.
func (cg *CodeGenerator) endLineMapping() {
	if cg.lineDirectives {
		cg.output.WriteString("#line 1 \"<autogenerated>\"\n")
	}
}

// lineFile is a #line directive's file: tokenSourceFile's spelling, or with
// absolute paths on, the module loader's absolute stamp, else the source
// name resolved against the working directory.
func (cg *CodeGenerator) lineFile(tok token.Token) string {
	file := cg.tokenSourceFile(tok)
	if !cg.absoluteLinePaths {
		return file
	}
	if _, stamped := tok.Origin(); filepath.IsAbs(stamped) {
		return stamped
	}
	if abs, err := filepath.Abs(file); err == nil {
		return abs
	}
	return file
}

// tokenSourceFile is the file a token came from, for assertion traps and
// #line directives. The module loader stamps every token `package#file`
// (docs/spec/83-modules.md section 7), so a multi-package program names the
// assertion's own file rather than the root package's directory (F21); the
// file is spelled relative to the compiled package directory when it lies
// inside it. A token without a stamp (a bare source) keeps the
// compilation's source name, and so does a token of a helper the compiler
// generates for a declaration of a bare source, a derived function or a
// reader of a codec: its context names the helper and no package,
// `#__derive_equal_Point` (compiler/derive.go, helperContext), and what
// stands after the `#` is no file. The comment above such a helper named
// it where a file stands, `// @source: __derive_equal_Point:-1:22`. The
// tokens of a specialization carry the instance after the file
// (`package#file|instance`), which token.Origin leaves out, and so do
// those of a helper's copy in its caller (compiler/inline.go,
// inlineContext): an assertion in a generic function names its file, not
// `rings.oak|rings__mpsc_upublish_u32`.
func (cg *CodeGenerator) tokenSourceFile(tok token.Token) string {
	pkg, file := tok.Origin()
	if file == "" || pkg == "" {
		return cg.sourceFile
	}
	dir := cg.sourceFile
	if cg.packageDir != "" {
		// The root package is one file given alone, and sourceFile names
		// it as the command did: so does a token of it, a nested module's
		// among them, as when the file compiled as a bare source.
		if file == cg.sourceFile {
			return file
		}
		dir = cg.packageDir
	}
	if filepath.IsAbs(file) && dir != "" {
		if rel, err := filepath.Rel(dir, file); err == nil && rel != ".." && !strings.HasPrefix(rel, ".."+string(filepath.Separator)) {
			return rel
		}
	}
	return file
}

// statementToken is the token that opens a statement, for source mapping.
func statementToken(stmt ast.Statement) token.Token {
	switch s := stmt.(type) {
	case *ast.VariableDeclaration:
		return s.Token
	case *ast.AssignmentStatement:
		return s.Token
	case *ast.IndexAssignmentStatement:
		return s.Token
	case *ast.ExpressionStatement:
		return s.Token
	case *ast.WhileStatement:
		return s.Token
	case *ast.IfStatement:
		return s.Token
	case *ast.BlockStatement:
		return s.Token
	case *ast.UnsafeBlock:
		return s.Token
	}
	return token.Token{}
}

// Scanner columns are already one-based UTF-16 in the token's own file.
// For older hand-built tokens without an end position, the root source
// text can supply the range when both byte offsets refer to that file.
func (cg *CodeGenerator) getSourceLocation(tok token.Token) SourceLocation {
	file := cg.tokenSourceFile(tok)
	line, column := tok.Line, tok.Column
	endLine, endColumn := tok.EndLine, tok.EndColumn
	if endLine <= 0 || endColumn <= 0 {
		endLine, endColumn = line, column
		if file == cg.sourceFile && cg.sourceText != "" && tok.ByteStart >= 0 && tok.ByteEnd > tok.ByteStart {
			if cg.sourceIndex == nil {
				cg.sourceIndex = lsp.NewPositionIndex(cg.sourceText)
			}
			start := cg.sourceIndex.Position(tok.ByteStart, line)
			end := cg.sourceIndex.Position(tok.ByteEnd, endLine)
			line, column = start.Line+1, start.Character+1
			endLine, endColumn = end.Line+1, end.Character+1
		}
	}
	return SourceLocation{
		File: file, Line: line, Column: column, EndLine: endLine, EndCol: endColumn,
		ByteStart: tok.ByteStart, ByteEnd: tok.ByteEnd, Package: cg.packageName,
	}
}

// Source-range comments use zero-based UTF-16 positions, as in LSP.
func (cg *CodeGenerator) formatSourceRange(loc SourceLocation) string {
	if loc.Line == loc.EndLine && loc.Column == loc.EndCol {
		return fmt.Sprintf("%s:%d:%d", loc.File, loc.Line-1, loc.Column-1)
	}
	return fmt.Sprintf("%s:%d:%d-%d:%d", loc.File, loc.Line-1, loc.Column-1, loc.EndLine-1, loc.EndCol-1)
}

// emitBlockStatement emits a block statement
func (cg *CodeGenerator) emitBlockStatement(block *ast.BlockStatement, tc *typechecker.TypeChecker, isFunctionBody bool) {
	// Container metadata follows lexical scopes, including sibling blocks
	// that reuse a name with different array lengths.
	outer := cg.localTypes
	cg.localTypes = make(map[string]localContainer, len(outer))
	for name, info := range outer {
		cg.localTypes[name] = info
	}
	defer func() { cg.localTypes = outer }()
	cg.emitBlockStatements(block, tc, isFunctionBody)
}

// emitBlockStatements emits the statements of a block in the scope table
// that is current: the block's own (emitBlockStatement), or that of the
// block around it for a branch that is not nested (emitTail).
func (cg *CodeGenerator) emitBlockStatements(block *ast.BlockStatement, tc *typechecker.TypeChecker, isFunctionBody bool) {
	defer cg.localFunctionScope()()
	for i, stmt := range block.Statements {
		cg.emitStatement(stmt, tc, isFunctionBody && i == len(block.Statements)-1)
	}
}

// emitBlockExpression emits a block as an expression (last statement is the value)
func (cg *CodeGenerator) emitBlockExpression(block *ast.BlockStatement, tc *typechecker.TypeChecker) {
	// Inside the parentheses there is no statement position to hoist to.
	outerNoSequence := cg.noSequence
	cg.noSequence = true
	defer func() { cg.noSequence = outerNoSequence }()
	defer cg.localFunctionScope()()
	// For block expressions, we need to handle statements and return the last expression
	// This is simplified - in full implementation, we'd need proper scoping
	cg.output.WriteString("( ")

	for i, stmt := range block.Statements {
		if i < len(block.Statements)-1 {
			// Not the last statement - emit as statement
			cg.emitStatement(stmt, tc, false)
		} else {
			// Last statement - emit as expression
			if exprStmt, ok := stmt.(*ast.ExpressionStatement); ok {
				cg.emitExpressionFragment(exprStmt.Expression, tc)
			} else {
				cg.output.WriteString("/* block expression */")
			}
		}
	}

	cg.output.WriteString(" )")
}

// emitStatement emits a statement
func (cg *CodeGenerator) emitStatement(stmt ast.Statement, tc *typechecker.TypeChecker, isLastInFunction bool) {
	cg.emitLineDirective(statementToken(stmt))
	switch s := stmt.(type) {
	case *ast.VariableDeclaration:
		cg.emitVariableDeclaration(s, tc)
	case *ast.AssignmentStatement:
		cg.emitAssignmentStatement(s, tc)
	case *ast.BreakStatement:
		if target := cg.breakTarget; target != nil && cg.breakBarrier > target.barrier {
			if target.label == "" {
				target.label = fmt.Sprintf("oak__break_%d", cg.seqCounter)
				cg.seqCounter++
			}
			cg.write(fmt.Sprintf("  goto %s;\n", target.label))
		} else {
			cg.write("  break;\n")
		}
	case *ast.ExpressionStatement:
		if call, isCall := s.Expression.(*ast.InvocationExpression); isCall {
			if builtinCall(call, "test_launch") {
				// A recorded kernel launch (docs/spec/110-testing.md,
				// "Launch targets"): never a result, always a statement.
				cg.emitTestLaunch(call, tc)
				break
			}
		}
		if isLastInFunction && !s.Discard {
			// Last statement in function - emit as return. A trailing
			// discard (`_ = expr`) is a statement, never the result. It is
			// the last statement of the block being emitted, whose scope
			// table a branch that is not nested may use.
			cg.emitTailExpression(s.Expression, tc, true)
		} else if match, isMatch := s.Expression.(*ast.MatchExpression); isMatch {
			// Statement-position match with side-effecting arms
			// (docs/spec/30-adts): tag-guarded statement blocks.
			cg.emitMatchStatement(match, tc)
		} else {
			// Regular statement - emit without return
			cg.emitStatementExpression(s.Expression, tc)
		}
	case *ast.IndexAssignmentStatement:
		cg.emitIndexAssignment(s, tc)
	case *ast.WhileStatement:
		cg.emitWhileStatement(s, tc)
	case *ast.IfStatement:
		cg.emitIfStatement(s, tc)
	case *ast.BlockStatement:
		cg.write("  {\n")
		cg.indentLevel++
		cg.emitBlockStatement(s, tc, isLastInFunction)
		cg.indentLevel--
		cg.write("  }\n")
	case *ast.FunctionStatement:
		// A function declared inside the body is defined with the unit's
		// functions; here its name comes into scope
		// (codegen/local_functions.go).
		cg.declareLocalFunction(s)
	case *ast.UnsafeBlock:
		// An unsafe block is a scope like any other in C; what it admits is
		// decided by the checkers (Oak.Unsafe), and the comment keeps the
		// boundary visible in the emitted text. Before this case existed
		// the body was dropped with a TODO comment, a silent miscompile the
		// inbound-buffer tests exposed (docs/spec/92-ffi.md section 2.7).
		if s.Body != nil {
			cg.write("  { /* unsafe */\n")
			cg.indentLevel++
			cg.emitBlockStatement(s.Body, tc, false)
			cg.indentLevel--
			cg.write("  }\n")
		}
	default:
		cg.write(fmt.Sprintf("  /* TODO: emit statement type %T */\n", s))
	}
}

// emitLvaluePath emits an assignable access path: identifiers, field
// accesses, and bounds-checked owned-array/span element accesses (views are
// rejected upstream as read-only). Unknown shapes fail closed.
func (cg *CodeGenerator) emitLvaluePath(expr ast.Expression, tc *typechecker.TypeChecker) {
	switch e := expr.(type) {
	case *ast.Identifier:
		if cg.capturedPlaces[e] {
			cg.output.WriteString("(*" + e.Value + ")")
			return
		}
		cg.output.WriteString(cg.cVariable(e.Value))
	case *ast.IndexExpression:
		if e.Dot {
			cg.emitLvaluePath(e.Left, tc)
			if ident, ok := e.Index.(*ast.Identifier); ok {
				cg.output.WriteString(fmt.Sprintf(".%s", cIdent(ident.Value)))
			} else {
				cg.output.WriteString(".OAK_UNSUPPORTED_FIELD")
			}
			return
		}
		info := cg.localContainerOf(e.Left)
		switch info.kind {
		case containerOwnedArray:
			cg.emitLvaluePath(e.Left, tc)
			if tc != nil && tc.IndexProven(e.Token) {
				// The checker proved the element in range
				// (typechecker/extents.go): `a[i].f = v` under `i < N`
				// selects the element directly, as a read would.
				cg.output.WriteString(".v[ ")
				cg.emitExpressionFragment(e.Index, tc)
				cg.output.WriteString(" ]")
				return
			}
			cg.output.WriteString(".v[ oak_lv_idx( (u64)( ")
			cg.emitExpressionFragment(e.Index, tc)
			cg.output.WriteString(fmt.Sprintf(" ), %d ) ]", info.length))
		case containerSpan:
			cg.emitLvaluePath(e.Left, tc)
			cg.output.WriteString(".base[ oak_lv_idx( (u64)( ")
			cg.emitExpressionFragment(e.Index, tc)
			cg.output.WriteString(" ), (u64)(")
			cg.emitLvaluePath(e.Left, tc)
			cg.output.WriteString(".len) ) ]")
		default:
			cg.output.WriteString("OAK_UNSUPPORTED_LVALUE")
		}
	case *ast.InvocationExpression:
		// A lowered core_index over a known container re-emits as a checked
		// lvalue access.
		if isCoreIndex(e) {
			// The lowered element index carries the source position the
			// checker keyed its proof by (typechecker/extents.go).
			cg.emitLvaluePath(&ast.IndexExpression{Token: e.Token, Left: e.Arguments[0], Index: e.Arguments[1]}, tc)
			return
		}
		cg.output.WriteString("OAK_UNSUPPORTED_LVALUE")
	default:
		cg.output.WriteString("OAK_UNSUPPORTED_LVALUE")
	}
}

// emitIndexAssignment emits a bounds-checked element store: spans go through
// the trapping helper, owned arrays through the static-length store guard;
// unknown targets fail closed.
func (cg *CodeGenerator) emitIndexAssignment(stmt *ast.IndexAssignmentStatement, tc *typechecker.TypeChecker) {
	target := stmt.Target
	left, index, value := target.Left, target.Index, stmt.Value
	info := cg.localContainerOf(left)
	if !target.Dot && info.kind == containerSpan {
		// A span descriptor is a value. Snapshotting it still writes through
		// to the originally selected storage.
		members := cg.sequenceGroup([]ast.Expression{left, index, value}, tc)
		left, index, value = members[0], members[1], members[2]
	} else {
		// A record or owned array denotes the destination itself. Finish any
		// earlier checked projections before a later observable operand, and
		// retain the address of that storage across evaluation of the RHS.
		left = cg.sequencePlace(left, tc)
		if indexedPlace(target.Left) {
			laterIndex := index
			if target.Dot {
				laterIndex = nil // a field name is not an evaluated operand
			}
			sensitive, _ := cg.sensitiveMembers([]ast.Expression{target.Left, laterIndex, value}, tc)
			if sensitive != nil && sensitive[0] {
				left = cg.capturePlace(left, target.Left, tc)
			}
		}
		if target.Dot {
			value = cg.sequence(value, tc)
		} else {
			members := cg.sequenceGroup([]ast.Expression{index, value}, tc)
			index, value = members[0], members[1]
		}
	}
	// Record field assignment: p.x = value, pool[i].next = value —
	// the target's path emits in lvalue position with checked indices
	// (docs/spec/40-records.md, docs/spec/50-borrowing.md).
	if target.Dot {
		cg.write("  ")
		cg.emitLvaluePath(left, tc)
		if fieldIdent, isIdent := index.(*ast.Identifier); isIdent {
			cg.output.WriteString(fmt.Sprintf(".%s = ", cIdent(fieldIdent.Value)))
		} else {
			cg.output.WriteString(".OAK_UNSUPPORTED_FIELD = ")
		}
		cg.emitExpressionFragment(value, tc)
		cg.output.WriteString(";\n")
		return
	}

	if tc.IndexProven(target.Token) && (info.kind == containerSpan || info.kind == containerOwnedArray) {
		// Proven store (typechecker/extents.go): direct element assignment.
		cg.write("  ")
		if info.kind == containerSpan {
			cg.output.WriteString("( ")
			cg.emitExpressionFragment(left, tc)
			cg.output.WriteString(" ).base")
		} else {
			cg.emitLvaluePath(left, tc)
			cg.output.WriteString(".v")
		}
		cg.output.WriteString("[ ")
		cg.emitExpressionFragment(index, tc)
		cg.output.WriteString(" ] = ")
		cg.emitExpressionFragment(value, tc)
		cg.output.WriteString(";\n")
		return
	}
	switch info.kind {
	case containerSpan:
		cg.write(fmt.Sprintf("  oak_span_store_%s( ", cg.elementIdent(info.element)))
		cg.emitExpressionFragment(left, tc)
		cg.output.WriteString(", (u64)( ")
		cg.emitExpressionFragment(index, tc)
		cg.output.WriteString(" ), ")
		cg.emitExpressionFragment(value, tc)
		cg.output.WriteString(" );\n")
	case containerOwnedArray:
		// The checked store macro evaluates its subscript and RHS as the two
		// sides of a C assignment. Oak evaluates the value before this last
		// bounds check, even when the final index itself is a plain name.
		effects := cg.summarize(value, tc)
		if effects.effectful || effects.mayTrap {
			value = cg.hoist(value, stmt.Value, tc)
		}
		cg.write("  oak_store( ")
		// Preserve the owning storage through nested record/span paths.
		// Rvalue indexing returns a record copy, so projecting its array
		// here would silently store into a temporary.
		cg.emitLvaluePath(left, tc)
		cg.output.WriteString(fmt.Sprintf(".v, %d, (u64)( ", info.length))
		cg.emitExpressionFragment(index, tc)
		cg.output.WriteString(" ), ")
		if _, isLiteral := value.(*ast.ArrayLiteral); isLiteral {
			// oak_store is a macro, and the braces of a compound literal
			// do not group its commas for the preprocessor (as for
			// oak_0index): a row stored at an index the checker did not
			// prove, `grid[i] = [10, 11, 12]`, was three arguments too many.
			cg.output.WriteString("( ")
			cg.emitExpressionFragment(value, tc)
			cg.output.WriteString(" )")
		} else {
			cg.emitExpressionFragment(value, tc)
		}
		cg.output.WriteString(" );\n")
	default:
		cg.write("  OAK_UNSUPPORTED_STORE_TARGET;\n")
	}
}

// emitVariableDeclaration emits a variable declaration
func (cg *CodeGenerator) emitVariableDeclaration(stmt *ast.VariableDeclaration, tc *typechecker.TypeChecker) {
	if cg.refuseBindingWithoutStorage(stmt) {
		return
	}
	stmt = cg.inferredCallableDeclaration(stmt, tc)
	stmt = cg.borrowedLiteralDeclaration(stmt)
	if stmt.Value != nil {
		if value := cg.sequence(stmt.Value, tc); value != stmt.Value {
			sequenced := *stmt
			sequenced.Value = value
			stmt = &sequenced
		}
	}
	varName := stmt.Name.Value
	if cg.localTypes == nil {
		cg.localTypes = make(map[string]localContainer)
	}
	if stmt.Type != nil {
		info := cg.classifyContainer(stmt.Type)
		if name, isName := stmt.Type.(*ast.Identifier); isName && name.Value == "never" {
			// The binding of a value that is never made
			// (codegen/never.go).
			info.never = true
		}
		cg.localTypes[varName] = info
	} else if _, known := cg.localTypes[varName]; !known {
		// An inferred binding is a local too: the sequencing pass
		// (codegen/sequence.go) tells locals from globals by this table.
		cg.localTypes[varName] = localContainer{kind: containerUnknown}
	}

	if stmt.Type != nil {
		if cType, atomic := atomicTypeC(stmt.Type); atomic {
			cg.noteAtomicCarrier(stmt.Type)
			if stmt.Value != nil {
				cg.write("  OAK_ATOMIC_INITIALIZER_MUST_BE_ZERO_INIT;\n")
				return
			}
			cg.write(fmt.Sprintf("  %s %s%s;\n", cType, cg.cVariable(varName), cg.zeroInitializer(stmt.Type)))
			return
		}
	}

	if fn, ok := stmt.Type.(*ast.FunctionTypeExpression); ok {
		cg.write("  " + cg.cFunctionPointer(fn, cg.cVariable(varName)))
		if stmt.Value != nil {
			cg.write(" = ")
			cg.emitExpressionFragment(stmt.Value, tc)
		} else {
			// Not reached by a checked program: a function value has no
			// zero (OAK-T0801). The declarator used to stand alone here,
			// the one declaration the backend wrote without an initializer.
			cg.write(cg.zeroInitializer(stmt.Type))
		}
		cg.write(";\n")
		return
	}

	// Owned arrays are wrapper-struct values (codegen/arrays.go); value-less
	// arrays are zero-filled, as every value-less binding is (the zero of
	// its type; the backend never leaves storage uninitialized). A literal
	// initializer
	// is a brace initializer; any other initializer is a struct copy.
	if stmt.Type != nil {
		if info := cg.classifyContainer(stmt.Type); info.kind == containerOwnedArray {
			cg.write(fmt.Sprintf("  %s %s", cg.parseTypeExpression(stmt.Type), cg.cVariable(varName)))
			if stmt.Value == nil {
				// An array with a dimension of no elements has no element
				// to zero, and one of 2^32 or more has none the C compiler
				// counts: the wrapper takes the empty initializer ({0}
				// names an element).
				cg.output.WriteString(cg.zeroInitializer(stmt.Type))
			} else if literal, isLiteral := stmt.Value.(*ast.ArrayLiteral); isLiteral {
				cg.output.WriteString(" = ")
				cg.emitArrayInitializer(literal, tc)
			} else {
				cg.output.WriteString(" = ")
				cg.emitExpressionFragment(stmt.Value, tc)
			}
			cg.output.WriteString(";\n")
			return
		}
	}

	// A binding inferred from a typed function literal is a function
	// pointer of the literal's own signature.
	if literal, isLiteral := stmt.Value.(*ast.FunctionLiteral); isLiteral && stmt.Type == nil && (len(literal.Parameters) > 0 || literal.ReturnType != nil) {
		signature := &ast.FunctionTypeExpression{Token: literal.Token, Return: literal.ReturnType}
		for _, param := range literal.Parameters {
			signature.Parameters = append(signature.Parameters, param.Type)
		}
		if signature.Return == nil {
			signature.Return = &ast.Identifier{Token: literal.Token, Value: "()"}
		}
		cg.write("  " + cg.cFunctionPointer(signature, cg.cVariable(varName)) + " = ")
		cg.emitExpressionFragment(stmt.Value, tc)
		cg.write(";\n")
		return
	}

	// Determine type
	var varType string
	if stmt.Type != nil {
		varType = cg.parseTypeExpression(stmt.Type)
	} else if inferred, ok := cg.inferLocalType(stmt.Value); ok {
		varType = inferred
	} else if floatType, ok := cg.inferFloatLocalType(stmt.Value, tc); ok {
		// The checker recorded a float width for the initializer
		// (docs/spec/20-types.md section 11.3.2: no context means f64).
		varType = floatType
	} else {
		// Untyped scalar initializers default to i32 (integer literals and
		// arithmetic); everything the checker knows more about is handled
		// by inferLocalType, which fails closed to this default only for
		// shapes it does not recognize.
		varType = "i32"
	}

	// C style: type name;
	cg.write(fmt.Sprintf("  %s %s", varType, cg.cVariable(varName)))

	if stmt.Value != nil {
		cg.write(" = ")
		cg.emitExpressionFragment(stmt.Value, tc)
	} else {
		// A binding declared without a value is its type's zero
		// (docs/spec/20-types.md section 12.2: the zero value must satisfy
		// every refinement it carries): a scalar is 0, a record or union
		// the all-zero aggregate. The backend never leaves storage
		// uninitialized (zeroInitializer).
		cg.write(cg.zeroInitializer(stmt.Type))
	}

	cg.write(";\n")
}

// borrowedLiteralDeclaration is the backend's own reading of a view or a
// span declared over a list literal that reaches it without a shape: the
// literal is the declaration's storage, so it takes the declaration's type
// and is emitted as a view over an unnamed array, as the typed literal
// `[]T{ ... }` is (emitArrayLiteral, emitFileScopeInitializer).
//
// A literal normally arrives typed: the checker stamps the shape a context
// gives it, and the lowering the shape of its checked type where the
// checker left none (docs/spec/90-backend.md section 6a). One whose element
// type neither can spell does not, and the declaration's own annotation
// spells it. Emitted as the brace initializer of an owned array, the
// literal gave the view's pointer its first element: the C compiler refuses
// that, except where the element is a constant zero, and the view was then
// empty.
func (cg *CodeGenerator) borrowedLiteralDeclaration(stmt *ast.VariableDeclaration) *ast.VariableDeclaration {
	literal, isLiteral := stmt.Value.(*ast.ArrayLiteral)
	if !isLiteral || literal.Type != nil || stmt.Type == nil {
		return stmt
	}
	if info := cg.classifyContainer(stmt.Type); info.kind != containerView && info.kind != containerSpan {
		return stmt
	}
	typed := *literal
	typed.Type = stmt.Type
	shaped := *stmt
	shaped.Value = &typed
	return &shaped
}

// refuseBindingWithoutStorage is the backend's own guard against a local
// or a global whose type gives it nothing to declare: `()` or an array of
// it, which has no storage, and an anonymous record shape, for which no
// representation is selected (docs/spec/40-records.md section 4). It reads
// the annotation the source wrote or the lowering carried over
// (docs/spec/90-backend.md section 6a).
//
// A compilation that lowers for the code generator refuses both while it
// checks types (docs/spec/90-backend.md section 5b), so the guard is
// reached only by a tree that was checked without that restriction, as
// `oak prove` and the REPL check. It refuses the binding by name instead
// of declaring a `void`, or an `i32`, that the C compiler then refuses.
func (cg *CodeGenerator) refuseBindingWithoutStorage(stmt *ast.VariableDeclaration) bool {
	reason := bindingWithoutStorage(stmt)
	if reason == "" {
		return false
	}
	cg.globalErrors = append(cg.globalErrors, fmt.Errorf("codegen: %d:%d: %s %s", stmt.Name.Token.Line, stmt.Name.Token.Column, stmt.Name.Value, reason))
	return true
}

// bindingWithoutStorage is the reason a binding has nothing to declare, or
// "" for one that has storage (refuseBindingWithoutStorage).
func bindingWithoutStorage(stmt *ast.VariableDeclaration) string {
	element := stmt.Type
	for {
		array, isIndex := element.(*ast.IndexExpression)
		if !isIndex {
			break
		}
		// [N]T, []T and [*]T; a type application is not an array.
		if _, sized := array.Index.(*ast.IntegerLiteral); !sized {
			if marker, isMarker := array.Index.(*ast.Identifier); !isMarker || (marker.Value != "" && marker.Value != "*") {
				break
			}
		}
		element = array.Left
	}
	reason := ""
	switch e := element.(type) {
	case *ast.Identifier:
		if e.Value == "()" {
			reason = "has type " + stmt.Type.String() + ", which has no storage for the C backend to declare; write the expression alone, without a binding"
		}
	case *ast.RecordLiteral:
		reason = "is bound to an anonymous record, which the C backend has no layout for; declare the shape as a struct and name it in the literal"
	}
	// A shape the lowering could not spell leaves its literal unannotated.
	if literal, isLiteral := stmt.Value.(*ast.RecordLiteral); stmt.Type == nil && isLiteral && literal.TypeName == nil && literal.CheckedTypeName == "" {
		reason = "is bound to an anonymous record, which the C backend has no layout for; declare the shape as a struct and name it in the literal"
	}
	return reason
}

// zeroInitializer is the C initializer of storage declared without a value:
// the zero of its type (docs/spec/10-syntax.md section 2). It is the one
// function that decides it, for a global (emitGlobal, emitAtomicGlobals)
// and for a local (emitVariableDeclaration) alike, so the two cannot be
// written differently, and a type the backend has no case for takes the
// initializer that is right for any C object with a first scalar member.
//
//   - An atomic cell is `= 0`.
//   - A function type is `= 0`, the null pointer. No checked program
//     declares one without a value (OAK-T0801).
//   - An owned array is the wrapper's `{0}`, or the empty braces where a
//     dimension has no element for `{0}` to name (zeroArrayInitializer).
//   - Every other type goes by its C spelling (zeroInitializerFor): `= 0`
//     for the scalar spellings it lists and for a pointer, `= {0}` for the
//     rest, which C reads as zero for a scalar and for an aggregate alike
//     (C99 6.7.8p11, p21). A refinement of a scalar is a typedef of its
//     base and takes the braces.
//   - A scalable vector is the exception to the braces: its C type is a
//     sizeless vector on some carriers, which no braces initialize, so it
//     names the macro of its zero, defined beside each typedef of the type
//     in the mode it is emitted in (codegen/simd.go, scalableZeroOf).
//
// Before this function a global asked the syntax of its annotation and
// took `= 0` unless the type was an index expression, `string`, or a name
// the program declares, where a local asked the C spelling and took `{0}`
// unless it was a scalar's. A global of a simd vector, which is a struct
// of its lanes, and a global of the type of a sealed import, which is a
// typedef of the package's struct, were therefore `= 0`: every build of a
// program `oak vet` accepts stopped in the C compiler, where the same
// declaration as a local built (docs/spec/90-backend.md section 6).
func (cg *CodeGenerator) zeroInitializer(typeExpr ast.Expression) string {
	if _, atomic := atomicTypeC(typeExpr); atomic {
		return " = 0"
	}
	if _, isFunction := typeExpr.(*ast.FunctionTypeExpression); isFunction {
		return " = 0"
	}
	if info := cg.classifyContainer(typeExpr); info.kind == containerOwnedArray {
		return zeroArrayInitializer(cg.arrayDimensions(info)...)
	}
	return zeroInitializerFor(cg.parseTypeExpression(typeExpr))
}

// zeroInitializerFor is the C zero of storage by its C type: `= 0` for the
// scalar carriers it lists, the zero's macro for a scalable vector, `= {0}`
// for a struct or union carrier and for every spelling it does not list.
// Only zeroInitializer asks it.
func zeroInitializerFor(cType string) string {
	// A scalable vector is a sizeless vector on some carriers, which no
	// braces initialize: it names the zero's macro, defined beside each
	// typedef of the type (scalableZeroOf, codegen/simd.go).
	if macro, scalable := scalableZeroOf(cType); scalable {
		return " = " + macro
	}
	switch cType {
	case "u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64", "f16", "f32", "f64", "bf16", "f8", "Bool", "bool", "_Bool", "size_t", "void *", "uintptr_t":
		return " = 0"
	}
	if strings.HasSuffix(cType, "*") {
		return " = 0"
	}
	return " = {0}"
}

// emitAssignmentStatement emits an assignment statement
func (cg *CodeGenerator) emitAssignmentStatement(stmt *ast.AssignmentStatement, tc *typechecker.TypeChecker) {
	if stmt.Name != nil && cg.storesNothing(stmt.Name.Value, stmt.Value, tc) {
		cg.emitStatementExpression(stmt.Value, tc)
		return
	}
	value := cg.sequence(stmt.Value, tc)
	cg.write("  ")
	cg.emitExpressionFragment(stmt.Name, tc)
	cg.write(" = ")
	cg.emitExpressionFragment(value, tc)
	cg.write(";\n")
}

// A generated loop or switch can intercept a C break belonging to an
// enclosing Oak while. Such breaks jump to the end of their source loop.
type sourceLoopBreak struct {
	barrier int
	label   string
}

// emitWhileStatement emits a while loop
func (cg *CodeGenerator) emitWhileStatement(stmt *ast.WhileStatement, tc *typechecker.TypeChecker) {
	target := sourceLoopBreak{barrier: cg.breakBarrier}
	emitBody := func() {
		outer := cg.breakTarget
		cg.breakTarget = &target
		cg.emitBlockStatement(stmt.Body, tc, false)
		cg.breakTarget = outer
	}
	defer func() {
		if target.label != "" {
			cg.write(fmt.Sprintf("%s: ;\n", target.label))
		}
	}()
	if cg.needsSequencing(stmt.Condition, tc) {
		// The condition's operands are sequenced on every iteration: the
		// temporaries live inside the loop, ahead of the exit test
		// (codegen/sequence.go).
		cg.write("  for ( ;; ) {\n")
		cg.indentLevel++
		cg.breakBarrier++
		condition := cg.sequence(stmt.Condition, tc)
		cg.write("  if ( !( ")
		cg.emitExpressionFragment(condition, tc)
		cg.breakBarrier--
		cg.output.WriteString(" ) ) { break; }\n")
		emitBody()
		cg.indentLevel--
		cg.write("  }\n")
		return
	}
	cg.write("  while ( ")
	cg.emitCondition(stmt.Condition, tc)
	cg.write(" ) {\n")
	cg.indentLevel++

	emitBody()

	cg.indentLevel--
	cg.write("  }\n")
}

// emitIfStatement emits the statement-position conditional as C if/else
// (docs/spec/10-syntax.md).
func (cg *CodeGenerator) emitIfStatement(stmt *ast.IfStatement, tc *typechecker.TypeChecker) {
	condition := cg.sequence(stmt.Condition, tc)
	cg.write("  if ( ")
	cg.emitCondition(condition, tc)
	cg.write(" ) {\n")
	cg.indentLevel++
	if stmt.Consequence != nil {
		cg.emitBlockStatement(stmt.Consequence, tc, false)
	}
	cg.indentLevel--
	switch alternative := stmt.Alternative.(type) {
	case *ast.IfStatement:
		cg.write("  } else {\n")
		cg.indentLevel++
		cg.emitIfStatement(alternative, tc)
		cg.indentLevel--
		cg.write("  }\n")
	case *ast.BlockStatement:
		cg.write("  } else {\n")
		cg.indentLevel++
		cg.emitBlockStatement(alternative, tc, false)
		cg.indentLevel--
		cg.write("  }\n")
	default:
		cg.write("  }\n")
	}
}

// emitArrayLiteral emits an array literal
func (cg *CodeGenerator) emitArrayLiteral(expr *ast.ArrayLiteral, tc *typechecker.TypeChecker) {
	// A literal the lowering did not annotate still has the checker's
	// type. In a refinement predicate the bare literal is a view of its
	// own storage (docs/spec/90-backend.md section 6a), so it needs the
	// same compound literal a body writes, not a bare initializer.
	if expr.Type == nil {
		if info := cg.localContainerOf(expr); info.kind == containerView || info.kind == containerSpan {
			viewType := fmt.Sprintf("oak_view_%s", cg.elementIdent(info.element))
			if info.kind == containerSpan {
				viewType = fmt.Sprintf("oak_span_%s", cg.elementIdent(info.element))
			}
			cg.output.WriteString(fmt.Sprintf("(%s){ (%s[]){ ", viewType, info.element))
			for i, elem := range expr.Elements {
				if i > 0 {
					cg.output.WriteString(", ")
				}
				cg.emitExpressionFragment(elem, tc)
			}
			cg.output.WriteString(fmt.Sprintf(" }, %d }", len(expr.Elements)))
			return
		}
	}
	// A typed literal is a C99 compound literal of the wrapper struct, so it
	// is a value in any expression position (argument, return, assignment,
	// record field); an untyped literal is a bare initializer.
	if expr.Type != nil {
		if _, _, isArray := ownedArrayParameter(expr.Type, cg); isArray {
			cg.output.WriteString(fmt.Sprintf("(%s)", cg.parseTypeExpression(expr.Type)))
		} else if info := cg.classifyContainer(expr.Type); info.kind == containerView || info.kind == containerSpan {
			// A view or span literal ([]T{ ... }, or a bare literal in a
			// []T context): a view over a C99 array compound literal, whose
			// automatic storage lives to the end of the enclosing block —
			// long enough for the call or initializer it appears in
			// (docs/spec/10-syntax.md section 2c).
			viewType := fmt.Sprintf("oak_view_%s", cg.elementIdent(info.element))
			if info.kind == containerSpan {
				viewType = fmt.Sprintf("oak_span_%s", cg.elementIdent(info.element))
			}
			cg.output.WriteString(fmt.Sprintf("(%s){ (%s[]){ ", viewType, info.element))
			for i, elem := range expr.Elements {
				if i > 0 {
					cg.output.WriteString(", ")
				}
				cg.emitExpressionFragment(elem, tc)
			}
			cg.output.WriteString(fmt.Sprintf(" }, %d }", len(expr.Elements)))
			return
		}
	}
	cg.emitArrayInitializer(expr, tc)
}

// emitArrayInitializer emits the brace initializer of an owned array: the
// outer braces initialize the wrapper struct, the inner ones its array
// member (explicit, so no brace-elision warning is ever emitted).
func (cg *CodeGenerator) emitArrayInitializer(expr *ast.ArrayLiteral, tc *typechecker.TypeChecker) {
	cg.output.WriteString("{ { ")
	for i, elem := range expr.Elements {
		if i > 0 {
			cg.output.WriteString(", ")
		}
		cg.emitExpressionFragment(elem, tc)
	}
	cg.output.WriteString(" } }")
}

// emitRecordLiteral emits a record literal
func (cg *CodeGenerator) emitRecordLiteral(expr *ast.RecordLiteral, tc *typechecker.TypeChecker) {
	// A named record needs a C99 compound literal when used as an
	// expression, including when Oak inferred its name from context.
	name := expr.CheckedTypeName
	if expr.TypeName != nil {
		name = expr.TypeName.Value
	}
	if name != "" {
		cg.output.WriteString(fmt.Sprintf("((%s)", cg.cTypeName(name)))
	}
	cg.output.WriteString("{ ")
	first := true
	for _, field := range expr.FieldOrder {
		if !first {
			cg.output.WriteString(", ")
		}
		cg.output.WriteString(fmt.Sprintf(".%s = ", cIdent(field.Name)))
		cg.emitExpressionFragment(field.Value, tc)
		first = false
	}
	cg.output.WriteString(" }")
	if name != "" {
		cg.output.WriteString(")")
	}
}

// emitFunctionLiteral emits a function literal. A typed literal
// (docs/spec/10-syntax.md section 3c) is lifted to a top-level C function
// and the expression is that function's name — a plain code pointer, which
// is all a captureless literal is (capturing literals are rejected by the
// checker, OAK-T0401). The lifted definition is spliced after the
// prototypes, so any function may refer to it. An untyped literal
// (`fn(a, b) { ... }`) is lifted with the signature the checker gave it
// (signedFunctionLiteral); one the checker recorded no function type for
// fails closed.
func (cg *CodeGenerator) emitFunctionLiteral(expr *ast.FunctionLiteral, tc *typechecker.TypeChecker) {
	if len(expr.Parameters) == 0 && expr.ReturnType == nil {
		signed, ok := cg.signedFunctionLiteral(expr, tc)
		if !ok {
			cg.output.WriteString("OAK_UNSUPPORTED_UNTYPED_FUNCTION_LITERAL")
			return
		}
		expr = signed
	}
	cg.output.WriteString(cg.cFunctionName(cg.liftFunctionLiteral(expr, tc)))
}

// signedFunctionLiteral gives an untyped literal the signature it was
// checked with (docs/spec/10-syntax.md section 3c): each parameter is i32
// and the result is the type of the body. The checker accepts the shape in
// a compiled program, and it was written as a name the C compiler stops on
// (OAK_UNSUPPORTED_UNTYPED_FUNCTION_LITERAL), bound, passed or called. The
// signature is the one a binding inferred from the literal is declared with
// (inferredCallableDeclaration), so the pointer and the function it points
// at are one C type. The copy is the emitter's: the checked tree keeps the
// literal as it was written.
func (cg *CodeGenerator) signedFunctionLiteral(expr *ast.FunctionLiteral, tc *typechecker.TypeChecker) (*ast.FunctionLiteral, bool) {
	if tc == nil || tc.Env() == nil {
		return nil, false
	}
	checked := tc.Env().CheckedExpressionType(expr)
	if checked == nil {
		if tok, positioned := ast.ExpressionToken(expr); positioned {
			checked, _ = tc.ExpressionTypeAt(tok)
		}
	}
	signature, isFunction := checked.(*typechecker.FunctionType)
	if !isFunction || signature.Variadic || len(signature.Parameters) != len(expr.Arguments) {
		return nil, false
	}
	signed := *expr
	signed.Parameters = make([]*ast.FunctionParameter, 0, len(expr.Arguments))
	for i, argument := range expr.Arguments {
		parameterType, ok := callableTypeExpression(signature.Parameters[i])
		if !ok || argument == nil {
			return nil, false
		}
		signed.Parameters = append(signed.Parameters, &ast.FunctionParameter{Token: argument.Token, Name: argument, Type: parameterType})
	}
	result, ok := callableTypeExpression(signature.ReturnType)
	if !ok {
		return nil, false
	}
	signed.ReturnType = result
	return &signed, true
}

// liftFunctionLiteral emits a typed function literal as a top-level
// function into the lifted-literal buffer and returns its Oak-side name.
// The name begins with a digit, which no Oak identifier can, so it never
// collides with a program function's mangled name. Nested literals are
// lifted while the outer body is emitted, so their definitions precede it.
func (cg *CodeGenerator) liftFunctionLiteral(expr *ast.FunctionLiteral, tc *typechecker.TypeChecker) string {
	name := fmt.Sprintf("0lit_%d", cg.liftedCount)
	cg.liftedCount++
	fn := &ast.FunctionStatement{
		Token:      expr.Token,
		Name:       &ast.Identifier{Token: expr.Token, Value: name},
		Parameters: expr.Parameters,
		ReturnType: expr.ReturnType,
		Body:       &ast.BlockExpression{Token: expr.Token, Block: expr.Body},
	}
	saved, savedIndent, savedLocals := cg.output, cg.indentLevel, cg.localTypes
	cg.output = strings.Builder{}
	cg.indentLevel = 0
	cg.localTypes = nil
	cg.emitFunction(fn, tc)
	lifted := cg.output.String()
	cg.output, cg.indentLevel, cg.localTypes = saved, savedIndent, savedLocals
	cg.liftedLiterals.WriteString(lifted)
	return name
}

func (cg *CodeGenerator) parsePayloadType(expr ast.Expression) string {
	return cg.parseTypeExpression(expr)
}

// payloadDeclaration declares name with the type of a variant's payload: a
// union member, a constructor's parameter, a match arm's binder. A
// function-typed payload is a plain function pointer, as a function-typed
// record field is (docs/spec/90-backend.md section 9), and a function
// pointer's declarator holds the name; it used to be spelled `void name`,
// which the C compiler refused.
func (cg *CodeGenerator) payloadDeclaration(payload ast.Expression, name string) string {
	if fn, isFn := payload.(*ast.FunctionTypeExpression); isFn {
		return cg.cFunctionPointer(fn, name)
	}
	return fmt.Sprintf("%s %s", cg.parsePayloadType(payload), name)
}

// payloadBinder is payloadDeclaration for the binder of a match arm; unit
// reports a payload with no bytes, whose binder is a placeholder.
func (cg *CodeGenerator) payloadBinder(payload ast.Expression, name string) (declaration string, unit bool) {
	if _, isFn := payload.(*ast.FunctionTypeExpression); !isFn && cg.parsePayloadType(payload) == "void" {
		return "", true
	}
	return cg.payloadDeclaration(payload, name), false
}

// inferPayloadBinder declares a match arm's binder for a variant's payload
// (payloadBinder), with the fallbacks of a declaration the backend cannot
// find.
func (cg *CodeGenerator) inferPayloadBinder(adtType *ast.ADTType, variantName, name string) (declaration string, unit bool) {
	if adtType == nil {
		return "void* " + name, false // Fallback
	}

	// Find the variant in the ADT definition
	for _, variant := range adtType.Variants {
		if variant.Name.Value == variantName {
			// Check if variant has a payload type
			if variant.Payload != nil {
				return cg.payloadBinder(variant.Payload, name)
			}
			// No payload
			return "", true
		}
	}

	// Variant not found - fallback
	return "void* " + name, false
}

// findADTTypeByName finds an ADT type definition by name in the program
func (cg *CodeGenerator) findADTTypeByName(program *ast.Program, name string) *ast.ADTType {
	// This is a helper that would need access to the program
	// For now, we'll need to pass the program or maintain a map
	return nil
}

// emitBoolADT emits the standard Bool ADT
func (cg *CodeGenerator) emitBoolADT() {
	if cg.types["Bool"] {
		return
	}
	cg.types["Bool"] = true
	defer cg.headerItem()()

	cg.write("typedef enum oak_Bool {\n")
	cg.indentLevel++
	cg.write("  oak_Bool_False = 0,\n")
	cg.write("  oak_Bool_True  = 1\n")
	cg.indentLevel--
	cg.write("} Bool;\n")
	cg.write("\n")
}

// emitComparisonADT emits the standard Comparison ADT
func (cg *CodeGenerator) emitComparisonADT() {
	if cg.types["Comparison"] {
		return
	}
	cg.types["Comparison"] = true
	defer cg.headerItem()()

	// Comparison enum with explicit signed values
	cg.write("typedef enum oak_Comparison {\n")
	cg.indentLevel++
	cg.write("  oak_Comparison_Less    = -1,\n")
	cg.write("  oak_Comparison_Equal    = 0,\n")
	cg.write("  oak_Comparison_Greater  = 1\n")
	cg.indentLevel--
	cg.write("} Comparison;\n")
	cg.write("\n")
}

// emitRecordType emits C code for a record type definition
func (cg *CodeGenerator) emitRecordType(typeName string, recordLit *ast.RecordLiteral, tc *typechecker.TypeChecker) {
	cName := cg.cTypeName(typeName)

	// Check if already emitted
	if cg.types[cName] {
		return
	}
	cg.types[cName] = true

	// Emit source location comment
	loc := cg.getSourceLocation(recordLit.Token)
	// Use EndToken if available
	if recordLit.EndToken.Line > 0 {
		endLoc := cg.getSourceLocation(recordLit.EndToken)
		loc.EndLine = endLoc.EndLine
		loc.EndCol = endLoc.EndCol
		loc.ByteEnd = endLoc.ByteEnd
	} else {
		// Fallback: use start position
		loc.EndLine = loc.Line
		loc.EndCol = loc.Column
		loc.ByteEnd = loc.ByteStart
	}

	metadata := SourceMetadata{
		Source:     cg.formatSourceRange(loc),
		Package:    cg.packageName,
		Kind:       "record",
		Identifier: typeName,
	}
	cg.emitSourceLocationComment(metadata)

	// Emit struct definition (C style: opening brace on same line)
	cg.write(fmt.Sprintf("typedef struct %s {\n", cName))
	cg.indentLevel++

	// Emit fields in declaration order
	// Note: Go maps don't preserve order, so we'll iterate in the order they appear
	// For now, we'll use the map order (which may vary)
	for fieldName, fieldExpr := range recordLit.Fields {
		// Parse field type
		fieldType := cg.parseTypeExpression(fieldExpr)
		// C style: pointer asterisk with type (u8* ptr)
		cg.write(fmt.Sprintf("  %s %s;\n", fieldType, fieldName))
	}

	cg.indentLevel--
	cg.write(fmt.Sprintf("} %s;\n", cName))
	cg.write("\n")
}

// inferLocalType determines the C type of an untyped local from its
// initializer where the declaration surface makes it unambiguous: a call to
// a program function takes the callee's declared return type, a typed record
// literal its type, and a type-qualified variant its ADT. Other shapes report
// false and keep the scalar default.
func (cg *CodeGenerator) inferLocalType(value ast.Expression) (string, bool) {
	switch v := value.(type) {
	case *ast.InvocationExpression:
		callee, ok := declaredCallee(v)
		if !ok {
			return "", false
		}
		fn := cg.programFunctions[callee.Value]
		if fn == nil || fn.ReturnType == nil || fn.ExternSymbol != "" {
			return "", false
		}
		if _, isFnType := fn.ReturnType.(*ast.FunctionTypeExpression); isFnType {
			return "", false
		}
		cType := cg.parseTypeExpression(fn.ReturnType)
		if cType == "" || cType == "void" {
			return "", false
		}
		return cType, true
	case *ast.RecordLiteral:
		if v.TypeName != nil {
			return cg.cTypeName(v.TypeName.Value), true
		}
	case *ast.VariantExpression:
		if v.TypeName != nil {
			return cg.cTypeName(v.TypeName.Value), true
		}
	}
	return "", false
}

// SetAbstractAliases records the fresh abstract types of sealed imports
// (fresh internal name -> underlying internal name); each is emitted as a
// typedef alias of its underlying C type after the types.
func (cg *CodeGenerator) SetAbstractAliases(aliases map[string]string) {
	cg.abstractAliases = aliases
}

// SetUtf8Validator names the function the runtime helper behind
// is_valid_utf8 and str_from_utf8 calls: the standard library's utf8.valid
// under its internal name, in a build whose loader took the library's
// `utf8` package in (docs/spec/70-strings.md section 8). Whoever builds the
// program says so, because only the loader knows which package a function
// came from. Without it the helper is the C transliteration, and a function
// of the program that is merely spelled like the internal name stays the
// program's own: the emitter never finds the validator by its spelling.
func (cg *CodeGenerator) SetUtf8Validator(name string) {
	cg.utf8Validator = name
}

func (cg *CodeGenerator) emitAbstractAliases() {
	if len(cg.abstractAliases) == 0 {
		return
	}
	names := make([]string, 0, len(cg.abstractAliases))
	for fresh := range cg.abstractAliases {
		names = append(names, fresh)
	}
	sort.Strings(names)
	cg.write("/* sealed abstract types: aliases of their underlying representation */\n")
	for _, fresh := range names {
		cg.write(fmt.Sprintf("typedef %s %s;\n", cg.cTypeName(cg.abstractAliases[fresh]), cg.cTypeName(fresh)))
	}
	cg.write("\n")
}

// emitProtocolLoweringBody emits the body of a projected protocol step
// function from its compile-time transition table
// (docs/spec/112-protocols.md section 2a, 90-backend.md section 14). The
// signature, metadata, and closing brace are the ordinary function's; this
// writes only the statements between them.
//
// Dense form: `static const u8 T[States+1][Symbols]`, sentinel States;
// legal is one load and compare, next is one load, a compare on the
// sentinel that traps, and the tag. Shift form (States+1 <= 10): one u64
// row per symbol holding the next offset in the 6-bit field at the current
// state's offset, so a step is `(rows[sym] >> tag) & 63`; the state type's
// tags are the offsets (ADTType.TagValues). `run` steps a whole byte view
// with the sink absorbing, and checks once at the end
// (Oak.Protocol.runSink_correct).
func (cg *CodeGenerator) emitProtocolLoweringBody(fn *ast.FunctionStatement) {
	l := fn.Lowering
	tableName := cg.cFunctionName(snakeIdent(l.Protocol) + "_transitions")
	sink := l.States
	sinkValue := sink
	if l.Shift {
		sinkValue = 6 * sink
	}
	if cg.protocolTables == nil {
		cg.protocolTables = map[string]bool{}
	}
	if !cg.protocolTables[tableName] {
		cg.protocolTables[tableName] = true
		var table strings.Builder
		if l.Shift {
			// rows[symbol]: field s holds 6 * next(s, symbol); field sink holds 6 * sink.
			table.WriteString(fmt.Sprintf("  /* shift-DFA rows of protocol %s: field 6*s of rows[symbol] is 6*next(s, symbol) */\n", l.Protocol))
			table.WriteString(fmt.Sprintf("  static const u64 %s[%d] = {", tableName, l.Symbols))
			for t := 0; t < l.Symbols; t++ {
				var row uint64
				for s := 0; s <= sink; s++ {
					row |= uint64(6*l.Table[s*l.Symbols+t]) << (6 * uint(s))
				}
				if t > 0 {
					table.WriteString(",")
				}
				if t%4 == 0 {
					table.WriteString("\n    ")
				} else {
					table.WriteString(" ")
				}
				table.WriteString(fmt.Sprintf("0x%016xULL", row))
			}
			table.WriteString("\n  };\n")
		} else {
			table.WriteString(fmt.Sprintf("  /* transition table of protocol %s: T[state][symbol] is the next state, %d the sink */\n", l.Protocol, sink))
			table.WriteString(fmt.Sprintf("  static const u8 %s[%d][%d] = {\n", tableName, sink+1, l.Symbols))
			for s := 0; s <= sink; s++ {
				table.WriteString("    {")
				for t := 0; t < l.Symbols; t++ {
					if t > 0 {
						table.WriteString(",")
					}
					table.WriteString(fmt.Sprintf(" %d", l.Table[s*l.Symbols+t]))
				}
				table.WriteString(" },\n")
			}
			table.WriteString("  };\n")
		}
		// Mixed symbols: one flat class table over every step's payload
		// domain (one entry for a step without a classed payload), the
		// step's offset into it, and the step's first symbol.
		if l.Bases != nil {
			total := 0
			offsets := make([]int, len(l.Bases))
			for i, classes := range l.Classes {
				offsets[i] = total
				if classes == nil {
					total++
				} else {
					total += len(classes)
				}
			}
			table.WriteString(fmt.Sprintf("  /* payload classes of protocol %s: classes[offsets[tag] + payload] is the class, symbol = bases[tag] + class */\n", l.Protocol))
			table.WriteString(fmt.Sprintf("  static const u8 %s[%d] = {", classTableName(tableName), total))
			n := 0
			for _, classes := range l.Classes {
				if classes == nil {
					classes = []int{0}
				}
				for _, class := range classes {
					if n > 0 {
						table.WriteString(",")
					}
					if n%32 == 0 {
						table.WriteString("\n    ")
					}
					table.WriteString(fmt.Sprintf("%d", class))
					n++
				}
			}
			table.WriteString("\n  };\n")
			table.WriteString(fmt.Sprintf("  static const u32 %s_offsets[%d] = {", classTableName(tableName), len(offsets)))
			for i, off := range offsets {
				if i > 0 {
					table.WriteString(",")
				}
				table.WriteString(fmt.Sprintf(" %d", off))
			}
			table.WriteString(" };\n")
			table.WriteString(fmt.Sprintf("  static const u32 %s_bases[%d] = {", classTableName(tableName), len(l.Bases)))
			for i, base := range l.Bases {
				if i > 0 {
					table.WriteString(",")
				}
				table.WriteString(fmt.Sprintf(" %d", base))
			}
			table.WriteString(" };\n")
		}
		// File scope, spliced after the prototypes with the lifted literals:
		// the three step functions and any caller share one table.
		cg.liftedLiterals.WriteString(table.String())
	}
	// The parameters by the names the function declares: the state first,
	// the step or the bytes last. They are binders the compiler declared
	// (docs/spec/83-modules.md section 7), so their spelling is the
	// function's to give and is not written here.
	parameter := func(i int) string {
		if i < 0 || i >= len(fn.Parameters) || fn.Parameters[i] == nil || fn.Parameters[i].Name == nil {
			return "OAK_UNSUPPORTED_PROTOCOL_LOWERING"
		}
		return cg.cVariable(fn.Parameters[i].Name.Value)
	}
	state, step := parameter(0), parameter(len(fn.Parameters)-1)
	symbol := step + ".tag"
	if l.ByteSymbol {
		symbol = fmt.Sprintf("%s.payload.%s", step, cIdent(l.StepName))
	}
	if l.Bases != nil {
		// The symbol is the step's base plus its payload's class. Every
		// classed payload member is read and the tag selects among them
		// (a select, not a branch: measured 1.0 ns/step against 2.8 for a
		// switch on the tag, benchmarks/state-machines/ workload E); the
		// step type is zero-initialized so each read finds defined bytes.
		// A step without a classed payload selects 0, the one entry of
		// its region of the class table.
		symbol = "sym"
		cg.write("  u32 payload = 0u;\n")
		for i, classes := range l.Classes {
			if classes == nil {
				continue
			}
			cg.write(fmt.Sprintf("  payload = %s.tag == %du ? (u32)%s.payload.%s : payload;\n", step, i, step, cIdent(l.ClassVariant[i])))
		}
		classes := classTableName(tableName)
		cg.write(fmt.Sprintf("  u32 sym = %s_bases[ %s.tag ] + (u32)%s[ %s_offsets[ %s.tag ] + payload ];\n", classes, step, classes, classes, step))
	}
	lookup := func(state, sym string) string {
		if l.Shift {
			return fmt.Sprintf("(u32)( ( %s[ %s ] >> %s ) & 63u )", tableName, sym, state)
		}
		return fmt.Sprintf("(u32)%s[ %s ][ %s ]", tableName, state, sym)
	}
	stateType := cg.cTypeName(l.Protocol + "State")
	switch l.Kind {
	case "legal":
		cg.write(fmt.Sprintf("  return %s != %du ? oak_Bool_True : oak_Bool_False;\n", lookup(state+".tag", symbol), sinkValue))
	case "next":
		cg.write(fmt.Sprintf("  u32 next = %s;\n", lookup(state+".tag", symbol)))
		cg.write(fmt.Sprintf("  oak_assert( next != %du ? oak_Bool_True : oak_Bool_False, \"%s\", 0 );\n", sinkValue, l.Protocol))
		cg.write(fmt.Sprintf("  %s result;\n  result.tag = next;\n  return result;\n", stateType))
	case "run":
		// The sink absorbs, so the loop carries no check; the trap fires
		// once at the end exactly when some step was illegal.
		cg.write(fmt.Sprintf("  u32 current = %s.tag;\n", state))
		cg.write(fmt.Sprintf("  const u8 *symbols = %s.base;\n", step))
		cg.write(fmt.Sprintf("  u64 count = (u64)%s.len;\n", step))
		cg.write("  for (u64 i = 0; i < count; i++) {\n")
		cg.write(fmt.Sprintf("    current = %s;\n", lookup("current", "symbols[ i ]")))
		cg.write("  }\n")
		cg.write(fmt.Sprintf("  oak_assert( current != %du ? oak_Bool_True : oak_Bool_False, \"%s\", 0 );\n", sinkValue, l.Protocol))
		cg.write(fmt.Sprintf("  %s result;\n  result.tag = current;\n  return result;\n", stateType))
	default:
		cg.write("  OAK_UNSUPPORTED_PROTOCOL_LOWERING;\n")
	}
}

// classTableName names the payload class table beside the protocol's
// transition table; its offsets and bases tables take a suffix.
func classTableName(tableName string) string {
	return strings.TrimSuffix(tableName, "_transitions") + "_classes"
}

// snakeIdent spells a protocol name the way its projected functions are
// prefixed (compiler/protocols.go snakeCase), for the shared table's name.
func snakeIdent(name string) string {
	var out strings.Builder
	for i, r := range name {
		if r >= 'A' && r <= 'Z' {
			if i > 0 {
				out.WriteByte('_')
			}
			out.WriteRune(r + ('a' - 'A'))
			continue
		}
		out.WriteRune(r)
	}
	return out.String()
}

// vectorContract reports a function whose parameters or result include a
// fixed vector type (nativegen.VectorContract's spelling: the type reads
// `simd.U8x16` and the like).
func vectorContract(fn *ast.FunctionStatement) bool {
	if fn == nil {
		return false
	}
	for _, p := range fn.Parameters {
		if _, ok := neonTypeOf(p.Type); ok {
			return true
		}
	}
	if fn.ReturnType != nil {
		if _, ok := neonTypeOf(fn.ReturnType); ok {
			return true
		}
	}
	return false
}

// neonTypeOf maps a fixed vector type to its NEON spelling and lane element.
func neonTypeOf(typeExpr ast.Expression) (neon neonVector, ok bool) {
	if typeExpr == nil {
		return neonVector{}, false
	}
	switch typeExpr.String() {
	case "simd.U8x16":
		return neonVector{ctype: "uint8x16_t", suffix: "u8", oak: "u8x16"}, true
	case "simd.U16x8":
		return neonVector{ctype: "uint16x8_t", suffix: "u16", oak: "u16x8"}, true
	case "simd.U32x4":
		return neonVector{ctype: "uint32x4_t", suffix: "u32", oak: "u32x4"}, true
	case "simd.U64x2":
		return neonVector{ctype: "uint64x2_t", suffix: "u64", oak: "u64x2"}, true
	case "simd.F32x4":
		return neonVector{ctype: "float32x4_t", suffix: "f32", oak: "f32x4"}, true
	case "simd.F64x2":
		return neonVector{ctype: "float64x2_t", suffix: "f64", oak: "f64x2"}, true
	}
	return neonVector{}, false
}

type neonVector struct {
	ctype  string // uint8x16_t
	suffix string // the intrinsic suffix: u8
	oak    string // the lane-array struct: u8x16
}

// rvvTypeOf maps a fixed vector type to its RVV spelling (a single-register
// group at LMUL=1) and the unit-stride load and store intrinsics of its
// lanes (docs/spec/94-assembler.md §9, vectors across the call boundary).
func rvvTypeOf(typeExpr ast.Expression) (rvv rvvVector, ok bool) {
	if typeExpr == nil {
		return rvvVector{}, false
	}
	switch typeExpr.String() {
	case "simd.U8x16":
		return rvvVector{ctype: "vuint8m1_t", load: "__riscv_vle8_v_u8m1", store: "__riscv_vse8_v_u8m1", lanes: 16, oak: "u8x16"}, true
	case "simd.U16x8":
		return rvvVector{ctype: "vuint16m1_t", load: "__riscv_vle16_v_u16m1", store: "__riscv_vse16_v_u16m1", lanes: 8, oak: "u16x8"}, true
	case "simd.U32x4":
		return rvvVector{ctype: "vuint32m1_t", load: "__riscv_vle32_v_u32m1", store: "__riscv_vse32_v_u32m1", lanes: 4, oak: "u32x4"}, true
	case "simd.U64x2":
		return rvvVector{ctype: "vuint64m1_t", load: "__riscv_vle64_v_u64m1", store: "__riscv_vse64_v_u64m1", lanes: 2, oak: "u64x2"}, true
	case "simd.F32x4":
		return rvvVector{ctype: "vfloat32m1_t", load: "__riscv_vle32_v_f32m1", store: "__riscv_vse32_v_f32m1", lanes: 4, oak: "f32x4"}, true
	case "simd.F64x2":
		return rvvVector{ctype: "vfloat64m1_t", load: "__riscv_vle64_v_f64m1", store: "__riscv_vse64_v_f64m1", lanes: 2, oak: "f64x2"}, true
	}
	return rvvVector{}, false
}

type rvvVector struct {
	ctype string // vuint8m1_t
	load  string // __riscv_vle8_v_u8m1
	store string // __riscv_vse8_v_u8m1
	lanes int    // the vl of the load and store
	oak   string // the lane-array struct: u8x16
}

// nativeEntryName is the C symbol of a vector-contract function's native
// entry (nativegen.NativeSymbolFor under the emitter's mangling): the
// lane's suffix, `_neon_abi` or `_rvv_abi`.
func (cg *CodeGenerator) nativeEntryName(fn *ast.FunctionStatement) string {
	if fn.AsmArch == asm.ArchRV64 {
		return cg.cFunctionName(fn.Name.Value + "_rvv_abi")
	}
	return cg.cFunctionName(fn.Name.Value + "_neon_abi")
}

// vectorEntryCondition guards the native entry and its shim: the lane's
// architecture, and on RV64 the vector extension the entry's types need
// (the C is compiled for the processor the bodies were lowered for).
func vectorEntryCondition(arch string) string {
	if arch == asm.ArchRV64 {
		return asm.ArchCondition(arch) + " && defined(__riscv_vector)"
	}
	return asm.ArchCondition(arch)
}

// emitVectorEntryPrototype declares the native entry of a function under
// the vector contract: its vectors are NEON values (v0–v7 under AAPCS64),
// everything else as the Oak prototype spells it. Only where the native
// lowering applies.
func (cg *CodeGenerator) emitVectorEntryPrototype(fn *ast.FunctionStatement) {
	arch := fn.AsmArch
	if arch == "" {
		arch = asm.ArchArm64
	}
	cg.write(fmt.Sprintf("#if (%s) && !defined(OAK_PORTABLE_INTRINSICS)\n", vectorEntryCondition(arch)))
	ret := cg.parseTypeExpression(fn.ReturnType)
	if ctype, ok := cg.vectorEntryType(fn.ReturnType, arch); ok {
		ret = ctype
	}
	var params []string
	for _, p := range fn.Parameters {
		if ctype, ok := cg.vectorEntryType(p.Type, arch); ok {
			params = append(params, fmt.Sprintf("%s %s", ctype, cg.cVariable(p.Name.Value)))
		} else {
			params = append(params, cg.cParameter(p.Type, p.Name.Value))
		}
	}
	if len(params) == 0 {
		params = []string{"void"}
	}
	cg.write(fmt.Sprintf("%s %s( %s );\n#endif\n", ret, cg.nativeEntryName(fn), strings.Join(params, ", ")))
}

// vectorEntryType is the C type a fixed vector takes at the native entry on
// a lane: the NEON vector type on AArch64, the RVV single-register type on
// RV64 (which the compiler passes in v8–v23 and returns in v8, the vector
// calling convention every function with vector arguments follows).
func (cg *CodeGenerator) vectorEntryType(typeExpr ast.Expression, arch string) (string, bool) {
	if arch == asm.ArchRV64 {
		rvv, ok := rvvTypeOf(typeExpr)
		return rvv.ctype, ok
	}
	neon, ok := neonTypeOf(typeExpr)
	return neon.ctype, ok
}

// emitVectorShim defines the Oak name of a natively lowered vector-contract
// function as a converting call to its native entry: lane-array structs in,
// NEON or RVV values through, the struct back out (docs/spec/93-simd.md
// section 1.4). The C compiler inlines it at every call.
func (cg *CodeGenerator) emitVectorShim(fn *ast.FunctionStatement, arch string) {
	cg.write(fmt.Sprintf("#if (%s) && !defined(OAK_PORTABLE_INTRINSICS)\n", vectorEntryCondition(arch)))
	ret := cg.parseTypeExpression(fn.ReturnType)
	cg.write(fmt.Sprintf("%s %s( %s ) {\n", ret, cg.cFunctionName(fn.Name.Value), cg.cParameterList(fn)))
	var args []string
	for _, p := range fn.Parameters {
		switch {
		case arch == asm.ArchRV64:
			if rvv, ok := rvvTypeOf(p.Type); ok {
				args = append(args, fmt.Sprintf("%s( %s.lanes, %d )", rvv.load, cg.cVariable(p.Name.Value), rvv.lanes))
				continue
			}
		default:
			if neon, ok := neonTypeOf(p.Type); ok {
				args = append(args, fmt.Sprintf("vld1q_%s( %s.lanes )", neon.suffix, cg.cVariable(p.Name.Value)))
				continue
			}
		}
		args = append(args, cg.cVariable(p.Name.Value))
	}
	call := fmt.Sprintf("%s( %s )", cg.nativeEntryName(fn), strings.Join(args, ", "))
	switch {
	case fn.ReturnType == nil || fn.ReturnType.String() == "()":
		cg.write(fmt.Sprintf("  %s;\n}\n#endif\n", call))
	case arch == asm.ArchRV64:
		if rvv, ok := rvvTypeOf(fn.ReturnType); ok {
			cg.write(fmt.Sprintf("  %s out;\n  %s( out.lanes, %s, %d );\n  return out;\n}\n#endif\n", rvv.oak, rvv.store, call, rvv.lanes))
		} else {
			cg.write(fmt.Sprintf("  return %s;\n}\n#endif\n", call))
		}
	default:
		if neon, ok := neonTypeOf(fn.ReturnType); ok {
			cg.write(fmt.Sprintf("  %s out;\n  vst1q_%s( out.lanes, %s );\n  return out;\n}\n#endif\n", neon.oak, neon.suffix, call))
		} else {
			cg.write(fmt.Sprintf("  return %s;\n}\n#endif\n", call))
		}
	}
}
