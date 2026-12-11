package compiler

import (
	"fmt"
	"hash/fnv"
	"os"
	"reflect"
	"runtime"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/codegen"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/internal/ice"
	"github.com/SCKelemen/oak/lsp"
	"github.com/SCKelemen/oak/machine"
	"github.com/SCKelemen/oak/nativegen"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/opt"
	"github.com/SCKelemen/oak/optir"
	"github.com/SCKelemen/oak/target"
	"github.com/SCKelemen/oak/typechecker"
)

// lowerNativeBodies runs the native backend over the program's ordinary
// functions on the target's assembler lane (docs/spec/94-assembler.md §9,
// AArch64 or RV64). A function the backend lowers
// becomes an asm function beside the units: it passes the seam checker (a
// finding there is a backend bug and rejects the compilation), is verified
// against its own Oak body (a mismatch rejects; proof, evidence, and trust
// are reported), and its Oak body stays as the portable realization. A
// function outside the backend's subset is left to the C backend, with the
// reason reported as information.
func (comp Compilation) lowerNativeBodies(root *ast.Program, tc *typechecker.TypeChecker, entryName, validator string) nativeLowering {
	var diagnostics []*diagnostic.Diagnostic
	result := nativeLowering{Verdicts: map[string]asm.Verdict{}, Fallbacks: map[string]string{}, ElidedBounds: map[string][]asm.ElidedBoundsClaim{}, ElidedGuards: map[string]int{}, BoundsElisionsAccounted: map[string]bool{}}
	selected, err := nativeBodySelection(os.Getenv("OAK_NATIVE_ONLY"))
	if err != nil {
		result.Diagnostics = []*diagnostic.Diagnostic{diagnostic.NewDiagnostic(lsp.Range{}, "native", err.Error())}
		return result
	}
	functions := map[string]*ast.FunctionStatement{}
	externs := map[string]*ast.FunctionStatement{}
	records := map[string]*ast.RecordLiteral{}
	adts := map[string]*ast.ADTType{}
	templates := map[string]*ast.ADTType{}
	symbols := map[string]bool{}
	for _, stmt := range root.Statements {
		// A record type declaration: an ADT with one record-literal variant
		// (docs/spec/40-records.md), monomorphic.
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
		if !ok || fn.Name == nil {
			continue
		}
		symbols[fn.Name.Value] = true
		if fn.ExternSymbol != "" {
			externs[fn.Name.Value] = fn
		}
		if fn.ExternSymbol == "" && fn.Receiver == nil && len(fn.TypeParams) == 0 {
			functions[fn.Name.Value] = fn
			if nativegen.VectorContract(fn) {
				// The native entry of a function under the vector contract
				// (nativegen.VectorContractSuffix, RVVContractSuffix): a
				// call target too.
				symbols[nativegen.NativeSymbolFor(comp.options.Target.AsmArch(), fn)] = true
			}
		}
	}
	specializeInstantiations(tc, templates, records, adts)
	declarations := programDeclarations(root)
	verified, fromCache := 0, 0 // the verdict cache's tally, reported once
	constants := constantGlobals(root, tc)
	globals, aggregates, globalDecls := addressableGlobals(root, tc, constants, records)
	optIRPlanner := newOptIRCallEffectPlanner(root, tc, checkedOptIRGlobals(root, tc))
	tables, data := nativeGlobalArrays(root)
	// The verdict cache (compiler/verdict_cache.go), the optimization
	// report (opt.Report; printed under --opt-report or OAK_OPT_REPORT), and
	// the lane's candidate search, shared by every body.
	//
	// Verified-profile builds (--verified) always verify every body fresh and
	// never read or write the verdict cache: they must not admit an
	// executable on the strength of an unsigned .verdict file on disk
	// (docs/notes/v1-roadmap-2026-11.md B7, cli-dx 2). --verify-fresh also
	// verifies every body anew: it clears the cached verdicts first and
	// publishes the verdicts it reaches, so a later ordinary build does
	// not take an entry the fresh run replaced.
	cacheDir := verdictCacheDir()
	cacheFresh := false
	if comp.options.VerifiedProfile {
		cacheDir = ""
	} else if comp.options.VerifyFresh {
		cacheFresh = true
		clearVerdictCache(cacheDir)
	}
	report := &opt.Report{}
	search, searchErr := nativeSearch(comp.options.Target.AsmArch(), report)
	if searchErr != nil {
		// The native lane has no valid optimizer configuration. This is a
		// compilation diagnostic, not permission to generate another ISA.
		result.Report = report
		result.Diagnostics = []*diagnostic.Diagnostic{
			diagnostic.NewDiagnostic(lsp.Range{}, "native", "native backend: "+searchErr.Error()),
		}
		return result
	}
	var lowered []*asm.Function
	tcFingerprint := tc.NativeLoweringFingerprint() // once for the pass (nativeDriver.tcFingerprint)
	var indexProofs map[string]typechecker.IndexProof
	if tc != nil {
		indexProofs = tc.IndexProofs()
	}
	// The program's call graph (nativegen/callgraph.go), read at the end
	// for the report: which bodies no entry point reaches. Every body is
	// lowered all the same — a package compiled for its exports has no
	// entry point of its own, and a test lowers each function it names.
	graph := nativegen.BuildCallGraph(functions)
	var siblingTargets map[string][]string
	if comp.options.Target.AsmArch() == asm.ArchArm64 {
		siblingTargets = graph.SiblingTargets()
	}
	// An executable's bodies that main does not reach are not lowered at
	// all (Options.EntryReachable): the C backend keeps them, and no
	// verdict, fallback, or verifier time is spent on code no path runs.
	var live map[string]bool
	if comp.options.EntryReachable {
		live = graph.ReachableFromEntry(entryName)
	}
	baseLane := nativegen.Lane{
		Arch:            comp.options.Target.AsmArch(),
		SoftFloat:       comp.options.Target.Freestanding() && comp.options.Target.Arch == target.ArchRiscv64,
		NoSIMD:          comp.options.Target.Freestanding() && comp.options.Target.Arch == target.ArchArm64,
		Tables:          tables,
		PackedStackArgs: comp.options.Target.OS == target.OSDarwin,
		// The verified profile refuses a native body whose bounds-check
		// elisions are unaccounted; keep such OptIR candidates on the
		// ordinary instrumented native lowering instead.
		RequireBoundsElisionAccounting: comp.options.VerifiedProfile,
		// The function is_valid_utf8 reaches is named by the build
		// (compiler/runtime_helpers.go), as it is for the C and Wasm lanes.
		Utf8Validator: validator,
	}
	baseLane.Globals = globals
	baseLane.Aggregates = aggregates
	// Instruction realizations (compiler/native_realize.go): a function the
	// verifier proves equal to an instruction expression stands as that
	// expression for the rest of the pass — in its own lowering, which is
	// still judged against the Oak body as written, and as a callee.
	// The search runs here, on this goroutine and to completion, before any
	// job is prepared: the parallel phase below reads its result and never
	// adds to it. The search's own verdicts are tallied apart from the
	// bodies'.
	searched, searchedFromCache := 0, 0
	realizer := &realizationSearch{functions: functions, externs: externs, records: records, adts: adts, constants: constants, tc: tc, symbols: symbols, declarations: declarations, cacheDir: cacheDir, cacheFresh: cacheFresh, lane: baseLane, verified: &searched, fromCache: &searchedFromCache}
	realizations, written := realizer.realize(func(fn *ast.FunctionStatement) bool {
		return fn.Body != nil && !fn.AsmBacked && len(fn.Dispatch) == 0 && (live == nil || live[fn.Name.Value]) && (selected == nil || selected(fn.Name.Value))
	})
	asWritten := functions
	functions = written
	// The pass's shared key fragments are taken over the functions in
	// force: a realized function's spelling there is its realization.
	shared := newNativeMaterializationShared(functions, records, adts, constants, globals, aggregates, tables, declarations, tcFingerprint)
	shared.coverCheckedTypes(checkedTypesOf(tc), functions)
	programKey := shared.programKey
	// The functions as written, a call to an instruction helper left a
	// call: the map a body is lowered under again when the verifier does
	// not follow it with realizations in place
	// (nativegen.KeepInstructionCalls). Built here, once, when the first
	// prepared body could need it, and read-only afterwards.
	var keptCalls map[string]*ast.FunctionStatement
	var keptShared *nativeMaterializationShared
	type nativeBodyJob struct {
		fn *ast.FunctionStatement // the source lowered: the declaration, or its realization
		// written is the declaration, whose body the verdict is about.
		written     *ast.FunctionStatement
		realization *nativeRealization
		lane        nativegen.Lane
		facts       *opt.Facts
		driver      *nativeDriver
		// kept is the driver of the body as written with its calls kept,
		// nil when no realization touches the body; keptWeak is the
		// verdict the form holding a realization's instructions was given,
		// set when the as-written form replaced it.
		kept      *nativeDriver
		keptLane  nativegen.Lane
		keptFacts *opt.Facts
		keptWeak  *opt.Verdict
		report    *opt.Report
		search    opt.Search
		// Only the selected body and its evidence survive the parallel search.
		candidate   *opt.Candidate
		validation  opt.Verdict
		proof       asm.Verdict
		verified    int
		fromCache   int
		allocations machine.ReallocationCacheStats
		assembly    string
		err         error
	}
	type nativeBodyItem struct {
		name           string
		fallbackReason string
		jobIndex       int // -1 when handled without candidate search
		// unselected is set for a function OAK_NATIVE_ONLY left out, whose
		// line says both of its names (nameBesideSpelling).
		unselected bool
	}
	var items []nativeBodyItem
	var jobs []nativeBodyJob
	// Phase 1 (sequential, in declaration order): filter eligible bodies and
	// prepare each function's lane, OptIR candidate, facts, and private driver.
	for _, stmt := range root.Statements {
		fn, ok := stmt.(*ast.FunctionStatement)
		if !ok || fn.Name == nil || fn.Body == nil || fn.AsmBacked || fn.ExternSymbol != "" || fn.Receiver != nil || len(fn.TypeParams) > 0 {
			continue
		}
		if live != nil && !live[fn.Name.Value] {
			if result.Unreachable == nil {
				result.Unreachable = map[string]bool{}
			}
			result.Unreachable[fn.Name.Value] = true
			continue
		}
		// A function with a dispatch clause (docs/spec/93-simd.md §6) is the
		// selection between its realizations, decided once at startup by
		// the processor's probed features; its Oak body is only the
		// portable one. The C backend emits that selection, so the function
		// stays there: lowering the body natively would define the symbol
		// as the portable realization and leave the hardware unit
		// unreachable (measured on CRC-32C: 23x behind the C backend,
		// benchmarks/native/README.md). Its callers lower as usual and
		// call the C backend's dispatching definition.
		if len(fn.Dispatch) > 0 {
			slots := make([]string, 0, len(fn.Dispatch))
			for _, slot := range fn.Dispatch {
				slots = append(slots, slot.Feature)
			}
			reason := fmt.Sprintf("it dispatches on %s; the C backend keeps the selection between its realizations", strings.Join(slots, ", "))
			items = append(items, nativeBodyItem{name: fn.Name.Value, fallbackReason: reason, jobIndex: -1})
			continue
		}
		// OAK_NATIVE_ONLY (a debugging aid): the functions named, and only
		// those, lower natively; the rest stay with the C backend, so a
		// native-against-C disagreement bisects to one function.
		if selected != nil && !selected(fn.Name.Value) {
			reason := fmt.Sprintf("OAK_NATIVE_ONLY names other functions; this one is %s", fn.Name.Value)
			items = append(items, nativeBodyItem{name: fn.Name.Value, fallbackReason: reason, jobIndex: -1, unselected: true})
			continue
		}
		// A read of a constant top-level scalar (the OS pilot's N1:
		// `page_size`, `entries`) reaches the backend and the verifier as
		// its folded value (constants); the C emitter keeps the body and
		// its `static const`.
		source := fn
		// A realized function lowers from its realization and is verified
		// against the body as written (nativeDriver.reference).
		realization := realizations[fn.Name.Value]
		if realization != nil {
			source = realization.function
		}
		lane := baseLane
		if siblingTargets != nil {
			lane.RecursiveGroup = siblingTargets[fn.Name.Value]
			if lane.RecursiveGroup == nil {
				lane.RecursiveGroup = []string{}
			}
		}
		lane.UnrollFillsEligible = nativegen.CanUnrollFills(source, tc, constants)
		lane.LoopRewrites = nativegen.AnalyzeLoopRewriteEligibility(source, functions, tc)
		// The processor decides the rv64 lane's vector lowering: the fixed
		// simd vectors need V (docs/spec/93-simd.md §1.4, 94-assembler.md §9).
		lane.Vector = comp.options.Target.Arch == target.ArchRiscv64 && comp.options.Target.CPUFeatures(comp.options.CPU)["v"]
		// The lane's transforms — check elision, strength reduction, compare
		// reuse, loop-invariant motion, loop rotation, reduction unrolling —
		// are the candidate search's to turn on (nativegen.Transforms,
		// below), not the lane's.
		// The OptIR candidate is built from the checked source; a realization
		// is an expression the checker never saw, so it lowers directly.
		if arch := comp.options.Target.AsmArch(); realization == nil && (arch == asm.ArchArm64 || arch == asm.ArchRV64) {
			applyNativeOptIRCandidate(&lane, nativeOptIRCandidate(source, optIRPlanner, tc, globals))
		}
		// The candidate search (compiler/native_search.go, package opt;
		// docs/notes/optimizer-search-2026-09.md): the plain lowering is the
		// identity candidate, the lane's transforms — check elision, strength
		// reduction, compare reuse, loop-invariant motion, reduction
		// unrolling (nativegen.Transforms) — propose configurations from it,
		// the seam checker and the verifier judge each, and the cheapest
		// proven body is kept, else the strongest verdict, the plain lowering
		// last. A refused or weaker form is reported as set aside.
		driver := &nativeDriver{
			source:        source,
			reference:     fn,
			realized:      realization != nil,
			functions:     functions,
			externs:       externs,
			records:       records,
			adts:          adts,
			constants:     constants,
			tc:            tc,
			indexProofs:   indexProofs,
			tcFingerprint: tcFingerprint,
			programKey:    programKey,
			shared:        shared,
			symbols:       symbols,
			declarations:  declarations,
			cacheDir:      cacheDir,
			cacheFresh:    cacheFresh,
			verdicts:      map[*asm.Function]asm.Verdict{},
		}
		// The driver of the body as written with its calls kept (see
		// runJob), prepared here so the parallel phase creates no shared
		// state: for a realized function, and for a body that holds a
		// realized callee's instructions. A copy of the declaration: the
		// lane remembers a body's expansion by its declaration (nativegen's
		// stage memo), and that lowering must not be handed the one the
		// first search judged.
		var kept *nativeDriver
		if realization != nil || len(realizations) > 0 && nativegen.CallsInstructionHelper(source, functions) {
			if keptCalls == nil {
				keptCalls = nativegen.KeepInstructionCalls(asWritten)
				keptShared = newNativeMaterializationShared(keptCalls, records, adts, constants, globals, aggregates, tables, declarations, tcFingerprint)
				keptShared.coverCheckedTypes(checkedTypesOf(tc), keptCalls)
			}
			again := *fn
			kept = &nativeDriver{
				source:        &again,
				reference:     fn,
				functions:     keptCalls,
				externs:       externs,
				records:       records,
				adts:          adts,
				constants:     constants,
				tc:            tc,
				indexProofs:   indexProofs,
				tcFingerprint: tcFingerprint,
				programKey:    keptShared.programKey,
				shared:        keptShared,
				symbols:       symbols,
				declarations:  declarations,
				cacheDir:      cacheDir,
				cacheFresh:    cacheFresh,
				verdicts:      map[*asm.Function]asm.Verdict{},
			}
		}
		jobReport := &opt.Report{}
		jobSearch := *search
		jobSearch.Report = jobReport
		facts := nativegen.FunctionFacts(source, tc)
		// The as-written form's lane and facts are those of the declaration:
		// a realized function's were taken from its realization.
		keptLane, keptFacts := lane, facts
		if kept != nil && realization != nil {
			keptLane.UnrollFillsEligible = nativegen.CanUnrollFills(fn, tc, constants)
			keptLane.LoopRewrites = nativegen.AnalyzeLoopRewriteEligibility(fn, keptCalls, tc)
			if arch := comp.options.Target.AsmArch(); arch == asm.ArchArm64 || arch == asm.ArchRV64 {
				applyNativeOptIRCandidate(&keptLane, nativeOptIRCandidate(fn, optIRPlanner, tc, globals))
			}
			keptFacts = nativegen.FunctionFacts(fn, tc)
		}
		items = append(items, nativeBodyItem{name: fn.Name.Value, jobIndex: len(jobs)})
		jobs = append(jobs, nativeBodyJob{
			fn:          source,
			written:     fn,
			realization: realization,
			lane:        lane,
			facts:       facts,
			driver:      driver,
			kept:        kept,
			keptLane:    keptLane,
			keptFacts:   keptFacts,
			report:      jobReport,
			search:      jobSearch,
		})
	}
	// Phase 2 (parallel across independent functions): each worker owns its
	// driver, compileSession, and opt.Report, writing only to its own job
	// slot. Every shared AST/typechecker/map input is read-only.
	// Cap concurrency at 8 so concurrent BDD orders stay within bounded RSS
	// on high-core-count machines while saturating typical multi-function builds.
	workers := runtime.GOMAXPROCS(0)
	if workers > 8 {
		workers = 8
	}
	if workers > len(jobs) {
		workers = len(jobs)
	}
	timing := os.Getenv("OAK_NATIVE_TIMING") != ""
	dump := os.Getenv("OAK_NATIVE_DUMP") != ""
	if workers < 1 || dump {
		workers = 1
	}
	runJob := func(job *nativeBodyJob) {
		// Workers own these drivers. Leaving either in the job retains its
		// discarded assembly candidates and lowering caches until every
		// function in the package has finished.
		driver, kept := job.driver, job.kept
		job.driver, job.kept = nil, nil
		selected, err := job.search.Run(job.fn.Name.Value, opt.Identity(nativegen.PlainLane(job.lane)), job.facts, driver)
		job.verified, job.fromCache = driver.verifiedCount, driver.fromCacheCount
		if err == nil && kept != nil && selected.Verdict.Outcome != opt.Proven && selected.Verdict.Outcome != opt.Refused {
			// A body containing a realization (its own or a callee's) may
			// ship only with proof (docs/spec/90-backend.md §16 rule 3).
			// Judge the as-written lowering under its original call map and
			// keep that result, along with the reason for the fallback.
			weak := selected.Verdict
			job.keptWeak = &weak
			driver = kept
			selected, err = job.search.Run(job.fn.Name.Value, opt.Identity(nativegen.PlainLane(job.keptLane)), job.keptFacts, driver)
			job.verified += driver.verifiedCount
			job.fromCache += driver.fromCacheCount
		}
		if timing {
			job.allocations = driver.compileSession.ReallocationStats()
		}
		job.err = err
		if err == nil {
			job.candidate, job.validation = selected.Candidate, selected.Verdict
			body := job.candidate.Body.(*asm.Function)
			job.proof = driver.verdicts[body]
			if dump {
				job.assembly = driver.describe(body)
			}
		}
	}
	if workers == 1 {
		for idx := range jobs {
			runJob(&jobs[idx])
		}
	} else {
		var next atomic.Int64
		var wg sync.WaitGroup
		var crash ice.Relay
		for w := 0; w < workers; w++ {
			wg.Add(1)
			go func() {
				defer wg.Done()
				defer crash.Catch(nil)
				for {
					idx := int(next.Add(1) - 1)
					if idx >= len(jobs) {
						return
					}
					runJob(&jobs[idx])
				}
			}()
		}
		wg.Wait()
		crash.Rethrow()
	}
	// Phase 3 (sequential, in exact declaration order): merge remarks,
	// diagnostics, AST flags, verdicts, and lowered functions deterministically.
	//
	// The lines of one function stand together. Where the function shares
	// its spelling with another of the build they say its internal name
	// beside the spelling (tellUnitApart), once they are all made: when
	// the next function starts, and after the last.
	printed := printedNames(sortedFunctionNames(asWritten))
	lineOf, since := "", 0
	finishLines := func() {
		if lineOf != "" {
			tellUnitApart(diagnostics[since:], lineOf, printed)
		}
	}
	for _, item := range items {
		finishLines()
		lineOf, since = item.name, len(diagnostics)
		if item.jobIndex < 0 {
			line := leftToC(item.name, item.fallbackReason)
			if item.unselected {
				nameBesideSpelling(line, item.name)
			}
			diagnostics = append(diagnostics, line)
			result.Fallbacks[item.name] = item.fallbackReason
			delete(result.BoundsElisionsAccounted, item.name)
			continue
		}
		job := &jobs[item.jobIndex]
		fn := job.written
		realization := job.realization
		report.Remarks = append(report.Remarks, job.report.Remarks...)
		verified += job.verified
		fromCache += job.fromCache
		if realization != nil && job.keptWeak == nil {
			diagnostics = append(diagnostics, diagnostic.NewInformation(lsp.Range{}, "native", describeRealization(fn.Name.Value, realization)))
		}
		if job.keptWeak != nil && realization != nil {
			diagnostics = append(diagnostics, diagnostic.NewInformation(lsp.Range{}, "native", fmt.Sprintf("native backend: %s is lowered as written (lowered from its realization %s it was judged %s: %s)", fn.Name.Value, realization.spelling, job.keptWeak.Outcome, job.keptWeak.Message)))
		} else if job.keptWeak != nil {
			diagnostics = append(diagnostics, diagnostic.NewInformation(lsp.Range{}, "native", fmt.Sprintf("native backend: %s keeps its calls (with its callees' instructions in place it was judged %s: %s)", fn.Name.Value, job.keptWeak.Outcome, job.keptWeak.Message)))
		}
		if stats := job.allocations; timing && stats.Requests > 0 {
			fmt.Fprintf(os.Stderr, "timing: %s allocation reuse: %d/%d hits, %d entries, %d retained payload bytes\n",
				fn.Name.Value, stats.Hits, stats.Requests, stats.Entries, stats.PayloadBytes)
		}
		if job.err != nil {
			if _, outside := job.err.(nativegen.Unsupported); outside {
				diagnostics = append(diagnostics, leftToC(fn.Name.Value, job.err.Error()))
				result.Fallbacks[fn.Name.Value] = job.err.Error()
				delete(result.BoundsElisionsAccounted, fn.Name.Value)
				continue
			}
			diagnostics = append(diagnostics, diagnostic.NewDiagnostic(lsp.Range{}, "native", fmt.Sprintf("native backend: %s: %v", fn.Name.Value, job.err)))
			continue
		}
		asmFn := job.candidate.Body.(*asm.Function)
		chosen := job.candidate.Config.(nativegen.Lane)
		if dump {
			// A debugging aid: the lowered assembly of every function, as the
			// checker sees it.
			fmt.Fprint(os.Stderr, job.assembly)
		}
		if job.validation.Outcome == opt.Refused {
			for _, finding := range job.validation.Findings {
				diagnostics = append(diagnostics, diagnostic.NewDiagnostic(lsp.Range{}, "native", fmt.Sprintf("native backend: the checker refuses the lowering of %s: %s", fn.Name.Value, finding)))
			}
			continue
		}
		// A unit the verifier declined because it could not type the body
		// is left to the C backend: the lane lowered it at types nothing
		// checked (asm.UntypedBody).
		if reason, untyped := asm.UntypedBody(job.proof); untyped {
			because := "the verifier does not type its body: " + reason
			diagnostics = append(diagnostics, leftToC(fn.Name.Value, because))
			result.Fallbacks[fn.Name.Value] = because
			delete(result.BoundsElisionsAccounted, fn.Name.Value)
			continue
		}
		for _, reason := range setAsideReasons(job.report, fn.Name.Value, job.candidate) {
			diagnostics = append(diagnostics, diagnostic.NewInformation(lsp.Range{}, "native", "native backend: "+reason))
		}
		// Layer A's rewrites and their obligations (nativegen/rewrite.go,
		// docs/spec/94-assembler.md §9.ag), reported per body.
		if sites := nativegen.RewriteSites(asmFn); len(sites) > 0 {
			diagnostics = append(diagnostics, diagnostic.NewInformation(lsp.Range{}, "native", fmt.Sprintf("native backend: %s: layer A — %s", fn.Name.Value, describeRewrites(sites))))
		}
		if elided := nativegen.ElidedGuards(asmFn); elided > 0 {
			if kept := nativegen.GuardLinesKept(chosen); len(kept) > 0 {
				diagnostics = append(diagnostics, diagnostic.NewInformation(lsp.Range{}, "native", fmt.Sprintf("native backend: %s: %d element guard(s) elided under the checker's own facts, the guards of line(s) %s kept (the checker did not admit their elided form)", fn.Name.Value, elided, joinLines(kept))))
			} else {
				diagnostics = append(diagnostics, diagnostic.NewInformation(lsp.Range{}, "native", fmt.Sprintf("native backend: %s: %d element guard(s) elided under the checker's own facts", fn.Name.Value, elided)))
			}
		}
		verdict := job.proof
		// A body compared against a callee's realization rests on the rules
		// the realization was proved under, whether or not one fired in
		// its own comparison.
		if job.keptWeak == nil {
			verdict = verdict.WithRules(realizedRules(fn, functions, realizations))
		}
		for _, name := range verdict.Rules {
			if rule, known := asm.RuleNamed(name); known && verdict.Kind == asm.VerdictProven {
				report.Analysis(fn.Name.Value, "verify", fmt.Sprintf("proven using spelling rule %s (%s)", rule.Name, rule.Theorem))
			}
		}
		if changed := nativegen.OptIRLowered(asmFn); changed > 0 && verdict.Kind == asm.VerdictProven {
			diagnostics = append(diagnostics, diagnostic.NewInformation(lsp.Range{}, "native", fmt.Sprintf("native backend: %s: optimized OptIR selected (%d generic SSA change(s), proven)", fn.Name.Value, changed)))
		}
		if kept := nativegen.VectorHomes(asmFn); kept > 0 && verdict.Kind == asm.VerdictProven {
			diagnostics = append(diagnostics, diagnostic.NewInformation(lsp.Range{}, "native", fmt.Sprintf("native backend: %s: %d vector local(s) kept in registers across calls", fn.Name.Value, kept)))
		} else if homed := nativegen.LeafVectorHomes(asmFn); homed > 0 && verdict.Kind == asm.VerdictProven {
			diagnostics = append(diagnostics, diagnostic.NewInformation(lsp.Range{}, "native", fmt.Sprintf("native backend: %s: %d leaf vector value(s) kept in caller-saved registers", fn.Name.Value, homed)))
		}
		if promoted := nativegen.PromotedSlots(asmFn); promoted > 0 && verdict.Kind == asm.VerdictProven {
			diagnostics = append(diagnostics, diagnostic.NewInformation(lsp.Range{}, "native", fmt.Sprintf("native backend: %s: %d frame slot(s) promoted to registers", fn.Name.Value, promoted)))
		}
		if reduced := nativegen.Reduced(asmFn); reduced > 0 && verdict.Kind == asm.VerdictProven {
			diagnostics = append(diagnostics, diagnostic.NewInformation(lsp.Range{}, "native", fmt.Sprintf("native backend: %s: %d constant operation(s) strength-reduced, proven", fn.Name.Value, reduced)))
		}
		if rotated := nativegen.Rotated(asmFn); rotated > 0 {
			// Rotations spelled with shifts lowered to `ror`
			// (docs/spec/94-assembler.md §9 "Rotates").
			diagnostics = append(diagnostics, diagnostic.NewInformation(lsp.Range{}, "native", fmt.Sprintf("native backend: %s: %d rotation(s) lowered to ror", fn.Name.Value, rotated)))
		}
		if rotated := nativegen.RotatedLoops(asmFn); rotated > 0 && verdict.Kind == asm.VerdictProven {
			diagnostics = append(diagnostics, diagnostic.NewInformation(lsp.Range{}, "native", fmt.Sprintf("native backend: %s: %d loop(s) bottom-tested, proven", fn.Name.Value, rotated)))
		}
		if verdict.Kind == asm.VerdictMismatch {
			diagnostics = append(diagnostics, diagnostic.NewDiagnostic(lsp.Range{}, "native", "native backend: "+verdict.Message))
			continue
		}
		diagnostics = append(diagnostics, diagnostic.NewInformation(lsp.Range{}, "native", "native backend: "+verdict.Message))
		result.Verdicts[fn.Name.Value] = verdict
		result.BoundsElisionsAccounted[fn.Name.Value] = asmFn.BoundsElisionsAccounted
		fn.NativeBacked = true
		fn.AsmArch = asmFn.Arch // the C emitter guards the Oak body by the lane's negation
		if realization != nil {
			// The callee map holds the realization's copy of the declaration.
			realization.function.NativeBacked, realization.function.AsmArch = true, asmFn.Arch
		}
		for name := range asmFn.Globals {
			// The C emitter gives the global external linkage under the
			// label the native code names (codegen/globals.go).
			globalDecls[name].NativeAddressed = true
		}
		lowered = append(lowered, asmFn)
	}
	finishLines()
	// A native function calls a vector-contract callee at its native entry,
	// so the callee must be native too; a caller whose callee stayed on the
	// C backend is demoted, and demotion cascades to a fixpoint.
	for changed := true; changed; {
		changed = false
		kept := lowered[:0]
		for _, asmFn := range lowered {
			fn := asmFn.Signature
			demoted := false
			for _, callee := range nativegen.VectorCallees(fn, functions) {
				if target := functions[callee]; target != nil && !target.NativeBacked {
					diagnostics = append(diagnostics, leftToC(fn.Name.Value, fmt.Sprintf("it passes vectors to %s, which the C backend realizes", callee)))
					tellUnitApart(diagnostics[len(diagnostics)-1:], fn.Name.Value, printed)
					result.Fallbacks[fn.Name.Value] = fmt.Sprintf("it passes vectors to %s, which the C backend realizes", callee)
					delete(result.Verdicts, fn.Name.Value)
					delete(result.BoundsElisionsAccounted, fn.Name.Value)
					demoted = true
					break
				}
			}
			if demoted {
				fn.NativeBacked = false
				fn.AsmArch = ""
				changed = true
				continue
			}
			kept = append(kept, asmFn)
		}
		lowered = kept
	}
	// The elision obligations follow the same selected bodies as the
	// verdicts: a demoted body is the C backend's, and an elided guard
	// without an obligation is a verified-profile refusal.
	for _, asmFn := range lowered {
		name := asmFn.Name
		if asmFn.Signature != nil {
			name = asmFn.Signature.Name.Value
		}
		if elided := nativegen.ElidedGuards(asmFn); elided > 0 {
			result.ElidedGuards[name] = elided
			result.ElidedBounds[name] = nativegen.ElidedBounds(asmFn)
		} else if claims := nativegen.ElidedBounds(asmFn); len(claims) > 0 {
			result.ElidedBounds[name] = claims
		}
	}
	if len(result.Verdicts) > 0 {
		diagnostics = append(diagnostics, diagnostic.NewInformation(lsp.Range{}, "native", "native backend: "+verdictTotals(result.Verdicts)))
	}
	if searched > 0 {
		diagnostics = append(diagnostics, diagnostic.NewInformation(lsp.Range{}, "native", fmt.Sprintf("native backend: realization search: %d of %d verdicts from the verdict cache, %d function(s) realized", searchedFromCache, searched, len(realizations))))
	}
	if verified > 0 {
		// The verdict cache's tally: how many of the verified bodies kept a
		// verdict from an earlier build under the same key.
		diagnostics = append(diagnostics, diagnostic.NewInformation(lsp.Range{}, "native", fmt.Sprintf("native backend: %d of %d verdicts from the verdict cache", fromCache, verified)))
	}
	// The call graph's reading of the verdicts: a trusted body whose reason
	// names a callee inherits the callee's verdict, so the callee whose own
	// reason names none is the fix that unlocks its callers; and the
	// functions no entry point reaches (nativegen/callgraph.go). Each line
	// lists functions, and names one that shares its spelling with another
	// of the build with its internal name beside the spelling (listLine).
	symbolNames := map[string]string{}
	for name, fn := range functions {
		symbolNames[nativegen.NativeSymbol(fn)] = name
	}
	for _, root := range nativegen.VerdictRoots(result.Verdicts, symbolNames) {
		diagnostics = append(diagnostics, listLine(fmt.Sprintf("native backend: call graph: %s keeps %d caller(s) trusted through its verdict (%s): %s", root.Name, len(root.Blocked), root.Reason, strings.Join(root.Blocked, ", ")), printed))
	}
	if len(result.Unreachable) > 0 {
		// An executable build's report: the count, not the names — under
		// a standard-library import they are most of the library.
		diagnostics = append(diagnostics, diagnostic.NewInformation(lsp.Range{}, "native", fmt.Sprintf("native backend: call graph: %d function(s) main does not reach were not lowered (the C backend keeps them; the Oak linker's image holds none)", len(result.Unreachable))))
	} else if unreachable := graph.Unreachable(); len(unreachable) > 0 {
		diagnostics = append(diagnostics, listLine(fmt.Sprintf("native backend: call graph: %d function(s) no entry point reaches after helper expansion: %s", len(unreachable), strings.Join(unreachable, ", ")), printed))
	}
	if comp.options.OptReport || os.Getenv("OAK_OPT_REPORT") != "" {
		fmt.Fprint(os.Stderr, printedReport(report, printed))
	}
	result.Report = report
	result.Functions, result.Data, result.Diagnostics = lowered, data, diagnostics
	return result
}

// nativeOptIRCandidate projects and runs the exact artifact-DAG middle end
// used by Compilation.OptIR. Unsupported functions and any failed analysis
// simply have no candidate: the direct native lowering remains the identity.
// Only a CFG changed by SCCP/CFG cleanup, GVN/DCE, LICM, checked region DSE, or
// checked region-load forwarding is proposed, so the search never pays to
// validate an alternate spelling with no generic optimization in it.
type nativeOptIRPlan struct {
	cfg              *optir.CFG
	changes          int
	fingerprint      string
	metadata         *optir.RegionMemoryMetadata
	memorySSA        *optir.RegionMemorySSA
	memoryAuthority  *optir.CheckedMemoryAuthority
	memoryProjection *optir.CheckedMemoryProjection
	memoryCallCert   *optir.CheckedMemoryCallCertificate
	observability    optir.RegionMemoryObservability
	bindings         map[optir.RegionID]nativegen.OptIRRegionGlobal
}

func applyNativeOptIRCandidate(lane *nativegen.Lane, plan nativeOptIRPlan) {
	if lane == nil || plan.cfg == nil {
		return
	}
	lane.OptIR = plan.cfg
	lane.OptIRChanges = plan.changes
	lane.OptIRFingerprint = plan.fingerprint
	lane.OptIRMemory = plan.metadata
	lane.OptIRMemorySSA = plan.memorySSA
	lane.OptIRMemoryAuthority = plan.memoryAuthority
	lane.OptIRMemoryProjection = plan.memoryProjection
	lane.OptIRMemoryCallCertificate = plan.memoryCallCert
	lane.OptIRMemoryObservability = plan.observability
	lane.OptIRRegionGlobals = plan.bindings
}

func nativeOptIRCandidate(function *ast.FunctionStatement, planner *optIRCallEffectPlanner, tc *typechecker.TypeChecker, globals map[string]asm.Global) nativeOptIRPlan {
	if planner == nil {
		return nativeOptIRPlan{}
	}
	checked, err := planner.lowerRoot(function)
	if err != nil {
		return nativeOptIRPlan{}
	}
	authority, memoryAuthority, cfg := checked.facts, checked.memory, checked.cfg
	if err := optir.VerifyCFGCheckedFacts(cfg, authority); err != nil {
		return nativeOptIRPlan{}
	}
	analyses, err := runOptIRAnalysisGraphWithMemory(cfg, memoryAuthority)
	if err != nil {
		return nativeOptIRPlan{}
	}
	if err := verifyOptIRAnalysisFacts(authority, analyses); err != nil {
		return nativeOptIRPlan{}
	}
	changes := analyses.sccpSimplification.Changes() + analyses.simplification.Changes() + analyses.loopMotion.HoistedOperations
	optimized := analyses.loopInvariant
	if analyses.hasMemory {
		changes += len(analyses.deadStoreElimination.Removed)
		changes += analyses.regionLoadForwarding.Changes()
		changes += analyses.memoryCleanup.Changes()
		optimized = analyses.memoryCleanup.CFG
	}
	if changes == 0 {
		return nativeOptIRPlan{}
	}
	if !analyses.hasMemory {
		fingerprint, err := optir.FingerprintCFG(optimized)
		if err != nil {
			return nativeOptIRPlan{}
		}
		return nativeOptIRPlan{cfg: &optimized, changes: changes, fingerprint: fingerprint}
	}
	if err := optir.VerifyDeadStoreElimination(
		analyses.loopInvariant,
		analyses.memoryProjection.Metadata,
		analyses.memorySSA,
		analyses.memoryProjection.Observability,
		analyses.memoryLiveness,
		analyses.deadStores,
		analyses.deadStoreMetadata,
		analyses.deadStoreElimination,
	); err != nil {
		return nativeOptIRPlan{}
	}
	if !reflect.DeepEqual(analyses.postDSEProjection.Metadata, analyses.deadStoreMetadata) ||
		!reflect.DeepEqual(analyses.postDSEProjection.Observability, analyses.memoryProjection.Observability) {
		return nativeOptIRPlan{}
	}
	if err := optir.VerifyCheckedMemoryProjection(analyses.deadStores, memoryAuthority, analyses.postDSEProjection); err != nil {
		return nativeOptIRPlan{}
	}
	if err := optir.VerifyRegionLoadForwarding(
		analyses.deadStores,
		analyses.postDSEProjection.Metadata,
		analyses.postDSEMemorySSA,
		analyses.regionLoads,
		analyses.regionLoadMetadata,
		analyses.regionLoadForwarding,
	); err != nil {
		return nativeOptIRPlan{}
	}
	if err := verifyOptIRMemoryCleanup(analyses.regionLoads, memoryAuthority, analyses.memoryCleanup); err != nil {
		return nativeOptIRPlan{}
	}
	projection, err := optir.ProjectCheckedMemory(optimized, memoryAuthority)
	if err != nil || !reflect.DeepEqual(projection, analyses.memoryCleanup.Projection) {
		return nativeOptIRPlan{}
	}
	if err := optir.VerifyCheckedMemoryProjection(optimized, memoryAuthority, projection); err != nil {
		return nativeOptIRPlan{}
	}
	memorySSA, err := optir.AnalyzeRegionMemorySSA(optimized, projection.Metadata)
	if err != nil {
		return nativeOptIRPlan{}
	}
	if err := optir.VerifyRegionMemorySSA(optimized, projection.Metadata, memorySSA); err != nil {
		return nativeOptIRPlan{}
	}
	if !reflect.DeepEqual(memorySSA, analyses.memoryCleanup.MemorySSA) {
		return nativeOptIRPlan{}
	}
	// SCCP can remove every memory-bearing path. The replay above authenticates
	// that removal; the surviving scalar/call CFG uses the ordinary selector.
	if len(projection.Metadata.Regions) == 0 {
		fingerprint, err := optir.FingerprintCFG(optimized)
		if err != nil {
			return nativeOptIRPlan{}
		}
		return nativeOptIRPlan{cfg: &optimized, changes: changes, fingerprint: fingerprint}
	}
	var certificate *optir.CheckedMemoryCallCertificate
	activeCalls, err := activeOptIRMemoryCalls(optimized, memoryAuthority)
	if err != nil {
		return nativeOptIRPlan{}
	}
	var fingerprint string
	if len(activeCalls) == 0 {
		fingerprint, err = optir.FingerprintRegionMemoryInput(optimized, projection.Metadata, projection.Observability)
	} else {
		checkedCertificate, certificateErr := planner.memoryCallCertificate(function.Name.Value, optimized, memoryAuthority)
		if certificateErr != nil {
			return nativeOptIRPlan{}
		}
		fingerprint, err = optir.FingerprintCertifiedRegionMemoryInput(
			optimized, projection.Metadata, projection.Observability,
			function.Name.Value, memoryAuthority, checkedCertificate,
		)
		certificate = &checkedCertificate
	}
	if err != nil {
		return nativeOptIRPlan{}
	}
	bindings, ok := nativeOptIRRegionBindings(projection.Metadata, tc, globals)
	if !ok {
		return nativeOptIRPlan{}
	}
	metadata := projection.Metadata
	return nativeOptIRPlan{
		cfg: &optimized, changes: changes, fingerprint: fingerprint,
		metadata: &metadata, memorySSA: &memorySSA, memoryAuthority: &memoryAuthority, memoryProjection: &projection,
		memoryCallCert: certificate, observability: projection.Observability, bindings: bindings,
	}
}

func nativeOptIRRegionBindings(metadata optir.RegionMemoryMetadata, tc *typechecker.TypeChecker, globals map[string]asm.Global) (map[optir.RegionID]nativegen.OptIRRegionGlobal, bool) {
	if tc == nil {
		return nil, false
	}
	regions := tc.ScalarGlobalRegions()
	bindings := make(map[optir.RegionID]nativegen.OptIRRegionGlobal, len(metadata.Regions))
	for _, regionID := range metadata.Regions {
		region, exists := regions[string(regionID)]
		if !exists {
			return nil, false
		}
		global, exists := globals[region.Name]
		if !exists || global.Type != region.Type {
			return nil, false
		}
		bindings[regionID] = nativegen.OptIRRegionGlobal{Symbol: region.Name, Global: global}
	}
	return bindings, true
}

// nativeLowering is what the native backend made of a program: the
// lowered functions and their constant tables, each lowered body's
// verdict by Oak name, each body left to the C backend with the reason,
// and the diagnostics that say the same in prose.
type nativeLowering struct {
	Functions []*asm.Function
	Data      []asm.DataSymbol
	Verdicts  map[string]asm.Verdict
	Fallbacks map[string]string
	// ElidedBounds holds, by Oak function name, one proof obligation per
	// elided element bounds check; ElidedGuards is the independent count
	// of elisions the verified profile reconciles against
	// (docs/spec/94-assembler.md §9 "Check elision").
	ElidedBounds map[string][]asm.ElidedBoundsClaim
	ElidedGuards map[string]int
	// BoundsElisionsAccounted records, for every selected native lowering,
	// whether it accounted for the bounds checks it may have elided. The
	// verified profile requires true for every native body.
	BoundsElisionsAccounted map[string]bool
	// Unreachable names the bodies an executable build left unlowered
	// because its entry point does not reach them (Options.EntryReachable).
	Unreachable map[string]bool
	Diagnostics []*diagnostic.Diagnostic
	// Report is the optimization report: what the candidate search tried,
	// kept, and set aside for each body, with the facts that licensed it.
	Report *opt.Report
}

// nativeGlobalArrays collects the program's constant tables: top-level
// arrays of fixed-width integers or floats with literal initializers that no
// statement writes — no assignment, no element assignment, no mutable
// borrow (`span(&t)`, `&t` outside `view`). A native body reads one through
// its data symbol (nativegen.GlobalArray), and the object carries the bytes
// in its read-only data section (docs/spec/94-assembler.md §9, constant
// tables). The C backend keeps its own `static const` copy for the bodies
// it realizes; the two never alias, both being constant.
//
// A zero table that is not laid out (nativeTableShapes) is in the map
// without a symbol and without bytes: nothing is allocated for it, the
// object does not carry it, and a body that names it is left to the C
// backend.
func nativeGlobalArrays(root *ast.Program) (map[string]nativegen.GlobalArray, []asm.DataSymbol) {
	if root == nil {
		return nil, nil
	}
	// The shapes first: which tables are laid out is decided before a
	// byte of any of them is made.
	tables, declarations := nativeTableShapes(root)
	var data []asm.DataSymbol
	for _, decl := range declarations {
		if !tables[decl.Name.Value].LaidOut() {
			continue
		}
		table, bytes, ok := nativegen.GlobalArrayOf(decl)
		if !ok {
			// An element the table cannot hold: not a table at all.
			delete(tables, decl.Name.Value)
			continue
		}
		tables[decl.Name.Value] = table
		data = append(data, asm.DataSymbol{Name: table.Symbol, Bytes: bytes, Align: table.ElemSize()})
	}
	return tables, data
}

// nativeTableShapes reads the program's constant tables without building
// them: each table's shape (nativegen.TableShape) and the declarations in
// their order. A table whose elements are written out is laid out. The
// zero tables, the ones with no initializer, are laid out in the order
// they are declared while their bytes together stay within
// nativegen.MaxTableBytes; one that would pass the bound, by itself or
// with the ones before it, has no symbol (docs/spec/94-assembler.md §9,
// "Bounds on what is laid out").
func nativeTableShapes(root *ast.Program) (map[string]nativegen.GlobalArray, []*ast.VariableDeclaration) {
	mutated := mutatedTables(root)
	tables := map[string]nativegen.GlobalArray{}
	var declarations []*ast.VariableDeclaration
	zeros := int64(0) // the bytes of the zero tables laid out so far
	// The names of the program's functions: a table's data symbol is
	// `data_<name>`, and a function may be spelled that way.
	functions := map[string]bool{}
	for _, name := range functionsOf(root) {
		functions[name] = true
	}
	for _, stmt := range root.Statements {
		decl, isDecl := stmt.(*ast.VariableDeclaration)
		if !isDecl || decl.Name == nil || decl.Section != "" || mutated[decl.Name.Value] {
			continue
		}
		shape, isTable := nativegen.TableShape(decl)
		if !isTable {
			continue
		}
		if functions[nativegen.TableSymbol(decl.Name.Value)] {
			// The table `t` beside a function `data_t`: one symbol for
			// two objects, which a unit, the checker and the object
			// cannot tell apart. The array is no table of the lane, and
			// a body that names it is the C backend's, as for any global
			// the lane does not hold (docs/spec/94-assembler.md §9,
			// "A table named as a function is").
			continue
		}
		if shape.Zero && shape.LaidOut() {
			// Within the bound by itself, so the product is small.
			size := shape.Length * shape.ElemSize()
			if zeros+size > nativegen.MaxTableBytes {
				shape = shape.Declined()
			} else {
				zeros += size
			}
		}
		tables[decl.Name.Value] = shape
		declarations = append(declarations, decl)
	}
	return tables, declarations
}

// zeroTablePastBound says of a top-level declaration that it is a zero
// table the native lane does not lay out, and why: an array nothing writes
// that has no initializer, past nativegen.MaxTableBytes by itself or with
// the zero tables declared before it (nativeTableShapes;
// docs/spec/94-assembler.md §9, "Bounds on what is laid out").
func zeroTablePastBound(root *ast.Program, decl *ast.VariableDeclaration) (reason string, past bool) {
	if root == nil || decl == nil || decl.Name == nil {
		return "", false
	}
	tables, _ := nativeTableShapes(root)
	shape, isTable := tables[decl.Name.Value]
	if !isTable || shape.LaidOut() {
		return "", false
	}
	return fmt.Sprintf("%s bytes of zeros that nothing writes, and the native lane lays out at most %d bytes of zero tables (docs/spec/94-assembler.md §9)", shape.Bytes(), nativegen.MaxTableBytes), true
}

// tableNamedAsFunction says of a top-level declaration that it is a table
// the native lane does not lay out because a function of the program is
// spelled as the table's data symbol (nativeTableShapes;
// docs/spec/94-assembler.md §9, "Names the lane reads twice").
func tableNamedAsFunction(root *ast.Program, decl *ast.VariableDeclaration) (reason string, clash bool) {
	if root == nil || decl == nil || decl.Name == nil || decl.Section != "" {
		return "", false
	}
	if _, isTable := nativegen.TableShape(decl); !isTable {
		return "", false
	}
	symbol := nativegen.TableSymbol(decl.Name.Value)
	for _, name := range functionsOf(root) {
		if name == symbol {
			return fmt.Sprintf("a table whose data symbol %s is the name of a function of the program (docs/spec/94-assembler.md §9)", symbol), true
		}
	}
	return "", false
}

// mutatedTables names every top-level identifier some statement may write:
// the target of an assignment or element assignment, or the operand of a
// borrow `&x` that is not the argument of `view(...)` (a shared borrow).
func mutatedTables(program *ast.Program) map[string]bool {
	mutated := map[string]bool{}
	var walk func(v reflect.Value, shared bool)
	walk = func(v reflect.Value, shared bool) {
		switch v.Kind() {
		case reflect.Interface, reflect.Pointer:
			if v.IsNil() {
				return
			}
			switch node := v.Interface().(type) {
			case *ast.AssignmentStatement:
				if node.Name != nil {
					mutated[node.Name.Value] = true
				}
			case *ast.IndexAssignmentStatement:
				if root, ok := pathRoot(node.Target); ok {
					mutated[root] = true
				}
			case *ast.InvocationExpression:
				if fn, isIdent := node.Function.(*ast.Identifier); isIdent && fn.Value == "view" {
					for _, arg := range node.Arguments {
						walk(reflect.ValueOf(arg), true)
					}
					return
				}
			case *ast.PrefixExpression:
				if node.Operator == "&" && !shared {
					if root, ok := pathRoot(node.Right); ok {
						mutated[root] = true
					}
				}
			}
			walk(v.Elem(), false)
		case reflect.Struct:
			for i := 0; i < v.NumField(); i++ {
				if v.Type().Field(i).IsExported() && !ast.MapRepeatsOrder(v, i) {
					walk(v.Field(i), false)
				}
			}
		case reflect.Slice, reflect.Array:
			for i := 0; i < v.Len(); i++ {
				walk(v.Index(i), false)
			}
		case reflect.Map:
			for _, key := range v.MapKeys() {
				walk(v.MapIndex(key), false)
			}
		}
	}
	walk(reflect.ValueOf(program), false)
	return mutated
}

// pathRoot is the identifier a place expression roots at: `t`, `t[i]`,
// `t.f[i]`, `*t`.
func pathRoot(expr ast.Expression) (string, bool) {
	for {
		switch e := expr.(type) {
		case *ast.Identifier:
			return e.Value, true
		case *ast.IndexExpression:
			expr = e.Left
		case *ast.PrefixExpression:
			expr = e.Right
		default:
			return "", false
		}
	}
}

// specializeInstantiations adds every generic ADT instantiation the
// typechecker recorded (Option[u32], Result[u32, Overflow], Ring[u8, 4]) as
// a monomorphic declaration under its mangled name — the template's
// variants with the type parameters substituted (typechecker.SubstituteTypeAST,
// the one substitution authority) — so the native backend and the verifier
// see exactly the types the C backend emits for them.
func specializeInstantiations(tc *typechecker.TypeChecker, templates map[string]*ast.ADTType, records map[string]*ast.RecordLiteral, adts map[string]*ast.ADTType) {
	for _, specialized := range specializedInstantiationDeclarations(tc, templates) {
		mangled := specialized.Name.Value
		if literal, isRecord := recordShape(specialized); isRecord {
			records[mangled] = literal
		} else {
			adts[mangled] = specialized
		}
	}
}

// argumentExpressionOf spells an instantiation argument atom as a type
// expression: an integer constant, an array, view, span or function type
// (typechecker/structural_atoms.go), or a type name.
func argumentExpressionOf(atom string) ast.Expression {
	return typechecker.ArgumentAtomSyntax(atom)
}

// constantScalarTypes are the declared types of the globals the native
// backend folds: the C backend's scalar constant set less the floats (a
// float constant is not yet materialized natively).
var constantScalarTypes = map[string]bool{
	"u8": true, "u16": true, "u32": true, "u64": true, "i8": true, "i16": true, "i32": true, "i64": true,
	"Bool": true, "byte": true,
}

// constantGlobals folds the program's constant globals to their values
// under the C backend's own rule (docs/spec/90-backend.md §8a,
// codegen.ConstantScalarGlobals: a typed scalar top-level binding with a
// constant initializer that no statement assigns, index-assigns, borrows,
// or addresses, outside any placed section; a target constant's `c.const`
// is no constant initializer, since only the C compiler knows its value
// per target). The initializers fold through the
// interpreter in declaration order — the semantics the C backend's own
// file-scope fold uses, so both realizations agree on every value — and
// every constant-initialized global, mutated or not, is bound for the
// initializers after it, as the C backend binds them. A global whose
// initializer does not fold is left out, and a function reading it stays
// with the C backend.
// addressableGlobals lists the mutable top-level scalars a native body
// may address (docs/spec/94-assembler.md §9, the OS pilot's N3): a typed
// scalar binding some statement writes (the constant ones are folded
// instead), neither measured nor a target constant.
func addressableGlobals(root *ast.Program, tc *typechecker.TypeChecker, constants map[string]asm.Constant, records map[string]*ast.RecordLiteral) (map[string]asm.Global, map[string]*ast.VariableDeclaration, map[string]*ast.VariableDeclaration) {
	globals := map[string]asm.Global{}
	aggregates := map[string]*ast.VariableDeclaration{}
	decls := map[string]*ast.VariableDeclaration{}
	if root == nil {
		return globals, aggregates, decls
	}
	mutated := codegen.MutatedGlobals(root)
	targetConstants := map[string]bool{}
	if tc != nil {
		for _, constant := range tc.TargetConstants() {
			targetConstants[constant.Name] = true
		}
	}
	for _, stmt := range root.Statements {
		decl, isDecl := stmt.(*ast.VariableDeclaration)
		if !isDecl || decl.Name == nil || decl.Type == nil || decl.Measured != nil {
			continue
		}
		name := decl.Name.Value
		if _, isConst := constants[name]; isConst || targetConstants[name] {
			continue
		}
		// A top-level record, or a written array (an unwritten array is a
		// constant table, nativegen.Lane.Tables): an aggregate the body
		// addresses as a place (the OS pilot's N9).
		if typeName, isIdent := decl.Type.(*ast.Identifier); isIdent {
			if _, isRecord := records[typeName.Value]; isRecord {
				aggregates[name] = decl
				decls[name] = decl
				continue
			}
		} else if index, isIndex := decl.Type.(*ast.IndexExpression); isIndex && !index.Dot {
			if _, isLit := index.Index.(*ast.IntegerLiteral); isLit && mutated[name] {
				aggregates[name] = decl
				decls[name] = decl
			}
			continue
		}
		if !mutated[name] {
			continue
		}
		typeName, isIdent := decl.Type.(*ast.Identifier)
		if !isIdent {
			continue
		}
		global, ok := nativegen.GlobalStorage(typeName.Value)
		if !ok {
			continue
		}
		globals[name] = global
		decls[name] = decl
	}
	return globals, aggregates, decls
}

// ConstantGlobals is the program's folded scalar constants, by name: the
// package-level declarations the native backend reads as immediate values
// rather than cells. The prover uses the same set so a theorem naming a
// constant decides (docs/spec/125-verification.md).
func ConstantGlobals(root *ast.Program, tc *typechecker.TypeChecker) map[string]asm.Constant {
	return constantGlobals(root, tc)
}

// ProofConstantGlobals is ConstantGlobals for the prover: without the
// constants whose value was computed from which NaN an operation yielded
// (docs/spec/20-types.md section 11.3.3: the sign, quiet bit, and payload
// are the implementation's, and a constant the compiler folds may be
// another NaN than the running program's). `u64_bits_f64(0.0 / 0.0)` folds
// to this interpreter's pattern; a theorem is a claim about every
// conforming lane and may not read it as a value. The initializers are
// evaluated with NaNs tracked: one that observes an operation's NaN, or
// reads a global that did, is left out, and so is every later constant
// that names it. What the compiler folds for the program it emits is
// ConstantGlobals, unchanged.
func ProofConstantGlobals(root *ast.Program, tc *typechecker.TypeChecker) map[string]asm.Constant {
	return constantGlobalsUnder(root, tc, &object.NaNs{})
}

// ProofSpecializations is every generic type instantiation the checker
// recorded (Option[u32], Result[u32, Overflow], Pair[u8]) as a monomorphic
// declaration under its mangled name: the declarations the native backend
// and the verifier lower (specializedInstantiationDeclarations), handed to
// the theorem decider so a local, a callee's result, or a match scrutinee
// of an instantiated type is an aggregate of leaves like a declared one
// (docs/spec/30-adts-patterns.md section 1a).
func ProofSpecializations(root *ast.Program, tc *typechecker.TypeChecker) []*ast.ADTType {
	if root == nil || tc == nil {
		return nil
	}
	templates := map[string]*ast.ADTType{}
	for _, statement := range root.Statements {
		declaration, isADT := statement.(*ast.ADTType)
		if isADT && declaration.Name != nil && len(declaration.TypeParams) > 0 {
			templates[declaration.Name.Value] = declaration
		}
	}
	return specializedInstantiationDeclarations(tc, templates)
}

// proofTableElements bounds the constant tables the theorem decider reads
// by value: every read builds a value per element, and a read at a
// data-dependent index merges them all, so a larger table is left to the
// other rungs (the interpreter's enumeration), as every table was before
// the decider read tables. 4096 elements hold the lookup tables programs
// verify (a CRC or an S-box is 256).
const proofTableElements = 4096

// ProofConstantTables is the program's constant tables of fixed-width
// integers that some function or theorem reads (a top-level array with a
// literal initializer that no statement writes, nativeGlobalArrays's
// rule), each with its elements' width, signedness, and bit patterns, the
// bytes the native backend's read-only data holds: the theorem decider
// reads a lookup into one by value (docs/spec/125-verification.md section
// 3). A table no body names, or one past proofTableElements, is never
// built: `oak prove` on a package with a large zeroed buffer took
// gigabytes, and one of 2^60 bytes failed to allocate, though no theorem
// read it.
func ProofConstantTables(root *ast.Program) map[string]asm.ConstantTable {
	if root == nil {
		return nil
	}
	named := namesInFunctions(root)
	var mutated map[string]bool
	out := map[string]asm.ConstantTable{}
	for _, statement := range root.Statements {
		decl, isDecl := statement.(*ast.VariableDeclaration)
		if !isDecl || decl.Name == nil || decl.Section != "" || !named[decl.Name.Value] {
			continue
		}
		// The declared length, before anything is allocated for it.
		shape, isIndex := decl.Type.(*ast.IndexExpression)
		if !isIndex || shape.Dot {
			continue
		}
		length, isLiteral := shape.Index.(*ast.IntegerLiteral)
		if !isLiteral || length.Value <= 0 || length.Value > proofTableElements {
			continue
		}
		if mutated == nil {
			mutated = mutatedTables(root)
		}
		if mutated[decl.Name.Value] {
			continue
		}
		table, bytes, ok := nativegen.GlobalArrayOf(decl)
		if !ok {
			continue
		}
		var signed bool
		switch table.Elem {
		case "u8", "u16", "u32", "u64":
		case "i8", "i16", "i32", "i64":
			signed = true
		default:
			continue // a float or Bool table stays out
		}
		size := table.ElemSize()
		if int64(len(bytes)) != table.Length*size {
			continue
		}
		values := make([]uint64, table.Length)
		for i := range values {
			for b := int64(0); b < size; b++ {
				values[i] |= uint64(bytes[int64(i)*size+b]) << (8 * uint(b))
			}
		}
		out[decl.Name.Value] = asm.ConstantTable{Width: int(size * 8), Signed: signed, Values: values}
	}
	return out
}

// namesInFunctions is every identifier spelled in a function's or a
// theorem's body: the names a theorem, or a function it calls, can read.
func namesInFunctions(program *ast.Program) map[string]bool {
	names := map[string]bool{}
	var walk func(v reflect.Value)
	walk = func(v reflect.Value) {
		switch v.Kind() {
		case reflect.Interface, reflect.Pointer:
			if v.IsNil() {
				return
			}
			if ident, isIdent := v.Interface().(*ast.Identifier); isIdent {
				names[ident.Value] = true
				return
			}
			walk(v.Elem())
		case reflect.Struct:
			for i := 0; i < v.NumField(); i++ {
				if v.Type().Field(i).IsExported() && !ast.MapRepeatsOrder(v, i) {
					walk(v.Field(i))
				}
			}
		case reflect.Slice, reflect.Array:
			for i := 0; i < v.Len(); i++ {
				walk(v.Index(i))
			}
		case reflect.Map:
			for _, key := range v.MapKeys() {
				walk(v.MapIndex(key))
			}
		}
	}
	for _, statement := range program.Statements {
		if fn, isFn := statement.(*ast.FunctionStatement); isFn && fn.Body != nil {
			walk(reflect.ValueOf(fn.Body))
		}
	}
	return names
}

func constantGlobals(root *ast.Program, tc *typechecker.TypeChecker) map[string]asm.Constant {
	return constantGlobalsUnder(root, tc, nil)
}

func constantGlobalsUnder(root *ast.Program, tc *typechecker.TypeChecker, nans *object.NaNs) map[string]asm.Constant {
	out := map[string]asm.Constant{}
	if root == nil || tc == nil {
		return out
	}
	eligible := codegen.ConstantScalarGlobals(root)
	visitFoldedGlobalsUnder(root, tc, nans, func(decl *ast.VariableDeclaration, value object.Object) {
		if c, ok := foldedScalarGlobal(eligible, decl, value); ok {
			out[decl.Name.Value] = c
		}
	})
	return out
}

// visitFoldedGlobals evaluates static initializers in declaration order at
// their checked widths. Each consumer selects the storage it can represent.
func visitFoldedGlobals(root *ast.Program, tc *typechecker.TypeChecker, visit func(*ast.VariableDeclaration, object.Object)) {
	visitFoldedGlobalsUnder(root, tc, nil, visit)
}

// visitFoldedGlobalsUnder is visitFoldedGlobals, and with a record the
// initializers are evaluated with NaNs tracked: a global whose
// initializer observed which NaN an operation yielded, or read such a
// global, is bound for the initializers after it and marked derived, but
// is neither visited nor a constant a later initializer may name.
func visitFoldedGlobalsUnder(root *ast.Program, tc *typechecker.TypeChecker, nans *object.NaNs, visit func(*ast.VariableDeclaration, object.Object)) {
	env := evaluator.NewConstantEnvironment(root, tc)
	if nans != nil {
		env.TrackDerivedGlobals()
		env.SetEvaluation(object.Evaluation{NaNs: nans})
	}
	folded := map[string]bool{}
	for _, stmt := range root.Statements {
		decl, isDecl := stmt.(*ast.VariableDeclaration)
		if !isDecl || decl.Name == nil || decl.Type == nil || decl.Value == nil {
			continue
		}
		if !typechecker.IsConstantInitializerIn(decl.Value, folded) {
			continue
		}
		var result object.Object
		if nans == nil {
			result = evaluator.Eval(decl, env)
		} else {
			before := nans.Observed()
			result, _ = evaluator.GuardSomeNaN(nans, func() object.Object { return evaluator.Eval(decl, env) })
			if nans.Observed() != before {
				env.MarkDerivedGlobal(decl.Name.Value)
				continue
			}
		}
		if result == nil {
			continue
		} else if _, isErr := result.(*object.Error); isErr {
			continue
		}
		folded[decl.Name.Value] = true
		if value, bound := env.Get(decl.Name.Value); bound {
			visit(decl, value)
		}
	}
}

func foldedScalarGlobal(eligible map[string]*ast.VariableDeclaration, decl *ast.VariableDeclaration, value object.Object) (asm.Constant, bool) {
	typeName, named := decl.Type.(*ast.Identifier)
	if !named || eligible[decl.Name.Value] != decl || !constantScalarTypes[typeName.Value] {
		return asm.Constant{}, false
	}
	return scalarConstantValue(typeName.Value, value)
}

func scalarConstantValue(typeName string, value object.Object) (asm.Constant, bool) {
	switch v := value.(type) {
	case *object.Integer:
		return asm.Constant{Type: typeName, Value: uint64(v.Value)}, true
	case *object.Boolean:
		bit := uint64(0)
		if v.Value {
			bit = 1
		}
		return asm.Constant{Type: typeName, Value: bit}, true
	}
	return asm.Constant{}, false
}

// joinLines spells the kept lines for the diagnostic.
func joinLines(lines []int) string {
	parts := make([]string, len(lines))
	for i, line := range lines {
		parts[i] = strconv.Itoa(line)
	}
	return strings.Join(parts, ", ")
}

// verifiedBody is the Oak body the verifier judges a lowering against: the
// body the lowering realized when it rewrote the source's (a verified
// rewrite, asm.Function.Body), else the source's.
func verifiedBody(asmFn *asm.Function, source *ast.FunctionStatement) ast.Expression {
	if asmFn.Body != nil {
		return asmFn.Body
	}
	return source.Body
}

// describeRewrites summarizes a body's layer-A rewrite sites by rewrite
// and obligation: decided per site, law-backed, or left as written.
func describeRewrites(sites []nativegen.RewriteSite) string {
	type tally struct {
		decided, law, left int
		lawName            string
	}
	var order []string
	tallies := map[string]*tally{}
	for _, s := range sites {
		t, seen := tallies[s.Rewrite]
		if !seen {
			t = &tally{}
			tallies[s.Rewrite] = t
			order = append(order, s.Rewrite)
		}
		switch {
		case s.Decided:
			t.decided++
		case s.Law != "":
			t.law++
			t.lawName = s.Law
		default:
			t.left++
		}
	}
	var parts []string
	for _, name := range order {
		t := tallies[name]
		var kinds []string
		if t.decided > 0 {
			kinds = append(kinds, fmt.Sprintf("×%d decided at the bit level", t.decided))
		}
		if t.law > 0 {
			kinds = append(kinds, fmt.Sprintf("×%d under %s", t.law, t.lawName))
		}
		if t.left > 0 {
			kinds = append(kinds, fmt.Sprintf("×%d left as written", t.left))
		}
		parts = append(parts, name+" "+strings.Join(kinds, ", "))
	}
	return strings.Join(parts, "; ")
}

// nativeBodySelection reads OAK_NATIVE_ONLY, a debugging switch: the
// functions it names are lowered natively and the rest stay with the C
// backend. An empty value selects every function, and the result is nil.
//
// A list of names selects a function by either of the two names its unit
// has: the name the function is compiled under, which is the unit's own
// and the key of the lane's tables, or the name the program wrote, which is
// what the log prints (ast.SourceSpelling). The two differ for an instance
// of a generic function (`0spec_pick_u32`, `pick_u32`), for an instance of
// one a body declares (`0in0_pick_u32`) and for a function declared under
// a builtin's or a layout query's name (`0fn_offset_of`). A spelling that
// several units have, the instances of generic functions that two bodies
// declare under one name, selects each of them, and the internal name
// selects the one; the line for a function the switch left out says both
// (nameBesideSpelling). The assembly spelling of a dotted name is taken as
// it was (nativeUnitName).
//
// shard:I/N selects the functions whose name hashes to I of N, counted
// from zero, so that the shards partition a program and each function has
// one owner, the ones made during specialization included. The name that
// is hashed is the one the function is compiled under: the shard a
// function falls in does not change with how a message prints it.
func nativeBodySelection(raw string) (func(string) bool, error) {
	if raw == "" {
		return nil, nil
	}
	if shard, ok := strings.CutPrefix(raw, "shard:"); ok {
		part, total, _ := strings.Cut(shard, "/")
		index, indexErr := strconv.ParseUint(part, 10, 32)
		count, countErr := strconv.ParseUint(total, 10, 32)
		if indexErr != nil || countErr != nil || index >= count {
			return nil, fmt.Errorf("OAK_NATIVE_ONLY: expected shard:I/N with 0 <= I < N, got %q", raw)
		}
		return func(name string) bool {
			h := fnv.New32a()
			h.Write([]byte(name))
			return h.Sum32()%uint32(count) == uint32(index)
		}, nil
	}
	only := map[string]bool{}
	for _, name := range strings.Split(raw, ",") {
		if name = strings.TrimSpace(name); name != "" {
			only[name] = true
		}
	}
	return func(name string) bool {
		return only[name] || only[nativeUnitName(name)] || only[ast.SourceSpelling(name)]
	}, nil
}

// nativeUnitName spells a source function name as its native unit is
// spelled in the diagnostics: a module's dot becomes two underscores and
// an underscore in the name becomes `_u`.
func nativeUnitName(name string) string {
	module, local := "", name
	if k := strings.LastIndex(name, "."); k >= 0 {
		module, local = name[:k], name[k+1:]
	}
	local = strings.ReplaceAll(local, "_", "_u")
	if module == "" {
		return local
	}
	return module + "__" + local
}

// leftToC is the line of a function the native backend leaves to the C
// backend, with the reason: one construction for every such reason, so
// the lines read alike and the lane's log has one place that writes them.
func leftToC(name, reason string) *diagnostic.Diagnostic {
	return diagnostic.NewInformation(lsp.Range{}, "native", fmt.Sprintf("native backend: %s left to the C backend (%s)", name, reason))
}
