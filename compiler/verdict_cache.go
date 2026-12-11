package compiler

import (
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"reflect"
	"sort"
	"strconv"
	"strings"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/buildcache"
	"github.com/SCKelemen/oak/internal/childproc"
	"github.com/SCKelemen/oak/nativegen"
	"github.com/SCKelemen/oak/typechecker"
)

const (
	// 16: the trap-domain admission is two-way, and a proof decides its
	// atomic fences and ordering strength (asm/ordering.go). A proof stored
	// under the one-way rule decided nothing where the Oak body traps, and
	// one stored before the ordering decision did not decide it; neither
	// is read.
	//
	// 17: the verifier reads the checker's record of a natively lowered
	// body's types (asm.Function.CheckedTypes), and the key covers what it
	// reads of the record (checkedTypeSpelling). A verdict stored before
	// was reached on the declaration-derived reading alone, and a body it
	// left trusted may now be proven; none is read.
	//
	// 18: a loop body's trap-domain obligation is decided in one spelling
	// of each scope first, and what is decided past it is charged to a work
	// allowance that fails closed (asm/trap_spelling.go). A verdict stored
	// before may be evidence where the spelling now proves, or a proof
	// that the allowance now leaves undecided; none is read.
	//
	// 19: an unsigned order against zero is spelled as the zero test it
	// equals (asm.cmpTerm), which the branch the lowering selects for it
	// records. A verdict stored before may be evidence where the two
	// sides now meet; none is read.
	//
	// 20: a pattern binder that shadows a local is the binder inside its
	// arm only (asm.selectMatch). A verdict stored before judged machine
	// code against a body read with the payload left in the outer local;
	// none is read.
	//
	// 21: a fork over a register's zero test binds the register only
	// when its value is one bit wide (asm.bindZeroTest). A verdict stored
	// before may be evidence or a budget refusal where the paths now
	// read one term; none is read.
	//
	// 22: the verifier does not read an array of more elements than it
	// counts in 32 bits (asm.maxVerifiedArrayLength). A verdict stored
	// before may be a proof through the count read modulo 2^32; none is
	// read.
	//
	// 23: the span readers of one verification have an allowance, and the
	// trap walk outside loops is charged (asm.spanReadWorkLimit,
	// asm.trapWorkLimit). A verdict stored before may be a proof the
	// allowances now leave undecided; none is read.
	//
	// 26: the verifier reads a call as a library's only by the checker's
	// record (ast.CallLibrary). A verdict stored before may be a proof of
	// a method called through a binding read as the library's instruction;
	// none is read. (24 is taken by a branch that has not landed.)
	//
	// 27: the Oak side reads a vector load through a derived span at the
	// root span's elements, start + i (asm vectorLoad). A verdict stored
	// before read the derived span's own name at i, behind the root's
	// writes at the unshifted index; none is read.
	//
	// 28: the Oak side writes a vector store through a derived span to the
	// root span at start + i (asm simdStore). A verdict stored before
	// logged the write at i; none is read.
	//
	// 29: the Oak side lowers a float converted to an 8- or 16-bit
	// integer (asm floatConversionTrapping). A verdict stored before is
	// the trusted one for every such body; none is read.
	//
	// 30: the payloads of a union's variants at one place of a span's
	// element have one memory, named for the first (asm leafMemory). A
	// verdict stored before names a memory for each; none is read.
	//
	// 31: a variant an instance of an indexed sum type excludes is outside
	// the tag domain of a parameter (asm recordTagDomains). The mark is a
	// function of the key, and a verdict stored before judged the unit at
	// the excluded tag too; none is read.
	//
	// 32: a conditional inside the first arm of another with the same
	// second arm is built as one conditional (asm iteTerm), and a trap
	// path is read whole before it is split. No verdict of the library
	// moved, but a verdict's text names the forms the terms took; none
	// stored before is read.
	//
	// 33: a record handed on to a callee holds, where the payloads of a
	// union's variants share an offset, the leaf the tag selects (asm
	// leafBytes), and a range inside a leaf is read (asm recordBytes). A
	// verdict stored before is the trusted one for such a body; none is
	// read.
	//
	// 34: a conditional in value position has the type every arm widens
	// into (nativegen joinArmTypes), where it had its first arm's. The
	// lane's code for such a body changed and a verdict stored before is
	// of the code that cut the wider arm; none is read.
	//
	// 35: a construction of a refinement is read by the checker's mark
	// or its guard and never by its spelling (asm refinementCall), and a
	// refinement under any name the lane reads as a builtin leaves the
	// unit to its Oak body (asm NativePrimitiveRefinement). A verdict
	// stored before may be of a unit proven against a body read by the
	// spelling; none is read.
	//
	// 36: a value of a refinement is not laid out as a sum type of one
	// variant (nativegen adtLayoutOf, asm namedType): a function that
	// takes, holds, or returns one is left to the C backend. A verdict
	// stored before may be of a unit proven against that layout; none is
	// read.
	//
	// 37: an operator the checker left no record for has its typed
	// operand's type where the other operand is built from literals
	// alone (nativegen literalOnly), where it had its left operand's.
	// The lane's code for such a body changed; none stored before is
	// read.
	//
	// 38: a helper whose result is a builtin the lane does not place, or
	// one the checker types by its context, is not expanded in its
	// caller (nativegen aggregateHelper). The lane's code for such a
	// caller changed; none stored before is read.
	//
	// 39: a constant that is negative at a signed type narrower than its
	// register is not a comparison's immediate (nativegen
	// narrowNegative): it is compared extended, as the register holds a
	// value of the type. The lane's code for such a comparison changed;
	// none stored before is read.
	//
	// 40: a loop's witness runs, after the grid, the edges of each
	// integer parameter's type and the constants of the body (asm
	// loopWitnessEdgeInputs). A witnessed verdict stored before says
	// agreement on the grid alone; none is read.
	//
	// 41: the operand of a named conversion is lowered at the type the
	// name states (nativegen convert), where it was typed by the target.
	// The lane's code for an integer literal under a float target
	// changed; none stored before is read.
	//
	// 42: a function with a float or a vector result declares its first
	// integer register clobbered where a call writes it (nativegen).
	// Bodies the lane's check refused are units now; none stored before
	// is read.
	//
	// 43: a unit the verifier declines because it could not type its own
	// body is left to the C backend (asm UntypedBody). A trusted verdict
	// stored before for such a unit is of a body the lane no longer
	// keeps; none is read.
	//
	// 44: a builtin type's name is not read through a guard or a
	// declaration where a type is written (asm oakTypeOf, namedType;
	// nativegen layoutOf). A verdict stored before may be of a unit
	// proven against the declaration's layout; none is read.
	//
	// 45: a trap witness runs the input the refuted trap obligation
	// names and the edges of each integer parameter after the grid, so a
	// unit whose sides trap on different inputs off the grid is a
	// mismatch where it was witness-checked (docs/spec/94-assembler.md,
	// The inputs of a trap witness).
	//
	// 46: a loop witness also runs inputs that name a memory other than
	// the fixed one (every span the same contents, all zero, all ones, a
	// shared prefix), so a unit's line counts them and a body that
	// compares spans is refuted where it was witness-checked
	// (docs/spec/94-assembler.md, The contents of a witness's spans).
	// The summary of a call also reads the elements of a callee's float
	// span as floats, so a caller of a float comparison through a call is
	// proven where it was witness-checked.
	//
	// 47: a witness's edge inputs stand in each integer leaf of a record
	// parameter, and a trap witness of a body without a loop also runs
	// the inputs that name another memory (docs/spec/94-assembler.md,
	// The leaves of a record on a witness).
	//
	// 48: the lane names an instance by the checker's spelling of its
	// value argument, so a function that names a type at a value from
	// 2^63 to 2^64-1 is a unit of the lane where it was left to the C
	// backend (docs/spec/94-assembler.md, The name of an instance at a
	// wide value). Numbered past the three witness layers in the same
	// chains (45, 46, 47).
	//
	// 49: the unit verifier reads a refinement's construction (its
	// argument at the base's width, and a trap where the predicate
	// fails), and a trap witness gives the register bits above a narrow
	// argument a value, so a unit over a construction is proven or
	// refused where it was trusted, and a unit over a narrow argument
	// that traps where its Oak body yields is a mismatch where it was
	// witness-checked (docs/spec/94-assembler.md, A refinement's
	// construction in a unit). Numbered past the instance-name layer
	// in the same chains (48).
	verdictCacheNamespace     = "verdict-cache-49-unit-refinement-construction"
	verdictCacheFormatVersion = 5 // 5: bind key inside the JSON payload to prevent cross-key file renaming
)

type storedVerdict struct {
	Version int             `json:"version"`
	Key     string          `json:"key"`
	Kind    asm.VerdictKind `json:"kind"`
	Message string          `json:"message"`
	Callees []string        `json:"callees"`
	// Rules are the spelling rules the verdict used (asm.Verdict.Rules).
	Rules []string `json:"rules"`
	// SystemEffects are the system instructions a proof under the
	// system-effect model names (asm.Verdict.SystemEffects). Dropping them
	// would turn that proof into one without a trusted part, so every
	// entry states the list, empty or not.
	SystemEffects []string `json:"system_effects"`
}

// decodedVerdict uses pointers so a missing or null field cannot silently
// become the zero value. In particular, every cache entry must state its
// key and callee dependency list even when that list is empty.
type decodedVerdict struct {
	Version *int             `json:"version"`
	Key     *string          `json:"key"`
	Kind    *asm.VerdictKind `json:"kind"`
	Message *string          `json:"message"`
	Callees *[]string        `json:"callees"`
	Rules   *[]string        `json:"rules"`
	Effects *[]string        `json:"system_effects"`
}

// The verdict cache (docs/spec/94-assembler.md §9). A body's verdict is a
// function of what the verifier reads: the lowered assembly as the checker
// sees it, the Oak body, the bodies of the program functions the body can
// reach (the call summaries inline them), the program's type and global
// declarations, and the compiler itself. A build recomputes none of it
// when a verdict for the same key is on disk — an edit to one function
// re-verifies that function and its callers, not the program. The cache is
// the verdict/ directory of the proof-cache directory, beside the solver
// cache (docs/spec/115-tooling.md §3.2): under the cache root $OAKCACHE
// unless $OAKPROOFCACHE names another place, created for the current user
// alone. A verdict is read only from a directory and a file that the
// current user owns and that neither group nor others may write; anything
// else is passed over, reported once, and the body is verified.
// OAK_VERIFY_CACHE=0 turns the cache off, as do OAKCACHE=off and
// OAKPROOFCACHE=off.

// verdictCacheNotice is what a build does in place of a refused cache.
const verdictCacheNotice = "the bodies are verified"

// verdictCacheDir is the directory of cached verdicts, "" when the cache
// is off or its directory cannot be trusted.
func verdictCacheDir() string {
	if os.Getenv("OAK_VERIFY_CACHE") == "0" || os.Getenv("OAK_VERIFY_ONLY") != "" || os.Getenv("OAK_VERIFY_OFF") != "" {
		return ""
	}
	dir, err := buildcache.ProofCacheDir(buildcache.ProofVerdicts)
	if err != nil {
		if !errors.Is(err, buildcache.ErrDisabled) {
			buildcache.Notice("verdict cache", err.Error(), err, verdictCacheNotice)
		}
		return ""
	}
	return dir
}

// verdictCacheKey hashes everything a verdict depends on. The compiler is
// identified by the SHA-256 of its executable's contents, read once per
// process (buildcache.ExecutableDigest): two builds of the compiler never
// share a verdict, whatever their sizes and modification times.
func verdictCacheKey(asmFn *asm.Function, fn *ast.FunctionStatement, functions map[string]*ast.FunctionStatement, declarations string) string {
	compiler, err := buildcache.ExecutableDigest()
	if err != nil {
		return "" // no identity means no cached verdict
	}
	return verdictCacheKeyFor(compiler, asmFn, fn, functions, declarations)
}

// verdictCacheKeyFor is verdictCacheKey for the compiler whose executable
// has the given content digest.
func verdictCacheKeyFor(compiler string, asmFn *asm.Function, fn *ast.FunctionStatement, functions map[string]*ast.FunctionStatement, declarations string) string {
	return verdictCacheKeyWithDigests(compiler, nativegen.Describe(asmFn), fn.String(), nil, nil, nil, asmFn, fn, functions, declarations)
}

// directCalleeNames collects the sorted unique function names referenced
// directly by identifiers inside node.
func directCalleeNames(node ast.Node, functions map[string]*ast.FunctionStatement) []string {
	if node == nil || len(functions) == 0 {
		return nil
	}
	seen := map[string]bool{}
	identifiersUnder(node, func(name string) {
		if _, isFunction := functions[name]; isFunction {
			seen[name] = true
		}
	})
	if len(seen) == 0 {
		return nil
	}
	names := make([]string, 0, len(seen))
	for name := range seen {
		names = append(names, name)
	}
	sort.Strings(names)
	return names
}

// baseReachedCallees returns the sorted direct callee names referenced by
// fn.Body. Transitive callee dependencies are folded into each callee's
// Merkle digest (computeCalleeDigests) so keying a call chain of depth N is
// O(1) per function rather than O(N^2).
func baseReachedCallees(fn *ast.FunctionStatement, functions map[string]*ast.FunctionStatement) []string {
	if fn == nil {
		return nil
	}
	return directCalleeNames(fn.Body, functions)
}

// buildCalleeDigestGraph precomputes direct callee lists and transitive Merkle
// SHA-256 digests for every function in functions in O(V + E) time.
func buildCalleeDigestGraph(functions map[string]*ast.FunctionStatement, fnStrings map[string]string) (map[string][]string, map[string]string) {
	direct := make(map[string][]string, len(functions))
	roots := make([]string, 0, len(functions))
	for name, fn := range functions {
		roots = append(roots, name)
		if fn != nil {
			direct[name] = directCalleeNames(fn.Body, functions)
		}
	}
	sort.Strings(roots)
	digests := computeCalleeDigests(roots, functions, fnStrings, direct)
	return direct, digests
}

// computeCalleeDigests computes deterministic transitive Merkle SHA-256
// digests for every function reachable from roots using Tarjan's SCC
// decomposition. Because a node's SCC and all outgoing edges depend solely on
// the subgraph reachable from that node, computing digests from any subset of
// roots produces byte-for-byte identical digests to precomputing the whole
// program graph.
func computeCalleeDigests(
	roots []string,
	functions map[string]*ast.FunctionStatement,
	fnStrings map[string]string,
	directCache map[string][]string,
) map[string]string {
	digests := make(map[string]string, len(roots))
	if len(roots) == 0 {
		return digests
	}
	localDirect := directCache
	if localDirect == nil {
		localDirect = map[string][]string{}
	}
	directOf := func(name string) []string {
		if edges, ok := localDirect[name]; ok {
			return edges
		}
		var edges []string
		if fn := functions[name]; fn != nil {
			edges = directCalleeNames(fn.Body, functions)
		}
		if directCache == nil {
			localDirect[name] = edges
		}
		return edges
	}
	textOf := func(name string) string {
		if text, ok := fnStrings[name]; ok {
			return text
		}
		if fn := functions[name]; fn != nil {
			return fn.String()
		}
		return ""
	}
	writePart := func(h io.Writer, parts ...string) {
		for _, part := range parts {
			_, _ = h.Write([]byte(part))
			_, _ = h.Write([]byte{0})
		}
	}

	nextIndex := 1
	index := map[string]int{}
	lowlink := map[string]int{}
	onStack := map[string]bool{}
	var stack []string

	var strongConnect func(v string)
	strongConnect = func(v string) {
		index[v] = nextIndex
		lowlink[v] = nextIndex
		nextIndex++
		stack = append(stack, v)
		onStack[v] = true

		for _, w := range directOf(v) {
			if _, ok := functions[w]; !ok {
				continue
			}
			if index[w] == 0 {
				strongConnect(w)
				if lowlink[w] < lowlink[v] {
					lowlink[v] = lowlink[w]
				}
			} else if onStack[w] && index[w] < lowlink[v] {
				lowlink[v] = index[w]
			}
		}

		if lowlink[v] != index[v] {
			return
		}
		var comp []string
		for {
			w := stack[len(stack)-1]
			stack = stack[:len(stack)-1]
			onStack[w] = false
			comp = append(comp, w)
			if w == v {
				break
			}
		}
		sort.Strings(comp)

		selfLoop := false
		if len(comp) == 1 {
			u := comp[0]
			for _, c := range directOf(u) {
				if c == u {
					selfLoop = true
					break
				}
			}
		}
		if len(comp) == 1 && !selfLoop {
			u := comp[0]
			h := sha256.New()
			writePart(h, "callee-node-v1", u, textOf(u))
			for _, c := range directOf(u) {
				if _, ok := functions[c]; !ok {
					continue
				}
				writePart(h, c, digests[c])
			}
			digests[u] = hex.EncodeToString(h.Sum(nil))
			return
		}

		inComp := make(map[string]bool, len(comp))
		for _, u := range comp {
			inComp[u] = true
		}
		extSet := map[string]bool{}
		h := sha256.New()
		writePart(h, "callee-scc-v1")
		for _, u := range comp {
			writePart(h, "member", u, textOf(u))
			for _, c := range directOf(u) {
				if _, ok := functions[c]; !ok {
					continue
				}
				if inComp[c] {
					writePart(h, "internal", c)
				} else {
					writePart(h, "external", c)
					extSet[c] = true
				}
			}
		}
		extNames := make([]string, 0, len(extSet))
		for c := range extSet {
			extNames = append(extNames, c)
		}
		sort.Strings(extNames)
		for _, c := range extNames {
			writePart(h, "ext-digest", c, digests[c])
		}
		sccHash := hex.EncodeToString(h.Sum(nil))
		for _, u := range comp {
			mh := sha256.New()
			writePart(mh, "callee-scc-member-v1", u, sccHash)
			digests[u] = hex.EncodeToString(mh.Sum(nil))
		}
	}

	for _, root := range roots {
		if _, ok := functions[root]; !ok || index[root] != 0 {
			continue
		}
		strongConnect(root)
	}
	return digests
}

// verdictCacheKeyWith computes the exact same SHA-256 verdict key as
// verdictCacheKeyFor while reusing precomputed assembly text, source text,
// base direct callees, and program function spellings when provided.
func verdictCacheKeyWith(
	compiler, description, sourceText string,
	baseDirect []string,
	fnStrings map[string]string,
	asmFn *asm.Function,
	fn *ast.FunctionStatement,
	functions map[string]*ast.FunctionStatement,
	declarations string,
) string {
	return verdictCacheKeyWithDigests(compiler, description, sourceText, baseDirect, fnStrings, nil, asmFn, fn, functions, declarations)
}

// verdictCacheKeyWithDigests computes the SHA-256 verdict key using precomputed
// per-callee Merkle digests when provided so hashing scales O(out-degree(fn))
// per candidate instead of O(transitive callees).
func verdictCacheKeyWithDigests(
	compiler, description, sourceText string,
	baseDirect []string,
	fnStrings map[string]string,
	calleeDigests map[string]string,
	asmFn *asm.Function,
	fn *ast.FunctionStatement,
	functions map[string]*ast.FunctionStatement,
	declarations string,
) string {
	return verdictCacheKeyChecked(compiler, description, sourceText, baseDirect, fnStrings, calleeDigests, nil, asmFn, fn, functions, declarations)
}

// verdictCacheKeyChecked is verdictCacheKeyWithDigests with the checked-type
// part of the key precomputed (checkedTypeKey); nil computes it here. The
// key is the same either way.
func verdictCacheKeyChecked(
	compiler, description, sourceText string,
	baseDirect []string,
	fnStrings map[string]string,
	calleeDigests map[string]string,
	checked *checkedTypeKey,
	asmFn *asm.Function,
	fn *ast.FunctionStatement,
	functions map[string]*ast.FunctionStatement,
	declarations string,
) string {
	h := sha256.New()
	write := func(parts ...string) {
		for _, part := range parts {
			h.Write([]byte(part))
			h.Write([]byte{0})
		}
	}
	write("compiler-sha256", compiler)
	write(verdictCacheNamespace, asmFn.Arch, strconv.FormatBool(asmFn.PackedStackArgs), strconv.FormatBool(asmFn.System), asmFn.ResultSlot, description, sourceText, declarations)
	// The decider's budget setting: a verdict under the escalated budget
	// (OAK_VERIFY_BUDGET) is not a verdict under the base one.
	write("verify-budget", os.Getenv("OAK_VERIFY_BUDGET"))
	if asmFn.Body != nil {
		write("lowered-body", asmFn.Body.String()) // a verified rewrite: the body the verdict judged
	}
	globals := make([]string, 0, len(asmFn.Globals))
	for name, global := range asmFn.Globals {
		globals = append(globals, fmt.Sprintf("%s=%s/%d/%t/%d", name, global.Type, global.Bits, global.Aggregate, global.Size))
	}
	sort.Strings(globals)
	write("globals")
	write(globals...)
	composites := make([]string, 0, len(asmFn.Composites))
	for name, comp := range asmFn.Composites {
		composites = append(composites, fmt.Sprintf("%s=%+v", name, comp))
	}
	sort.Strings(composites)
	write("composites")
	write(composites...)
	if len(asmFn.Externs) > 0 {
		externs := make([]string, 0, len(asmFn.Externs))
		for name, ext := range asmFn.Externs {
			externs = append(externs, fmt.Sprintf("%s=%+v", name, ext))
		}
		sort.Strings(externs)
		write("externs")
		write(externs...)
	}
	if len(asmFn.Constants) > 0 {
		constants := make([]string, 0, len(asmFn.Constants))
		for name, c := range asmFn.Constants {
			constants = append(constants, fmt.Sprintf("%s=%+v", name, c))
		}
		sort.Strings(constants)
		write("constants")
		write(constants...)
	}
	if len(asmFn.Tables) > 0 {
		tables := make([]string, 0, len(asmFn.Tables))
		for name, tbl := range asmFn.Tables {
			tables = append(tables, fmt.Sprintf("%s=%+v", name, tbl))
		}
		sort.Strings(tables)
		write("tables")
		write(tables...)
	}
	if len(asmFn.FrameObjects) > 0 {
		write("frame-objects")
		for _, fo := range asmFn.FrameObjects {
			write(fmt.Sprintf("%+v", fo))
		}
	}
	// Collect direct callee roots from the source body, any verified rewrite
	// body, and direct machine calls; each root's Merkle digest folds in its
	// entire transitive call subgraph.
	var rootCallees []string
	var extra map[string]bool
	addExtra := func(name string) {
		if _, isFunction := functions[name]; !isFunction {
			return
		}
		if extra == nil {
			// Check whether name is already in baseDirect before allocating.
			if baseDirect != nil {
				idx := sort.SearchStrings(baseDirect, name)
				if idx < len(baseDirect) && baseDirect[idx] == name {
					return
				}
			}
			extra = make(map[string]bool, len(baseDirect)+4)
			for _, existing := range baseDirect {
				extra[existing] = true
			}
		}
		extra[name] = true
	}
	if baseDirect == nil {
		if fn != nil {
			baseDirect = directCalleeNames(fn.Body, functions)
		}
	}
	if asmFn.Body != nil {
		// A theorem-licensed rewrite is the verifier's reference body. Its
		// call graph may differ from the original body even though both texts
		// are already part of the key.
		identifiersUnder(asmFn.Body, addExtra)
	}
	// Candidate construction is untrusted. Include every known Oak function
	// named by a direct machine call even when the original source body did not
	// call it: asm.Verify may summarize that callee and make this verdict depend
	// on its semantic body. Unreachable calls are harmless over-approximation.
	for _, item := range asmFn.Items {
		instruction, ok := item.(asm.Instruction)
		if !ok || (instruction.Mnemonic != "bl" && instruction.Mnemonic != "call") || len(instruction.Operands) == 0 {
			continue
		}
		symbol, ok := instruction.Operands[0].(asm.Symbol)
		if !ok {
			continue
		}
		callee, resolved := asm.ResolveNativeCallee(asmFn.Arch, symbol.Name, functions)
		if !resolved {
			continue
		}
		addExtra(callee.Name.Value)
	}
	if extra != nil {
		rootCallees = make([]string, 0, len(extra))
		for name := range extra {
			rootCallees = append(rootCallees, name)
		}
		sort.Strings(rootCallees)
	} else {
		rootCallees = baseDirect
	}
	if len(rootCallees) > 0 {
		var missing []string
		for _, name := range rootCallees {
			if calleeDigests == nil {
				missing = rootCallees
				break
			}
			if _, ok := calleeDigests[name]; !ok {
				missing = append(missing, name)
			}
		}
		var computed map[string]string
		if len(missing) > 0 {
			computed = computeCalleeDigests(missing, functions, fnStrings, nil)
		}
		for _, name := range rootCallees {
			digest, ok := calleeDigests[name]
			if !ok {
				digest = computed[name]
			}
			write("callee-digest", name, digest)
		}
	}
	// The checker's record, when the verifier is handed it
	// (asm.Function.CheckedTypes): what the Oak side reads of it under the
	// function as written, under a rewritten reference body, and under
	// every program function the verdict can reach. Two bodies of one text
	// whose expressions the checker typed differently do not share a
	// verdict. A function without the record has no such part, so its key
	// is not one a function with the record can have.
	if types := asmFn.CheckedTypes; types != nil {
		own := ""
		switch {
		case checked != nil && checked.ownSet:
			own = checked.own
		case fn != nil:
			own = checkedTypeSpelling(types, fn)
		}
		write("checked-types", own)
		if asmFn.Body != nil {
			write("checked-types-lowered-body", checkedTypeSpelling(types, asmFn.Body))
		}
		var typeDigests map[string]string
		if checked != nil {
			typeDigests = checked.digests
		}
		var missing []string
		for _, name := range rootCallees {
			if _, ok := typeDigests[name]; !ok {
				missing = append(missing, name)
			}
		}
		var computed map[string]string
		if len(missing) > 0 {
			computed = computeCalleeDigests(missing, functions, checkedTypeSpellings(types, missing, functions), nil)
		}
		for _, name := range rootCallees {
			digest, ok := typeDigests[name]
			if !ok {
				digest = computed[name]
			}
			write("callee-checked-types", name, digest)
		}
	}
	return hex.EncodeToString(h.Sum(nil))
}

// checkedTypeKey is the checked-type part of a verdict key, precomputed:
// the spelling of the function as written (own, when ownSet) and the
// Merkle digests of the program functions' spellings (digests, the
// callee-digest construction over checkedTypeSpelling in place of the
// function text). What is absent is computed by the key.
type checkedTypeKey struct {
	own     string
	ownSet  bool
	digests map[string]string
}

// checkedTypeSpelling spells what the verifier's Oak side reads of the
// checker's record under a node (asm.CheckedTypeSpelling): each expression
// with a reading, by its position in a fixed walk of the syntax (the
// exported fields in order, a map by its sorted keys), and the number of
// expressions walked. Equal syntax with equal readings spells the same;
// a reading that differs at any expression spells differently.
func checkedTypeSpelling(types *typechecker.TypeEnvironment, node ast.Node) string {
	var out strings.Builder
	index := 0
	var walk func(v reflect.Value)
	walk = func(v reflect.Value) {
		switch v.Kind() {
		case reflect.Interface:
			if !v.IsNil() {
				walk(v.Elem())
			}
		case reflect.Pointer:
			if v.IsNil() {
				return
			}
			if expr, ok := v.Interface().(ast.Expression); ok {
				if reading := asm.CheckedTypeSpelling(types, expr); reading != "" {
					fmt.Fprintf(&out, "%d=%s;", index, reading)
				}
				index++
			}
			walk(v.Elem())
		case reflect.Struct:
			for i := 0; i < v.NumField(); i++ {
				if places, ordered := ast.OrderedPlaces(v, i); ordered {
					for place := range places {
						walk(place)
					}
					continue
				}
				if v.Type().Field(i).IsExported() {
					walk(v.Field(i))
				}
			}
		case reflect.Slice:
			for i := 0; i < v.Len(); i++ {
				walk(v.Index(i))
			}
		case reflect.Map:
			keys := v.MapKeys()
			sort.Slice(keys, func(i, j int) bool { return fmt.Sprint(keys[i].Interface()) < fmt.Sprint(keys[j].Interface()) })
			for _, key := range keys {
				walk(v.MapIndex(key))
			}
		}
	}
	if node != nil {
		walk(reflect.ValueOf(node))
	}
	fmt.Fprintf(&out, "n=%d", index)
	return out.String()
}

// checkedTypeSpellings is checkedTypeSpelling for every program function
// the roots reach, by name: the texts computeCalleeDigests folds.
func checkedTypeSpellings(types *typechecker.TypeEnvironment, roots []string, functions map[string]*ast.FunctionStatement) map[string]string {
	spellings := map[string]string{}
	var reach func(name string)
	reach = func(name string) {
		fn, isFunction := functions[name]
		if _, seen := spellings[name]; seen || !isFunction {
			return
		}
		spellings[name] = checkedTypeSpelling(types, fn)
		if fn == nil {
			return
		}
		for _, callee := range directCalleeNames(fn.Body, functions) {
			reach(callee)
		}
	}
	for _, name := range roots {
		reach(name)
	}
	return spellings
}

// identifiersUnder visits every identifier under a node.
func identifiersUnder(node ast.Node, visit func(string)) {
	var walk func(v reflect.Value)
	walk = func(v reflect.Value) {
		switch v.Kind() {
		case reflect.Interface, reflect.Pointer:
			if v.IsNil() {
				return
			}
			if id, ok := v.Interface().(*ast.Identifier); ok {
				visit(id.Value)
				return
			}
			walk(v.Elem())
		case reflect.Struct:
			for i := 0; i < v.NumField(); i++ {
				if v.Type().Field(i).IsExported() {
					walk(v.Field(i))
				}
			}
		case reflect.Slice:
			for i := 0; i < v.Len(); i++ {
				walk(v.Index(i))
			}
		}
	}
	walk(reflect.ValueOf(node))
}

// programDeclarations is the text of the program's non-function
// statements (types, globals, constants), which every verdict may depend
// on through layouts and folded values.
func programDeclarations(root *ast.Program) string {
	var b strings.Builder
	for _, stmt := range root.Statements {
		if _, isFunction := stmt.(*ast.FunctionStatement); isFunction {
			continue
		}
		b.WriteString(stmt.String())
		b.WriteByte('\n')
	}
	return b.String()
}

// trustedVerdictDir reports whether verdicts may be read from and written
// to dir (buildcache.CheckPrivateDir), saying once why not.
func trustedVerdictDir(dir string) bool {
	err := buildcache.CheckPrivateDir(dir)
	var untrusted *buildcache.UntrustedError
	if errors.As(err, &untrusted) {
		buildcache.Notice("verdict cache", dir, err, verdictCacheNotice)
	}
	return err == nil
}

// cachedVerdict reads a verdict for the key, if one is on disk in a
// directory and a file that only the current user can have written.
func cachedVerdict(dir, key string, functions map[string]*ast.FunctionStatement) (asm.Verdict, bool) {
	if dir == "" || !validVerdictCacheKey(key) || !trustedVerdictDir(dir) {
		return asm.Verdict{}, false
	}
	data, err := buildcache.ReadPrivateFile(filepath.Join(dir, key+".verdict"))
	if err != nil {
		var untrusted *buildcache.UntrustedError
		if errors.As(err, &untrusted) {
			buildcache.Notice("cached verdict", dir, err, "its body is verified (reported once for this directory)")
		}
		return asm.Verdict{}, false
	}
	var stored decodedVerdict
	decoder := json.NewDecoder(bytes.NewReader(data))
	decoder.DisallowUnknownFields()
	if err := decoder.Decode(&stored); err != nil {
		return asm.Verdict{}, false
	}
	if err := decoder.Decode(&struct{}{}); err != io.EOF {
		return asm.Verdict{}, false
	}
	if stored.Version == nil || *stored.Version != verdictCacheFormatVersion ||
		stored.Key == nil || *stored.Key != key ||
		stored.Kind == nil || !validVerdictKind(*stored.Kind) ||
		stored.Message == nil || stored.Callees == nil || stored.Rules == nil || stored.Effects == nil ||
		!validVerdictCallees(*stored.Callees, functions, true) || !validVerdictRules(*stored.Rules) ||
		!asm.ValidSystemEffects(*stored.Kind, *stored.Effects) {
		return asm.Verdict{}, false
	}
	return asm.Verdict{
		Kind:          *stored.Kind,
		Message:       *stored.Message,
		Callees:       append([]string(nil), (*stored.Callees)...),
		Rules:         append([]string(nil), (*stored.Rules)...),
		SystemEffects: append([]string(nil), (*stored.Effects)...),
	}, true
}

// clearVerdictCache removes the cached verdicts in dir, which a fresh
// verification has been asked to replace. It touches only .verdict files
// in the private directory verdictCacheDir returned. A file that cannot
// be removed is left for the ordinary cache's checks, which refuse a
// directory or file the current user may not have written.
func clearVerdictCache(dir string) {
	if dir == "" {
		return
	}
	entries, err := os.ReadDir(dir)
	if err != nil {
		return
	}
	for _, entry := range entries {
		if strings.HasSuffix(entry.Name(), ".verdict") {
			_ = os.Remove(filepath.Join(dir, entry.Name()))
		}
	}
}

// storeVerdict writes a verdict under the key (a temporary file renamed
// into place, so a concurrent build never reads a partial one).
func storeVerdict(dir, key string, verdict asm.Verdict) {
	if dir == "" || !validVerdictCacheKey(key) || !validVerdictKind(verdict.Kind) ||
		!validVerdictCallees(verdict.Callees, nil, false) || !validVerdictRules(verdict.Rules) ||
		!asm.ValidSystemEffects(verdict.Kind, verdict.SystemEffects) {
		return
	}
	data, err := json.Marshal(storedVerdict{
		Version:       verdictCacheFormatVersion,
		Key:           key,
		Kind:          verdict.Kind,
		Message:       verdict.Message,
		Callees:       append([]string{}, verdict.Callees...),
		Rules:         append([]string{}, verdict.Rules...),
		SystemEffects: append([]string{}, verdict.SystemEffects...),
	})
	if err != nil {
		return
	}
	if err := os.MkdirAll(dir, 0o700); err != nil || !trustedVerdictDir(dir) {
		return
	}
	// The temporary file is scratch, recorded where it is made: a signal
	// or a limit that ends the command before the rename removes it
	// (internal/childproc). Once renamed the name is gone, and the
	// deferred removal finds nothing.
	tmp, remove, err := childproc.CreateScratch(dir, key+".*.tmp")
	if err != nil {
		return
	}
	defer remove()
	_, writeErr := tmp.Write(data)
	closeErr := tmp.Close()
	if writeErr != nil || closeErr != nil {
		os.Remove(tmp.Name())
		return
	}
	if err := os.Rename(tmp.Name(), filepath.Join(dir, key+".verdict")); err != nil {
		os.Remove(tmp.Name())
	}
}

func validVerdictCacheKey(key string) bool {
	if len(key) != sha256.Size*2 {
		return false
	}
	_, err := hex.DecodeString(key)
	return err == nil
}

// validVerdictRules accepts only names of the verifier's rule catalog, each
// once: an entry naming a rule this compiler does not have is not read.
func validVerdictRules(rules []string) bool {
	seen := make(map[string]bool, len(rules))
	for _, name := range rules {
		if _, known := asm.RuleNamed(name); !known || seen[name] {
			return false
		}
		seen[name] = true
	}
	return true
}

func validVerdictKind(kind asm.VerdictKind) bool {
	switch kind {
	case asm.VerdictTrusted, asm.VerdictProven, asm.VerdictWitnessed, asm.VerdictMismatch:
		return true
	default:
		return false
	}
}

func validVerdictCallees(callees []string, functions map[string]*ast.FunctionStatement, requireKnown bool) bool {
	seen := make(map[string]bool, len(callees))
	for _, name := range callees {
		if name == "" || seen[name] || (requireKnown && functions[name] == nil) {
			return false
		}
		seen[name] = true
	}
	return true
}
