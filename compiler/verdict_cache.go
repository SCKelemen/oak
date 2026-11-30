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
	"github.com/SCKelemen/oak/nativegen"
)

const (
	verdictCacheNamespace     = "verdict-cache-13-system-effects"
	verdictCacheFormatVersion = 4 // 4: the system effects a proof is relative to
)

type storedVerdict struct {
	Version int             `json:"version"`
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
// callee dependency list even when that list is empty.
type decodedVerdict struct {
	Version *int             `json:"version"`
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
	return verdictCacheKeyWith(compiler, nativegen.Describe(asmFn), fn.String(), nil, nil, asmFn, fn, functions, declarations)
}

// baseReachedCallees collects the sorted transitive callee names reachable
// from fn.Body so a driver validating multiple candidates of one function
// avoids repeating the reflection walk over fn and its callees.
func baseReachedCallees(fn *ast.FunctionStatement, functions map[string]*ast.FunctionStatement) []string {
	reached := map[string]bool{}
	var reach func(f *ast.FunctionStatement)
	var reachName func(name string)
	reachName = func(name string) {
		callee, isFunction := functions[name]
		if !isFunction || reached[name] {
			return
		}
		reached[name] = true
		reach(callee)
	}
	reach = func(f *ast.FunctionStatement) {
		identifiersUnder(f.Body, reachName)
	}
	reach(fn)
	names := make([]string, 0, len(reached))
	for name := range reached {
		names = append(names, name)
	}
	sort.Strings(names)
	return names
}

// verdictCacheKeyWith computes the exact same SHA-256 verdict key as
// verdictCacheKeyFor while reusing precomputed assembly text, source text,
// base reachable callees, and program function spellings when provided.
func verdictCacheKeyWith(
	compiler, description, sourceText string,
	baseReached []string,
	fnStrings map[string]string,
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
	write(verdictCacheNamespace, asmFn.Arch, strconv.FormatBool(asmFn.PackedStackArgs), description, sourceText, declarations)
	// The decider's budget setting: a verdict under the escalated budget
	// (OAK_VERIFY_BUDGET) is not a verdict under the base one.
	write("verify-budget", os.Getenv("OAK_VERIFY_BUDGET"))
	if asmFn.Body != nil {
		write("lowered-body", asmFn.Body.String()) // a verified rewrite: the body the verdict judged
	}
	globals := make([]string, 0, len(asmFn.Globals))
	for name, global := range asmFn.Globals {
		globals = append(globals, fmt.Sprintf("%s=%s/%d", name, global.Type, global.Bits))
	}
	sort.Strings(globals)
	write(globals...)
	composites := make([]string, 0, len(asmFn.Composites))
	for name, comp := range asmFn.Composites {
		composites = append(composites, fmt.Sprintf("%s=%+v", name, comp))
	}
	sort.Strings(composites)
	write(composites...)
	// The functions the body can reach through calls, transitively: every
	// identifier under the body that names a program function (an
	// over-approximation of the calls, the safe direction for a key).
	reached := make(map[string]bool, len(baseReached))
	addedBeyondBase := false
	var reach func(f *ast.FunctionStatement)
	var reachName func(name string)
	reachName = func(name string) {
		callee, isFunction := functions[name]
		if !isFunction || reached[name] {
			return
		}
		reached[name] = true
		addedBeyondBase = true
		reach(callee)
	}
	reach = func(f *ast.FunctionStatement) {
		identifiersUnder(f.Body, reachName)
	}
	if baseReached != nil {
		for _, name := range baseReached {
			reached[name] = true
		}
	} else {
		reach(fn)
	}
	if asmFn.Body != nil {
		// A theorem-licensed rewrite is the verifier's reference body. Its
		// call graph may differ from the original body even though both texts
		// are already part of the key.
		identifiersUnder(asmFn.Body, reachName)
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
		name := callee.Name.Value
		if reached[name] {
			continue
		}
		reached[name] = true
		addedBeyondBase = true
		reach(callee)
	}
	names := baseReached
	if baseReached == nil || addedBeyondBase {
		names = make([]string, 0, len(reached))
		for name := range reached {
			names = append(names, name)
		}
		sort.Strings(names)
	}
	for _, name := range names {
		if text, ok := fnStrings[name]; ok {
			write(name, text)
		} else {
			write(name, functions[name].String())
		}
	}
	return hex.EncodeToString(h.Sum(nil))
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
	tmp, err := os.CreateTemp(dir, key+".*.tmp")
	if err != nil {
		return
	}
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
