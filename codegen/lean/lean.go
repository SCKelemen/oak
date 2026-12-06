// Package lean extracts a bounded imperative Oak subset into Lean 4
// definitions (docs/spec/95-extraction.md). The output is the shallow
// embedding the verification experiment's hand-written models use, produced
// mechanically from the type-checked program: every fixed-width integer is
// the Lean UInt of that width (wrapping arithmetic, exactly Oak's), every
// array, view, and span is an Array value, every function returns an Option
// of its result together with the spans it wrote, every while loop is a
// fuel-indexed structurally recursive helper, and every conditional is an
// if over the variables the branches assign. Anything outside the subset
// is an error, never an approximation.
//
// Two modeling choices are deliberate and stated: an out-of-range read
// yields the element type's zero and an out-of-range write is dropped where
// Oak would trap, and division by zero yields zero where Oak would trap.
// Both are sound for the refinement direction the experiment proves — an Oak
// run that produced a result took no trapping path, and on such runs the
// model computes the same values — and both are what the experiment's
// hand-written models already assume.
package lean

import (
	"fmt"
	"math"
	"sort"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/typechecker"
)

// Options select the extraction's modeling choices a driver may vary.
type Options struct {
	// BitFloats renders the supported f32 arithmetic and sign operations
	// through Oak.FloatOps' bit-level operations instead of Lean's opaque
	// Float32 operators (docs/spec/95-extraction.md section 3).
	BitFloats bool
	// SourceNotice carries an Oak line-comment block into the generated module.
	SourceNotice string
}

// Emit extracts the named declarations of program (all of them when names is
// nil) into one Lean module body under the given namespace.
func Emit(program *ast.Program, tc *typechecker.TypeChecker, namespace string, names map[string]bool) (string, error) {
	return EmitWith(program, tc, namespace, names, Options{})
}

// EmitWith is Emit under the given options.
func EmitWith(program *ast.Program, tc *typechecker.TypeChecker, namespace string, names map[string]bool, options Options) (string, error) {
	em := &emitter{
		options:     options,
		tc:          tc,
		env:         tc.Env(),
		adts:        map[string]*ast.ADTType{},
		records:     map[string]*ast.ADTType{},
		usedTypes:   map[string]bool{},
		leanNames:   map[string]string{},
		functions:   map[string]*ast.FunctionStatement{},
		globals:     map[string]*ast.VariableDeclaration{},
		usedGlobals: map[string]bool{},
	}
	em.collectTypes(program)
	for _, stmt := range program.Statements {
		if decl, ok := stmt.(*ast.VariableDeclaration); ok && decl.Name != nil && (decl.Value != nil || decl.Type != nil) {
			em.globals[decl.Name.Value] = decl
			em.globalOrder = append(em.globalOrder, decl.Name.Value)
		}
	}
	for name, adt := range em.adts {
		if len(adt.TypeParams) == 0 {
			em.leanNames[ident(name)] = name
		}
	}
	// Every ordinary function is a candidate; the ones outside the subset
	// fail closed only when the extraction reaches them.
	candidates := map[string]*ast.FunctionStatement{}
	var declared []string
	for _, stmt := range program.Statements {
		if fn, ok := stmt.(*ast.FunctionStatement); ok && fn.Name != nil {
			// A method is a candidate under the checker's Type::method
			// identity, so no function can shadow it.
			key := functionKey(fn)
			if key == "" {
				continue
			}
			candidates[key] = fn
			declared = append(declared, key)
		}
	}
	// The roots are the named declarations (all of them when names is
	// nil); the extraction closes over their callees, so a program that
	// calls into the standard library extracts the library functions it
	// uses (docs/spec/95-extraction.md section 4).
	var functionOrder []string
	queue := []string{}
	for _, name := range declared {
		if names == nil || names[name] {
			queue = append(queue, name)
		}
	}
	// A dispatch realization is not part of the meaning: the dispatched
	// function's body is (docs/spec/93-simd.md section 6). A body-less one
	// — an asm unit's declaration — is skipped rather than refused.
	realizations := map[string]bool{}
	for _, fn := range candidates {
		for _, slot := range fn.Dispatch {
			realizations[slot.Realization] = true
		}
	}
	for len(queue) > 0 {
		name := queue[0]
		queue = queue[1:]
		if _, done := em.functions[name]; done {
			continue
		}
		fn := candidates[name]
		if fn.Body == nil && realizations[name] {
			continue
		}
		if len(fn.TypeParams) != 0 || fn.ExternSymbol != "" || fn.Body == nil {
			return "", fmt.Errorf("lean: %s: generics and extern functions are outside the extracted subset", name)
		}
		for _, p := range functionParams(fn) {
			if _, function := p.Type.(*ast.FunctionTypeExpression); function {
				return "", fmt.Errorf("lean: %s: function parameter %s must be bound by a call with a named function argument", name, p.Name.Value)
			}
		}
		if err := em.routeCalls(fn, candidates); err != nil {
			return "", err
		}
		em.functions[name] = fn
		functionOrder = append(functionOrder, name)
		for _, callee := range em.callees(fn) {
			if _, known := candidates[callee]; known {
				queue = append(queue, callee)
			}
		}
	}
	em.analyzeState(candidates)
	ordered, err := em.dependencyOrder(functionOrder)
	if err != nil {
		return "", err
	}
	var functions strings.Builder
	for _, name := range ordered {
		text, err := em.emitFunction(em.functions[name])
		if err != nil {
			return "", err
		}
		functions.WriteString(text)
		functions.WriteString("\n")
	}
	globalsText, err := em.emitGlobals()
	if err != nil {
		return "", err
	}
	typeRoots := map[string]bool{}
	for name := range em.adts {
		if names == nil || names[name] {
			typeRoots[name] = true
		}
	}
	var out strings.Builder
	out.WriteString("-- Generated by the Oak compiler (codegen/lean): do not edit.\n")
	out.WriteString("-- Extracted from the type-checked program; docs/spec/95-extraction.md\n")
	out.WriteString("-- states the translation and its modeling choices.\n\n")
	if options.SourceNotice != "" {
		for line := range strings.SplitSeq(options.SourceNotice, "\n") {
			fmt.Fprintf(&out, "--%s\n", strings.TrimPrefix(line, "//"))
		}
		out.WriteByte('\n')
	}
	for _, name := range ordered {
		if em.functions[name].Theorem {
			// Theorem statements try bv_decide, which lives outside Init.
			out.WriteString("import Std.Tactic.BVDecide\n\n")
			break
		}
	}
	if em.usesFloatOps {
		out.WriteString("import Oak.FloatOps\n\n")
	}
	if em.usesByteSIMD {
		out.WriteString("import Oak.Simd\n\n")
	}
	if em.usesUtf8 {
		out.WriteString("import Oak.Utf8Exec\n\n")
	}
	out.WriteString("set_option autoImplicit false\n")
	// Straight-line translation rebinds and returns variables the source
	// never reads again; that is the source's shape, not a defect.
	out.WriteString("set_option linter.unusedVariables false\n")
	// An unrolled function (a hash compression round) is one long do-block;
	// the elaborator's default recursion limit is sized for hand-written code.
	out.WriteString("set_option maxRecDepth 65536\n")
	// The code generator's budget is sized the same way; an unrolled
	// compression function is one definition with hundreds of binds.
	out.WriteString("set_option maxHeartbeats 4000000\n")
	fmt.Fprintf(&out, "namespace %s\n\n", namespace)
	for _, name := range ordered {
		if em.functions[name].Theorem {
			// The lemma the theorem scripts use to push a bind through a
			// construction's guard (docs/spec/125-verification.md §5).
			out.WriteString("theorem oak_bind_ite {α β : Type} (c : Prop) [Decidable c] (a : α) (f : α → Option β) :\n")
			out.WriteString("    (if c then some a else none).bind f = if c then f a else none := by\n")
			out.WriteString("  split <;> rfl\n\n")
			break
		}
	}
	typeNames := em.orderedTypes(typeRoots)
	if err := em.checkLeanNames(ordered, typeNames); err != nil {
		return "", err
	}
	for _, name := range typeNames {
		adt := em.adts[name]
		var text string
		if isRecordADT(adt) {
			text, err = em.emitRecord(adt)
		} else {
			text, err = em.emitSum(adt)
		}
		if err != nil {
			return "", err
		}
		out.WriteString(text)
		out.WriteString("\n")
	}
	out.WriteString(globalsText)
	out.WriteString(functions.String())
	fmt.Fprintf(&out, "end %s\n", namespace)
	return out.String(), nil
}

// emitGlobals renders the top-level constants the extracted functions
// read, in declaration order, closing over the constants they mention. A
// global initializer is a pure term: one that needs a call fails closed.
func (em *emitter) emitGlobals() (string, error) {
	rendered := map[string]string{}
	for {
		progressed := false
		for _, name := range em.globalOrder {
			if !em.usedGlobals[name] || rendered[name] != "" {
				continue
			}
			decl := em.globals[name]
			typ, err := em.globalLeanType(name)
			if err != nil {
				return "", fmt.Errorf("lean: %w", err)
			}
			if decl.Measured != nil {
				// A measured constant (docs/spec/60-effects-allocation.md
				// section 10b) is opaque within its range: theorems about
				// code reading it quantify over every value the load may
				// supply, and the range is the hypothesis `NAME_range`
				// they may take (95-extraction.md section 3).
				rendered[name] = fmt.Sprintf("/-- `%s` is measured within `%d..%d`, pinned to `%s` when the load supplies nothing. -/\nopaque %s : %s\n\nvariable (%s_range : (%d : %s) ≤ %s ∧ %s ≤ (%d : %s))\n\n",
					ident(name), decl.Measured.Lo, decl.Measured.Hi, decl.Value.String(), ident(name), typ, ident(name), decl.Measured.Lo, typ, ident(name), ident(name), decl.Measured.Hi, typ)
				progressed = true
				continue
			}
			defName := ident(name)
			doc := ""
			if em.mutable[name] {
				// Package state: the functions that touch it take it as a
				// parameter and return it; this is the value it starts at.
				defName = ident(name) + "_init"
				doc = fmt.Sprintf("/-- `%s` is package state, threaded through the functions that touch it (docs/spec/95-extraction.md section 3); this is its initial value. -/\n", ident(name))
			}
			if decl.Value == nil {
				zero, err := em.zeroTerm(decl.Type, typ)
				if err != nil {
					return "", fmt.Errorf("lean: global %s: %w", name, err)
				}
				rendered[name] = fmt.Sprintf("%sdef %s : %s := %s\n\n", doc, defName, typ, zero)
				progressed = true
				continue
			}
			if _, isTargetConstant := typechecker.TargetConstantCall(decl.Value); isTargetConstant {
				// A target constant (docs/spec/92-ffi.md section 2.11) is a
				// value the target's C headers define; the extraction knows
				// only its type, so it is an uninterpreted constant and a
				// theorem about code reading it holds for every value
				// (95-extraction.md section 3).
				rendered[name] = fmt.Sprintf("opaque %s : %s\n\n", ident(name), typ)
				progressed = true
				continue
			}
			em.fnName = name
			em.scope = newScope(nil)
			var hoisted []string
			em.hoisted = &hoisted
			term, err := em.expr(decl.Value, typ)
			em.hoisted = nil
			if err != nil {
				return "", fmt.Errorf("lean: global %s: %w", name, err)
			}
			if len(hoisted) != 0 {
				return "", fmt.Errorf("lean: global %s: an initializer that calls a function is outside the extracted subset", name)
			}
			rendered[name] = fmt.Sprintf("%sdef %s : %s := %s\n\n", doc, defName, typ, term)
			progressed = true
		}
		if !progressed {
			break
		}
	}
	var out strings.Builder
	for _, name := range em.globalOrder {
		out.WriteString(rendered[name])
	}
	return out.String(), nil
}

type emitter struct {
	options Options
	tc      *typechecker.TypeChecker
	env     *typechecker.TypeEnvironment
	// valueBinding is the Lean name `value` reads as while a refinement's
	// predicate is rendered (predicateTerm); empty otherwise.
	valueBinding string
	// recursive marks the functions that call themselves; they extract by
	// structural recursion on the fuel (docs/spec/95-extraction.md §2).
	recursive map[string]bool
	// adts holds every ADT declaration of the program plus every recorded
	// generic instantiation, specialized; templates are never emitted.
	adts      map[string]*ast.ADTType
	typeOrder []string
	// records is the record-shaped subset of adts (one field-list variant).
	records   map[string]*ast.ADTType
	usedTypes map[string]bool
	// leanNames maps a Lean type name back to the ADT it renders.
	leanNames map[string]string
	functions map[string]*ast.FunctionStatement
	// Specializations share checked expression nodes. Routes resolve calls
	// separately for each function instance without rewriting those nodes.
	routes   map[string]map[*ast.InvocationExpression]callRoute
	bindings map[string]map[string]string
	// globals holds the program's top-level bindings; the ones the
	// extracted functions read are emitted as Lean definitions, and the ones
	// some function writes — package state (docs/spec/95-extraction.md
	// section 3) — are threaded through the functions that touch them.
	globals     map[string]*ast.VariableDeclaration
	globalOrder []string
	// mutable names the globals some function assigns; touched and written
	// list, per extracted function key, the mutable globals it reads or
	// writes and the ones it writes, transitively through its callees, in
	// declaration order.
	mutable     map[string]bool
	touched     map[string][]string
	written     map[string][]string
	usedGlobals map[string]bool
	// usesFloatOps records a call to fma, copysign, or round_even, whose
	// bit-exact carriers live in Oak.FloatOps rather than in Lean's core.
	usesFloatOps bool
	// usesUtf8 records a call to is_valid_utf8, decided over the carrier by
	// Oak.Utf8Exec.valid (docs/spec/95-extraction.md section 3).
	usesUtf8     bool
	usesByteSIMD bool

	// Per-function state.
	fnName  string
	fnKey   string
	scope   *scope
	helpers []string // loop helpers, innermost first
	loops   int
	temps   int
	// userNames holds every name the function's source declares (parameters,
	// locals, pattern binders, the package state it touches): the names the
	// translation generates for itself (`rN`, `<window>_lo`) must miss them.
	userNames map[string]bool
	// hoisted collects the do-lines a statement's expressions need before
	// the statement itself (calls bound with <-).
	hoisted *[]string
	indent  string
}

// scope is the ordered set of Lean-visible variables with their Lean types.
type scope struct {
	names   []string
	types   map[string]string
	aliases map[string]spanAlias
	// spans marks the bindings that are writable borrows in Oak — a span, or
	// a record holding one — as opposed to owned arrays, which share their
	// Lean type. A borrow is never rebound, and every local one has an
	// alias entry naming its owner (docs/spec/95-extraction.md section 3a).
	spans map[string]bool
	outer *scope
}

// spanAlias records that a writable span variable is a window of another
// array in scope: `s: [*]T = owner[lo:hi]`, `subslice(owner, lo, n)`,
// `span(&owner)`, or a span variable. In Oak the window aliases the
// owner's storage; the extraction models it as a copy, so every write to
// the alias is written back into the owner (docs/spec/95-extraction.md
// sections 2 and 3a). Every local span has one: a span whose owner cannot
// be named is refused at its declaration, never left as an untracked copy.
// low is the Lean variable holding the window's start; whole marks a span
// of the entire owner.
type spanAlias struct {
	owner string
	low   string
	whole bool
}

func newScope(outer *scope) *scope {
	return &scope{types: map[string]string{}, aliases: map[string]spanAlias{}, spans: map[string]bool{}, outer: outer}
}

func (s *scope) markSpan(name string) { s.spans[name] = true }

// isSpan reports whether the innermost binding of a name is a writable
// borrow.
func (s *scope) isSpan(name string) bool {
	for cur := s; cur != nil; cur = cur.outer {
		if _, declared := cur.types[name]; declared {
			return cur.spans[name]
		}
	}
	return false
}

// aliasDepth counts the windows between a span variable and the storage
// that owns it: 0 for an owner, 1 for a window of an owner, and so on.
func (s *scope) aliasDepth(name string) int {
	depth := 0
	for depth < 1024 {
		alias, ok := s.alias(name)
		if !ok {
			break
		}
		depth++
		name = alias.owner
	}
	return depth
}

func (s *scope) declareAlias(name string, alias spanAlias) { s.aliases[name] = alias }

// alias finds the window a span variable was declared as, if any.
func (s *scope) alias(name string) (spanAlias, bool) {
	for cur := s; cur != nil; cur = cur.outer {
		if a, ok := cur.aliases[name]; ok {
			return a, true
		}
	}
	return spanAlias{}, false
}

func (s *scope) declare(name, typ string) {
	if _, exists := s.types[name]; !exists {
		s.names = append(s.names, name)
	}
	s.types[name] = typ
}

func (s *scope) lookup(name string) (string, bool) {
	for cur := s; cur != nil; cur = cur.outer {
		if typ, ok := cur.types[name]; ok {
			return typ, true
		}
	}
	return "", false
}

// ordered lists every visible variable, outermost scope first.
func (s *scope) ordered() []string {
	if s == nil {
		return nil
	}
	return append(s.outer.ordered(), s.names...)
}

// dependencyOrder sorts functions so callees precede callers; recursion is
// outside the subset.
func (em *emitter) dependencyOrder(names []string) ([]string, error) {
	var ordered []string
	state := map[string]int{}
	var visit func(name string, path []string) error
	visit = func(name string, path []string) error {
		switch state[name] {
		case 2:
			return nil
		case 1:
			return fmt.Errorf("lean: recursive functions are outside the extracted subset: %s", strings.Join(append(path, name), " -> "))
		}
		state[name] = 1
		for _, callee := range em.callees(em.functions[name]) {
			if callee == name {
				// Direct self-recursion extracts by structural recursion on
				// the fuel (emitFunction); mutual recursion still fails closed.
				if em.recursive == nil {
					em.recursive = map[string]bool{}
				}
				em.recursive[name] = true
				continue
			}
			if _, known := em.functions[callee]; known {
				if err := visit(callee, append(path, name)); err != nil {
					return err
				}
			}
		}
		state[name] = 2
		ordered = append(ordered, name)
		return nil
	}
	for _, name := range names {
		if err := visit(name, nil); err != nil {
			return nil, err
		}
	}
	return ordered, nil
}

func (em *emitter) callees(fn *ast.FunctionStatement) []string {
	seen := map[string]bool{}
	var names []string
	walkExpressions(fn.Body, func(e ast.Expression) {
		if call, ok := e.(*ast.InvocationExpression); ok {
			if route, ok := em.routes[functionKey(fn)][call]; ok {
				if !seen[route.target] {
					seen[route.target] = true
					names = append(names, route.target)
				}
				return
			}
			if call.ResolvedMethod != "" {
				// A method call, under the identity the checker resolved.
				if !seen[call.ResolvedMethod] {
					seen[call.ResolvedMethod] = true
					names = append(names, call.ResolvedMethod)
				}
				return
			}
			if ident, ok := call.Function.(*ast.Identifier); ok && !seen[ident.Value] {
				seen[ident.Value] = true
				names = append(names, ident.Value)
			}
		}
	})
	sort.Strings(names)
	return names
}

// ---- types ----

// cScalarLean renders the c.* integer scalars a target constant may carry
// (docs/spec/92-ffi.md section 2.11) at the widths of the section 2.4
// target model, LP64: int is 32 bits, long and size_t 64.
var cScalarLean = map[string]string{
	"c.Int": "Int32", "c.UInt": "UInt32", "c.Int32": "Int32", "c.UInt32": "UInt32",
	"c.Int64": "Int64", "c.UInt64": "UInt64", "c.Long": "Int64", "c.ULong": "UInt64", "c.Size": "UInt64",
}

var primitiveLean = map[string]string{
	"u8": "UInt8", "u16": "UInt16", "u32": "UInt32", "u64": "UInt64",
	"i8": "Int8", "i16": "Int16", "i32": "Int32", "i64": "Int64",
	"Bool": "Bool", "()": "Unit",
	// f32 and f64 are Lean's Float32 and Float: the host's binary32 and
	// binary64 (docs/spec/95-extraction.md section 3).
	"f32": "Float32", "f64": "Float",
}

// leanType renders an Oak type expression.
func (em *emitter) leanType(expr ast.Expression) (string, error) {
	switch t := expr.(type) {
	case *ast.Identifier:
		if t.Value == "simd.U8x16" {
			return leanByteVector, nil
		}
		if lean, ok := primitiveLean[t.Value]; ok {
			return lean, nil
		}
		if t.Value == "string" {
			// A string is its UTF-8 bytes (docs/spec/70-strings.md
			// section 2); validity is a fact about the value, stated where
			// a string is made from bytes (str_from_utf8).
			return "Array UInt8", nil
		}
		// A refinement type is its base's representation
		// (docs/spec/20-types.md section 12); the predicate is stated at
		// each construction and as a hypothesis of each theorem.
		if base, _, isRefinement := em.tc.Refinement(t.Value); isRefinement {
			if lean, ok := primitiveLean[base]; ok {
				return lean, nil
			}
		}
		if lean, ok := em.adtLeanName(t.Value); ok {
			return lean, nil
		}
		if lean, ok := cScalarLean[t.Value]; ok {
			// The c.* integer scalars, at the widths of the §2.4 target
			// model (LP64: long and size_t are 64 bits); they appear as
			// the types of target constants.
			return lean, nil
		}
		return "", fmt.Errorf("lean: type %s is outside the extracted subset", t.Value)
	case *ast.IndexExpression:
		if t.Dot {
			return "", fmt.Errorf("lean: qualified type %s is outside the extracted subset", t.String())
		}
		if encoding, isStr := strEncoding(t); isStr {
			if encoding == "Utf8" {
				return "Array UInt8", nil
			}
			return "", fmt.Errorf("lean: type %s is outside the extracted subset (UTF-8 strings only)", t.String())
		}
		// A generic ADT applied to its arguments is the recorded
		// instantiation under its mangled name.
		if mangled, isApplication := em.applicationName(t); isApplication {
			if lean, ok := em.adtLeanName(mangled); ok {
				return lean, nil
			}
			return "", fmt.Errorf("lean: instantiation %s was not recorded by the checker", t.String())
		}
		// [N]T, []T, [*]T all become Array T.
		element, err := em.leanType(t.Left)
		if err != nil {
			return "", err
		}
		return "Array " + element, nil
	}
	return "", fmt.Errorf("lean: type %s is outside the extracted subset", expr.String())
}

// leanTypeOf renders a checked type.
// strEncoding reads the phantom-encoded string type Str[E].
func strEncoding(t *ast.IndexExpression) (string, bool) {
	head, isIdent := t.Left.(*ast.Identifier)
	encoding, isEncoding := t.Index.(*ast.Identifier)
	if !isIdent || !isEncoding || head.Value != "Str" {
		return "", false
	}
	return encoding.Value, true
}

func (em *emitter) leanTypeOf(typ typechecker.Type) (string, error) {
	switch t := typ.(type) {
	case *typechecker.SimdType:
		if t.Name == "U8x16" {
			return leanByteVector, nil
		}
	case *typechecker.StringType:
		if t.Encoding == "" || t.Encoding == "Utf8" {
			return "Array UInt8", nil
		}
	case *typechecker.PrimitiveType:
		if lean, ok := primitiveLean[t.Name]; ok {
			return lean, nil
		}
		if lean, ok := primitiveLean[normalizePrimitive(t.Name)]; ok {
			return lean, nil
		}
	case *typechecker.BoolType:
		return "Bool", nil
	case *typechecker.UnitType:
		return "Unit", nil
	case *typechecker.ArrayType:
		element, err := em.leanTypeOf(t.ElementType)
		if err != nil {
			return "", err
		}
		return "Array " + element, nil
	case *typechecker.RecordType:
		if t.Name != "" {
			if lean, ok := em.adtLeanName(t.Name); ok {
				return lean, nil
			}
			return ident(t.Name), nil
		}
	case *typechecker.ADTType, *typechecker.GenericType, *typechecker.NarrowedADTVariantType:
		if name, ok := em.adtOfChecked(t); ok {
			if lean, isADT := em.adtLeanName(name); isADT {
				return lean, nil
			}
		}
	}
	return "", fmt.Errorf("lean: checked type %v is outside the extracted subset", typ)
}

func normalizePrimitive(name string) string {
	switch name {
	case "byte":
		return "u8"
	case "rune":
		return "u32"
	}
	return name
}

// zeroOf is the default value of a Lean type.
func zeroOf(leanType string) string {
	switch {
	case leanType == "Bool":
		return "false"
	case leanType == "Unit":
		return "()"
	case strings.HasPrefix(leanType, "UInt") || strings.HasPrefix(leanType, "Int"):
		return "(0 : " + leanType + ")"
	case isFloatLean(leanType):
		return "(" + leanType + ".ofBits 0)"
	case strings.HasPrefix(leanType, "Array "):
		return "(#[] : " + leanType + ")"
	default:
		return "(default : " + leanType + ")"
	}
}

func elementOf(leanType string) (string, bool) {
	if strings.HasPrefix(leanType, "Array ") {
		return strings.TrimPrefix(leanType, "Array "), true
	}
	return "", false
}

// ---- records ----

func (em *emitter) emitRecord(adt *ast.ADTType) (string, error) {
	record := adt.Variants[0].Literal.(*ast.RecordLiteral)
	var out strings.Builder
	fmt.Fprintf(&out, "structure %s where\n", ident(adt.Name.Value))
	var zero []string
	for _, field := range record.FieldOrder {
		typ, err := em.leanType(field.Value)
		if err != nil {
			return "", fmt.Errorf("lean: %s.%s: %w", adt.Name.Value, field.Name, err)
		}
		fmt.Fprintf(&out, "  %s : %s\n", ident(field.Name), typ)
		zero = append(zero, fmt.Sprintf("%s := %s", ident(field.Name), em.initialValue(field.Value, typ)))
	}
	out.WriteString("  deriving Repr, BEq, DecidableEq\n")
	// The default value is the zero record Oak's uninitialized declaration
	// denotes: a fixed array field `[N]T` is N zeroes, not the empty array
	// `deriving Inhabited` would pick, whose element stores would all be
	// dropped as out of range (docs/spec/95-extraction.md section 3).
	fmt.Fprintf(&out, "instance : Inhabited %s := ⟨{ %s }⟩\n", ident(adt.Name.Value), strings.Join(zero, ", "))
	return out.String(), nil
}

// ---- functions ----

// functionKey is the identity a function is extracted under: its name,
// or the checker's Type::method identity for a method on a nominal
// receiver ("" for any other receiver, which stays outside the subset).
func functionKey(fn *ast.FunctionStatement) string {
	if fn.Receiver == nil {
		return fn.Name.Value
	}
	receiver, isIdent := fn.Receiver.Type.(*ast.Identifier)
	if !isIdent || receiver.Value == "" {
		return ""
	}
	return receiver.Value + "::" + fn.Name.Value
}

// functionParams lists a function's parameters with a method's receiver
// first, the order the C backend and the calls use.
func functionParams(fn *ast.FunctionStatement) []*ast.FunctionParameter {
	if fn.Receiver == nil {
		return fn.Parameters
	}
	return append([]*ast.FunctionParameter{fn.Receiver}, fn.Parameters...)
}

// defName is the Lean name of an extracted function: the identifier, or
// `Type.method` under the receiver type's Lean name for a method.
func (em *emitter) defName(fn *ast.FunctionStatement) string {
	if fn.Receiver == nil {
		return ident(fn.Name.Value)
	}
	receiver := fn.Receiver.Type.(*ast.Identifier).Value
	typeName, ok := em.adtLeanName(receiver)
	if !ok {
		typeName = ident(receiver)
	}
	return typeName + "." + ident(fn.Name.Value)
}

// threadedParams lists the indices of a function's parameters (receiver
// first, as functionParams orders them) that carry writable storage — span
// parameters, and record parameters holding a span field (a `MutTensor2`
// written through `t.data[i] = v`) — the storage it may write and
// therefore returns beside its result (docs/spec/95-extraction.md section 2).
func (em *emitter) threadedParams(fn *ast.FunctionStatement) []int {
	var threaded []int
	for i, p := range functionParams(fn) {
		if em.isThreadedType(p.Type) {
			threaded = append(threaded, i)
		}
	}
	return threaded
}

// isThreadedType reports a span type or a record type with a span field.
func (em *emitter) isThreadedType(typ ast.Expression) bool {
	if isSpanType(typ) {
		return true
	}
	name, ok := typ.(*ast.Identifier)
	if !ok {
		return false
	}
	return em.recordHasSpan(name.Value)
}

// recordHasSpan reports whether a declared record has a span field.
func (em *emitter) recordHasSpan(recordType string) bool {
	adt, ok := em.records[recordType]
	if !ok || len(adt.Variants) == 0 {
		return false
	}
	record, isRecord := adt.Variants[0].Literal.(*ast.RecordLiteral)
	if !isRecord {
		return false
	}
	for _, f := range record.FieldOrder {
		if isSpanType(f.Value) {
			return true
		}
	}
	return false
}

func isSpanType(expr ast.Expression) bool {
	index, ok := expr.(*ast.IndexExpression)
	if !ok || index.Dot {
		return false
	}
	marker, ok := index.Index.(*ast.Identifier)
	return ok && marker.Value == "*"
}

func (em *emitter) emitFunction(fn *ast.FunctionStatement) (string, error) {
	em.fnName = em.defName(fn)
	em.fnKey = functionKey(fn)
	em.scope = newScope(nil)
	em.helpers = nil
	em.loops = 0
	em.temps = 0

	if err := em.collectUserNames(fn); err != nil {
		return "", err
	}

	// A method's receiver is its first parameter (docs/spec/90-backend.md),
	// and the definition lives under the receiver type's name.
	var params []string
	for _, p := range functionParams(fn) {
		if p.Variadic {
			return "", fmt.Errorf("lean: %s: variadic parameters are outside the extracted subset", fn.Name.Value)
		}
		typ, err := em.leanType(p.Type)
		if err != nil {
			return "", fmt.Errorf("lean: %s: parameter %s: %w", fn.Name.Value, p.Name.Value, err)
		}
		em.scope.declare(p.Name.Value, typ)
		if em.isThreadedType(p.Type) {
			em.scope.markSpan(p.Name.Value)
		}
		params = append(params, fmt.Sprintf("(%s : %s)", ident(p.Name.Value), typ))
	}
	returnType := "Unit"
	if fn.ReturnType != nil {
		var err error
		if returnType, err = em.leanType(fn.ReturnType); err != nil {
			return "", fmt.Errorf("lean: %s: return type: %w", fn.Name.Value, err)
		}
	}
	resultTypes := []string{returnType}
	var spanNames []string
	// Indexed in functionParams order: a method's receiver is parameter 0.
	allParams := functionParams(fn)
	for _, i := range em.threadedParams(fn) {
		typ, _ := em.scope.lookup(allParams[i].Name.Value)
		resultTypes = append(resultTypes, typ)
		spanNames = append(spanNames, ident(allParams[i].Name.Value))
	}
	// Package state (docs/spec/95-extraction.md section 3): every mutable
	// global the function touches is a parameter, and every one it writes
	// comes back in the result, after the threaded spans.
	key := functionKey(fn)
	for _, g := range em.touched[key] {
		typ, err := em.globalLeanType(g)
		if err != nil {
			return "", fmt.Errorf("lean: %s: package state %s: %w", fn.Name.Value, g, err)
		}
		em.scope.declare(g, typ)
		params = append(params, fmt.Sprintf("(%s : %s)", ident(g), typ))
	}
	for _, g := range em.written[key] {
		typ, _ := em.scope.lookup(g)
		resultTypes = append(resultTypes, typ)
		spanNames = append(spanNames, ident(g))
	}

	body := newScope(em.scope)
	em.scope = body
	var lines []string
	em.indent = "  "
	if em.recursive[functionKey(fn)] {
		em.indent = "    "
	}
	statements, result, err := em.functionBody(fn, returnType)
	if err != nil {
		return "", err
	}
	if err := em.block(statements, &lines); err != nil {
		return "", fmt.Errorf("lean: %s: %w", fn.Name.Value, err)
	}
	resultTerm := "()"
	if result != nil {
		var hoisted []string
		em.hoisted = &hoisted
		term, err := em.expr(result, returnType)
		em.hoisted = nil
		if err != nil {
			return "", fmt.Errorf("lean: %s: result: %w", fn.Name.Value, err)
		}
		lines = append(lines, hoisted...)
		// A call in the result expression may write through a window; the
		// owner the function returns must hold that write.
		em.writeBack(em.assignedOuter(result), &lines)
		resultTerm = term
	}
	lines = append(lines, em.indent+"pure "+tuple(append([]string{resultTerm}, spanNames...)))

	var out strings.Builder
	for _, helper := range em.helpers {
		out.WriteString(helper)
		out.WriteString("\n")
	}
	if em.recursive[functionKey(fn)] {
		// A self-recursive function is a definition by recursion on the
		// fuel: no fuel, no result; otherwise the body, whose recursive
		// calls pass the fuel that remains.
		fmt.Fprintf(&out, "def %s %s : Nat → Option %s\n", em.defName(fn), strings.Join(params, " "), tupleType(resultTypes))
		out.WriteString("  | 0 => none\n")
		out.WriteString("  | fuel + 1 => do\n")
	} else {
		fmt.Fprintf(&out, "def %s %s (fuel : Nat) : Option %s := do\n", em.defName(fn), strings.Join(params, " "), tupleType(resultTypes))
	}
	out.WriteString(strings.Join(lines, "\n"))
	out.WriteString("\n")
	if fn.Theorem {
		out.WriteString(em.theoremStatement(fn, params, len(resultTypes) > 1))
	}
	return out.String(), nil
}

// predicateTerm renders a refinement's predicate with `value` read as the
// given Lean binding, in the current scope.
func (em *emitter) predicateTerm(predicate ast.Expression, binding string) (string, error) {
	saved := em.valueBinding
	em.valueBinding = binding
	defer func() { em.valueBinding = saved }()
	return em.expr(predicate, "Bool")
}

// TheoremDeclarationName is the Lean constant carrying a source theorem's
// universal claim. Proof admission uses the same escaping as emission.
func TheoremDeclarationName(oakName string) string { return ident(oakName) + "_holds" }

// theoremStatement states a theorem's universal claim over its extracted
// definition (docs/spec/125-verification.md section 5): for every
// argument and every fuel, the definition returns `some true`. The proof
// script tries the kernel's deciders in turn — `decide` for closed and
// small statements, `omega` for linear arithmetic over the naturals the
// `toNat` views expose, `bv_decide` for fixed-width bit-vector claims —
// and a statement none of them settles is left for a hand-written proof
// in a module of its own; the build reports it open.
func (em *emitter) theoremStatement(fn *ast.FunctionStatement, params []string, returnsState bool) string {
	var out strings.Builder
	name := ident(fn.Name.Value)
	// A parameter of a refinement type carries its predicate as a
	// hypothesis: the theorem is about the values the construction admits
	// (docs/spec/20-types.md section 12). An annotation spelled like a
	// builtin type is the builtin, whatever the program declares under
	// the name (typechecker.BuiltinTypeName): with
	// `u8: type = u16 where value > 5`, the parameter of
	// `theorem (x: u8)` ranges over every byte, and the theorem has no
	// hypothesis the program did not write.
	var hypotheses []string
	for _, p := range fn.Parameters {
		typeName, isIdent := p.Type.(*ast.Identifier)
		if !isIdent || typechecker.BuiltinTypeName(typeName.Value) {
			continue
		}
		if _, predicate, isRefinement := em.tc.Refinement(typeName.Value); isRefinement {
			if cond, err := em.predicateTerm(predicate, ident(p.Name.Value)); err == nil {
				hypotheses = append(hypotheses, fmt.Sprintf("(h_%s : %s = true)", ident(p.Name.Value), cond))
			}
		}
	}
	out.WriteString("set_option linter.unusedSimpArgs false in\n")
	fmt.Fprintf(&out, "theorem %s %s %s(fuel : Nat) : ", TheoremDeclarationName(fn.Name.Value), strings.Join(params, " "),
		strings.Join(append(hypotheses, ""), " "))
	if returnsState {
		out.WriteByte('(')
	}
	out.WriteString(name)
	for _, p := range fn.Parameters {
		out.WriteString(" " + ident(p.Name.Value))
	}
	for _, g := range em.touched[functionKey(fn)] {
		out.WriteString(" " + ident(g))
	}
	out.WriteString(" fuel")
	if returnsState {
		out.WriteString(").map Prod.fst")
	}
	out.WriteString(" = some true := by\n")
	// The theorem and every extracted function it reaches are unfolded, so
	// the deciders see one term.
	unfolds := []string{name}
	seen := map[string]bool{fn.Name.Value: true}
	queue := []*ast.FunctionStatement{fn}
	for len(queue) > 0 {
		current := queue[0]
		queue = queue[1:]
		for _, callee := range em.callees(current) {
			target, known := em.functions[callee]
			if !known || seen[callee] {
				continue
			}
			seen[callee] = true
			unfolds = append(unfolds, em.defName(target))
			queue = append(queue, target)
		}
	}
	fmt.Fprintf(&out, "  unfold %s\n", strings.Join(unfolds, " "))
	out.WriteString("  simp only [pure, bind, Option.bind_some, Option.bind_none, oak_bind_ite, Option.ite_none_right_eq_some, Option.some.injEq, decide_eq_true_eq] at *\n")
	// A statement over a sum type or under a guard splits on its matches
	// and conditionals first, then each case goes to the same deciders.
	// Normalizing unsigned arithmetic before omega gives a kernel proof of
	// modular linear bounds. Pinned Lean's bv_decide can use native
	// certificate evaluation, whose extra axiom cannot advance a proof row.
	out.WriteString("  first | rfl | decide | omega | (simp [" +
		"UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le, UInt8.toNat_sub, " +
		"UInt16.lt_iff_toNat_lt, UInt16.le_iff_toNat_le, UInt16.toNat_sub, " +
		"UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le, UInt32.toNat_sub, " +
		"UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt64.toNat_sub] at * <;> omega) | " +
		"((repeat' split) <;> (try simp_all) <;> first | rfl | decide | omega) | bv_decide | ((repeat' split) <;> (try simp_all) <;> bv_decide)\n")
	return out.String()
}

// functionBody splits a body into its statements and result expression.
func (em *emitter) functionBody(fn *ast.FunctionStatement, returnType string) ([]ast.Statement, ast.Expression, error) {
	block, isBlock := fn.Body.(*ast.BlockExpression)
	if !isBlock {
		return nil, fn.Body, nil
	}
	if block.Block == nil {
		return nil, nil, nil
	}
	statements := block.Block.Statements
	if returnType == "Unit" || len(statements) == 0 {
		return statements, nil, nil
	}
	last, isExpr := statements[len(statements)-1].(*ast.ExpressionStatement)
	if !isExpr {
		return nil, nil, fmt.Errorf("lean: %s: body does not end in its result expression", fn.Name.Value)
	}
	return statements[:len(statements)-1], last.Expression, nil
}

func tuple(items []string) string {
	if len(items) == 1 {
		return items[0]
	}
	return "(" + strings.Join(items, ", ") + ")"
}

func tupleType(items []string) string {
	if len(items) == 1 {
		return "(" + items[0] + ")"
	}
	return "(" + strings.Join(items, " × ") + ")"
}

// ---- statements ----

// block emits statements as do-lines at the current indent.
func (em *emitter) block(statements []ast.Statement, lines *[]string) error {
	for _, stmt := range statements {
		if err := em.statement(stmt, lines); err != nil {
			return err
		}
	}
	return nil
}

// statement emits one statement, then writes every span window the
// statement rebound back into its owner, transitively, so the owner's
// value agrees with the compiled program where the window aliased it.
func (em *emitter) statement(stmt ast.Statement, lines *[]string) error {
	if err := em.statementInner(stmt, lines); err != nil {
		return err
	}
	em.writeBack(em.assignedOuter(&ast.BlockExpression{Block: &ast.BlockStatement{Statements: []ast.Statement{stmt}}}), lines)
	return nil
}

// writeBack emits the write-back of every window among the written names
// into its owner, and of that owner into its own owner, innermost window
// first: a window of a window must reach its parent before the parent is
// copied outward, or the outer owner receives the parent's stale value.
// Windows at one depth are siblings the borrow checker proved disjoint
// (docs/spec/50-borrowing.md section 7), so their order does not matter.
func (em *emitter) writeBack(written []string, lines *[]string) {
	pending := append([]string(nil), written...)
	seen := map[string]bool{}
	var windows []string
	for len(pending) > 0 {
		name := pending[0]
		pending = pending[1:]
		if seen[name] {
			continue
		}
		seen[name] = true
		alias, ok := em.scope.alias(name)
		if !ok {
			continue
		}
		windows = append(windows, name)
		pending = append(pending, alias.owner)
	}
	sort.SliceStable(windows, func(i, j int) bool {
		return em.scope.aliasDepth(windows[i]) > em.scope.aliasDepth(windows[j])
	})
	for _, name := range windows {
		alias, _ := em.scope.alias(name)
		em.writeWindow(name, alias, lines)
	}
}

func (em *emitter) writeWindow(name string, alias spanAlias, lines *[]string) {
	if alias.whole {
		*lines = append(*lines, fmt.Sprintf("%slet %s := %s", em.indent, ident(alias.owner), ident(name)))
	} else {
		*lines = append(*lines, fmt.Sprintf("%slet %s := ((%s.extract 0 %s) ++ %s ++ (%s.extract (%s + %s.size) %s.size))",
			em.indent, ident(alias.owner), ident(alias.owner), alias.low, ident(name), ident(alias.owner), alias.low, ident(name), ident(alias.owner)))
	}
}

func (em *emitter) statementInner(stmt ast.Statement, lines *[]string) error {
	var hoisted []string
	em.hoisted = &hoisted
	defer func() { em.hoisted = nil }()
	emit := func(format string, args ...any) {
		*lines = append(*lines, hoisted...)
		hoisted = nil
		*lines = append(*lines, em.indent+fmt.Sprintf(format, args...))
	}
	switch s := stmt.(type) {
	case *ast.VariableDeclaration:
		var typ string
		var err error
		if s.Type != nil {
			typ, err = em.leanType(s.Type)
		} else if declared := em.env.CheckedDeclarationType(s); declared != nil {
			typ, err = em.leanTypeOf(declared)
		} else {
			err = fmt.Errorf("declaration %s has no type", s.Name.Value)
		}
		if err != nil {
			return err
		}
		if s.Value == nil {
			emit("let %s : %s := %s", ident(s.Name.Value), typ, em.initialValue(s.Type, typ))
		} else {
			term, err := em.expr(s.Value, typ)
			if err != nil {
				return err
			}
			emit("let %s : %s := %s", ident(s.Name.Value), typ, term)
		}
		em.scope.declare(s.Name.Value, typ)
		switch em.declaredBorrow(s) {
		case borrowRecord:
			// A record holding a span aliases the storage its field was
			// built from; a local one would be a copy whose stores never
			// reach that storage (docs/spec/95-extraction.md section 3a).
			return fmt.Errorf("local %s holds a writable span in a record, which is outside the extracted subset (its stores would not reach the storage the span borrows; take the record as a parameter)", s.Name.Value)
		case borrowSpan:
			em.scope.markSpan(s.Name.Value)
			if s.Value == nil {
				// The zero span: no storage, so nothing to alias.
				return nil
			}
			owner, low, whole := spanWindow(s.Value)
			if owner == "" {
				return fmt.Errorf("span %s = %s is outside the extracted subset: its owner is not tracked (a writable window is `owner[a:b]`, `subslice(owner, a, n)`, `span(&owner)`, or a span variable; a span returned by a call, chosen by a conditional, or read from a field is not modeled)", s.Name.Value, s.Value.String())
			}
			if _, known := em.scope.lookup(owner); !known {
				return fmt.Errorf("span %s = %s is outside the extracted subset: its owner %s is not a variable in scope", s.Name.Value, s.Value.String(), owner)
			}
			alias := spanAlias{owner: owner, whole: whole}
			if !whole {
				alias.low = ident(s.Name.Value) + "_lo"
				if em.userNames[s.Name.Value+"_lo"] {
					return fmt.Errorf("window %s needs the name %s for its start, which the function declares itself; this is outside the extracted subset", s.Name.Value, alias.low)
				}
				// The start was rendered once inside the window's value; a
				// start that calls a function would run the call twice.
				before := len(hoisted)
				lowTerm, err := em.indexTerm(low)
				if err != nil {
					return err
				}
				if len(hoisted) != before {
					return fmt.Errorf("window %s starts at %s, which calls a function; this is outside the extracted subset (bind the start to a local first)", s.Name.Value, low.String())
				}
				emit("let %s : Nat := %s", alias.low, lowTerm)
				em.scope.declare(s.Name.Value+"_lo", "Nat")
			}
			em.scope.declareAlias(s.Name.Value, alias)
		}
		return nil
	case *ast.AssignmentStatement:
		typ, ok := em.scope.lookup(s.Name.Value)
		if !ok {
			return fmt.Errorf("assignment to unknown variable %s", s.Name.Value)
		}
		if em.scope.isSpan(s.Name.Value) {
			// Rebinding a borrow would change what it aliases; the write-back
			// is fixed at the declaration.
			return fmt.Errorf("rebinding the span %s is outside the extracted subset (a writable borrow keeps the owner it was declared with)", s.Name.Value)
		}
		term, err := em.expr(s.Value, typ)
		if err != nil {
			return err
		}
		emit("let %s := %s", ident(s.Name.Value), term)
		return nil
	case *ast.IndexAssignmentStatement:
		root, term, err := em.assignment(s.Target, s.Value)
		if err != nil {
			return err
		}
		emit("let %s := %s", ident(root), term)
		return nil
	case *ast.WhileStatement:
		return em.whileStatement(s, lines, &hoisted)
	case *ast.ExpressionStatement:
		if match, ok := s.Expression.(*ast.MatchExpression); ok && (isBoolConditional(match) || isIntegerMatch(match)) {
			return em.conditionalStatement(match, lines, &hoisted)
		}
		if match, ok := s.Expression.(*ast.MatchExpression); ok && isVariantMatch(match) {
			return em.matchStatement(match, lines, &hoisted)
		}
		if call, ok := s.Expression.(*ast.InvocationExpression); ok {
			if callee, isIdent := call.Function.(*ast.Identifier); isIdent && callee.Value == "assert" && len(call.Arguments) == 1 {
				cond, err := em.expr(call.Arguments[0], "Bool")
				if err != nil {
					return err
				}
				emit("let () ← (if %s then pure () else none)", cond)
				return nil
			}
			// assert_eq / assert_ne trap exactly when the comparison fails; the
			// values they would print are not part of the model.
			if callee, isIdent := call.Function.(*ast.Identifier); isIdent && (callee.Value == "assert_eq" || callee.Value == "assert_ne") && len(call.Arguments) == 2 {
				got, err := em.expr(call.Arguments[0], "")
				if err != nil {
					return err
				}
				want, err := em.expr(call.Arguments[1], "")
				if err != nil {
					return err
				}
				if callee.Value == "assert_eq" {
					emit("let () ← (if %s == %s then pure () else none)", got, want)
				} else {
					emit("let () ← (if %s == %s then none else pure ())", got, want)
				}
				return nil
			}
			// A call in statement position is evaluated for its span effects.
			if window, owner := em.directWindow(call); window != nil && em.scope.isSpan(owner) {
				if err := em.windowStatement(call, window, owner); err != nil {
					return err
				}
			} else if _, err := em.expr(call, ""); err != nil {
				return err
			}
			*lines = append(*lines, hoisted...)
			return nil
		}
		return fmt.Errorf("expression statement %s is outside the extracted subset", s.Expression.String())
	case *ast.BlockStatement:
		return em.block(s.Statements, lines)
	case *ast.FunctionStatement:
		// A template declared in the body is no statement of it: the
		// checker has made each call of it a call of an instance, which is
		// a function of the program and is extracted as one where the
		// extraction reaches it (docs/spec/20-types.md section 11.2). The
		// function around a generic function that a body declares was
		// outside the subset, where the same generic function at package
		// level left it in.
		if typechecker.DeclaresTemplate(s) {
			return nil
		}
	}
	return fmt.Errorf("statement %T is outside the extracted subset", stmt)
}

// initialValue is the zero value of a declared-without-initializer binding.
func (em *emitter) initialValue(typeExpr ast.Expression, leanType string) string {
	if index, ok := typeExpr.(*ast.IndexExpression); ok && !index.Dot {
		if length, isLiteral := index.Index.(*ast.IntegerLiteral); isLiteral {
			element, _ := elementOf(leanType)
			return fmt.Sprintf("Array.replicate %d %s", length.Value, zeroOf(element))
		}
	}
	return zeroOf(leanType)
}

func (em *emitter) recordFieldType(recordType, field string) (string, error) {
	adt, ok := em.records[recordType]
	if !ok {
		return "", fmt.Errorf("%s is not an extracted record", recordType)
	}
	record := adt.Variants[0].Literal.(*ast.RecordLiteral)
	for _, f := range record.FieldOrder {
		if f.Name == field {
			return em.leanType(f.Value)
		}
	}
	return "", fmt.Errorf("record %s has no field %s", recordType, field)
}

func isBoolConditional(match *ast.MatchExpression) bool {
	if len(match.Arms) != 2 {
		return false
	}
	for _, arm := range match.Arms {
		literal, ok := arm.Pattern.(*ast.LiteralPattern)
		if !ok {
			return false
		}
		if _, isBool := literal.Value.(*ast.Boolean); !isBool {
			return false
		}
	}
	return true
}

// isIntegerMatch recognizes a match on integer constants: every arm but
// the last a literal pattern over an integer, the last a literal or the
// wildcard. It extracts as a chain of equality tests against the scrutinee
// (docs/spec/95-extraction.md section 2).
func isIntegerMatch(match *ast.MatchExpression) bool {
	if len(match.Arms) < 2 {
		return false
	}
	for i, arm := range match.Arms {
		switch pattern := arm.Pattern.(type) {
		case *ast.LiteralPattern:
			if _, isInt := pattern.Value.(*ast.IntegerLiteral); !isInt {
				return false
			}
		case *ast.WildcardPattern:
			if i != len(match.Arms)-1 {
				return false
			}
		case *ast.BindingPattern:
			// The parser spells `_` as a binding named "_"; a real binding
			// names the scrutinee and stays outside the subset.
			if i != len(match.Arms)-1 || pattern.Name == nil || pattern.Name.Value != "_" {
				return false
			}
		default:
			return false
		}
	}
	return true
}

// branch is one guarded arm of a conditional chain; the final arm has no
// condition.
type branch struct {
	cond string
	body ast.Expression
}

// branches renders a Bool conditional or an integer-constant match as a
// chain of guarded arms ending in the unguarded one.
func (em *emitter) branches(match *ast.MatchExpression) ([]branch, error) {
	if isBoolConditional(match) {
		trueBody, falseBody := match.Arms[0].Body, match.Arms[1].Body
		if literal := match.Arms[0].Pattern.(*ast.LiteralPattern).Value.(*ast.Boolean); !literal.Value {
			trueBody, falseBody = falseBody, trueBody
		}
		cond, err := em.expr(match.Scrutinee, "Bool")
		if err != nil {
			return nil, err
		}
		return []branch{{cond, trueBody}, {"", falseBody}}, nil
	}
	typ := em.checkedLeanType(match.Scrutinee)
	scrutinee, err := em.expr(match.Scrutinee, typ)
	if err != nil {
		return nil, err
	}
	var chain []branch
	for i, arm := range match.Arms {
		if i == len(match.Arms)-1 {
			// The last arm is the else, whether a wildcard or the closing
			// literal of an exhaustive match.
			chain = append(chain, branch{"", arm.Body})
			break
		}
		literal := arm.Pattern.(*ast.LiteralPattern).Value.(*ast.IntegerLiteral)
		chain = append(chain, branch{fmt.Sprintf("(%s == %s)", scrutinee, literalTerm(literal.Value, typ)), arm.Body})
	}
	return chain, nil
}

// conditionalStatement emits a Bool conditional or integer-constant match
// whose arms are blocks: the variables any arm assigns are rebound from the
// chosen arm, through a chain of `if ... then (do ...) else if ...`.
func (em *emitter) conditionalStatement(match *ast.MatchExpression, lines *[]string, hoisted *[]string) error {
	chain, err := em.branches(match)
	if err != nil {
		return err
	}
	*lines = append(*lines, *hoisted...)
	*hoisted = nil
	var bodies []ast.Expression
	for _, b := range chain {
		bodies = append(bodies, b.body)
	}
	written := em.assignedOuter(bodies...)
	outs := tuple(identAll(written))
	if len(written) == 0 {
		outs = "()"
	}
	for i, b := range chain {
		switch {
		case i == 0:
			*lines = append(*lines, fmt.Sprintf("%slet %s ← (if %s then (do", em.indent, outs, b.cond))
		case b.cond != "":
			*lines = append(*lines, fmt.Sprintf("%s  else if %s then (do", em.indent, b.cond))
		default:
			*lines = append(*lines, em.indent+"  else (do")
		}
		saved := em.indent
		em.indent = saved + "    "
		var armLines []string
		if err := em.branchBody(b.body, &armLines); err != nil {
			return err
		}
		armLines = append(armLines, em.indent+"pure "+outs+")")
		em.indent = saved
		*lines = append(*lines, armLines...)
	}
	last := len(*lines) - 1
	(*lines)[last] += ")"
	return nil
}

// branchBody emits a conditional arm: a block's statements, or a single
// expression (evaluated for effects only in statement position).
func (em *emitter) branchBody(body ast.Expression, lines *[]string) error {
	switch b := body.(type) {
	case *ast.BlockExpression:
		if b.Block == nil {
			return nil
		}
		inner := newScope(em.scope)
		em.scope = inner
		err := em.block(b.Block.Statements, lines)
		em.scope = inner.outer
		return err
	case *ast.MatchExpression:
		if isBoolConditional(b) || isIntegerMatch(b) {
			var hoisted []string
			return em.conditionalStatement(b, lines, &hoisted)
		}
		if isVariantMatch(b) {
			var hoisted []string
			return em.matchStatement(b, lines, &hoisted)
		}
	}
	return fmt.Errorf("conditional arm %s is outside the extracted subset in statement position", body.String())
}

// whileStatement emits a loop as a fuel-indexed helper taking every outer
// variable the loop reads and returning every outer variable it writes.
func (em *emitter) whileStatement(loop *ast.WhileStatement, lines *[]string, hoisted *[]string) error {
	em.loops++
	name := fmt.Sprintf("%s.loop%d", em.fnName, em.loops)
	reads := em.referencedOuter(loop.Condition, &ast.BlockExpression{Block: loop.Body})
	// The condition is evaluated every iteration, so a call in it that
	// writes a span or package state is a write of the loop.
	writes := em.assignedOuter(loop.Condition, &ast.BlockExpression{Block: loop.Body})
	// Parameters: every referenced outer variable, in scope order.
	var params []string
	for _, v := range reads {
		typ, _ := em.scope.lookup(v)
		params = append(params, fmt.Sprintf("(%s : %s)", ident(v), typ))
	}
	var resultTypes []string
	for _, v := range writes {
		typ, _ := em.scope.lookup(v)
		resultTypes = append(resultTypes, typ)
	}
	outs := tuple(identAll(writes))
	if len(writes) == 0 {
		outs = "()"
		resultTypes = []string{"Unit"}
	}

	// The helper body is emitted in a scope holding only its parameters.
	savedScope, savedIndent, savedHoisted := em.scope, em.indent, em.hoisted
	helperScope := newScope(nil)
	for _, v := range reads {
		typ, _ := savedScope.lookup(v)
		helperScope.declare(v, typ)
		if savedScope.isSpan(v) {
			helperScope.markSpan(v)
		}
	}
	em.scope = newScope(helperScope)
	em.indent = "    "
	var condHoisted []string
	em.hoisted = &condHoisted
	cond, err := em.expr(loop.Condition, "Bool")
	em.hoisted = nil
	if err != nil {
		em.scope, em.indent, em.hoisted = savedScope, savedIndent, savedHoisted
		return err
	}
	em.writeBack(em.assignedOuter(loop.Condition), &condHoisted)
	var bodyLines []string
	em.indent = "      "
	if err := em.block(loop.Body.Statements, &bodyLines); err != nil {
		em.scope, em.indent, em.hoisted = savedScope, savedIndent, savedHoisted
		return err
	}
	em.scope, em.indent, em.hoisted = savedScope, savedIndent, savedHoisted

	var helper strings.Builder
	fmt.Fprintf(&helper, "def %s %s : Nat → Option %s\n", name, strings.Join(params, " "), tupleType(resultTypes))
	helper.WriteString("  | 0 => none\n")
	helper.WriteString("  | fuel + 1 => do\n")
	for _, line := range condHoisted {
		helper.WriteString(line + "\n")
	}
	fmt.Fprintf(&helper, "    if %s then do\n", cond)
	for _, line := range bodyLines {
		helper.WriteString(line + "\n")
	}
	fmt.Fprintf(&helper, "      %s %s fuel\n", name, strings.Join(identAll(reads), " "))
	fmt.Fprintf(&helper, "    else pure %s\n", outs)
	em.helpers = append(em.helpers, helper.String())

	*lines = append(*lines, *hoisted...)
	*hoisted = nil
	*lines = append(*lines, fmt.Sprintf("%slet %s ← %s %s fuel", em.indent, outs, name, strings.Join(identAll(reads), " ")))
	return nil
}

// assignedOuter lists the variables in the current scope chain that the
// given expressions assign (directly, by element or field, or as a span
// argument), in scope order.
func (em *emitter) assignedOuter(bodies ...ast.Expression) []string {
	written := map[string]bool{}
	declaredInside := map[string]bool{}
	for _, body := range bodies {
		walkStatements(body, func(stmt ast.Statement) {
			switch s := stmt.(type) {
			case *ast.VariableDeclaration:
				declaredInside[s.Name.Value] = true
			case *ast.AssignmentStatement:
				written[s.Name.Value] = true
			case *ast.IndexAssignmentStatement:
				if root := rootIdentifier(s.Target); root != "" {
					written[root] = true
				}
			}
		})
		walkExpressions(body, func(e ast.Expression) {
			if call, ok := e.(*ast.InvocationExpression); ok {
				for _, owner := range em.callWrites(call) {
					written[owner] = true
				}
			}
		})
	}
	// A write to a span window is a write to its owner (and the owner's
	// owner): windows declared in scope and windows declared inside the
	// bodies both count.
	// A name may be declared as a window more than once inside the bodies
	// (sibling blocks), over different owners: every one counts.
	aliases := map[string][]string{}
	for _, body := range bodies {
		walkStatements(body, func(stmt ast.Statement) {
			if decl, ok := stmt.(*ast.VariableDeclaration); ok && em.declaredBorrow(decl) == borrowSpan {
				if owner, _, _ := spanWindow(decl.Value); owner != "" {
					aliases[decl.Name.Value] = append(aliases[decl.Name.Value], owner)
				}
			}
		})
	}
	for changed := true; changed; {
		changed = false
		for name := range written {
			owners := aliases[name]
			if alias, inScope := em.scope.alias(name); inScope {
				owners = append(append([]string(nil), owners...), alias.owner)
			}
			for _, owner := range owners {
				if !written[owner] {
					written[owner] = true
					changed = true
				}
			}
		}
	}
	var result []string
	for _, name := range em.scope.ordered() {
		if written[name] && !declaredInside[name] {
			result = append(result, name)
		}
	}
	return result
}

// borrowKind classifies a local declaration by what it borrows.
type borrowKind int

const (
	borrowNone   borrowKind = iota
	borrowSpan              // a writable span [*]T
	borrowRecord            // a record with a span field
)

// declaredBorrow reports whether a local declaration binds a writable
// borrow, from its annotation or, for an inferred declaration, from the
// checked type.
func (em *emitter) declaredBorrow(decl *ast.VariableDeclaration) borrowKind {
	if decl.Type != nil {
		if isSpanType(decl.Type) {
			return borrowSpan
		}
		if em.isThreadedType(decl.Type) {
			return borrowRecord
		}
		return borrowNone
	}
	switch t := em.env.CheckedDeclarationType(decl).(type) {
	case *typechecker.ArrayType:
		if t.IsSpan {
			return borrowSpan
		}
	case *typechecker.RecordType:
		if em.recordHasSpan(t.Name) {
			return borrowRecord
		}
	}
	return borrowNone
}

// spanWindow recognizes the window forms a span variable is declared as:
// owner[lo:hi] and subslice(owner, lo, n) (low is the lo expression, a
// literal 0 for an open start), span(&owner), and a span variable itself
// (the whole owner). Any other initializer has no tracked owner.
func spanWindow(value ast.Expression) (owner string, low ast.Expression, whole bool) {
	switch v := value.(type) {
	case *ast.Identifier:
		return v.Value, nil, true
	case *ast.SliceExpression:
		if id, ok := v.Seq.(*ast.Identifier); ok {
			if v.Low == nil {
				return id.Value, &ast.IntegerLiteral{Value: 0}, false
			}
			return id.Value, v.Low, false
		}
	case *ast.InvocationExpression:
		callee, ok := v.Function.(*ast.Identifier)
		if !ok {
			return "", nil, false
		}
		if callee.Value == "span" && len(v.Arguments) == 1 {
			if o := addressOf(v.Arguments[0]); o != "" {
				return o, nil, true
			}
		}
		if callee.Value == "subslice" && len(v.Arguments) == 3 {
			if id, isIdent := v.Arguments[0].(*ast.Identifier); isIdent {
				return id.Value, v.Arguments[1], false
			}
		}
	}
	return "", nil, false
}

// referencedOuter lists the outer variables the expressions mention.
func (em *emitter) referencedOuter(bodies ...ast.Expression) []string {
	mentioned := map[string]bool{}
	for _, body := range bodies {
		walkExpressions(body, func(e ast.Expression) {
			if id, ok := e.(*ast.Identifier); ok {
				mentioned[id.Value] = true
			}
			if call, ok := e.(*ast.InvocationExpression); ok {
				touched, _ := em.callState(call)
				for _, g := range touched {
					mentioned[g] = true
				}
			}
		})
		walkStatements(body, func(stmt ast.Statement) {
			switch s := stmt.(type) {
			case *ast.AssignmentStatement:
				mentioned[s.Name.Value] = true
			case *ast.IndexAssignmentStatement:
				if root := rootIdentifier(s.Target); root != "" {
					mentioned[root] = true
				}
			}
		})
	}
	// Writing back a window mentions its owner and its start.
	for _, name := range em.assignedOuter(bodies...) {
		if alias, ok := em.scope.alias(name); ok {
			mentioned[alias.owner] = true
			if !alias.whole {
				mentioned[name+"_lo"] = true
			}
		}
	}
	var result []string
	for _, name := range em.scope.ordered() {
		if mentioned[name] {
			result = append(result, name)
		}
	}
	return result
}

func rootIdentifier(expr ast.Expression) string {
	switch e := expr.(type) {
	case *ast.Identifier:
		return e.Value
	case *ast.IndexExpression:
		return rootIdentifier(e.Left)
	}
	return ""
}

// callWrites names every owner a call rebinds: the operands of inline
// span(&owner) arguments, and for a call to an extracted function the owner
// behind every argument at a span parameter — a bare span variable or a
// view/span of one — exactly the set the hoisted call rebinds
// (`let (r, items) ← f items ...`). Omitting the span-variable case dropped
// such writes from loop and arm write sets (oak #186).
func (em *emitter) callWrites(call *ast.InvocationExpression) []string {
	owners := spanArguments(call)
	if _, owner := em.directWindow(call); owner != "" {
		owners = append(owners, owner)
	}
	_, state := em.callState(call)
	owners = append(owners, state...)
	route, routed := em.routes[em.fnKey][call]
	if !routed {
		return owners
	}
	fn, known := em.functions[route.target]
	if !known || len(functionParams(fn)) != len(route.arguments) {
		return owners
	}
	params := functionParams(fn)
	for i, arg := range route.arguments {
		if !em.isThreadedType(params[i].Type) {
			continue
		}
		owner := addressOf(argOperand(arg))
		if owner == "" {
			if id, isIdent := arg.(*ast.Identifier); isIdent {
				owner = id.Value
			}
		}
		if owner != "" {
			owners = append(owners, owner)
		}
	}
	return owners
}

// spanArguments names the owners a call writes through span(&owner)
// arguments or span variables.
func spanArguments(call *ast.InvocationExpression) []string {
	var owners []string
	for _, arg := range call.Arguments {
		if inner, ok := arg.(*ast.InvocationExpression); ok {
			if callee, isIdent := inner.Function.(*ast.Identifier); isIdent && callee.Value == "span" && len(inner.Arguments) == 1 {
				if owner := addressOf(inner.Arguments[0]); owner != "" {
					owners = append(owners, owner)
				}
			}
		}
	}
	return owners
}

func addressOf(expr ast.Expression) string {
	prefix, ok := expr.(*ast.PrefixExpression)
	if !ok || prefix.Operator != "&" {
		return ""
	}
	if id, isIdent := prefix.Right.(*ast.Identifier); isIdent {
		return id.Value
	}
	return ""
}

// A standalone call with a single span parameter has no sibling arguments
// to alias or reorder. A pure callee with respect to package state also has
// no implicit global argument that could alias the owner.
func (em *emitter) directWindow(call *ast.InvocationExpression) (*ast.InvocationExpression, string) {
	if len(call.Arguments) != 1 || (call.CheckedBinding != ast.CallPackageBinding && call.CheckedBinding != ast.CallSelf) {
		return nil, ""
	}
	window, ok := call.Arguments[0].(*ast.InvocationExpression)
	if !ok || window.CheckedBinding != ast.CallIntrinsic {
		return nil, ""
	}
	callee, ok := window.Function.(*ast.Identifier)
	if !ok || callee.Value != "subslice" || len(window.Arguments) != 3 {
		return nil, ""
	}
	route, ok := em.routes[em.fnKey][call]
	if !ok || len(em.touched[route.target]) != 0 {
		return nil, ""
	}
	fn := em.functions[route.target]
	if fn == nil || fn.Receiver != nil || len(fn.Parameters) != 1 || !isSpanType(fn.Parameters[0].Type) {
		return nil, ""
	}
	owner, ok := window.Arguments[0].(*ast.Identifier)
	if !ok {
		return nil, ""
	}
	return window, owner.Value
}

// Bind the offset before forming the window, use the normal threaded call,
// then splice the returned array into the owner. The surrounding statement
// handles transitive writeback if the owner itself is a named window.
func (em *emitter) windowStatement(call, window *ast.InvocationExpression, owner string) error {
	preparations := len(*em.hoisted)
	start, err := em.indexTerm(window.Arguments[1])
	if err != nil {
		return err
	}
	count, err := em.indexTerm(window.Arguments[2])
	if err != nil {
		return err
	}
	if len(*em.hoisted) != preparations {
		return fmt.Errorf("writable argument %s has a bound that needs a do binding, which is outside the extracted subset (bind the bounds to locals first)", window.String())
	}
	low, part := em.freshTemp(), em.freshTemp()
	*em.hoisted = append(*em.hoisted,
		fmt.Sprintf("%slet %s : Nat := %s", em.indent, low, start),
		fmt.Sprintf("%slet %s := (%s.extract %s (%s + %s))", em.indent, part, ident(owner), low, low, count))
	route := em.routes[em.fnKey][call]
	if _, err := em.bindCall(route.target, em.defName(em.functions[route.target]), []string{part}, []string{part}); err != nil {
		return err
	}
	em.writeWindow(part, spanAlias{owner: owner, low: low}, em.hoisted)
	return nil
}

// ---- expressions ----

// expr renders an expression as a pure Lean term; calls are hoisted into
// the current statement's preceding lines. want is the Lean type the
// context expects, used to type integer literals.
// arrayLiteralTerm renders an array literal. Lean elaborates `#[...]`
// through a nested list literal, so a long table (a 2048-entry CRC table)
// exceeds the default recursion depth as one literal; it is emitted as a
// concatenation of chunks instead, which denotes the same array.
func arrayLiteralTerm(terms []string, element string) string {
	const chunk = 128
	if len(terms) <= chunk {
		return fmt.Sprintf("(#[%s] : Array %s)", strings.Join(terms, ", "), element)
	}
	var chunks []string
	for start := 0; start < len(terms); start += chunk {
		end := start + chunk
		if end > len(terms) {
			end = len(terms)
		}
		chunks = append(chunks, fmt.Sprintf("#[%s]", strings.Join(terms[start:end], ", ")))
	}
	return fmt.Sprintf("((%s) : Array %s)", strings.Join(chunks, " ++ "), element)
}

// literalTerm renders an integer literal at a Lean type. The parser stores
// every literal in an int64, so an unsigned constant above 2^63 - 1 arrives
// wrapped negative and is printed back as the unsigned value it spells.
func literalTerm(value int64, typ string) string {
	if value < 0 && strings.HasPrefix(typ, "UInt") {
		return fmt.Sprintf("(%d : %s)", uint64(value), typ)
	}
	return fmt.Sprintf("(%d : %s)", value, typ)
}

// leanIntWidth is the bit width of a Lean fixed-width integer type name,
// and whether it is signed.
func leanIntWidth(name string) (int, bool, bool) {
	switch name {
	case "UInt8":
		return 8, false, true
	case "UInt16":
		return 16, false, true
	case "UInt32":
		return 32, false, true
	case "UInt64":
		return 64, false, true
	case "Int8":
		return 8, true, true
	case "Int16":
		return 16, true, true
	case "Int32":
		return 32, true, true
	case "Int64":
		return 64, true, true
	}
	return 0, false, false
}

// expr renders an expression where a value of Lean type `want` is expected
// (or "" when the context fixes nothing). Oak widens a narrower integer of
// the same signedness implicitly (docs/spec/20-types.md section 11.1); the
// extraction makes that widening explicit with the `toUIntN`/`toIntN` of
// the wanted type, since Lean has no such coercion.
func (em *emitter) expr(expr ast.Expression, want string) (string, error) {
	term, err := em.exprValue(expr, want)
	if err != nil {
		return "", err
	}
	wantBits, wantSigned, wantInt := leanIntWidth(want)
	if !wantInt {
		return term, nil
	}
	have := em.checkedLeanType(expr)
	haveBits, haveSigned, haveInt := leanIntWidth(have)
	if !haveInt || have == want || haveSigned != wantSigned || haveBits >= wantBits {
		return term, nil
	}
	return fmt.Sprintf("(%s.to%s)", term, want), nil
}

func (em *emitter) exprValue(expr ast.Expression, want string) (string, error) {
	switch e := expr.(type) {
	case *ast.StringLiteral:
		// Preserve the decoded bytes, including arbitrary bytes of a literal
		// projected directly by str_bytes (docs/spec/10-syntax.md §2a).
		bytes := make([]string, len(e.Value))
		for i := 0; i < len(e.Value); i++ {
			bytes[i] = fmt.Sprintf("%d", e.Value[i])
		}
		return fmt.Sprintf("(#[%s] : Array UInt8)", strings.Join(bytes, ", ")), nil
	case *ast.IntegerLiteral:
		typ := want
		if checked := em.checkedLeanType(e); checked != "" {
			typ = checked
		}
		if typ == "" {
			return "", fmt.Errorf("integer literal %d has no type in context", e.Value)
		}
		return literalTerm(e.Value, typ), nil
	case *ast.FloatLiteral:
		typ := want
		if checked := em.checkedLeanType(e); checked != "" {
			typ = checked
		}
		return floatLiteralTerm(e.Text, typ)
	case *ast.Boolean:
		if e.Value {
			return "true", nil
		}
		return "false", nil
	case *ast.Identifier:
		if e.Value == "value" && em.valueBinding != "" {
			// A refinement's predicate, read at the value it guards.
			return em.valueBinding, nil
		}
		if _, ok := em.scope.lookup(e.Value); !ok {
			if _, isGlobal := em.globals[e.Value]; isGlobal {
				em.usedGlobals[e.Value] = true
				return ident(e.Value), nil
			}
			return "", fmt.Errorf("identifier %s is not a variable in scope", e.Value)
		}
		return ident(e.Value), nil
	case *ast.PrefixExpression:
		switch e.Operator {
		case "!":
			inner, err := em.expr(e.Right, "Bool")
			if err != nil {
				return "", err
			}
			return "(!" + inner + ")", nil
		case "-":
			typ := em.checkedLeanType(e)
			if typ == "" {
				typ = want
			}
			inner, err := em.expr(e.Right, typ)
			if err != nil {
				return "", err
			}
			if isFloatLean(typ) {
				// Negation flips the sign bit (section 11.3.5); `0 - x` would
				// give +0 for x = +0.
				if em.options.BitFloats && typ == "Float32" {
					em.usesFloatOps = true
					return "(Oak.FloatOps.neg32 " + inner + ")", nil
				}
				return "(-" + inner + ")", nil
			}
			return "(0 - " + inner + ")", nil
		case "^":
			// Bitwise complement over the operand's width.
			typ := em.checkedLeanType(e)
			if typ == "" {
				typ = want
			}
			inner, err := em.expr(e.Right, typ)
			if err != nil {
				return "", err
			}
			return "(~~~" + inner + ")", nil
		}
		return "", fmt.Errorf("prefix %s is outside the extracted subset", e.Operator)
	case *ast.InfixExpression:
		return em.infix(e, want)
	case *ast.IndexExpression:
		if e.Dot {
			field, ok := e.Index.(*ast.Identifier)
			if !ok {
				return "", fmt.Errorf("field access %s is outside the extracted subset", e.String())
			}
			base, err := em.expr(e.Left, "")
			if err != nil {
				return "", err
			}
			return base + "." + ident(field.Value), nil
		}
		base, err := em.expr(e.Left, "")
		if err != nil {
			return "", err
		}
		element := em.elementTypeOf(e.Left)
		if element == "" {
			return "", fmt.Errorf("indexing %s: element type unknown", e.Left.String())
		}
		index, err := em.indexTerm(e.Index)
		if err != nil {
			return "", err
		}
		return fmt.Sprintf("(%s.getD %s %s)", base, index, zeroOf(element)), nil
	case *ast.SliceExpression:
		base, err := em.expr(e.Seq, "")
		if err != nil {
			return "", err
		}
		low := "0"
		if e.Low != nil {
			if low, err = em.indexTerm(e.Low); err != nil {
				return "", err
			}
		}
		high := base + ".size"
		if e.High != nil {
			if high, err = em.indexTerm(e.High); err != nil {
				return "", err
			}
		}
		return fmt.Sprintf("(%s.extract %s %s)", base, low, high), nil
	case *ast.ArrayLiteral:
		// [N]T{ e1, ..., eN } is the Lean array literal; the element type
		// comes from the literal's own type, else from the context.
		arrayType := want
		if e.Type != nil {
			typ, err := em.leanType(e.Type)
			if err != nil {
				return "", err
			}
			arrayType = typ
		}
		element, isArray := elementOf(arrayType)
		if !isArray {
			if checked := em.checkedLeanType(e); checked != "" {
				element, isArray = elementOf(checked)
			}
		}
		if !isArray {
			return "", fmt.Errorf("array literal has no element type in context")
		}
		terms := make([]string, 0, len(e.Elements))
		for _, item := range e.Elements {
			term, err := em.expr(item, element)
			if err != nil {
				return "", err
			}
			terms = append(terms, term)
		}
		return arrayLiteralTerm(terms, element), nil
	case *ast.RecordLiteral:
		if e.TypeName == nil {
			return "", fmt.Errorf("record literal without a type name is outside the extracted subset")
		}
		var fields []string
		for _, field := range e.FieldOrder {
			fieldType, err := em.recordFieldType(e.TypeName.Value, field.Name)
			if err != nil {
				return "", err
			}
			term, err := em.expr(field.Value, fieldType)
			if err != nil {
				return "", err
			}
			fields = append(fields, fmt.Sprintf("%s := %s", ident(field.Name), term))
		}
		return fmt.Sprintf("({ %s } : %s)", strings.Join(fields, ", "), ident(e.TypeName.Value)), nil
	case *ast.VariantExpression:
		return em.variant(e, want)
	case *ast.MatchExpression:
		variantMatch := isVariantMatch(e)
		if !isBoolConditional(e) && !isIntegerMatch(e) && !variantMatch {
			return "", fmt.Errorf("match %s is outside the extracted subset (Bool conditionals, integer-constant matches, and variant matches only)", e.String())
		}
		for _, arm := range e.Arms {
			if em.needsDo(arm.Body) {
				return em.doValue(e, want)
			}
		}
		if variantMatch {
			return em.matchValue(e, want)
		}
		chain, err := em.branches(e)
		if err != nil {
			return "", err
		}
		var out strings.Builder
		out.WriteString("(")
		for i, b := range chain {
			value, err := em.armValue(b.body, want)
			if err != nil {
				return "", err
			}
			if b.cond == "" {
				out.WriteString("else " + value)
				break
			}
			if i > 0 {
				out.WriteString("else ")
			}
			out.WriteString(fmt.Sprintf("if %s then %s ", b.cond, value))
		}
		out.WriteString(")")
		return out.String(), nil
	case *ast.BlockExpression:
		return em.armValue(e, want)
	case *ast.InvocationExpression:
		return em.call(e, want)
	case *ast.QuantifierExpression:
		return em.quantifier(e)
	}
	return "", fmt.Errorf("expression %T is outside the extracted subset", expr)
}

// armValue renders a value-position conditional arm: an expression, or a
// block whose only statement is its result.
func (em *emitter) armValue(body ast.Expression, want string) (string, error) {
	block, isBlock := body.(*ast.BlockExpression)
	if !isBlock {
		return em.expr(body, want)
	}
	if block.Block == nil || len(block.Block.Statements) != 1 {
		return "", fmt.Errorf("value-position block with statements must be bound through a do-block")
	}
	stmt, ok := block.Block.Statements[0].(*ast.ExpressionStatement)
	if !ok {
		return "", fmt.Errorf("value-position block with statements must be bound through a do-block")
	}
	return em.expr(stmt.Expression, want)
}

func (em *emitter) infix(e *ast.InfixExpression, want string) (string, error) {
	switch e.Operator {
	case "&&", "||":
		if em.needsDoIn(e.Right, true) {
			// Hoisted writes, calls and failed assertions in the right
			// operand belong only to the branch that evaluates it.
			yes, no := &ast.Boolean{Value: true}, &ast.Boolean{Value: false}
			var whenTrue, whenFalse ast.Expression = e.Right, no
			if e.Operator == "||" {
				whenTrue, whenFalse = yes, e.Right
			}
			return em.doValue(&ast.MatchExpression{
				Token: e.Token, Scrutinee: e.Left,
				Arms: []*ast.MatchArm{
					{Pattern: &ast.LiteralPattern{Value: yes}, Body: whenTrue},
					{Pattern: &ast.LiteralPattern{Value: no}, Body: whenFalse},
				},
			}, "Bool")
		}
		left, err := em.expr(e.Left, "Bool")
		if err != nil {
			return "", err
		}
		right, err := em.expr(e.Right, "Bool")
		if err != nil {
			return "", err
		}
		return fmt.Sprintf("(%s %s %s)", left, e.Operator, right), nil
	case "==", "!=", "<", "<=", ">", ">=":
		operand := em.checkedLeanType(e.Left)
		if operand == "" {
			operand = em.checkedLeanType(e.Right)
		}
		left, err := em.expr(e.Left, operand)
		if err != nil {
			return "", err
		}
		right, err := em.expr(e.Right, operand)
		if err != nil {
			return "", err
		}
		if em.options.BitFloats && operand == "Float32" {
			op := map[string]string{
				"==": "eq32", "!=": "ne32", "<": "lt32",
				"<=": "le32", ">": "gt32", ">=": "ge32",
			}[e.Operator]
			em.usesFloatOps = true
			return fmt.Sprintf("(Oak.FloatOps.%s %s %s)", op, left, right), nil
		}
		switch e.Operator {
		case "==":
			return fmt.Sprintf("(%s == %s)", left, right), nil
		case "!=":
			return fmt.Sprintf("(%s != %s)", left, right), nil
		}
		return fmt.Sprintf("(decide (%s %s %s))", left, e.Operator, right), nil
	case "&", "|", "^", "<<", ">>":
		// Bitwise operators over one fixed width. Oak traps on a shift count
		// reaching the operand width (10-syntax.md section 3b); Lean masks
		// the count, which is the same on every run that produced a result
		// (docs/spec/95-extraction.md section 3).
		typ := em.checkedLeanType(e)
		if typ == "" {
			typ = em.checkedLeanType(e.Left)
		}
		if typ == "" {
			typ = want
		}
		left, err := em.expr(e.Left, typ)
		if err != nil {
			return "", err
		}
		right, err := em.expr(e.Right, typ)
		if err != nil {
			return "", err
		}
		leanOp := map[string]string{"&": "&&&", "|": "|||", "^": "^^^", "<<": "<<<", ">>": ">>>"}[e.Operator]
		return fmt.Sprintf("(%s %s %s)", left, leanOp, right), nil
	case "+", "-", "*", "/", "%":
		typ := em.checkedLeanType(e)
		if typ == "" {
			typ = em.checkedLeanType(e.Left)
		}
		if typ == "" {
			typ = em.checkedLeanType(e.Right)
		}
		if typ == "" {
			typ = want
		}
		left, err := em.expr(e.Left, typ)
		if err != nil {
			return "", err
		}
		right, err := em.expr(e.Right, typ)
		if err != nil {
			return "", err
		}
		if em.options.BitFloats && typ == "Float32" {
			// The bit-level operations (docs/spec/95-extraction.md section
			// 3, "Seventh"): one rounding of the exact result, defined
			// over the bit pattern, so a theorem reaches the rounding.
			switch e.Operator {
			case "+":
				em.usesFloatOps = true
				return fmt.Sprintf("(Oak.FloatOps.add32 %s %s)", left, right), nil
			case "-":
				em.usesFloatOps = true
				return fmt.Sprintf("(Oak.FloatOps.sub32 %s %s)", left, right), nil
			case "*":
				em.usesFloatOps = true
				return fmt.Sprintf("(Oak.FloatOps.mul32 %s %s)", left, right), nil
			}
		}
		return fmt.Sprintf("(%s %s %s)", left, e.Operator, right), nil
	}
	return "", fmt.Errorf("operator %s is outside the extracted subset", e.Operator)
}

// indexTerm renders an index as a Nat.
func (em *emitter) indexTerm(index ast.Expression) (string, error) {
	if literal, ok := index.(*ast.IntegerLiteral); ok {
		return fmt.Sprintf("%d", literal.Value), nil
	}
	typ := em.checkedLeanType(index)
	if typ == "" {
		typ = "UInt32"
	}
	term, err := em.expr(index, typ)
	if err != nil {
		return "", err
	}
	return term + ".toNat", nil
}

// call renders a builtin or a user function call; user calls are hoisted.
func (em *emitter) call(call *ast.InvocationExpression, want string) (string, error) {
	if route, ok := em.routes[em.fnKey][call]; ok {
		fn := em.functions[route.target]
		if fn == nil {
			return "", fmt.Errorf("call to %s is outside the extracted subset", route.target)
		}
		return em.extractedCall(route.target, em.defName(fn), functionParams(fn), route.arguments)
	}
	if call.ResolvedMethod != "" {
		// recv.method(args): the method's definition applied to the
		// receiver first (docs/spec/90-backend.md).
		access, isDot := call.Function.(*ast.IndexExpression)
		fn, known := em.functions[call.ResolvedMethod]
		if !isDot || !access.Dot || !known {
			return "", fmt.Errorf("method call %s is outside the extracted subset", call.Function.String())
		}
		return em.extractedCall(call.ResolvedMethod, em.defName(fn), functionParams(fn), append([]ast.Expression{access.Left}, call.Arguments...))
	}
	if op := em.env.CheckedSIMDOperation(call); op != "" {
		return em.byteVectorCall(op, call)
	}
	callee, ok := call.Function.(*ast.Identifier)
	if !ok {
		return "", fmt.Errorf("call through %s is outside the extracted subset", call.Function.String())
	}
	// What the call is, the checker says (ast.CallBinding), before any
	// name below is read. A program may declare a refinement under the
	// name of a builtin type, `u8: type = u16 where value > 5`, and
	// `u8(x)` is then the checked construction of that refinement and no
	// conversion (docs/spec/20-types.md section 12). Read by its name
	// first, it was extracted as the conversion to eight bits, without
	// the predicate: a definition of another function than the program's.
	if call.CheckedBinding == ast.CallRefinement {
		if term, constructed, err := em.refinementConstruction(callee.Value, call); constructed {
			return term, err
		}
		return "", fmt.Errorf("the construction %s(...) of a refinement is outside the extracted subset", callee.Value)
	}
	switch callee.Value {
	case "str_bytes":
		// The bytes of a string are the string's carrier
		// (docs/spec/70-strings.md): no copy, no conversion.
		if len(call.Arguments) != 1 {
			return "", fmt.Errorf("str_bytes takes one argument")
		}
		return em.expr(call.Arguments[0], "Array UInt8")
	case "str_from_utf8":
		// A string from a view is the view's bytes when they are valid
		// UTF-8; the C helper traps otherwise, so the extraction yields no
		// result, like a failed refinement construction.
		if len(call.Arguments) != 1 {
			return "", fmt.Errorf("str_from_utf8 takes one argument")
		}
		value, err := em.expr(call.Arguments[0], "Array UInt8")
		if err != nil {
			return "", err
		}
		if em.hoisted == nil {
			return "", fmt.Errorf("str_from_utf8 in a position that cannot bind its result")
		}
		result := em.freshTemp()
		*em.hoisted = append(*em.hoisted, fmt.Sprintf("%slet %s : Array UInt8 := %s", em.indent, result, value))
		em.scope.declare(result, "Array UInt8")
		em.usesUtf8 = true
		*em.hoisted = append(*em.hoisted, fmt.Sprintf("%slet () ← (if Oak.Utf8Exec.valid %s then pure () else none)", em.indent, result))
		return result, nil
	case "len":
		if len(call.Arguments) != 1 {
			return "", fmt.Errorf("len takes one argument")
		}
		base, err := em.expr(call.Arguments[0], "")
		if err != nil {
			return "", err
		}
		return "(" + base + ".size.toUInt32)", nil
	case "is_valid_utf8":
		// The compiler's UTF-8 validity intrinsic (docs/spec/70-strings.md)
		// decides Table 3-7 over a view; the extraction runs the same
		// decision procedure over the carrier (Oak.Utf8Exec.valid).
		if len(call.Arguments) != 1 {
			return "", fmt.Errorf("is_valid_utf8 takes one argument")
		}
		base, err := em.expr(call.Arguments[0], "")
		if err != nil {
			return "", err
		}
		em.usesUtf8 = true
		return "(Oak.Utf8Exec.valid " + base + ")", nil
	case "view_as":
		// view_as[U](v) (docs/spec/50-borrowing.md section 8d): the fields
		// of every record in declaration order, fixed arrays spliced.
		if len(call.Arguments) != 1 {
			return "", fmt.Errorf("view_as takes one argument")
		}
		base, err := em.expr(call.Arguments[0], "")
		if err != nil {
			return "", err
		}
		recordType := em.elementTypeOf(call.Arguments[0])
		adt, isRecord := em.records[recordType]
		if !isRecord {
			return "", fmt.Errorf("view_as of %s is outside the extracted subset (a view of a declared record)", recordType)
		}
		literal := adt.Variants[0].Literal.(*ast.RecordLiteral)
		element, isArray := elementOf(em.checkedLeanType(call))
		if !isArray {
			return "", fmt.Errorf("view_as has no recorded element type")
		}
		cast, known := em.tc.ReinterpretationAt(call.Token)
		if !known || em.hoisted == nil {
			return "", fmt.Errorf("view_as in a position that cannot check its result length")
		}
		rows := em.freshTemp()
		*em.hoisted = append(*em.hoisted,
			fmt.Sprintf("%slet %s := %s", em.indent, rows, base),
			fmt.Sprintf("%slet () ← (if %s.size ≤ %d then pure () else none)", em.indent, rows, int64(^uint32(0))/cast.Factor))
		parts := []string{fmt.Sprintf("([] : List %s)", element)}
		for _, f := range literal.FieldOrder {
			if _, fixed := f.Value.(*ast.IndexExpression); fixed {
				parts = append(parts, fmt.Sprintf("r.%s.toList", ident(f.Name)))
			} else {
				parts = append(parts, fmt.Sprintf("[r.%s]", ident(f.Name)))
			}
		}
		return fmt.Sprintf("((%s.toList.flatMap (fun r => %s)).toArray)", rows, strings.Join(parts, " ++ ")), nil
	case "span_as":
		return "", fmt.Errorf("span_as is outside the extracted subset (a writable alias of a record's storage)")
	case "subslice":
		// subslice(v, start, n) is the window of n elements from start
		// (docs/spec/50-borrowing.md); Oak traps past the end, the extraction
		// clamps the window to the array (docs/spec/95-extraction.md section
		// 3), which agrees on every run that produced a result.
		if len(call.Arguments) != 3 {
			return "", fmt.Errorf("subslice takes three arguments")
		}
		base, err := em.expr(call.Arguments[0], "")
		if err != nil {
			return "", err
		}
		start, err := em.indexTerm(call.Arguments[1])
		if err != nil {
			return "", err
		}
		count, err := em.indexTerm(call.Arguments[2])
		if err != nil {
			return "", err
		}
		return fmt.Sprintf("(%s.extract %s (%s + %s))", base, start, start, count), nil
	case "view", "span":
		if len(call.Arguments) != 1 {
			return "", fmt.Errorf("%s takes one argument", callee.Value)
		}
		if source := ast.ViewedSpan(call); source != nil {
			return em.expr(source, "")
		}
		owner := addressOf(call.Arguments[0])
		if owner == "" {
			return "", fmt.Errorf("%s of %s is outside the extracted subset", callee.Value, call.Arguments[0].String())
		}
		if _, known := em.scope.lookup(owner); !known {
			// A view of a top-level constant is the constant's array value;
			// a writable span of one would mutate the global and fails closed.
			if _, isGlobal := em.globals[owner]; isGlobal && callee.Value == "view" {
				em.usedGlobals[owner] = true
				return ident(owner), nil
			}
			if _, isGlobal := em.globals[owner]; isGlobal {
				return "", fmt.Errorf("span of the global %s is outside the extracted subset (globals are read-only constants here)", owner)
			}
			return "", fmt.Errorf("%s of unknown owner %s", callee.Value, owner)
		}
		return ident(owner), nil
	case "f32", "f64":
		// The implicit widening constructor (section 11.3.4): f64 of an f32 is
		// exact; the storage formats have no carrier here.
		if len(call.Arguments) != 1 {
			return "", fmt.Errorf("%s takes one argument", callee.Value)
		}
		target := primitiveLean[callee.Value]
		source := em.checkedLeanType(call.Arguments[0])
		inner, err := em.expr(call.Arguments[0], target)
		if err != nil {
			return "", err
		}
		switch {
		case source == target || source == "":
			return inner, nil
		case target == "Float" && source == "Float32":
			return "(" + inner + ".toFloat)", nil
		}
		return "", fmt.Errorf("%s of a %s is outside the extracted subset", callee.Value, source)
	case "u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64":
		if len(call.Arguments) != 1 {
			return "", fmt.Errorf("%s takes one argument", callee.Value)
		}
		target := primitiveLean[callee.Value]
		if literal, isLiteral := call.Arguments[0].(*ast.IntegerLiteral); isLiteral {
			return literalTerm(literal.Value, target), nil
		}
		source := em.checkedLeanType(call.Arguments[0])
		inner, err := em.expr(call.Arguments[0], source)
		if err != nil {
			return "", err
		}
		if source == target || source == "" {
			return inner, nil
		}
		sourceBits, sourceSigned, sourceInt := leanIntWidth(source)
		targetBits, targetSigned, targetInt := leanIntWidth(target)
		if sourceInt && targetInt && !sourceSigned && targetSigned && sourceBits < targetBits {
			// Lean only defines unsigned-to-signed reinterpretation at equal
			// widths. Oak's range-preserving constructor first zero-extends,
			// then reinterprets at the wider signed width (e.g. u32 -> i64).
			return fmt.Sprintf("(%s.toUInt%d.to%s)", inner, targetBits, target), nil
		}
		return fmt.Sprintf("(%s.to%s)", inner, target), nil
	}
	if term, handled, err := em.conversion(callee.Value, call); handled {
		return term, err
	}
	if _, shadowed := em.functions[callee.Value]; !shadowed && typechecker.FloatIntrinsicName(callee.Value) {
		return em.floatIntrinsic(callee.Value, call, want)
	}
	if term, constructed, err := em.refinementConstruction(callee.Value, call); constructed {
		return term, err
	}
	fn, known := em.functions[callee.Value]
	if !known {
		return "", fmt.Errorf("call to %s is outside the extracted subset", callee.Value)
	}
	return em.extractedCall(callee.Value, ident(callee.Value), fn.Parameters, call.Arguments)
}

// refinementConstruction extracts a refinement's construction Name(v): the
// value when the predicate holds, no result (the trap) otherwise, bound
// like a call (docs/spec/20-types.md section 12). constructed is false
// when name is no refinement of the program or the call is not one
// argument.
func (em *emitter) refinementConstruction(name string, call *ast.InvocationExpression) (term string, constructed bool, err error) {
	base, predicate, isRefinement := em.tc.Refinement(name)
	if !isRefinement || len(call.Arguments) != 1 {
		return "", false, nil
	}
	baseLean, ok := primitiveLean[base]
	if !ok {
		return "", true, fmt.Errorf("refinement %s over %s is outside the extracted subset", name, base)
	}
	value, err := em.expr(call.Arguments[0], baseLean)
	if err != nil {
		return "", true, err
	}
	if em.hoisted == nil {
		return "", true, fmt.Errorf("construction of %s in a position that cannot bind its result", name)
	}
	result := em.freshTemp()
	*em.hoisted = append(*em.hoisted, fmt.Sprintf("%slet %s : %s := %s", em.indent, result, baseLean, value))
	em.scope.declare(result, baseLean)
	cond, err := em.predicateTerm(predicate, result)
	if err != nil {
		return "", true, err
	}
	*em.hoisted = append(*em.hoisted, fmt.Sprintf("%slet () ← (if %s then pure () else none)", em.indent, cond))
	return result, true, nil
}

// extractedCall applies an extracted definition to its arguments, bound
// through a hoisted `let r ← name args fuel`; a span argument rebinds its
// owner to the returned value.
func (em *emitter) extractedCall(key, name string, params []*ast.FunctionParameter, arguments []ast.Expression) (string, error) {
	if len(arguments) != len(params) {
		return "", fmt.Errorf("call to %s passes %d arguments for %d parameters", name, len(arguments), len(params))
	}
	var args []string
	var rebinds []string
	for i, arg := range arguments {
		paramType, err := em.leanType(params[i].Type)
		if err != nil {
			return "", err
		}
		term, err := em.expr(arg, paramType)
		if err != nil {
			return "", err
		}
		args = append(args, term)
		if em.isThreadedType(params[i].Type) {
			owner := addressOf(argOperand(arg))
			if owner == "" {
				if id, isIdent := arg.(*ast.Identifier); isIdent {
					owner = id.Value
				}
			}
			if owner == "" {
				return "", fmt.Errorf("writable argument %s to %s is outside the extracted subset: it must name its owner (a span variable, span(&owner), or a record parameter holding a span), so bind a window to a local first", arg.String(), name)
			}
			for _, earlier := range rebinds {
				if earlier == ident(owner) {
					return "", fmt.Errorf("call to %s passes %s as two writable arguments, which is outside the extracted subset", name, owner)
				}
			}
			rebinds = append(rebinds, ident(owner))
		}
	}
	return em.bindCall(key, name, args, rebinds)
}

func (em *emitter) bindCall(key, name string, args, rebinds []string) (string, error) {
	// The callee's package state: passed from the caller's bindings and
	// rebound from the result (docs/spec/95-extraction.md section 3).
	for _, g := range em.touched[key] {
		if _, inScope := em.scope.lookup(g); !inScope {
			return "", fmt.Errorf("call to %s reaches the package state %s outside its scope", name, g)
		}
		args = append(args, ident(g))
	}
	for _, g := range em.written[key] {
		rebinds = append(rebinds, ident(g))
	}
	result := em.freshTemp()
	if em.hoisted == nil {
		return "", fmt.Errorf("call to %s in a position that cannot bind its result", name)
	}
	*em.hoisted = append(*em.hoisted, fmt.Sprintf("%slet %s ← %s %s fuel", em.indent, tuple(append([]string{result}, rebinds...)), name, strings.Join(args, " ")))
	return result, nil
}

// globalLeanType is the Lean type of a top-level binding.
func (em *emitter) globalLeanType(name string) (string, error) {
	decl := em.globals[name]
	if decl.Type != nil {
		return em.leanType(decl.Type)
	}
	if declared := em.env.CheckedDeclarationType(decl); declared != nil {
		return em.leanTypeOf(declared)
	}
	return "", fmt.Errorf("global %s has no type", name)
}

// analyzeState finds the package state (docs/spec/95-extraction.md section
// 3): the globals some function assigns, and per extracted function the
// ones it reads or writes, transitively through its callees. A name the
// function declares itself shadows the global.
func (em *emitter) analyzeState(candidates map[string]*ast.FunctionStatement) {
	em.mutable = map[string]bool{}
	em.touched = map[string][]string{}
	em.written = map[string][]string{}
	type direct struct{ reads, writes map[string]bool }
	directs := map[string]direct{}
	scan := func(fn *ast.FunctionStatement) direct {
		locals := map[string]bool{}
		for _, p := range functionParams(fn) {
			locals[p.Name.Value] = true
		}
		for name := range em.bindings[functionKey(fn)] {
			locals[name] = true
		}
		body := fn.Body
		walkStatements(body, func(stmt ast.Statement) {
			if decl, ok := stmt.(*ast.VariableDeclaration); ok && decl.Name != nil {
				locals[decl.Name.Value] = true
			}
		})
		d := direct{reads: map[string]bool{}, writes: map[string]bool{}}
		isGlobal := func(name string) bool {
			_, global := em.globals[name]
			return global && !locals[name]
		}
		walkStatements(body, func(stmt ast.Statement) {
			switch st := stmt.(type) {
			case *ast.AssignmentStatement:
				if isGlobal(st.Name.Value) {
					d.writes[st.Name.Value] = true
				}
			case *ast.IndexAssignmentStatement:
				if root := rootIdentifier(st.Target); root != "" && isGlobal(root) {
					d.writes[root] = true
				}
			}
		})
		walkExpressions(fn.Body, func(e ast.Expression) {
			switch x := e.(type) {
			case *ast.Identifier:
				if isGlobal(x.Value) {
					d.reads[x.Value] = true
				}
			case *ast.InvocationExpression:
				// span(&G) hands the global to a writer.
				if callee, ok := x.Function.(*ast.Identifier); ok && callee.Value == "span" && len(x.Arguments) == 1 {
					if owner := addressOf(x.Arguments[0]); owner != "" && isGlobal(owner) {
						d.writes[owner] = true
					}
				}
			}
		})
		return d
	}
	for key, fn := range candidates {
		if fn.Body == nil {
			continue
		}
		d := scan(fn)
		directs[key] = d
		for g := range d.writes {
			em.mutable[g] = true
		}
	}
	// Transitive closure over the extracted functions' call graphs: a
	// fixed point, since the sets only grow.
	touched := map[string]map[string]bool{}
	written := map[string]map[string]bool{}
	for key := range em.functions {
		touched[key], written[key] = map[string]bool{}, map[string]bool{}
		for g := range directs[key].reads {
			if em.mutable[g] {
				touched[key][g] = true
			}
		}
		for g := range directs[key].writes {
			touched[key][g], written[key][g] = true, true
		}
	}
	for changed := true; changed; {
		changed = false
		for key, fn := range em.functions {
			for _, callee := range em.callees(fn) {
				if _, known := em.functions[callee]; !known {
					continue
				}
				for g := range touched[callee] {
					if !touched[key][g] {
						touched[key][g], changed = true, true
					}
				}
				for g := range written[callee] {
					if !written[key][g] {
						written[key][g], changed = true, true
					}
				}
			}
		}
	}
	for key := range em.functions {
		for _, g := range em.globalOrder {
			if touched[key][g] {
				em.touched[key] = append(em.touched[key], g)
				em.usedGlobals[g] = true
			}
			if written[key][g] {
				em.written[key] = append(em.written[key], g)
			}
		}
	}
}

// callState lists the package state a call touches and writes, for the
// loop analyses: a loop body that calls a state-touching function threads
// that state like a variable it mentions.
func (em *emitter) callState(call *ast.InvocationExpression) (touched, written []string) {
	if route, ok := em.routes[em.fnKey][call]; ok {
		return em.touched[route.target], em.written[route.target]
	}
	key := call.ResolvedMethod
	if key == "" {
		callee, ok := call.Function.(*ast.Identifier)
		if !ok {
			return nil, nil
		}
		key = callee.Value
	}
	return em.touched[key], em.written[key]
}

// argOperand unwraps span(&x) / view(&x) to the &x operand.
func argOperand(arg ast.Expression) ast.Expression {
	if call, ok := arg.(*ast.InvocationExpression); ok && len(call.Arguments) == 1 {
		if callee, isIdent := call.Function.(*ast.Identifier); isIdent && (callee.Value == "span" || callee.Value == "view") {
			return call.Arguments[0]
		}
	}
	return arg
}

// checkedLeanType is the Lean type of an expression's checked type, or "".
// conversion extracts the integer rows of the `{target}_{op}_{source}`
// scheme (docs/spec/20-types.md section 11.1): `trunc` is Lean's wrapping
// `toUIntN`/`toIntN`, `bits` the same-width reinterpretation, `saturating`
// a clamp before the truncation. `checked` builds an ADT value and the
// floating-point rows have no Lean carrier here, so both stay outside the
// subset and fail closed.
func (em *emitter) conversion(name string, call *ast.InvocationExpression) (string, bool, error) {
	target, op, source, ok := typechecker.ConversionParts(name)
	if !ok {
		return "", false, nil
	}
	targetLean, targetKnown := primitiveLean[target]
	sourceLean, sourceKnown := primitiveLean[source]
	if !targetKnown || !sourceKnown || target == "Bool" || source == "Bool" {
		return "", true, fmt.Errorf("call to %s is outside the extracted subset (integer and f32/f64 conversions only)", name)
	}
	if len(call.Arguments) != 1 {
		return "", true, fmt.Errorf("%s takes one argument", name)
	}
	inner, err := em.expr(call.Arguments[0], sourceLean)
	if err != nil {
		return "", true, err
	}
	if isFloatLean(targetLean) || isFloatLean(sourceLean) {
		term, err := floatConversion(name, op, targetLean, sourceLean, inner)
		return term, true, err
	}
	switch op {
	case "trunc", "bits":
		return fmt.Sprintf("(%s.to%s)", inner, targetLean), true, nil
	case "saturating":
		bits := typechecker.PrimitiveBits(target)
		if target[0] == 'u' {
			max := uint64(1)<<uint(bits) - 1
			return fmt.Sprintf("(if %s > (%d : %s) then (%d : %s) else %s.to%s)", inner, max, sourceLean, max, targetLean, inner, targetLean), true, nil
		}
		max := int64(1)<<uint(bits-1) - 1
		min := -int64(1) << uint(bits-1)
		return fmt.Sprintf("(if %s > (%d : %s) then (%d : %s) else if %s < (%d : %s) then (%d : %s) else %s.to%s)",
			inner, max, sourceLean, max, targetLean, inner, min, sourceLean, min, targetLean, inner, targetLean), true, nil
	case "checked":
		// A checked conversion builds Result[target, Overflow]: Ok with the
		// wrapped value when the source lies within the target's range,
		// Err(Overflow) otherwise (docs/spec/20-types.md section 11.1).
		resultName, _ := em.tc.ADTInstantiationName("Result", []typechecker.Type{&typechecker.PrimitiveType{Name: target}, &typechecker.ADTType{Name: "Overflow"}})
		result, known := em.adtLeanName(resultName)
		overflow, knownOverflow := em.adtLeanName("Overflow")
		if !known || !knownOverflow {
			return "", true, fmt.Errorf("call to %s: instantiation %s was not recorded by the checker", name, resultName)
		}
		bits := typechecker.PrimitiveBits(target)
		sourceBits := typechecker.PrimitiveBits(source)
		var outOfRange string
		switch {
		case target[0] == 'u' && source[0] == 'u':
			if bits >= sourceBits {
				outOfRange = "false"
			} else {
				outOfRange = fmt.Sprintf("%s > (%d : %s)", inner, uint64(1)<<uint(bits)-1, sourceLean)
			}
		case target[0] == 'u':
			max := uint64(1)<<uint(bits) - 1
			if bits >= sourceBits {
				outOfRange = fmt.Sprintf("%s < (0 : %s)", inner, sourceLean)
			} else {
				outOfRange = fmt.Sprintf("(%s < (0 : %s) || %s > (%d : %s))", inner, sourceLean, inner, max, sourceLean)
			}
		case source[0] == 'u':
			max := uint64(1)<<uint(bits-1) - 1
			if bits > sourceBits {
				outOfRange = "false"
			} else {
				outOfRange = fmt.Sprintf("%s > (%d : %s)", inner, max, sourceLean)
			}
		default:
			if bits >= sourceBits {
				outOfRange = "false"
			} else {
				max := int64(1)<<uint(bits-1) - 1
				min := -int64(1) << uint(bits-1)
				outOfRange = fmt.Sprintf("(%s < (%d : %s) || %s > (%d : %s))", inner, min, sourceLean, inner, max, sourceLean)
			}
		}
		return fmt.Sprintf("(if %s then %s.Err %s.Overflow else %s.Ok %s.to%s)", outOfRange, result, overflow, result, inner, targetLean), true, nil
	}
	return "", true, fmt.Errorf("call to %s is outside the extracted subset (%s conversions are not modeled)", name, op)
}

func (em *emitter) checkedLeanType(expr ast.Expression) string {
	typ := em.env.CheckedExpressionType(expr)
	if typ == nil {
		return ""
	}
	lean, err := em.leanTypeOf(typ)
	if err != nil {
		return ""
	}
	return lean
}

// elementTypeOf is the Lean element type of an array-valued expression.
func (em *emitter) elementTypeOf(expr ast.Expression) string {
	if id, ok := expr.(*ast.Identifier); ok {
		if typ, known := em.scope.lookup(id.Value); known {
			if element, isArray := elementOf(typ); isArray {
				return element
			}
		}
	}
	if typ := em.checkedLeanType(expr); typ != "" {
		if element, isArray := elementOf(typ); isArray {
			return element
		}
	}
	return ""
}

// ---- identifiers ----

var leanReserved = map[string]bool{
	"at": true, "end": true, "do": true, "then": true, "else": true, "if": true, "fun": true, "let": true,
	"have": true, "from": true, "in": true, "match": true, "with": true, "by": true, "def": true,
	"structure": true, "where": true, "deriving": true, "open": true, "namespace": true, "section": true,
	"variable": true, "theorem": true, "example": true, "calc": true, "show": true, "suffices": true,
	"obtain": true, "exact": true, "intro": true, "type": true, "instance": true, "class": true,
	"mutual": true, "partial": true, "private": true, "protected": true, "noncomputable": true,
	"abbrev": true, "axiom": true, "inductive": true, "extends": true, "import": true, "sorry": true,
	"macro": true, "syntax": true, "notation": true, "infix": true, "prefix": true, "postfix": true,
	"universe": true, "opaque": true, "unsafe": true, "return": true, "break": true, "continue": true,
	"for": true, "unless": true, "repeat": true, "while": true, "try": true, "catch": true,
	"finally": true, "mut": true, "pure": true, "fuel": true, "default": true, "none": true, "some": true,
	"true": true, "false": true, "Nat": true, "Bool": true, "Array": true, "Option": true, "id": true,
	// Keywords of later Lean releases and the float carriers, so a parameter
	// named like one (the float package's `meta`) is escaped the same way.
	"meta": true, "public": true, "export": true, "omit": true, "include": true, "lemma": true,
	"matches": true,
	"only":    true, "using": true, "attribute": true, "scoped": true, "local": true, "renaming": true,
	"hiding": true, "nomatch": true, "nofun": true, "termination_by": true, "decreasing_by": true,
	"Type": true, "Prop": true, "Sort": true, "Float": true, "Float32": true,
}

// ident renders an Oak identifier as a Lean identifier: Lean keywords and
// the names the translation itself uses get a trailing underscore, and a
// name Lean cannot spell as an atomic identifier — the closure pass's
// lifted literals and clones, `0clos_lit_0` and `0clos_0_fold`, lead with
// a digit precisely so no source name can equal them — is escaped under
// the `oak_name__` prefix by the module mangling (modules.Escape, the
// rule the function-argument specializations already use), which is
// injective and stays in `[A-Za-z0-9_]`. Two source names that would
// render alike are refused (collectUserNames, checkLeanNames), never
// merged.
func ident(name string) string {
	// A root function declared under a builtin's name is extracted under
	// the name the program gave it (ast.BuiltinShadowName); no other
	// identifier of its package has that spelling.
	if user, shadowed := ast.BuiltinShadowed(name); shadowed {
		name = user
	}
	// So is a type or a value the root declares under a name the
	// language means (ast.GivenUpName).
	if user, givenUp := ast.GivenUp(name); givenUp {
		name = user
	}
	// An instance of a generic function is extracted under its spelling,
	// as it was before it had a name of its own (ast.InstanceName).
	if spelling, isInstance := ast.InstanceNamed(name); isInstance {
		name = spelling
	}
	if leanReserved[name] {
		return name + "_"
	}
	if validLeanIdent(name) {
		return name
	}
	return "oak_name__" + modules.Escape(name)
}

// validLeanIdent reports an ASCII identifier Lean reads as one atom: a
// letter or underscore, then letters, digits, and underscores.
func validLeanIdent(name string) bool {
	if name == "" {
		return false
	}
	for i, r := range name {
		letter := r == '_' || (r >= 'a' && r <= 'z') || (r >= 'A' && r <= 'Z')
		digit := r >= '0' && r <= '9'
		if !letter && !(digit && i > 0) {
			return false
		}
	}
	return true
}

// freshTemp names the next hoisted result, `rN`, skipping any the
// function's source declares itself: a local named `r1` must not be
// shadowed by the binding of a call.
func (em *emitter) freshTemp() string {
	for {
		em.temps++
		name := fmt.Sprintf("r%d", em.temps)
		if !em.userNames[name] && em.globals[name] == nil && em.functions[name] == nil && em.adts[name] == nil {
			return name
		}
	}
}

// collectUserNames records every name the function declares and refuses
// two that render as one Lean identifier (`end` and `end_`): the second
// binding would silently replace the first.
func (em *emitter) collectUserNames(fn *ast.FunctionStatement) error {
	em.userNames = map[string]bool{}
	rendered := map[string]string{}
	var conflict error
	add := func(name string) {
		if name == "" || name == "_" || em.userNames[name] {
			return
		}
		em.userNames[name] = true
		lean := ident(name)
		if other, taken := rendered[lean]; taken && conflict == nil {
			conflict = fmt.Errorf("lean: %s: the names %s and %s both render as the Lean identifier %s, which is outside the extracted subset", fn.Name.Value, other, name, lean)
		}
		rendered[lean] = name
	}
	for _, p := range functionParams(fn) {
		add(p.Name.Value)
	}
	for _, g := range em.touched[functionKey(fn)] {
		add(g)
	}
	walkStatements(fn.Body, func(stmt ast.Statement) {
		if decl, ok := stmt.(*ast.VariableDeclaration); ok && decl.Name != nil {
			add(decl.Name.Value)
		}
	})
	var binders func(p ast.Pattern)
	binders = func(p ast.Pattern) {
		switch pat := p.(type) {
		case *ast.BindingPattern:
			if pat.Name != nil {
				add(pat.Name.Value)
			}
		case *ast.VariantPattern:
			if pat.Payload != nil {
				binders(pat.Payload)
			}
		}
	}
	walkExpressions(fn.Body, func(e ast.Expression) {
		if match, ok := e.(*ast.MatchExpression); ok {
			for _, arm := range match.Arms {
				binders(arm.Pattern)
			}
		}
	})
	return conflict
}

// checkLeanNames refuses a module in which two declarations — extracted
// functions, the constants and package state they read, the types — would
// share one Lean name after rendering (a function `end_` beside `end`, a
// source name spelled like an escaped one).
func (em *emitter) checkLeanNames(functions []string, types []string) error {
	owners := map[string]string{}
	claim := func(lean, source string) error {
		if other, taken := owners[lean]; taken && other != source {
			return fmt.Errorf("lean: %s and %s both render as the Lean name %s, which is outside the extracted subset", other, source, lean)
		}
		owners[lean] = source
		return nil
	}
	for _, key := range functions {
		if err := claim(em.defName(em.functions[key]), "function "+key); err != nil {
			return err
		}
	}
	for _, name := range em.globalOrder {
		if !em.usedGlobals[name] {
			continue
		}
		lean := ident(name)
		if em.mutable[name] {
			lean += "_init"
		}
		if err := claim(lean, "global "+name); err != nil {
			return err
		}
	}
	for _, name := range types {
		lean, ok := em.adtLeanName(name)
		if !ok {
			lean = ident(name)
		}
		if err := claim(lean, "type "+name); err != nil {
			return err
		}
	}
	return nil
}

func identAll(names []string) []string {
	out := make([]string, len(names))
	for i, name := range names {
		out[i] = ident(name)
	}
	return out
}

// ---- walking ----

// walkStatements visits every statement nested in an expression.
func walkStatements(expr ast.Expression, visit func(ast.Statement)) {
	var stmts func(list []ast.Statement)
	var exprs func(e ast.Expression)
	stmts = func(list []ast.Statement) {
		for _, stmt := range list {
			visit(stmt)
			switch s := stmt.(type) {
			case *ast.VariableDeclaration:
				exprs(s.Value)
			case *ast.AssignmentStatement:
				exprs(s.Value)
			case *ast.IndexAssignmentStatement:
				exprs(s.Value)
			case *ast.WhileStatement:
				exprs(s.Condition)
				if s.Body != nil {
					stmts(s.Body.Statements)
				}
			case *ast.ExpressionStatement:
				exprs(s.Expression)
			case *ast.BlockStatement:
				stmts(s.Statements)
			}
		}
	}
	exprs = func(e ast.Expression) {
		switch x := e.(type) {
		case *ast.BlockExpression:
			if x.Block != nil {
				stmts(x.Block.Statements)
			}
		case *ast.MatchExpression:
			exprs(x.Scrutinee)
			for _, arm := range x.Arms {
				exprs(arm.Body)
			}
		case *ast.InfixExpression:
			exprs(x.Left)
			exprs(x.Right)
		case *ast.PrefixExpression:
			exprs(x.Right)
		case *ast.InvocationExpression:
			for _, arg := range x.Arguments {
				exprs(arg)
			}
		case *ast.ArrayLiteral:
			for _, element := range x.Elements {
				exprs(element)
			}
		case *ast.RecordLiteral:
			for _, field := range x.FieldOrder {
				exprs(field.Value)
			}
		case *ast.VariantExpression:
			exprs(x.Payload)
		}
	}
	exprs(expr)
}

// walkExpressions visits every expression nested in an expression,
// including those inside nested statements.
func walkExpressions(expr ast.Expression, visit func(ast.Expression)) {
	var stmts func(list []ast.Statement)
	var exprs func(e ast.Expression)
	stmts = func(list []ast.Statement) {
		for _, stmt := range list {
			switch s := stmt.(type) {
			case *ast.VariableDeclaration:
				exprs(s.Value)
			case *ast.AssignmentStatement:
				exprs(s.Value)
			case *ast.IndexAssignmentStatement:
				exprs(s.Target)
				exprs(s.Value)
			case *ast.WhileStatement:
				exprs(s.Condition)
				if s.Body != nil {
					stmts(s.Body.Statements)
				}
			case *ast.ExpressionStatement:
				exprs(s.Expression)
			case *ast.BlockStatement:
				stmts(s.Statements)
			}
		}
	}
	exprs = func(e ast.Expression) {
		if e == nil {
			return
		}
		visit(e)
		switch x := e.(type) {
		case *ast.QuantifierExpression:
			exprs(x.Body)
		case *ast.BlockExpression:
			if x.Block != nil {
				stmts(x.Block.Statements)
			}
		case *ast.MatchExpression:
			exprs(x.Scrutinee)
			for _, arm := range x.Arms {
				exprs(arm.Body)
			}
		case *ast.InfixExpression:
			exprs(x.Left)
			exprs(x.Right)
		case *ast.PrefixExpression:
			exprs(x.Right)
		case *ast.InvocationExpression:
			exprs(x.Function)
			for _, arg := range x.Arguments {
				exprs(arg)
			}
		case *ast.IndexExpression:
			exprs(x.Left)
			if !x.Dot {
				exprs(x.Index)
			}
		case *ast.SliceExpression:
			exprs(x.Seq)
			exprs(x.Low)
			exprs(x.High)
		case *ast.RecordLiteral:
			for _, field := range x.FieldOrder {
				exprs(field.Value)
			}
		case *ast.ArrayLiteral:
			for _, element := range x.Elements {
				exprs(element)
			}
		case *ast.VariantExpression:
			exprs(x.Payload)
		}
	}
	exprs(expr)
}

// ---- floating point ----

// isFloatLean reports whether a Lean type name is one of the two float
// carriers.
func isFloatLean(typ string) bool { return typ == "Float" || typ == "Float32" }

// floatLiteralTerm renders a floating-point literal exactly: the text is
// rounded once to its type's width by the checker's own rule
// (typechecker.FloatLiteralValue, correct rounding from the exact decimal
// or hexadecimal value) and the resulting bit pattern is spelled through
// `ofBits`, so no Lean-side decimal parsing takes part.
func floatLiteralTerm(text, typ string) (string, error) {
	switch typ {
	case "Float32":
		value, ok := typechecker.FloatLiteralValue(text, "f32")
		if !ok {
			return "", fmt.Errorf("floating-point literal %s does not fit f32", text)
		}
		return fmt.Sprintf("(Float32.ofBits (0x%08X : UInt32) /- %s -/)", math.Float32bits(float32(value)), text), nil
	case "Float":
		value, ok := typechecker.FloatLiteralValue(text, "f64")
		if !ok {
			return "", fmt.Errorf("floating-point literal %s does not fit f64", text)
		}
		return fmt.Sprintf("(Float.ofBits (0x%016X : UInt64) /- %s -/)", math.Float64bits(value), text), nil
	}
	return "", fmt.Errorf("floating-point literal %s in a non-float context %q", text, typ)
}

// floatConversion renders the f32/f64 rows of section 11.3.4 onto Lean's
// Float and Float32: `round` between the two formats and from the integers
// (`toFloat32`, `toFloat`), `bits` as `ofBits`/`toBits` over the same-width
// unsigned integer, `saturating` into an integer as Lean's `toUIntN`/`toIntN`
// (toward zero, clamped to the range, NaN to zero — the row's semantics), and
// `trunc` into an integer as the same operation, since the trap it would
// take out of range is a path the model does not follow (section 3).
// `checked` into an integer and every storage-format row fail closed.
func floatConversion(name, op, targetLean, sourceLean, inner string) (string, error) {
	switch {
	case op == "round" && targetLean == "Float32" && sourceLean == "Float":
		return "(" + inner + ".toFloat32)", nil
	case op == "round" && isFloatLean(targetLean) && !isFloatLean(sourceLean):
		return fmt.Sprintf("(%s.to%s)", inner, targetLean), nil
	case op == "bits" && targetLean == "Float" && sourceLean == "UInt64",
		op == "bits" && targetLean == "Float32" && sourceLean == "UInt32":
		return fmt.Sprintf("(%s.ofBits %s)", targetLean, inner), nil
	case op == "bits" && sourceLean == "Float" && targetLean == "UInt64",
		op == "bits" && sourceLean == "Float32" && targetLean == "UInt32":
		return "(" + inner + ".toBits)", nil
	case (op == "saturating" || op == "trunc") && isFloatLean(sourceLean) && !isFloatLean(targetLean):
		return fmt.Sprintf("(%s.to%s)", inner, targetLean), nil
	}
	return "", fmt.Errorf("call to %s is outside the extracted subset (the %s row from %s to %s has no Lean carrier)", name, op, sourceLean, targetLean)
}

// floatIntrinsic renders the correctly rounded intrinsics of section 11.3.5
// that Lean's Float and Float32 carry with the same contract: square root,
// absolute value, floor, ceiling, `round` (ties away from zero, as Lean's
// `Float.round`), and the classifications; fma, copysign, and round_even
// go through the bit-exact carriers in Oak.FloatOps. trunc, min/max,
// is_normal, and total_order have no exact Lean counterpart yet and fail
// closed.
func (em *emitter) floatIntrinsic(name string, call *ast.InvocationExpression, want string) (string, error) {
	// The bit-exact carriers of Oak.FloatOps (spec/lean/Oak/FloatOps.lean):
	// fma as one rounding of the exact product-sum over the bit patterns,
	// copysign as a bit operation, round_even from Lean's ties-away round
	// with the ties moved to even.
	arity := map[string]int{"fma": 3, "copysign": 2, "round_even": 1}[name]
	if arity != 0 {
		if len(call.Arguments) != arity {
			return "", fmt.Errorf("floating-point intrinsic %s: expected %d operands", name, arity)
		}
		width := ""
		for _, argument := range call.Arguments {
			if width = em.checkedLeanType(argument); width != "" {
				break
			}
		}
		if width == "" && isFloatLean(want) {
			width = want
		}
		if !isFloatLean(width) {
			return "", fmt.Errorf("floating-point intrinsic %s: operand width is not f32 or f64", name)
		}
		suffix := "64"
		if width == "Float32" {
			suffix = "32"
		}
		carrier := map[string]string{"fma": "fma", "copysign": "copysign", "round_even": "roundEven"}[name]
		terms := make([]string, len(call.Arguments))
		for i, argument := range call.Arguments {
			term, err := em.expr(argument, width)
			if err != nil {
				return "", err
			}
			terms[i] = term
		}
		em.usesFloatOps = true
		return fmt.Sprintf("(Oak.FloatOps.%s%s %s)", carrier, suffix, strings.Join(terms, " ")), nil
	}
	leanName := map[string]string{
		"sqrt": "sqrt", "abs": "abs", "floor": "floor", "ceil": "ceil", "round": "round",
		"is_nan": "isNaN", "is_finite": "isFinite", "is_infinite": "isInf",
	}[name]
	if leanName == "" || len(call.Arguments) != 1 {
		return "", fmt.Errorf("floating-point intrinsic %s is outside the extracted subset (no Lean carrier)", name)
	}
	width := em.checkedLeanType(call.Arguments[0])
	if width == "" && isFloatLean(want) {
		width = want
	}
	if !isFloatLean(width) {
		return "", fmt.Errorf("floating-point intrinsic %s: operand width is not f32 or f64", name)
	}
	inner, err := em.expr(call.Arguments[0], width)
	if err != nil {
		return "", err
	}
	if em.options.BitFloats && width == "Float32" && name == "abs" {
		em.usesFloatOps = true
		return fmt.Sprintf("(Oak.FloatOps.abs32 %s)", inner), nil
	}
	return fmt.Sprintf("(%s.%s %s)", width, leanName, inner), nil
}

// zeroTerm is the Lean value of a zero-initialized global: 0, false, a
// record's explicit zero default, or a fixed array of such values.
func (em *emitter) zeroTerm(typeExpr ast.Expression, typ string) (string, error) {
	switch typ {
	case "Bool":
		return "false", nil
	case "UInt8", "UInt16", "UInt32", "UInt64", "Int8", "Int16", "Int32", "Int64":
		return "0", nil
	}
	if _, isRecord := em.records[typ]; isRecord {
		// emitRecord supplies the same zero value as an uninitialized
		// local record, including fixed-size arrays in its fields.
		return zeroOf(typ), nil
	}
	if index, isArray := typeExpr.(*ast.IndexExpression); isArray && !index.Dot {
		if length, isLiteral := index.Index.(*ast.IntegerLiteral); isLiteral {
			element, err := em.leanType(index.Left)
			if err != nil {
				return "", err
			}
			zero, err := em.zeroTerm(index.Left, element)
			if err != nil {
				return "", err
			}
			return fmt.Sprintf("(Array.replicate %d %s)", length.Value, zero), nil
		}
	}
	return "", fmt.Errorf("a zero-initialized global of type %s is outside the extracted subset", typ)
}
