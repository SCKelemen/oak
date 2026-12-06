package typechecker

import (
	"fmt"
	"sort"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/token"
)

// Refinement types (docs/spec/20-types.md section 12, docs/spec/125-verification.md
// §7). `Small: type = u16 where value < u16(256)` declares a nominal type
// whose values are the base type's values satisfying the predicate. The
// predicate is a Bool expression over `value`, checked like any expression
// with `value` bound at the base type. A refined value flows to its base
// freely (the refinement is dropped, as arithmetic drops it); a base value
// becomes refined only through the checked construction `Small(v)`, which
// the backend realizes as the base value guarded by the predicate — a trap,
// never a wrong value — and the interpreter as an assertion. Inside a body,
// a parameter or binding of a refined type carries the predicate as extent
// facts, so `table[i]` with `i: Small` and a 256-element table is proven.

// CodeRefinementShape reports a refinement declaration outside the shape:
// a base that is not a machine integer, a predicate that is not Bool.
const CodeRefinementShape = "OAK-T0602"

// CodeRefinementLiteral reports an integer literal written where a refined
// type is expected whose predicate is not proven of the literal at compile
// time (docs/spec/20-types.md section 12).
const CodeRefinementLiteral = "OAK-T0603"

// CodeRefinementStorage reports a refinement naming storage that a form
// fills at the base type: the target of a view_as/span_as scalar view or a
// field span_as writes through (docs/spec/50-borrowing.md section 8d), the
// carrier of an Atomic cell (docs/spec/65-machine-memory.md section 1).
// Such storage would hold a refined value that no construction checked
// (docs/spec/20-types.md section 12).
const CodeRefinementStorage = "OAK-T0604"

type refinementInfo struct {
	base      *PrimitiveType
	predicate ast.Expression
}

// RefinementSubject is the name by which a refinement's predicate reads
// the value the refinement holds: `value` in
// `Small: type = u32 where value < 50` (docs/spec/20-types.md section
// 12). The checker binds it for the predicate, and it names nothing in
// scope: beside a declaration of the program under the spelling the
// predicate still reads its subject. A pass that gives declarations
// another spelling asks here, so that it leaves the subject as it is
// written (compiler/unscoped_names.go).
const RefinementSubject = "value"

// checkRefinementType registers `Name: type = Base where pred`.
func (tc *TypeChecker) checkRefinementType(stmt *ast.ADTType) {
	if len(stmt.TypeParams) != 0 || len(stmt.Variants) != 1 || stmt.Variants[0].Payload == nil {
		tc.addTypeDiagnostic(stmt.Name, CodeRefinementShape,
			fmt.Sprintf("refinement %s: a refinement names one base type and no type parameters", stmt.Name.Value))
		return
	}
	baseType := tc.parseTypeExpression(stmt.Variants[0].Payload)
	base, isPrim := baseType.(*PrimitiveType)
	if !isPrim || !tc.isNumericType(base) || base.Refinement != "" {
		tc.addTypeDiagnostic(stmt.Name, CodeRefinementShape,
			fmt.Sprintf("refinement %s: the base must be a machine integer type, not %s", stmt.Name.Value, stmt.Variants[0].Payload.String()))
		return
	}
	// The predicate types with `value` at the base.
	predicateEnv := NewEnclosedTypeEnvironment(tc.env)
	predicateEnv.SetType(RefinementSubject, &PrimitiveType{Name: base.Name})
	outer := tc.env
	tc.env = predicateEnv
	predicateType := tc.checkExpression(stmt.Refinement, &BoolType{})
	tc.env = outer
	if predicateType == nil {
		return
	}
	if !predicateType.Equals(&BoolType{}) {
		tc.addTypeDiagnostic(stmt.Refinement, CodeRefinementShape,
			fmt.Sprintf("refinement %s: the predicate is %s, not Bool", stmt.Name.Value, predicateType.String()))
		return
	}
	if tc.refinements == nil {
		tc.refinements = map[string]*refinementInfo{}
	}
	tc.refinements[stmt.Name.Value] = &refinementInfo{base: &PrimitiveType{Name: base.Name}, predicate: stmt.Refinement}
	tc.env.SetTypeName(stmt.Name.Value, &PrimitiveType{Name: base.Name, Refinement: stmt.Name.Value})
}

// refusesRefinementName reports a function declared inside a body under
// the name of a refinement, and whether it did.
//
// A base value becomes refined only through the checked construction
// `Name(v)` (docs/spec/20-types.md section 12): the construction is a call
// of the type's name, in every scope the type is in, as `u8(x)` is the
// construction of a primitive type. A function declared inside a body
// hides a function of the package with its name
// (docs/spec/10-syntax.md section 3), and nothing lets it hide a type: an
// unqualified name means one declaration, by existence and never by
// precedence (docs/spec/83-modules.md section 3.4). So the declaration is
// refused, as one under the name of a primitive type is
// (compiler/builtin_shadow.go). It was accepted and never called: a call
// of the name is read as the construction before any scope is asked
// (checkInvocationExpression), so `Small(v)` beside a function `Small`
// declared in the body checked `v` against the predicate and returned it.
func (tc *TypeChecker) refusesRefinementName(stmt *ast.FunctionStatement) bool {
	if stmt == nil || stmt.Name == nil || stmt.Receiver != nil || !tc.insideBody() || tc.refinements[stmt.Name.Value] == nil {
		return false
	}
	name := ast.SourceSpelling(stmt.Name.Value)
	// The spelling as the checker holds it: a refinement the root declares
	// under a name it gives up (ast.GivenUpName) is spelled as the program
	// wrote it by SourceSpellingOfName, and is no instance.
	if applied := tc.sourceSpellingOfName(stmt.Name.Value); applied != stmt.Name.Value {
		// The name of an instance of a generic refinement, which the
		// program writes as an application (section 12.1): the instance is
		// a declaration of the package under that name, and the name is
		// not free for the body.
		tc.addCodedError(stmt.Name, CodeRedeclared, "%s is the name the refinement %s is compiled under, and a call of it is that refinement's checked construction; a function may not take the name", name, applied)
	} else {
		tc.addCodedError(stmt.Name, CodeRedeclared, "%s names a refinement type, and %s(v) is its checked construction wherever the type is in scope; a function may not take the name (Oak does not allow shadowing)", name, name)
	}
	if reported := tc.Diagnostics(); len(reported) != 0 {
		reported[len(reported)-1].AddHelp("give the function another name; a method, a field or a variant may be spelled like the type")
	}
	return true
}

// checkRefinementConstruction types `Name(v)` for a refinement Name: the
// argument at the base type, the result refined, the call recorded for
// the backend's guard. Nil when name is not a refinement.
func (tc *TypeChecker) checkRefinementConstruction(name string, call *ast.InvocationExpression) Type {
	info, isRefinement := tc.refinements[name]
	if !isRefinement {
		return nil
	}
	if len(call.Arguments) != 1 {
		tc.addError(call, "refinement %s takes one value to check, got %d", name, len(call.Arguments))
		return nil
	}
	argType := tc.checkExpression(call.Arguments[0], info.base)
	if argType == nil {
		return nil
	}
	if !tc.isAssignable(argType, info.base) {
		if prim, isPrim := argType.(*PrimitiveType); !isPrim || prim.Refinement == "" || !tc.isAssignable(&PrimitiveType{Name: prim.Name}, info.base) {
			tc.addError(call.Arguments[0], "refinement %s checks a %s, got %s", name, info.base.Name, argType.String())
			return nil
		}
	}
	if tc.refinementChecks == nil {
		tc.refinementChecks = map[tokenKey]string{}
	}
	call.CheckedBinding = ast.CallRefinement
	tc.refinementChecks[positionKey(call.Token)] = name
	// Static discharge: the facts in scope prove the predicate of the
	// argument — by the index laws for a bound, by evaluation for a
	// constant, by shape for divisibility (typechecker/discharge.go); the
	// guard is then never emitted, unless another construction at this
	// position keeps its own (typechecker/extents.go recordRefinementDischarge).
	tc.recordRefinementDischarge(call.Token, tc.dischargePredicate(info.predicate, call.Arguments[0], argType, info.base.Name))
	return &PrimitiveType{Name: info.base.Name, Refinement: name}
}

// unrefined is the type an operator computes at: the base of a refined
// type, and any other type unchanged. An operator reads a refined operand
// at its base and yields a base value (docs/spec/20-types.md section 12),
// so `s + s` with s: Slot is a u16 and returns to Slot only through the
// checked construction.
func unrefined(typ Type) Type {
	if prim, isPrim := typ.(*PrimitiveType); isPrim && prim != nil && prim.Refinement != "" {
		return &PrimitiveType{Name: prim.Name}
	}
	return typ
}

// checkRefinedLiteral decides an integer literal written where a refined
// type is expected: a declaration, an assignment, an argument, a field, an
// element, a payload, a return (docs/spec/20-types.md section 12). The
// literal stands for the construction Name(literal) with its check made at
// compile time, so it is admitted exactly when the static discharge proves
// the predicate of it (typechecker/discharge.go) and refused otherwise: a
// literal has no guard to fall back on. negated marks the operand of a
// unary minus, which is one constant with its sign; the diagnostic points
// at node. An expected type that is not refined admits every literal that
// fits it.
func (tc *TypeChecker) checkRefinedLiteral(node ast.Expression, literal *ast.IntegerLiteral, negated bool, expected *PrimitiveType) {
	if expected.Refinement == "" {
		return
	}
	constant, text := literal, literal.Token.Literal
	if negated {
		constant, text = &ast.IntegerLiteral{Token: literal.Token, Value: -literal.Value}, "-"+literal.Token.Literal
	}
	info, declared := tc.refinements[expected.Refinement]
	if !declared {
		tc.addTypeDiagnostic(node, CodeRefinementLiteral,
			fmt.Sprintf("literal %s is not proven inside the refinement %s", text, expected.Refinement))
		return
	}
	if tc.dischargePredicate(info.predicate, constant, info.base, info.base.Name) {
		return
	}
	domain := fmt.Sprintf("%s holds the %s values where %s", expected.Refinement, info.base.Name, info.predicate.String())
	if holds, decided := tc.foldPredicate(info.predicate, constant.Value, info.base.Name); decided && !holds {
		d := tc.addTypeDiagnostic(node, CodeRefinementLiteral,
			fmt.Sprintf("literal %s is outside the refinement %s", text, expected.Refinement))
		d.AddNote(domain)
		return
	}
	// The predicate is outside what the checker evaluates. The literal is
	// refused rather than assumed, and the construction keeps its guard.
	d := tc.addTypeDiagnostic(node, CodeRefinementLiteral,
		fmt.Sprintf("literal %s is not proven inside the refinement %s", text, expected.Refinement))
	d.AddNote(domain + "; a literal is admitted only when that is decided at compile time")
	d.AddHelp(fmt.Sprintf("construct it with %s(%s), which checks the predicate at run time", expected.Refinement, text))
}

// predicateBound reads the exclusive upper bound a predicate puts on
// `value`: `value < K` or `value <= K` with a literal K (either order),
// the tightest such conjunct of an `&&`.
func predicateBound(predicate ast.Expression) (int64, bool) {
	infix, isInfix := predicate.(*ast.InfixExpression)
	if !isInfix {
		return 0, false
	}
	if infix.Operator == "&&" {
		left, okLeft := predicateBound(infix.Left)
		right, okRight := predicateBound(infix.Right)
		switch {
		case okLeft && okRight && right < left:
			return right, true
		case okLeft:
			return left, true
		default:
			return right, okRight
		}
	}
	return upperBoundOf(infix)
}

// predicateNonNegative reports a refinement predicate that bounds its
// value below by zero: a conjunct `value >= K` (or its mirror forms) with
// K at least 0, anywhere in an && chain.
func predicateNonNegative(predicate ast.Expression) bool {
	infix, isInfix := predicate.(*ast.InfixExpression)
	if !isInfix {
		return false
	}
	if infix.Operator == "&&" {
		return predicateNonNegative(infix.Left) || predicateNonNegative(infix.Right)
	}
	low, ok := lowerBoundOf(infix)
	return ok && low >= 0
}

// RefinementDischarged reports whether the construction at tok was proven
// by the facts in scope, so the backend emits no guard.
func (tc *TypeChecker) RefinementDischarged(tok token.Token) bool {
	return tc.refinementDischarged[positionKey(tok)]
}

// Refinement reports a declared refinement: its base type name and predicate.
func (tc *TypeChecker) Refinement(name string) (string, ast.Expression, bool) {
	info, ok := tc.refinements[name]
	if !ok {
		return "", nil, false
	}
	return info.base.Name, info.predicate, true
}

// RefinedConstruction reports the refinement a call at tok constructs.
func (tc *TypeChecker) RefinedConstruction(tok token.Token) (string, bool) {
	name, ok := tc.refinementChecks[positionKey(tok)]
	return name, ok
}

// refinementFacts are the extent facts a binding of a refined type carries:
// the predicate with `value` read as the binding, through the same reader
// the loop guards use (typechecker/extents.go).
func (tc *TypeChecker) refinementFacts(binding string, typ Type) []extentFact {
	prim, isPrim := typ.(*PrimitiveType)
	if !isPrim || prim.Refinement == "" || !tc.localBinding(binding) {
		return nil
	}
	info, ok := tc.refinements[prim.Refinement]
	if !ok {
		return nil
	}
	predicate := substituteIdentifier(info.predicate, "value", binding)
	if predicate == nil {
		return nil
	}
	return tc.factsFromCondition(predicate)
}

// substituteIdentifier copies the expression forms a predicate may use,
// renaming one identifier; anything else yields nil (no facts, never a
// wrong one).
func substituteIdentifier(expr ast.Expression, from, to string) ast.Expression {
	switch e := expr.(type) {
	case *ast.Identifier:
		if e.Value == from {
			return &ast.Identifier{Token: e.Token, Value: to}
		}
		return &ast.Identifier{Token: e.Token, Value: e.Value}
	case *ast.IntegerLiteral:
		return e
	case *ast.Boolean:
		return e
	case *ast.PrefixExpression:
		right := substituteIdentifier(e.Right, from, to)
		if right == nil {
			return nil
		}
		return &ast.PrefixExpression{Token: e.Token, Operator: e.Operator, Right: right}
	case *ast.InfixExpression:
		left := substituteIdentifier(e.Left, from, to)
		right := substituteIdentifier(e.Right, from, to)
		if left == nil || right == nil {
			return nil
		}
		return &ast.InfixExpression{Token: e.Token, Left: left, Operator: e.Operator, Right: right}
	case *ast.InvocationExpression:
		fn, isIdent := e.Function.(*ast.Identifier)
		if !isIdent {
			return nil
		}
		args := make([]ast.Expression, len(e.Arguments))
		for i, arg := range e.Arguments {
			if args[i] = substituteIdentifier(arg, from, to); args[i] == nil {
				return nil
			}
		}
		return &ast.InvocationExpression{Token: e.Token, Function: &ast.Identifier{Token: fn.Token, Value: fn.Value}, Arguments: args}
	}
	return nil
}

// refinedBelow recognizes a construction `Name(e)` of a refinement whose
// predicate is `value < K` or `value <= K`, and returns the exclusive
// bound the constructed value satisfies.
func (tc *TypeChecker) refinedBelow(expr ast.Expression) (string, int64, bool) {
	call, isCall := expr.(*ast.InvocationExpression)
	if !isCall || len(call.Arguments) != 1 {
		return "", 0, false
	}
	// The index is proven before it is typed, so the construction is
	// recognized by its spelling: a call to a declared refinement's name,
	// which the checker types as nothing else.
	fn, isIdent := call.Function.(*ast.Identifier)
	if !isIdent {
		return "", 0, false
	}
	info, ok := tc.refinements[fn.Value]
	if !ok {
		return "", 0, false
	}
	name := fn.Value
	bound, ok := predicateBound(info.predicate)
	if !ok {
		return "", 0, false
	}
	return name, bound, true
}

// recordRefinedIndexProof proves `c[e]` when e has a refined type whose
// predicate bounds it below the container's static extent: the value was
// constructed through the guard, whatever expression produced it.
func (tc *TypeChecker) recordRefinedIndexProof(expr *ast.IndexExpression, arr *ArrayType, indexType Type) {
	prim, isPrim := indexType.(*PrimitiveType)
	if !isPrim || prim.Refinement == "" || arr == nil || arr.Length < 0 || arr.IsSlice || arr.IsSpan {
		return
	}
	info, ok := tc.refinements[prim.Refinement]
	if !ok {
		return
	}
	bound, ok := predicateBound(info.predicate)
	if !ok || bound > arr.Length {
		return
	}
	if info.base != nil && isSignedName(info.base.Name) && !predicateNonNegative(info.predicate) {
		// An upper bound alone does not keep a signed value in range:
		// `S: type = i32 where value < 4` admits S(-3), and TABLE[S(-3)]
		// was emitted unchecked (review: redteam-memory-safety MS-5). The
		// extent laws are stated over naturals, so the predicate must
		// also bound the value below by zero.
		return
	}
	name, _ := extentContainerPath(expr.Left)
	tc.recordCheckedIndexProof(expr.Token, name, arr, "index-in-extent", "checked refinement predicate", "refinement="+prim.Refinement)
}

// RefinementConstructions counts the constructions the program makes: the
// ones whose guard stays (a runtime check) and the ones the facts in scope
// discharged.
func (tc *TypeChecker) RefinementConstructions() (guarded, discharged int) {
	for key := range tc.refinementChecks {
		if tc.refinementDischarged[key] {
			discharged++
		} else {
			guarded++
		}
	}
	return guarded, discharged
}

// Refinements lists the declared refinements by name, sorted.
func (tc *TypeChecker) Refinements() []string {
	names := make([]string, 0, len(tc.refinements))
	for name := range tc.refinements {
		names = append(names, name)
	}
	sort.Strings(names)
	return names
}

// RefinementPredicateOver returns name's predicate with `value` read as
// binding — the hypothesis a theorem over a refined parameter carries.
// False when name is not a refinement or the predicate is outside the
// copyable forms.
func (tc *TypeChecker) RefinementPredicateOver(name, binding string) (ast.Expression, bool) {
	info, ok := tc.refinements[name]
	if !ok {
		return nil, false
	}
	predicate := substituteIdentifier(info.predicate, "value", binding)
	return predicate, predicate != nil
}

// refinedZero is a refined component of a zero value that zero is not
// proven to satisfy: the path to it from the binding, the refinement's name,
// and whether the predicate was decided false at zero rather than left
// undecided (either refuses the declaration).
type refinedZero struct {
	path       string
	refinement string
	decided    bool
}

// zeroOutsideRefinement reports a refined component of the zero value of
// typ whose predicate zero is not proven to satisfy, for a binding declared
// without an initializer (docs/spec/20-types.md section 12): nothing but
// the checked construction produces a refined value, and zero
// initialization is no construction. The walk is over the storage the
// declaration constructs, with the traversal zeroContainsCallable uses for
// function values (typechecker/callable_initialization.go): a scalar,
// every field of a record, the elements of a nonempty owned array, and,
// for a sum, the payload of its first variant, which is the variant
// zero-initialized storage holds (docs/spec/30-adts-patterns.md section
// 2). The other variants are not constructed, and a view or a span
// constructs no element. Record templates, generic sums and names declared
// after their use are followed to their instantiation. A refinement the
// checker cannot decide at zero is reported like one zero is outside: the
// declaration is refused, never assumed. Nil when the zero value is sound.
func (tc *TypeChecker) zeroOutsideRefinement(typ Type) *refinedZero {
	type storageNode struct {
		typ     Type
		context string
	}
	seen := make(map[storageNode]bool)
	context := ""
	adts := make(map[string]bool)
	var visit func(Type, string, map[string]*refinedZero) *refinedZero
	visit = func(typ Type, path string, bindings map[string]*refinedZero) *refinedZero {
		if typ == nil {
			return nil
		}
		if parameter, ok := typ.(*ADTType); ok {
			if bound, isParameter := bindings[parameter.Name]; isParameter {
				if bound == nil {
					return nil
				}
				return &refinedZero{path: path + bound.path, refinement: bound.refinement, decided: bound.decided}
			}
		}
		node := storageNode{typ, context}
		if seen[node] {
			return nil
		}
		seen[node] = true
		defer delete(seen, node)
		switch t := typ.(type) {
		case *PrimitiveType:
			if t.Refinement == "" {
				return nil
			}
			info, declared := tc.refinements[t.Refinement]
			if !declared {
				return &refinedZero{path: path, refinement: t.Refinement}
			}
			holds, decided := tc.foldPredicate(info.predicate, 0, info.base.Name)
			if decided && holds {
				return nil
			}
			return &refinedZero{path: path, refinement: t.Refinement, decided: decided}
		case *RecordType:
			for _, name := range t.orderedFieldNames() {
				if found := visit(t.Fields[name], path+"."+name, bindings); found != nil {
					return found
				}
			}
		case *ArrayType:
			if !t.IsSlice && !t.IsSpan && t.Length != 0 {
				return visit(t.ElementType, path+"[]", bindings)
			}
		case *AtomicType:
			return visit(t.Element, path, bindings)
		case *UnionType:
			for _, member := range t.Types {
				if found := visit(member, path, bindings); found != nil {
					return found
				}
			}
		case *IntersectionType:
			for _, member := range t.Types {
				if found := visit(member, path, bindings); found != nil {
					return found
				}
			}
		default:
			name, _, args, ok := adtInstantiation(typ)
			if !ok {
				return nil
			}
			// A record template's instantiation nested in a substituted
			// type is spelled by its mangled name and resolves through the
			// instantiation cache; a name declared after its use resolves
			// through the environment now that it is declared.
			if record := tc.recordInstantiationCache[name]; record != nil {
				return visit(record, path, bindings)
			}
			if resolved, exists := tc.env.GetType(name); exists && resolved != typ {
				if _, unresolved := resolved.(*ADTType); !unresolved {
					return visit(resolved, path, bindings)
				}
			}
			def := tc.adtTypes[name]
			if def == nil || len(def.Variants) == 0 {
				return nil
			}
			// Each type argument is abstracted to what its own zero value
			// violates, the finite state zeroContainsCallable walks: a
			// payload mentions its parameters by name, and a recursive
			// application (F[F[T]]) revisits F in a state already open.
			// The payload of the first variant takes the arguments in
			// the order its result names the parameters
			// (payload_arguments.go): in First[u32, Pos], with
			// `Swap: A => First[B, A]` first, the zero payload is a Pos.
			first := def.Variants[0]
			places := ResultArgumentPlaces(def.TypeParams, first.ResultIndices)
			next := make(map[string]*refinedZero, len(def.TypeParams))
			key := name + ":"
			for i, parameter := range def.TypeParams {
				var found *refinedZero
				place := i
				if places != nil {
					place = places[i]
				}
				if place < len(args) {
					found = visit(args[place], "", bindings)
				}
				next[parameter] = found
				if found != nil {
					key += "1"
				} else {
					key += "0"
				}
			}
			if adts[key] {
				return nil
			}
			adts[key] = true
			defer delete(adts, key)
			previous := context
			context = key
			defer func() { context = previous }()
			// Zero-initialized storage holds tag zero, the first variant,
			// with a zero payload; no other payload is constructed.
			return visit(tc.instantiatedVariantPayload(name, first, nil), path+"::"+first.Name, next)
		}
		return nil
	}
	return visit(typ, "", nil)
}

// reportZeroOutsideRefinement refuses the value-less declaration stmt of
// type typ, whose zero value holds found.
func (tc *TypeChecker) reportZeroOutsideRefinement(stmt *ast.VariableDeclaration, typ Type, found *refinedZero) {
	verdict := "is outside"
	if !found.decided {
		verdict = "is not proven inside"
	}
	d := tc.addTypeDiagnostic(stmt.Name, CodeRefinementShape,
		fmt.Sprintf("variable %s: the zero value of %s%s %s the refinement %s; initialize it", stmt.Name.Value, typ.String(), found.path, verdict, found.refinement))
	if strings.Contains(found.path, "::") {
		d.AddNote("a sum declared without a value is its first variant with a zero payload (docs/spec/30-adts-patterns.md section 2)")
	}
}

// refinedReinterpretTarget refuses view_as[R] and span_as[R] for a
// refinement R (docs/spec/50-borrowing.md section 8d, docs/spec/20-types.md
// section 12): the scalar view would be a []R or a [*]R over storage that
// holds whatever its records hold, and reading an element would yield an R
// that no construction checked. It reports the refusal and returns true.
func (tc *TypeChecker) refinedReinterpretTarget(name string, syntax ast.Expression, target *PrimitiveType) bool {
	if target.Refinement == "" {
		return false
	}
	d := tc.addTypeDiagnostic(syntax, CodeRefinementStorage,
		fmt.Sprintf("%s[%s]: the target is a fixed-width integer or floating-point type, not the refinement %s", name, target.Refinement, target.Refinement))
	d.AddNote(fmt.Sprintf("a scalar view of records would hold %s values that no construction %s(v) checked (docs/spec/20-types.md section 12)", target.Refinement, target.Refinement))
	d.AddHelp(fmt.Sprintf("view the records with %s[%s] and construct %s(v) from an element where a %s is needed", name, target.Name, target.Refinement, target.Refinement))
	return true
}

// refinedReinterpretField refuses span_as over a record whose field holds
// scalar, a refinement of the target (docs/spec/50-borrowing.md section 8d,
// docs/spec/20-types.md section 12): a store through the span would put any
// base value into the field, which is how a u16 reached a refined field
// with no construction. view_as only reads, and reads a refined field at
// its base as any refined value flows to its base, so it is admitted. It
// reports the refusal and returns true.
func (tc *TypeChecker) refinedReinterpretField(name string, target *PrimitiveType, source ast.Expression, record *RecordType, field string, scalar *PrimitiveType) bool {
	if name != "span_as" || scalar.Refinement == "" {
		return false
	}
	d := tc.addTypeDiagnostic(source, CodeRefinementStorage,
		fmt.Sprintf("span_as[%s]: field %s of %s holds the refinement %s, which a store through the span would bypass", target.Name, field, record.Name, scalar.Refinement))
	d.AddNote(fmt.Sprintf("the span is a [*]%s over the record's storage: a store through it puts any %s into %s, and nothing but the construction %s(v) produces a %s (docs/spec/20-types.md section 12)", target.Name, target.Name, field, scalar.Refinement, scalar.Refinement))
	d.AddHelp(fmt.Sprintf("write the field through the record's own span, where it is a %s, or read the record with view_as[%s]", scalar.Refinement, target.Name))
	return true
}

// refinedAtomicCarrier refuses Atomic[R] for a refinement R
// (docs/spec/65-machine-memory.md section 1, docs/spec/20-types.md section
// 12): a cell is zero-initialized storage that atomic_fetch_add_* adds to
// in place, so it would hold and return R values that no construction
// checked. A cell holds a base value. It reports the refusal and returns
// true; false for any other element.
func (tc *TypeChecker) refinedAtomicCarrier(node ast.Node, element Type) bool {
	carrier, isPrim := element.(*PrimitiveType)
	if !isPrim || carrier == nil || carrier.Refinement == "" {
		return false
	}
	d := tc.addTypeDiagnostic(node, CodeRefinementStorage,
		fmt.Sprintf("Atomic[%s]: an atomic cell holds a fixed-width integer, not the refinement %s", carrier.Refinement, carrier.Refinement))
	d.AddNote(fmt.Sprintf("a cell starts at zero and atomic_fetch_add_* adds in place, so it would hold %s values that no construction %s(v) checked (docs/spec/65-machine-memory.md section 1)", carrier.Refinement, carrier.Refinement))
	d.AddHelp(fmt.Sprintf("declare the cell as Atomic[%s] and construct %s(v) from a loaded value where a %s is needed", carrier.Name, carrier.Refinement, carrier.Refinement))
	return true
}
