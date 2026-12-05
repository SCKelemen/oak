package borrowchecker

// Region-indexed borrowed returns (docs/spec/50-borrowing.md section 8c).
// A function may return a view, a span, or a record carrying them when its
// signature names the parameter region the result borrows from: elided —
// a `[]T` return with exactly one `[]T` parameter of that element type, or
// `[*]T` with one `[*]T` — or explicit through region parameters
// (`frame[R]: (buf: View[u8, R]): View[u8, R]`, `Cursor[R]`), erased by the
// type checker into the side table read here. The parameter's owner
// outlives the call (`Oak.Escape.return_param_borrow_wf`), so the callee's
// obligation is provenance: the result must borrow that parameter and
// nothing else, or OAK-B0113 names what it borrows instead. At the caller
// the result is a reborrow of the argument (`Oak.Escape.reborrow_wf`):
// same owners, same kinds, bound at the caller's block depth, so every
// exclusivity and scope rule applies to it as to a borrow taken directly.

import (
	"fmt"
	"maps"
	"sort"
	"strconv"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/typechecker"
)

const parameterOwnerPrefix = "$parameter:"

// elidedRegion is the name of the region an elided signature implies.
const elidedRegion = "$elided"

// regionCandidate is the elision rule: a `[]T` return with exactly one
// `[]T` parameter of the same element type, or `[*]T` with exactly one
// `[*]T`, names that parameter as the region. Variadic functions have no
// candidate — the bundled trailing view is caller-stack storage that lives
// only for the call.
func regionCandidate(fn *typechecker.FunctionType) (int, bool) {
	if fn == nil || fn.Variadic {
		return -1, false
	}
	ret, isArray := fn.ReturnType.(*typechecker.ArrayType)
	if !isArray || (!ret.IsSlice && !ret.IsSpan) || ret.ElementType == nil {
		return -1, false
	}
	candidate := -1
	for i, param := range fn.Parameters {
		p, ok := param.(*typechecker.ArrayType)
		if !ok || p.IsSlice != ret.IsSlice || p.IsSpan != ret.IsSpan || p.ElementType == nil || !p.ElementType.Equals(ret.ElementType) {
			continue
		}
		if candidate >= 0 {
			return -1, false
		}
		candidate = i
	}
	return candidate, candidate >= 0
}

// functionType looks up a declared function's checked type.
func functionType(name string, env *typechecker.TypeEnvironment) *typechecker.FunctionType {
	scheme, ok := env.Get(name)
	if !ok || scheme == nil {
		return nil
	}
	fn, isFn := scheme.Type.(*typechecker.FunctionType)
	if !isFn {
		return nil
	}
	return fn
}

func (bc *BorrowChecker) pushLocalBinding(name string) {
	if name == "" {
		return
	}
	if bc.localBindings == nil {
		bc.localBindings = make(map[string]int)
	}
	bc.localBindings[name]++
}

func (bc *BorrowChecker) popLocalBinding(name string) {
	if name == "" || bc.localBindings == nil {
		return
	}
	bc.localBindings[name]--
	if bc.localBindings[name] <= 0 {
		delete(bc.localBindings, name)
	}
}

func (bc *BorrowChecker) isLocalBinding(name string) bool {
	return bc.localBindings[name] > 0 || bc.quantifierScalars[name] > 0
}

// isDirectDeclaredCall reports whether call directly invokes a declared Oak
// function rather than an indirect callable value (function-typed parameter,
// local or global variable, match payload, or foreign function pointer).
func (bc *BorrowChecker) isDirectDeclaredCall(call *ast.InvocationExpression) (string, bool) {
	if call == nil || call.ResolvedMethod != "" {
		return "", false
	}
	ident, isIdent := call.Function.(*ast.Identifier)
	if !isIdent {
		return "", false
	}
	name := ident.Value
	if bc.isLocalBinding(name) || bc.returnBindings[ident] != nil {
		return "", false
	}
	// A function declared inside a body is a declared function while its
	// name is in scope (borrowchecker/local_functions.go). The type
	// checker resolves its call to a binding of the body, as it does a
	// call through a function value.
	if bc.localFunction(name) != nil {
		return name, true
	}
	if !bc.declaredFunctions[name] {
		return "", false
	}
	if call.CheckedBinding == ast.CallValue && name != bc.currentFunction {
		return "", false
	}
	return name, true
}

func (bc *BorrowChecker) isDirectDeclaredCallName(call *ast.InvocationExpression) string {
	name, _ := bc.isDirectDeclaredCall(call)
	return name
}

// declaredRegionSignatureFor is a declared function's effective region
// signature: the declared one when it has region parameters, else the
// elided one. Only statically declared functions carry region contracts;
// indirect calls through function values must use callRegionSignature.
//
// The name is read where the checker is: a function declared inside a body
// has the contract of its own declaration, written or elided, and hides a
// function of the package with the same name
// (borrowchecker/local_functions.go).
func (bc *BorrowChecker) declaredRegionSignatureFor(name string, env *typechecker.TypeEnvironment) (*typechecker.FunctionType, typechecker.RegionSignature, bool) {
	fn := functionType(name, env)
	sig, declared := env.RegionSignature(name)
	if local := bc.localFunction(name); local != nil {
		fn = local.signature
		sig, declared = env.LocalRegionSignature(local.declaration)
	}
	if fn == nil {
		return nil, typechecker.RegionSignature{}, false
	}
	if declared {
		return fn, sig, true
	}
	idx, ok := regionCandidate(fn)
	if !ok {
		return fn, typechecker.RegionSignature{}, false
	}
	sig = typechecker.RegionSignature{Regions: []string{elidedRegion}, Params: make([]string, len(fn.Parameters)), Return: elidedRegion}
	sig.Params[idx] = elidedRegion
	return fn, sig, true
}

// callRegionSignature returns the effective region signature of a direct call
// to a declared Oak function. Indirect calls through function-typed values
// erase regions (docs/spec/50-borrowing.md section 8c) and have no region
// contract here, so borrow-returning indirect calls fail closed.
func (bc *BorrowChecker) callRegionSignature(call *ast.InvocationExpression, env *typechecker.TypeEnvironment) (string, *typechecker.FunctionType, typechecker.RegionSignature, bool) {
	name, ok := bc.isDirectDeclaredCall(call)
	if !ok {
		return "", nil, typechecker.RegionSignature{}, false
	}
	fn, sig, has := bc.declaredRegionSignatureFor(name, env)
	if !has {
		return "", fn, typechecker.RegionSignature{}, false
	}
	return name, fn, sig, true
}

// checkRegionFunctionValue rejects using an explicitly region-polymorphic
// function as a first-class callable value: function types erase region
// parameters (docs/spec/50-borrowing.md section 8c).
func (bc *BorrowChecker) checkRegionFunctionValue(ident *ast.Identifier, env *typechecker.TypeEnvironment) {
	if ident == nil || bc.isLocalBinding(ident.Value) {
		return
	}
	// A function declared inside a body with a region parameter is held
	// to this as one of the package is.
	if local := bc.localFunction(ident.Value); local != nil {
		if _, declared := env.LocalRegionSignature(local.declaration); !declared {
			return
		}
	} else {
		if !bc.declaredFunctions[ident.Value] {
			return
		}
		if _, declared := env.RegionSignature(ident.Value); !declared {
			return
		}
	}
	if typ := env.CheckedExpressionType(ident); typ != nil {
		if _, isFn := typ.(*typechecker.FunctionType); !isFn {
			return
		}
	} else if bc.calledFunctionType(ident.Value, env) == nil {
		return
	}
	d := bc.reportBorrow(ident, CodeReturnedBorrowRegion,
		fmt.Sprintf("region-polymorphic function %q cannot be used as a function value", ident.Value))
	d.AddNote("function types erase region parameters, so indirect calls cannot preserve the function's region contract")
	d.AddHelp("call the function directly instead of passing or storing it as a function value")
}

// withPrefix names a borrow field under a binding.
func withPrefix(binding, path string) string {
	if binding == "" {
		return path
	}
	if path == "" {
		return binding
	}
	return binding + "." + path
}

// returnKind classifies a region-indexed return type.
type returnKind int

const (
	returnsView returnKind = iota
	returnsSpan
	returnsAggregate // a record, or an ADT whose payloads carry borrows
)

// regionContract is what a function's body owes its signature: the owners
// of the return region, and the shape of the returned value.
type regionContract struct {
	function    string
	region      string
	kind        returnKind
	owners      map[string]bool
	checked     bool
	bodyBlock   *ast.BlockStatement // only the actual function body may discharge the return contract
	fieldOwners map[string]string   // result path -> exact parameter owner
}

// paramRegions reports the region each parameter of a declared function
// carries (empty when the function has no region structure).
func (bc *BorrowChecker) paramRegions(stmt *ast.FunctionStatement, env *typechecker.TypeEnvironment) []string {
	if stmt == nil || stmt.Name == nil {
		return nil
	}
	_, sig, ok := bc.declaredRegionSignatureFor(typechecker.CallableBindingName(stmt), env)
	if !ok {
		return nil
	}
	return sig.Params
}

// returnContractFor validates a function's region signature and builds
// the contract its body is checked against. nil means the signature has no
// region-indexed return and the conservative escape rule applies. An
// invalid signature is reported here and yields a contract that is
// already discharged, so the escape rule does not report it twice.
func (bc *BorrowChecker) returnContractFor(stmt *ast.FunctionStatement, env *typechecker.TypeEnvironment) *regionContract {
	if stmt == nil || stmt.Name == nil {
		return nil
	}
	fn, sig, ok := bc.declaredRegionSignatureFor(typechecker.CallableBindingName(stmt), env)
	if ok && sig.FieldSensitive {
		return bc.multipleRegionContract(stmt, fn, sig, env)
	}
	if !ok || sig.Return == "" {
		return nil
	}
	var origin ast.Node = stmt.ReturnType
	if origin == nil {
		origin = stmt.Name
	}
	contract := &regionContract{function: stmt.Name.Value, region: sig.Return, owners: map[string]bool{}}
	invalid := func(title, note string) *regionContract {
		d := bc.reportBorrow(origin, CodeReturnedBorrowRegion, title)
		d.AddNote(note)
		contract.checked = true
		return contract
	}
	switch ret := fn.ReturnType.(type) {
	case *typechecker.ArrayType:
		switch {
		case ret.IsSpan:
			contract.kind = returnsSpan
		case ret.IsSlice:
			contract.kind = returnsView
		default:
			return nil
		}
	case *typechecker.RecordType:
		if !env.ContainsBorrowStorage(ret) {
			return nil
		}
		rec, declared := env.RegionRecord(ret.Name)
		if !declared || len(rec.Regions) != 1 {
			return invalid(fmt.Sprintf("function %q returns record %q with borrows but no single declared region", stmt.Name.Value, ret.Name),
				"a record that crosses a call carries its borrows in exactly one region parameter (Cursor[R]: type = struct { data: View[u8, R], ... })")
		}
		if _, complete := env.BorrowPaths(ret); !complete {
			return invalid(fmt.Sprintf("function %q returns record %q whose borrowed fields cannot all be tracked", stmt.Name.Value, ret.Name),
				"only view and span fields (and records of them) cross a call in a region; strings and unions of borrows do not")
		}
		contract.kind = returnsAggregate
	default:
		// An ADT carrying borrows in its payloads (Result[Cursor[R], E],
		// Option[View[u8, R]]): the signature's return region names them.
		if !env.ContainsBorrowStorage(fn.ReturnType) {
			return nil
		}
		if _, complete := env.BorrowPaths(fn.ReturnType); !complete {
			return invalid(fmt.Sprintf("function %q returns a value whose borrowed fields cannot all be tracked", stmt.Name.Value),
				"only views, spans, records of them, and ADT payloads of them cross a call in a region; strings and unions of borrows do not")
		}
		contract.kind = returnsAggregate
	}
	labeled := 0
	for i, region := range sig.Params {
		if region != sig.Return || i >= len(fn.Parameters) || i >= len(stmt.Parameters) || stmt.Parameters[i].Name == nil {
			continue
		}
		labeled++
		name := stmt.Parameters[i].Name.Value
		switch pt := fn.Parameters[i].(type) {
		case *typechecker.ArrayType:
			// A view result may come from a span region (section 8c,
			// increment 5): at the caller it is a read-only reborrow of the
			// argument span, which suspends the span while the view lives,
			// so no write can reach what the view reads.
			if contract.kind == returnsView && !pt.IsSlice && !pt.IsSpan {
				return invalid(fmt.Sprintf("function %q returns a view from region %s, but parameter %q is neither a view nor a span", stmt.Name.Value, displayRegion(sig.Return), name),
					"a view result borrows a view or span parameter")
			}
			if contract.kind == returnsSpan && !pt.IsSpan {
				return invalid(fmt.Sprintf("function %q returns a span from region %s, but parameter %q gives that region a read-only view", stmt.Name.Value, displayRegion(sig.Return), name),
					"writable access cannot be derived from a read-only view")
			}
			contract.owners[parameterOwnerPrefix+name] = true
		default:
			fields, complete := env.BorrowPaths(fn.Parameters[i])
			if !complete {
				return invalid(fmt.Sprintf("function %q: region parameter %q has borrowed fields that cannot all be tracked", stmt.Name.Value, name),
					"only views, spans, records of them, and ADT payloads of them can be a region's source")
			}
			if len(contract.owners) == 0 && len(fields) > 8 {
				contract.owners = make(map[string]bool, len(fields))
			}
			for _, field := range fields {
				contract.owners[withPrefix(parameterOwnerPrefix+name, field.Path)] = true
			}
		}
	}
	if labeled == 0 {
		return invalid(fmt.Sprintf("function %q returns a borrow in region %s, which names no parameter", stmt.Name.Value, displayRegion(sig.Return)),
			"a returned borrow must come from a parameter's owner; give a view, span, or record parameter this region")
	}
	if labeled > 1 {
		return invalid(fmt.Sprintf("function %q gives region %s to %d parameters", stmt.Name.Value, displayRegion(sig.Return), labeled),
			"a region names exactly one parameter in this increment; the caller must know which argument the result borrows")
	}
	if len(contract.owners) == 0 {
		return invalid(fmt.Sprintf("function %q: region %s labels a parameter that carries no borrow", stmt.Name.Value, displayRegion(sig.Return)),
			"only view, span, and region-carrying record parameters can be a region's source")
	}
	return contract
}

func displayRegion(region string) string {
	if region == elidedRegion {
		return "(elided)"
	}
	return region
}

// registerRegionAggregateParameter registers an aggregate parameter's borrow
// fields as borrows of synthetic owners, one per path.
func (bc *BorrowChecker) registerRegionAggregateParameter(name string, typ typechecker.Type, origin ast.Node, env *typechecker.TypeEnvironment) bool {
	fields, complete := env.BorrowPaths(typ)
	if !complete {
		return false
	}
	// These fields all acquire distinct loans. Reserve their known size in
	// a fresh function scope without replacing any surrounding owner state.
	if len(fields) > 8 && len(bc.activeBorrows) == 0 && len(bc.ownerStates) == 0 {
		bc.activeBorrows = make(map[string]borrowInfo, len(fields))
		bc.ownerStates = make(map[string]BorrowState, len(fields))
	}
	for _, field := range fields {
		owner := withPrefix(parameterOwnerPrefix+name, field.Path)
		if field.Span {
			bc.createSpanBorrowWithRegion(owner, withPrefix(name, field.Path), nil, origin)
		} else {
			bc.createViewBorrowWithRegion(owner, withPrefix(name, field.Path), nil, origin)
		}
	}
	return true
}

// checkReturnedProvenance is the callee's obligation: every borrow the
// result carries must come from the contract's region. Runs while the
// body's borrows are still live.
func (bc *BorrowChecker) checkReturnedProvenance(result ast.Expression, contract *regionContract, env *typechecker.TypeEnvironment) {
	if contract == nil || contract.checked {
		return
	}
	contract.checked = true
	if result == nil {
		return
	}
	if contract.fieldOwners != nil {
		for _, path := range sortedRegionPaths(contract.fieldOwners) {
			owners, ok := bc.fieldProvenance(result, path, env, 0)
			valid := ok && len(owners) > 0
			for owner := range owners {
				valid = valid && owner == contract.fieldOwners[path]
			}
			if !valid {
				d := bc.reportBorrow(result, CodeReturnedBorrowRegion, fmt.Sprintf("function %q returns path %q outside its declared region", contract.function, path))
				d.AddNote(fmt.Sprintf("this field must borrow %s", describeOwner(contract.fieldOwners[path])))
			}
		}
		return
	}
	owners, ok := bc.provenanceOwners(result, env)
	if ok {
		outside := []string{}
		for owner := range owners {
			if !contract.owners[owner] {
				outside = append(outside, owner)
			}
		}
		if len(outside) == 0 {
			return
		}
		sort.Strings(outside)
		d := bc.reportBorrow(result, CodeReturnedBorrowRegion,
			fmt.Sprintf("function %q returns a borrow outside its region %s", contract.function, displayRegion(contract.region)))
		for _, owner := range outside {
			d.AddNote(fmt.Sprintf("the result borrows %s, which does not outlive the call", describeOwner(owner)))
		}
		d.AddHelp("return borrows of the region's parameter only (the parameter, a subslice of it, a local bound from it, or its fields), or return owned data")
		return
	}
	d := bc.reportBorrow(result, CodeReturnedBorrowRegion,
		fmt.Sprintf("function %q returns a borrow whose source the checker cannot trace", contract.function))
	d.AddNote("the returned expression is not a view, span, subslice, slice, field, record literal, or conditional over those whose sources are tracked")
	d.AddHelp("bind the borrow first and return the binding")
}

// describeOwner renders a synthetic or real owner name for a diagnostic.
func describeOwner(owner string) string {
	if strings.HasPrefix(owner, parameterOwnerPrefix) {
		rest := owner[len(parameterOwnerPrefix):]
		if dot := strings.IndexByte(rest, '.'); dot >= 0 {
			return fmt.Sprintf("field %q of parameter %q", rest[dot+1:], rest[:dot])
		}
		return fmt.Sprintf("parameter %q", rest)
	}
	if owner != "" && owner[0] == '$' {
		return "a temporary"
	}
	return fmt.Sprintf("local owner %q", owner)
}

// fieldPath renders a dotted field access chain rooted at an identifier.
func fieldPath(expr ast.Expression) (string, bool) {
	switch e := expr.(type) {
	case *ast.Identifier:
		return e.Value, true
	case *ast.IndexExpression:
		if !e.Dot {
			return "", false
		}
		field, isIdent := e.Index.(*ast.Identifier)
		if !isIdent {
			return "", false
		}
		base, ok := fieldPath(e.Left)
		if !ok {
			return "", false
		}
		return base + "." + field.Value, true
	}
	return "", false
}

// aggregateBorrowNames lists the tracked borrows a record binding carries
// (binding.field...), sorted.
func (bc *BorrowChecker) aggregateBorrowNames(binding string) []string {
	prefix := binding + "."
	var names []string
	for name := range bc.activeBorrows {
		if strings.HasPrefix(name, prefix) {
			names = append(names, name)
		}
	}
	sort.Strings(names)
	return names
}

// A return binding is shared by the identifier occurrences which resolve
// to that lexical declaration. Reassignment invalidates only that binding.
type returnBinding struct {
	source      ast.Expression
	pattern     bool
	payloadPath string // "$Full" for a tracked variant payload
}

// Only the innermost binding of a name is visible. Leaving a block or
// arm restores the entries it changed, without copying the enclosing scope.
type returnScope struct {
	names   map[string]*returnBinding
	changes []returnScopeChange
}

type returnScopeChange struct {
	name     string
	previous *returnBinding
}

func (s *returnScope) bind(name string, binding *returnBinding) {
	s.changes = append(s.changes, returnScopeChange{name, s.names[name]})
	s.names[name] = binding
}

func (s *returnScope) restore(mark int) {
	for i := len(s.changes) - 1; i >= mark; i-- {
		change := s.changes[i]
		if change.previous == nil {
			delete(s.names, change.name)
		} else {
			s.names[change.name] = change.previous
		}
	}
	s.changes = s.changes[:mark]
}

// Return checking happens after nested scopes close. Resolve uses while
// walking those scopes, before a sibling can introduce the same spelling.
func collectReturnBindings(body ast.Expression) map[*ast.Identifier]*returnBinding {
	uses := make(map[*ast.Identifier]*returnBinding)
	scope := returnScope{names: make(map[string]*returnBinding)}
	var statements func([]ast.Statement)
	var expression func(ast.Expression)
	statements = func(list []ast.Statement) {
		defer scope.restore(len(scope.changes))
		for _, stmt := range list {
			switch st := stmt.(type) {
			case *ast.VariableDeclaration:
				expression(st.Value)
				if st.Name != nil {
					scope.bind(st.Name.Value, &returnBinding{source: st.Value})
				}
			case *ast.AssignmentStatement:
				expression(st.Value)
				if st.Name != nil {
					if binding := scope.names[st.Name.Value]; binding != nil {
						binding.source = nil
					}
				}
			case *ast.IndexAssignmentStatement:
				expression(st.Target)
				expression(st.Value)
			case *ast.WhileStatement:
				expression(st.Condition)
				if st.Body != nil {
					statements(st.Body.Statements)
				}
			case *ast.IfStatement:
				expression(st.Condition)
				if st.Consequence != nil {
					statements(st.Consequence.Statements)
				}
				if st.Alternative != nil {
					statements([]ast.Statement{st.Alternative})
				}
			case *ast.UnsafeBlock:
				if st.Body != nil {
					statements(st.Body.Statements)
				}
			case *ast.ExpressionStatement:
				expression(st.Expression)
			case *ast.BlockStatement:
				statements(st.Statements)
			}
		}
	}
	expression = func(e ast.Expression) {
		switch x := e.(type) {
		case *ast.Identifier:
			if binding := scope.names[x.Value]; binding != nil {
				uses[x] = binding
			}
		case *ast.BlockExpression:
			if x.Block != nil {
				statements(x.Block.Statements)
			}
		case *ast.MatchExpression:
			expression(x.Scrutinee)
			for _, arm := range x.Arms {
				mark := len(scope.changes)
				pattern := arm.Pattern
				for {
					variant, ok := pattern.(*ast.VariantPattern)
					if !ok || variant.Variant == nil {
						break
					}
					pattern = variant.Payload
				}
				if binding, ok := pattern.(*ast.BindingPattern); ok && binding.Name != nil {
					origin := &returnBinding{pattern: true}
					// bindPayload tracks direct variant payloads. Other
					// patterns mask the name but grant no return authority.
					if variant, ok := arm.Pattern.(*ast.VariantPattern); ok && variant.Payload == binding && variant.Variant != nil {
						origin.source = x.Scrutinee
						origin.payloadPath = "$" + variant.Variant.Value
					}
					scope.bind(binding.Name.Value, origin)
				}
				expression(arm.Body)
				scope.restore(mark)
			}
		case *ast.InfixExpression:
			expression(x.Left)
			expression(x.Right)
		case *ast.PrefixExpression:
			expression(x.Right)
		case *ast.InvocationExpression:
			expression(x.Function)
			for _, arg := range x.Arguments {
				expression(arg)
			}
		case *ast.RecordLiteral:
			for _, field := range x.FieldOrder {
				expression(field.Value)
			}
		case *ast.VariantExpression:
			expression(x.Payload)
		case *ast.IndexExpression:
			expression(x.Left)
			if !x.Dot {
				expression(x.Index)
			}
		case *ast.SliceExpression:
			expression(x.Seq)
			expression(x.Low)
			expression(x.High)
		}
	}
	expression(body)
	return uses
}

// Resolve a payload use to its scrutinee and selected path before
// consulting live bindings by name.
func (bc *BorrowChecker) patternProjection(expr ast.Expression) (*returnBinding, string) {
	switch node := expr.(type) {
	case *ast.Identifier:
		if binding := bc.returnBindings[node]; binding != nil && binding.pattern {
			return binding, binding.payloadPath
		}
	case *ast.IndexExpression:
		if field, ok := node.Index.(*ast.Identifier); node.Dot && ok {
			if binding, path := bc.patternProjection(node.Left); binding != nil {
				return binding, withPrefix(path, field.Value)
			}
		}
	}
	return nil, ""
}

// staticValue resolves an identifier or field path to the expression that
// produced it, through declarations and record literals, when the borrows
// themselves are no longer live.
func (bc *BorrowChecker) staticValue(expr ast.Expression, depth int) (ast.Expression, bool) {
	if depth > 32 {
		return nil, false
	}
	switch e := expr.(type) {
	case *ast.Identifier:
		if binding := bc.returnBindings[e]; binding != nil && binding.source != nil {
			return binding.source, true
		}
		return nil, false
	case *ast.IndexExpression:
		if !e.Dot {
			return nil, false
		}
		field, isIdent := e.Index.(*ast.Identifier)
		if !isIdent {
			return nil, false
		}
		base, ok := bc.staticValue(e.Left, depth+1)
		if !ok {
			return nil, false
		}
		if literal, isLiteral := base.(*ast.RecordLiteral); isLiteral {
			if value, declared := literal.Fields[field.Value]; declared {
				return value, true
			}
			return nil, false
		}
		// A projection of a value produced whole (a call, a scrutinee):
		// its borrows are among the whole value's.
		return base, true
	}
	return nil, false
}

// A slice of an inline array borrows the place where the array is stored.
// Only an index through a view or span leaves that place for a caller's
// storage. Copying an array into a pattern or a local keeps it local.
func (bc *BorrowChecker) arrayPlaceOwners(place ast.Expression, env *typechecker.TypeEnvironment) (map[string]bool, bool) {
	for {
		switch e := place.(type) {
		case *ast.Identifier:
			return map[string]bool{e.Value: true}, true
		case *ast.IndexExpression:
			if !e.Dot {
				array, ok := env.CheckedExpressionType(e.Left).(*typechecker.ArrayType)
				if !ok {
					return nil, false
				}
				if array.IsSlice || array.IsSpan {
					return bc.provenanceOwners(e.Left, env)
				}
			}
			place = e.Left
		default:
			return nil, false
		}
	}
}

// A descriptor and its aliases may share this immutable set. Its identity
// also lets a whole-record return union shared field origins just once.
type borrowOrigins struct {
	owners map[string]bool
}

// originOwners returns a read-only set. Joins accumulate into a fresh map.
func (info borrowInfo) originOwners() map[string]bool {
	if info.origins != nil {
		return info.origins.owners
	}
	return map[string]bool{info.owner: true}
}

func (info borrowInfo) addOrigins(owners map[string]bool) {
	if info.origins == nil {
		owners[info.owner] = true
	} else {
		maps.Copy(owners, info.origins.owners)
	}
}

func (bc *BorrowChecker) aggregateOrigins(names []string) map[string]bool {
	owners := make(map[string]bool)
	var last *borrowOrigins
	for _, name := range names {
		info := bc.activeBorrows[name]
		if info.origins != nil {
			if info.origins == last {
				continue
			}
			last = info.origins
		}
		info.addOrigins(owners)
	}
	return owners
}

// The individual loans govern live access. The visible descriptor records
// the union of their origins so a later return, copy or reborrow must
// still satisfy the signature for every possible selection.
func (bc *BorrowChecker) setBorrowOrigins(name string, origins *borrowOrigins) {
	if origins == nil || len(origins.owners) == 0 {
		return
	}
	info, ok := bc.activeBorrows[name]
	if ok && (len(origins.owners) > 1 || !origins.owners[info.owner]) {
		info.origins = origins
		bc.activeBorrows[name] = info
	}
}

// provenanceOwners traces a borrow-valued expression to the set of owners
// it borrows: a tracked binding or field, a record binding's fields,
// `view(&owner)`/`span(&owner)`, a subslice or reinterpretation of a traced
// borrow, a slice expression, a record literal (its borrow fields), a
// conditional whose arms are all traced, a block's result, or a
// region-indexed call through its region argument.
func (bc *BorrowChecker) provenanceOwners(expr ast.Expression, env *typechecker.TypeEnvironment) (map[string]bool, bool) {
	if binding, path := bc.patternProjection(expr); binding != nil {
		return bc.fieldProvenance(binding.source, path, env, 0)
	}
	owners := map[string]bool{}
	merge := func(sub map[string]bool) {
		for owner := range sub {
			owners[owner] = true
		}
	}
	switch e := expr.(type) {
	case *ast.Identifier:
		if info, tracked := bc.activeBorrows[e.Value]; tracked {
			return info.originOwners(), true
		}
		if names := bc.aggregateBorrowNames(e.Value); len(names) > 0 {
			return bc.aggregateOrigins(names), true
		}
		if _, isOwner := bc.ownerStates[e.Value]; isOwner {
			// An owned array named where a borrow is expected borrows
			// itself. A record that owns an array (section 2) is owned data
			// when it is returned by value: it carries only what its borrow
			// fields carry, traced above or through its initializer below.
			if typ := env.CheckedExpressionType(e); typ == nil || !typechecker.HoldsOwnedArray(typ) {
				return map[string]bool{e.Value: true}, true
			}
		}
		if value, ok := bc.staticValue(e, 0); ok {
			return bc.provenanceOwners(value, env)
		}
		return nil, false
	case *ast.IndexExpression:
		if !e.Dot {
			return nil, false
		}
		path, ok := fieldPath(e)
		if !ok {
			return nil, false
		}
		if info, tracked := bc.activeBorrows[path]; tracked {
			return info.originOwners(), true
		}
		if names := bc.aggregateBorrowNames(path); len(names) > 0 {
			return bc.aggregateOrigins(names), true
		}
		if value, ok := bc.staticValue(e, 0); ok {
			return bc.provenanceOwners(value, env)
		}
		return nil, false
	case *ast.SliceExpression:
		if array, ok := env.CheckedExpressionType(e.Seq).(*typechecker.ArrayType); ok && !array.IsSlice && !array.IsSpan {
			return bc.arrayPlaceOwners(e.Seq, env)
		}
		return bc.provenanceOwners(e.Seq, env)
	case *ast.BlockExpression:
		return bc.provenanceOwners(e.Result(), env)
	case *ast.MatchExpression:
		if len(e.Arms) == 0 {
			return nil, false
		}
		for _, arm := range e.Arms {
			sub, ok := bc.provenanceOwners(arm.Body, env)
			if !ok {
				return nil, false
			}
			merge(sub)
		}
		return owners, true
	case *ast.RecordLiteral:
		for _, field := range e.FieldOrder {
			fieldType := env.CheckedExpressionType(field.Value)
			if fieldType == nil || !env.ContainsBorrowStorage(fieldType) {
				continue
			}
			sub, ok := bc.provenanceOwners(field.Value, env)
			if !ok {
				return nil, false
			}
			merge(sub)
		}
		return owners, true
	case *ast.VariantExpression:
		// A variant carries whatever its payload borrows; a bare variant
		// carries nothing.
		if e.Payload == nil {
			return owners, true
		}
		payloadType := env.CheckedExpressionType(e.Payload)
		if payloadType != nil && !env.ContainsBorrowStorage(payloadType) {
			return owners, true
		}
		return bc.provenanceOwners(e.Payload, env)
	case *ast.InvocationExpression:
		if !namedCallee(e) {
			return nil, false
		}
		// The borrow builtin the checker bound the call to, or "".
		builtin, _ := builtinCallee(e)
		switch builtin {
		case "view", "span":
			if len(e.Arguments) == 1 {
				if id := ast.ViewedSpan(e); id != nil {
					return bc.provenanceOwners(id, env)
				}
				if owner := bc.extractOwnerName(e.Arguments[0]); owner != "" {
					return map[string]bool{owner: true}, true
				}
				// `view(&s[i].slots)`: an array field of one element of a
				// tracked sequence borrows that sequence's owner (the ring's
				// slots behind a span parameter).
				if base, isElementField := elementFieldBase(e.Arguments[0]); isElementField {
					if info, tracked := bc.activeBorrows[base]; tracked {
						return info.originOwners(), true
					}
				}
			}
			return nil, false
		case "subslice", "view_as", "span_as":
			if len(e.Arguments) >= 1 {
				return bc.provenanceOwners(e.Arguments[0], env)
			}
			return nil, false
		}
		if _, _, sig, ok := bc.callRegionSignature(e, env); ok && sig.Return != "" {
			if sig.FieldSensitive {
				for _, path := range sortedRegionPaths(sig.ReturnPaths) {
					sub, traced := bc.fieldProvenance(e, path, env, 0)
					if !traced {
						return nil, false
					}
					merge(sub)
				}
				return owners, len(owners) > 0
			}
			for i, region := range sig.Params {
				if region == sig.Return && i < len(e.Arguments) {
					return bc.provenanceOwners(e.Arguments[i], env)
				}
			}
		}
		return nil, false
	}
	return nil, false
}

// regionCallResult reports whether a call yields a region-indexed borrow
// and, if so, its callee and the region argument.
func (bc *BorrowChecker) regionCallResult(expr ast.Expression, env *typechecker.TypeEnvironment) (callee string, regionArg ast.Expression, fn *typechecker.FunctionType, ok bool) {
	call, isCall := expr.(*ast.InvocationExpression)
	if !isCall {
		return "", nil, nil, false
	}
	name, fn, sig, has := bc.callRegionSignature(call, env)
	if !has || sig.Return == "" {
		return "", nil, nil, false
	}
	if sig.FieldSensitive {
		// This function also serves as the region-call predicate. Actual
		// multi-region provenance is resolved field by field, never via this value.
		return name, call, fn, true
	}
	for i, region := range sig.Params {
		if region == sig.Return && i < len(call.Arguments) {
			return name, call.Arguments[i], fn, true
		}
	}
	return "", nil, nil, false
}

// regionParameterAccepts reports whether the callee's parameter at index i
// carries a region, so a borrow-carrying record may be passed to it.
func (bc *BorrowChecker) regionParameterAccepts(call *ast.InvocationExpression, i int, env *typechecker.TypeEnvironment) bool {
	_, _, sig, ok := bc.callRegionSignature(call, env)
	return ok && i < len(sig.Params) && sig.Params[i] != ""
}

// borrowSource is one live borrow, or an owner about to be borrowed, that
// a region argument denotes at the caller.
type borrowSource struct {
	name    string // borrow name, or owner name when isOwner
	kind    borrowKind
	isOwner bool
}

// sourceBorrows resolves a region argument to the caller's live borrows
// (or owners) it denotes.
func (bc *BorrowChecker) sourceBorrows(expr ast.Expression, env *typechecker.TypeEnvironment) ([]borrowSource, bool) {
	switch e := expr.(type) {
	case *ast.Identifier:
		if info, tracked := bc.activeBorrows[e.Value]; tracked {
			return []borrowSource{{name: e.Value, kind: info.kind}}, true
		}
		names := bc.aggregateBorrowNames(e.Value)
		if len(names) == 0 {
			return nil, false
		}
		sources := make([]borrowSource, 0, len(names))
		for _, name := range names {
			sources = append(sources, borrowSource{name: name, kind: bc.activeBorrows[name].kind})
		}
		return sources, true
	case *ast.BlockExpression:
		// Only an expression-only block can forward a source from the
		// enclosing scope without introducing a new local lifetime.
		if e.Block != nil && len(e.Block.Statements) == 1 {
			return bc.sourceBorrows(e.Result(), env)
		}
		return nil, false
	case *ast.MatchExpression:
		sources := bc.conditionalBorrowSources(e, env)
		return sources, len(sources) > 0
	case *ast.IndexExpression:
		if !e.Dot {
			return nil, false
		}
		path, ok := fieldPath(e)
		if !ok {
			return nil, false
		}
		if info, tracked := bc.activeBorrows[path]; tracked {
			return []borrowSource{{name: path, kind: info.kind}}, true
		}
		names := bc.aggregateBorrowNames(path)
		if len(names) == 0 {
			return nil, false
		}
		sources := make([]borrowSource, 0, len(names))
		for _, name := range names {
			sources = append(sources, borrowSource{name: name, kind: bc.activeBorrows[name].kind})
		}
		return sources, true
	case *ast.SliceExpression:
		if owner, _ := bc.sliceOwner(e.Seq, env); owner != "" {
			return []borrowSource{{name: owner, kind: BorrowView, isOwner: true}}, true
		}
		return bc.sourceBorrows(e.Seq, env)
	case *ast.InvocationExpression:
		if !namedCallee(e) {
			return nil, false
		}
		// The borrow builtin the checker bound the call to, or "".
		builtin, _ := builtinCallee(e)
		switch builtin {
		case "view", "span":
			if len(e.Arguments) != 1 {
				return nil, false
			}
			if id := ast.ViewedSpan(e); id != nil {
				// `view(s)` of a named span lends s for reading
				// (docs/spec/50-borrowing.md section 2): what is derived from
				// it is a reader of s that other readers may overlap, as the
				// binding of `view(s)` is (checkViewCall), and not a writable
				// reborrow of s. The source says so by its kind
				// (reborrowSource).
				if info, tracked := bc.activeBorrows[id.Value]; tracked && info.kind == BorrowSpan {
					return []borrowSource{{name: id.Value, kind: BorrowView}}, true
				}
				return bc.sourceBorrows(id, env)
			}
			kind := BorrowView
			if builtin == "span" {
				kind = BorrowSpan
			}
			if owner := bc.extractOwnerName(e.Arguments[0]); owner != "" {
				return []borrowSource{{name: owner, kind: kind, isOwner: true}}, true
			}
			// `view(&s[i].field)`, `span(&s[i].field)`: the array of records
			// s, or the span or view binding s the result reborrows
			// (docs/spec/50-borrowing.md section 2). A writable field span
			// needs s to be a span; checkElementFieldBorrow reports that.
			source, isElementField := bc.elementFieldBorrowSource(e.Arguments[0])
			if !isElementField || (!source.isOwner && kind == BorrowSpan && source.kind != BorrowSpan) {
				return nil, false
			}
			if source.isOwner {
				source.kind = kind
			}
			return []borrowSource{source}, true
		case "subslice", "view_as", "span_as":
			if len(e.Arguments) < 1 {
				return nil, false
			}
			return bc.sourceBorrows(e.Arguments[0], env)
		}
		if _, _, sig, has := bc.callRegionSignature(e, env); has && sig.FieldSensitive {
			var sources []borrowSource
			for _, path := range sortedRegionPaths(sig.ReturnPaths) {
				sub, ok := bc.fieldSources(e, path, env, 0)
				if !ok {
					return nil, false
				}
				sources = append(sources, sub...)
			}
			return sources, len(sources) > 0
		}
		if _, regionArg, _, ok := bc.regionCallResult(e, env); ok {
			return bc.sourceBorrows(regionArg, env)
		}
		return nil, false
	}
	return nil, false
}

// Follow each conditional arm in the enclosing scope. Patterns which bind
// names need their own provenance environment. Different extents of one
// source collapse to that source with unknown extent.
func (bc *BorrowChecker) conditionalBorrowSources(match *ast.MatchExpression, env *typechecker.TypeEnvironment) []borrowSource {
	var result []borrowSource
	seen := make(map[borrowSource]bool)
	for _, arm := range match.Arms {
		switch arm.Pattern.(type) {
		case *ast.LiteralPattern, *ast.WildcardPattern:
		default:
			return nil
		}
		sources, ok := bc.sourceBorrows(arm.Body, env)
		if !ok {
			return nil
		}
		for _, source := range sources {
			if !seen[source] {
				result = append(result, source)
				seen[source] = true
			}
		}
	}
	return result
}

// A local choice holds every possible loan until its block ends. A
// writable choice reserves exclusive access to every candidate. Its
// distinct owner prevents a returned alias from claiming just the first
// alternative's lifetime.
func (bc *BorrowChecker) bindBorrowSources(sources []borrowSource, target string, span bool, origin ast.Node) bool {
	if len(sources) == 0 {
		return false
	}
	if span {
		for _, source := range sources {
			if source.kind != BorrowSpan {
				return false
			}
		}
	}
	var choices []string
	var prefix string
	if len(sources) > 1 {
		prefix = bc.freshBackingPrefix(target)
		choices = make([]string, 0, len(sources))
	}
	for i, source := range sources {
		name := target
		if len(sources) > 1 {
			name = prefix + strconv.Itoa(i)
			choices = append(choices, name)
		}
		switch {
		case !source.isOwner:
			bc.reborrowSource(source, name, origin)
		case span:
			bc.createSpanBorrowWithRegion(source.name, name, nil, origin)
		default:
			bc.createViewBorrowWithRegion(source.name, name, nil, origin)
		}
	}
	if len(sources) > 1 {
		origins := make(map[string]bool, len(choices))
		for _, name := range choices {
			if info, ok := bc.activeBorrows[name]; ok {
				info.addOrigins(origins)
			}
		}
		if span {
			bc.createSpanBorrowWithRegion(prefix, target, nil, origin)
		} else {
			bc.createViewBorrowWithRegion(prefix, target, nil, origin)
		}
		bc.setBorrowOrigins(target, &borrowOrigins{owners: origins})
		bc.retainBacking(target, choices)
	}
	return true
}

// reborrowSource makes name a reborrow of the live borrow a source names. A
// source of view kind over a span is `view(s)` (sourceBorrows): a read-only
// reborrow that other readers of s may overlap and that a writable sibling
// must be disjoint from (docs/spec/50-borrowing.md section 2). Any other
// source is reborrowed with the borrow's own kind, as subslice(s, …) is.
func (bc *BorrowChecker) reborrowSource(source borrowSource, name string, origin ast.Node) {
	if info, live := bc.activeBorrows[source.name]; live && info.kind == BorrowSpan && source.kind == BorrowView {
		bc.createDerivedBorrow(source.name, name, nil, origin, BorrowView)
		return
	}
	bc.createSubsliceWithRegion(source.name, name, nil, origin)
}

// Private backing loans cannot be mistaken for fields of a returned
// record, and stay distinct when a match arm shadows a visible name. They
// are the loans behind binding, and a diagnostic about one of them names
// the binding (displayLoanNames).
func (bc *BorrowChecker) freshBackingPrefix(binding string) string {
	bc.nextBorrowScope++
	prefix := backingLoanPrefix + strconv.FormatUint(bc.nextBorrowScope, 10) + ":"
	if bc.diagnostics == nil {
		bc.diagnostics = newDiagnosticsState()
	}
	bc.diagnostics.nameBacking(prefix, binding)
	return prefix
}

const backingLoanPrefix = "$backing:"

func (bc *BorrowChecker) retainBacking(name string, backing []string) {
	if len(backing) == 0 {
		return
	}
	if loan, ok := bc.activeBorrows[name]; ok {
		loan.backing = &backing
		bc.activeBorrows[name] = loan
	}
}

// bindRegionCall is the caller's side: a binding initialized from a
// region-indexed call becomes a reborrow of the region argument — one
// borrow per source of the result's kind, or per borrow field of a
// returned record. Reports whether the call was region-indexed.
func (bc *BorrowChecker) bindRegionCall(call *ast.InvocationExpression, targetVar string, env *typechecker.TypeEnvironment) bool {
	if _, _, sig, has := bc.callRegionSignature(call, env); has && sig.FieldSensitive {
		return bc.bindMultipleRegionCall(call, targetVar, sig, env)
	}
	callee, regionArg, fn, ok := bc.regionCallResult(call, env)
	if !ok {
		return false
	}
	fail := func(title string) bool {
		d := bc.reportBorrow(regionArg, CodeReturnedBorrowRegion, title)
		d.AddNote("the result of a region-indexed call borrows the argument's owners; the argument must be a tracked view, span, or record binding, view(&owner) or span(&owner), a subslice or slice of one, or another region-indexed call")
		d.AddHelp("bind the borrow first, then pass the binding")
		return true
	}
	sources, traced := bc.sourceBorrows(regionArg, env)
	if !traced || len(sources) == 0 {
		return fail(fmt.Sprintf("cannot bind %q: the region argument of %q is not a traceable borrow", borrowDisplayName(targetVar), callee))
	}
	derive := func(name string, kind borrowKind) bool {
		count := 0
		var origins *borrowOrigins
		var prefix string
		var backing []string
		if len(sources) > 1 {
			origins = &borrowOrigins{owners: make(map[string]bool, len(sources))}
		}
		for _, source := range sources {
			// A span source yields a view result as a reborrow that
			// suspends the span while it lives; the result's view type
			// makes it read-only (the typechecker refuses stores through
			// a view), so the borrow keeps its parent's kind.
			if source.kind != kind && !(kind == BorrowView && source.kind == BorrowSpan) {
				continue
			}
			borrowName := name
			if count > 0 {
				if prefix == "" {
					prefix = bc.freshBackingPrefix(name)
					backing = make([]string, 0, len(sources)-1)
				}
				borrowName = prefix + strconv.Itoa(count)
				backing = append(backing, borrowName)
			}
			count++
			switch {
			case source.isOwner && kind == BorrowSpan:
				bc.createSpanBorrowWithRegion(source.name, borrowName, bc.wholeOwnerRegion(source.name, env), call)
			case source.isOwner:
				bc.createViewBorrowWithRegion(source.name, borrowName, bc.wholeOwnerRegion(source.name, env), call)
			default:
				bc.reborrowSource(source, borrowName, call)
			}
			if origins != nil {
				if info, ok := bc.activeBorrows[borrowName]; ok {
					info.addOrigins(origins.owners)
				}
			}
		}
		bc.setBorrowOrigins(name, origins)
		bc.retainBacking(name, backing)
		return count > 0
	}
	switch ret := fn.ReturnType.(type) {
	case *typechecker.ArrayType:
		kind := BorrowView
		if ret.IsSpan {
			kind = BorrowSpan
		}
		if !derive(targetVar, kind) {
			return fail(fmt.Sprintf("cannot bind %q: the region argument of %q carries no %s", borrowDisplayName(targetVar), callee, kindName(kind)))
		}
	default:
		fields, complete := env.BorrowPaths(ret)
		if !complete {
			return fail(fmt.Sprintf("cannot bind %q: the result of %q has borrowed fields that cannot all be tracked", borrowDisplayName(targetVar), callee))
		}
		// Every read-only field of this single-region result can select
		// the same set of read-only inputs. Their live protections have
		// the same lexical end; take them once, then share the descriptor
		// summary. Writable sources still need their own suspension checks.
		shareReads := len(sources) > 1 && len(fields) > 1
		for _, source := range sources {
			if source.kind != BorrowView {
				shareReads = false
				break
			}
		}
		var shared string
		for _, field := range fields {
			name := withPrefix(targetVar, field.Path)
			if shared != "" && !field.Span {
				bc.createSubsliceWithRegion(shared, name, nil, call)
				continue
			}
			kind := BorrowView
			if field.Span {
				kind = BorrowSpan
			}
			if !derive(name, kind) {
				return fail(fmt.Sprintf("cannot bind %q: %q needs a %s and the region argument of %q carries none", borrowDisplayName(targetVar), field.Path, kindName(kind), callee))
			}
			if shareReads && !field.Span {
				shared = name
			}
		}
	}
	return true
}

// Renaming descriptors preserves their owners and suspension edges. Each
// renamed key is fresh and outside the source prefix, so revisiting a new
// map entry leaves both the name and its already-renamed edges unchanged.
func (bc *BorrowChecker) renameBorrows(rename func(string) string) {
	for old, loan := range bc.activeBorrows {
		name, parent := rename(old), rename(loan.parent)
		childrenChanged := false
		for i, child := range loan.reborrows {
			if renamed := rename(child); renamed != child {
				if !childrenChanged {
					loan.reborrows = append([]string(nil), loan.reborrows...)
					childrenChanged = true
				}
				loan.reborrows[i] = renamed
			}
		}
		if name != old {
			delete(bc.activeBorrows, old)
		}
		if name != old || parent != loan.parent || childrenChanged {
			loan.parent = parent
			bc.activeBorrows[name] = loan
		}
	}
}

// bindPayload gives a match arm's binder the borrows the scrutinee carries
// in the part the binder names: prefix is that part's path, `r.$Ok` for a
// variant's payload (`r.$Ok.value.data` becomes `item.value.data`) and the
// scrutinee itself for a catch-all (boundPart). They are reborrows at the
// current block depth. A shadowed descriptor gets a private name until the
// caller drops the arm's borrows and restores it.
func (bc *BorrowChecker) bindPayload(prefix string, binding string, origin ast.Node) string {
	sourcePrefix, bindingPrefix := prefix+".", binding+"."
	belongsToBinding := func(name string) bool { return name == binding || strings.HasPrefix(name, bindingPrefix) }
	var sources []string
	var hiddenPrefix string
	for name := range bc.activeBorrows {
		if name == prefix || strings.HasPrefix(name, sourcePrefix) {
			sources = append(sources, name)
		}
		if hiddenPrefix == "" && belongsToBinding(name) {
			bc.nextBorrowScope++
			hiddenPrefix = fmt.Sprintf("$arm:%d:", bc.nextBorrowScope)
		}
	}
	if hiddenPrefix != "" {
		bc.renameBorrows(func(name string) string {
			if belongsToBinding(name) {
				return hiddenPrefix + name
			}
			return name
		})
	}
	sort.Strings(sources)
	for _, name := range sources {
		source := name
		if hiddenPrefix != "" && belongsToBinding(name) {
			source = hiddenPrefix + name
		}
		path := strings.TrimPrefix(strings.TrimPrefix(name, prefix), ".")
		bc.createSubsliceWithRegion(source, withPrefix(binding, path), nil, origin)
	}
	return hiddenPrefix
}

func kindName(kind borrowKind) string {
	if kind == BorrowSpan {
		return "span"
	}
	return "view"
}
