package compiler

import (
	"fmt"
	"reflect"
	"slices"
	"sort"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/token"
)

// Capturing closures (docs/spec/60-effects-allocation.md §11, 10-syntax.md
// §3c): static higher-order specialization.
//
// A function literal that captures enclosing locals has no representation
// in Oak — a literal is a code pointer, never an environment — and the
// checker rejects it (OAK-T0401) unless the environment's storage is
// justified. This pass justifies the one shape whose storage is already
// there: the literal is passed to a top-level Oak function whose parameter
// only ever flows into calls, and every capture is a value the caller
// holds — a scalar, a string, a plain-data record or sum type, or a view
// or span of a scalar or named plain type. Then the callee is specialized for the call site —
// cloned with the function parameter removed and the captures appended as
// by-value parameters, each call through the parameter replaced by a
// direct call to the lifted literal — and the call site passes the
// captured values as ordinary arguments. A callee that forwards the
// parameter to another top-level function is specialized along with that
// function (the whole chain, once per call site; self-recursion resolves
// to the clone). A literal bound to a local first and used exactly once as
// a call argument is inlined into that call before the rewrite.
//
// The environment is the argument list: caller-owned storage that lives
// exactly as long as the call (Oak.ClosureCapture, non-escaping stack
// capture), no closure object, no allocation, no pointer into the frame,
// and the effect analysis sees a direct call. A captured view or span
// travels as the borrowed parameter it already is, so the borrow checker's
// call-local exclusivity judges the specialized call exactly as it judges
// a hand-written one; a captured record is the by-value copy a record
// parameter always is.
//
// Everything outside the shape is left untouched, so the checker's
// rejection still names the captures: a callee that stores, returns or
// compares its function parameter, a generic or extern callee, a capture
// of a Buffer-carrying or generic type or of an unannotated local, a
// capture the literal rebinds, or a bound literal mentioned more than once.
// Several capturing literals in one call are specialized together.

// closureScalarTypes are the scalar capture types, copied by value:
// fixed-width and platform integers, Bool, and the two arithmetic floats.
// Strings, views and spans of these, and plain-data records and sum types
// over them, are capturable too (captureTypes.spelling).
var closureScalarTypes = map[string]bool{
	"u8": true, "u16": true, "u32": true, "u64": true, "u128": true,
	"i8": true, "i16": true, "i32": true, "i64": true,
	"int": true, "uint": true, "ptr": true, "uptr": true,
	"byte": true, "rune": true, "Bool": true, "f32": true, "f64": true,
}

// specializeCapturingLiterals rewrites every call in the program that fits
// the shape above. It appends the lifted literals and specialized callees
// to the program; the counter keeps their names distinct and deterministic.
//
// What the pass moves keeps its meaning (moved_names.go,
// docs/spec/90-backend.md section 17). A literal bound to a local moves to
// its use only when every name it reads finds there what it found at the
// binding: in `o ? .Some(k) => apply(g, 1)` the literal `g` that read the
// parameter `k` would read the arm's binder, so the binder takes a
// spelling of the compiler's first. A literal is lifted only when every
// name it reads from the body around it is a capture the call passes, or
// a function declared in that body which reads nothing of the body
// itself: the lifted function stands in the package, where a binder or a
// local of the body is out of scope and the spelling finds a declaration
// of the package or none, and such a function moves to the package with
// the literal that calls it. A literal that fails either stays where it
// is, for the checker's OAK-T0401.
func specializeCapturingLiterals(program *ast.Program, moved *movedNames) {
	if program == nil {
		return
	}
	functions := map[string]*ast.FunctionStatement{}
	types := captureTypes{adts: map[string]*ast.ADTType{}}
	// declared is the names a parameter of a function of the package may
	// not take (OAK-T1003): its functions and its bindings.
	declared := map[string]bool{}
	for _, stmt := range program.Statements {
		switch d := stmt.(type) {
		case *ast.FunctionStatement:
			if d.Name != nil {
				functions[d.Name.Value] = d
				if d.Receiver == nil {
					declared[d.Name.Value] = true
				}
			}
		case *ast.VariableDeclaration:
			if d.Name != nil {
				declared[d.Name.Value] = true
			}
		case *ast.ADTType:
			if d.Name != nil {
				types.adts[d.Name.Value] = d
			}
		}
	}
	var added []ast.Statement
	counter := 0
	renamed := 0
	for _, stmt := range program.Statements {
		enclosing, ok := stmt.(*ast.FunctionStatement)
		if !ok || enclosing.Body == nil || enclosing.ExternSymbol != "" {
			continue
		}
		candidates := types.enclosingCaptures(enclosing)
		if len(candidates) == 0 {
			continue
		}
		site := &literalSite{enclosing: enclosing, moved: moved, renamed: &renamed, declared: declared}
		inlineBoundLiterals(site, candidates)
		_ = transformSyntax(reflect.ValueOf(&enclosing.Body).Elem(), func(e ast.Expression) (ast.Expression, error) {
			call, ok := e.(*ast.InvocationExpression)
			if !ok {
				return e, nil
			}
			if clones, ok := specializeCall(call, functions, candidates, counter, site); ok {
				added = append(added, clones...)
				counter++
			}
			return call, nil
		})
		// A function of the body that a lifted literal calls is a function
		// of the package from here on, under the spelling the pass gave it
		// and every name that meant it.
		for _, fn := range site.hoisted {
			removeStatement(enclosing.Body, fn)
			added = append(added, fn)
		}
	}
	program.Statements = append(program.Statements, added...)
}

// captureTypes decides which declared types a capture may have.
type captureTypes struct {
	adts map[string]*ast.ADTType
}

// spelling reports whether a declared type may be captured by value and
// returns its canonical spelling for comparing declarations: the scalars,
// `string`, views `[]T` and spans `[*]T` of a scalar or named plain type — the parser spells
// `[]T` as an IndexExpression with the element on the left and an empty
// identifier index, `[*]T` with `*` — and plain-data record and sum types
// (plain).
func (ct captureTypes) spelling(typeExpr ast.Expression) (string, bool) {
	return ct.spellingWith(typeExpr, map[string]bool{})
}

func (ct captureTypes) spellingWith(typeExpr ast.Expression, visiting map[string]bool) (string, bool) {
	switch t := typeExpr.(type) {
	case *ast.Identifier:
		if closureScalarTypes[t.Value] || t.Value == "string" {
			return t.Value, true
		}
		if ct.plain(t.Value, visiting) {
			return t.Value, true
		}
	case *ast.IndexExpression:
		element, isIdent := t.Left.(*ast.Identifier)
		marker, isMarker := t.Index.(*ast.Identifier)
		if !t.Dot && isIdent && isMarker && (marker.Value == "" || marker.Value == "*") &&
			(closureScalarTypes[element.Value] || ct.plain(element.Value, visiting)) {
			return "[" + marker.Value + "]" + element.Value, true
		}
		// A generic instantiation (`Option[u32]`, `Result[u32, Overflow]`,
		// `Ring[u8, 4]`) parses as a chain of index expressions with the
		// head on the innermost left; every argument must itself be
		// capturable (a scalar, a const-parameter literal, or a plain type)
		// and the head a plain generic ADT.
		if head, args, ok := instantiationChain(t); ok {
			spelled := head
			for _, arg := range args {
				switch a := arg.(type) {
				case *ast.IntegerLiteral:
					spelled += "," + a.String()
				default:
					argSpelling, argOK := ct.spellingWith(arg, visiting)
					if !argOK {
						return "", false
					}
					spelled += "," + argSpelling
				}
			}
			if ct.plainGeneric(head, len(args), visiting) {
				return spelled, true
			}
		}
	}
	return "", false
}

// instantiationChain flattens `Head[a, b, c]` — nested index expressions —
// into the head's name and its arguments in source order.
func instantiationChain(expr *ast.IndexExpression) (head string, args []ast.Expression, ok bool) {
	if expr.Dot {
		return "", nil, false
	}
	args = []ast.Expression{expr.Index}
	left := expr.Left
	for {
		switch l := left.(type) {
		case *ast.Identifier:
			// reverse args into source order
			for i, j := 0, len(args)-1; i < j; i, j = i+1, j-1 {
				args[i], args[j] = args[j], args[i]
			}
			return l.Value, args, true
		case *ast.IndexExpression:
			if l.Dot {
				return "", nil, false
			}
			args = append(args, l.Index)
			left = l.Left
		default:
			return "", nil, false
		}
	}
}

// plainGeneric reports whether the named generic ADT of the given arity is
// plain data once its type parameters are taken as plain — the arguments
// were checked by the caller.
func (ct captureTypes) plainGeneric(name string, arity int, visiting map[string]bool) bool {
	if visiting[name] {
		return true
	}
	decl := ct.adts[name]
	if decl == nil || len(decl.TypeParams) != arity {
		return false
	}
	visiting[name] = true
	defer delete(visiting, name)
	params := map[string]bool{}
	for _, tp := range decl.TypeParams {
		if tp != nil && tp.Name != nil {
			params[tp.Name.Value] = true
		}
	}
	return ct.plainBody(decl, visiting, params)
}

// plain reports whether the named top-level type is plain data: a
// non-generic struct, sum type or alias whose fields and payloads are
// recursively scalars, strings, plain types, or views or spans of those
// permitted elements.
// A Buffer field, a generic instantiation, a packed layout, an indexed
// result, or anything the parser spelled otherwise makes the type opaque
// to capture. A cycle through the type itself is plain (a sum type may
// refer to itself); the visiting set guards it.
func (ct captureTypes) plain(name string, visiting map[string]bool) bool {
	if visiting[name] {
		return true
	}
	decl := ct.adts[name]
	if decl == nil || len(decl.TypeParams) != 0 {
		return false
	}
	visiting[name] = true
	defer delete(visiting, name)
	return ct.plainBody(decl, visiting, map[string]bool{})
}

// plainBody checks a declaration's variants with the given names taken as
// plain (a generic's type parameters).
func (ct captureTypes) plainBody(decl *ast.ADTType, visiting map[string]bool, params map[string]bool) bool {
	component := func(typeExpr ast.Expression) bool {
		if typeExpr == nil {
			return true
		}
		if ident, ok := typeExpr.(*ast.Identifier); ok {
			if params[ident.Value] || closureScalarTypes[ident.Value] || ident.Value == "string" {
				return true
			}
			return ct.plain(ident.Value, visiting)
		}
		_, ok := ct.spellingWith(typeExpr, visiting)
		return ok
	}
	for _, variant := range decl.Variants {
		if variant == nil || variant.Result != nil {
			return false
		}
		switch shape := variant.Literal.(type) {
		case nil:
			if !component(variant.Payload) {
				return false
			}
		case *ast.RecordLiteral:
			if shape.Layout != nil && shape.Layout.Packed {
				return false
			}
			for _, field := range shape.FieldOrder {
				if field.Manifest != nil || !component(field.Value) {
					return false
				}
			}
		case *ast.Identifier:
			if !component(shape) {
				return false
			}
		default:
			return false
		}
	}
	return true
}

// enclosingCaptures maps every parameter and annotated local of the
// function to its declared type when that type is capturable. A name
// declared twice with different types, or with an uncapturable type, is
// not a candidate: capturing it stays rejected.
func (ct captureTypes) enclosingCaptures(fn *ast.FunctionStatement) map[string]ast.Expression {
	types := map[string]ast.Expression{}
	spellings := map[string]string{}
	blocked := map[string]bool{}
	note := func(name string, typeExpr ast.Expression) {
		spelled, ok := ct.spelling(typeExpr)
		if name == "" || !ok {
			blocked[name] = true
			return
		}
		if prior, seen := spellings[name]; seen && prior != spelled {
			blocked[name] = true
			return
		}
		spellings[name] = spelled
		types[name] = typeExpr
	}
	for _, param := range fn.Parameters {
		if param != nil && param.Name != nil {
			if param.Variadic {
				blocked[param.Name.Value] = true
				continue
			}
			note(param.Name.Value, param.Type)
		}
	}
	if fn.Receiver != nil && fn.Receiver.Name != nil {
		blocked[fn.Receiver.Name.Value] = true
	}
	walkStatements(fn.Body, func(s ast.Statement) {
		if decl, ok := s.(*ast.VariableDeclaration); ok && decl.Name != nil {
			note(decl.Name.Value, decl.Type)
		}
	})
	for name := range blocked {
		delete(types, name)
	}
	return types
}

// inlineBoundLiterals moves a capturing literal bound to a local — `g :=
// fn(...)`, or with a function-type annotation — into the one call that
// passes the local as an argument, and drops the declaration, so the
// ordinary rewrite sees the literal at the call. The local must be
// mentioned exactly once outside its declaration, as a direct argument of
// a call; and neither it nor any captured name may be assigned anywhere in
// the function, so the value captured at the call is the value that was in
// scope at the binding. A local that fails a condition is left alone and
// the checker's OAK-T0401 names its captures at the binding.
func inlineBoundLiterals(site *literalSite, candidates map[string]ast.Expression) {
	fn := site.enclosing
	var bound []*ast.VariableDeclaration
	walkStatements(fn.Body, func(s ast.Statement) {
		decl, ok := s.(*ast.VariableDeclaration)
		if !ok || decl.Name == nil || decl.Value == nil {
			return
		}
		lit, isLiteral := decl.Value.(*ast.FunctionLiteral)
		if !isLiteral || (len(lit.Parameters) == 0 && lit.ReturnType == nil) || lit.Body == nil {
			return
		}
		if decl.Type != nil {
			if _, isFunctionType := decl.Type.(*ast.FunctionTypeExpression); !isFunctionType {
				return
			}
		}
		if len(literalCaptures(lit, candidates)) != 0 {
			bound = append(bound, decl)
		}
	})
	for _, decl := range bound {
		name := decl.Name.Value
		lit := decl.Value.(*ast.FunctionLiteral)
		if assignsAny(fn.Body, append([]string{name}, literalCaptures(lit, candidates)...)) {
			continue
		}
		mentions, asArgument := 0, 0
		var call *ast.InvocationExpression
		position := -1
		_ = transformSyntax(reflect.ValueOf(&fn.Body).Elem(), func(e ast.Expression) (ast.Expression, error) {
			switch x := e.(type) {
			case *ast.Identifier:
				if x.Value == name {
					mentions++
				}
			case *ast.InvocationExpression:
				for i, arg := range x.Arguments {
					if id, ok := arg.(*ast.Identifier); ok && id.Value == name {
						asArgument++
						call, position = x, i
					}
				}
			}
			return e, nil
		})
		// The declaration's own name is not visited (VariableDeclaration.Name
		// is an *Identifier field, not an Expression), so the count is the
		// uses alone.
		if mentions != 1 || asArgument != 1 || call == nil {
			continue
		}
		// The literal reads its names where it is bound, and the one
		// mention must be of this local: a name is a use of the declaration
		// its scope finds, not of the one that shares its spelling.
		if !site.carry(decl, lit, call.Arguments[position]) {
			continue
		}
		call.Arguments[position] = lit
		removeStatement(fn.Body, decl)
		site.scopes = nil
	}
}

// removeStatement drops the statement (by identity) from whichever block
// under node holds it.
func removeStatement(node ast.Node, target ast.Statement) {
	var walk func(v reflect.Value)
	walk = func(v reflect.Value) {
		switch v.Kind() {
		case reflect.Interface, reflect.Pointer:
			if v.IsNil() {
				return
			}
			if block, ok := v.Interface().(*ast.BlockStatement); ok {
				kept := block.Statements[:0]
				for i, s := range block.Statements {
					if s != target {
						kept = append(kept, s)
						continue
					}
					// The block counts its statements where a deferred one
					// was written and where the deferred ones begin
					// (ast.BlockStatement); both are counts of what is left.
					at := len(kept)
					if i < block.DeferredFrom {
						block.DeferredFrom--
					}
					for j, registered := range block.DeferredAt {
						if registered > at {
							block.DeferredAt[j]--
						}
					}
				}
				block.Statements = kept
			}
			walk(v.Elem())
		case reflect.Struct:
			for _, i := range syntaxFields(v.Type()) {
				walk(v.Field(i))
			}
		case reflect.Slice:
			for i := 0; i < v.Len(); i++ {
				walk(v.Index(i))
			}
		}
	}
	walk(reflect.ValueOf(node))
}

// walkStatements visits every statement nested anywhere under node,
// function literals included (their locals shadow, which is why a name
// declared with two types is blocked rather than resolved).
func walkStatements(node ast.Node, visit func(ast.Statement)) {
	if node == nil {
		return
	}
	var walk func(v reflect.Value)
	walk = func(v reflect.Value) {
		switch v.Kind() {
		case reflect.Interface, reflect.Pointer:
			if v.IsNil() {
				return
			}
			if s, ok := v.Interface().(ast.Statement); ok {
				visit(s)
			}
			walk(v.Elem())
		case reflect.Struct:
			for _, i := range syntaxFields(v.Type()) {
				walk(v.Field(i))
			}
		case reflect.Slice:
			for i := 0; i < v.Len(); i++ {
				walk(v.Index(i))
			}
		}
	}
	walk(reflect.ValueOf(node))
}

// specializeCall rewrites one call in place when at least one argument is a
// capturing typed literal in the supported shape, returning the lifted
// literals and the specialized callees (the whole forwarding chain) to
// append to the program. Several capturing literals in one call are
// specialized together: each is lifted, the captures are the union, and
// the callee's clone drops every literal-bearing parameter.
func specializeCall(call *ast.InvocationExpression, functions map[string]*ast.FunctionStatement, candidates map[string]ast.Expression, counter int, site *literalSite) ([]ast.Statement, bool) {
	calleeIdent, isIdent := call.Function.(*ast.Identifier)
	if !isIdent {
		return nil, false
	}
	callee := functions[calleeIdent.Value]
	if !specializable(callee) || len(callee.Parameters) != len(call.Arguments) {
		return nil, false
	}
	literals := map[int]*ast.FunctionLiteral{}
	literalNames := map[int][]string{}
	captureSet := map[string]bool{}
	for i, arg := range call.Arguments {
		lit, isLiteral := arg.(*ast.FunctionLiteral)
		if !isLiteral {
			continue
		}
		names := literalCaptures(lit, candidates)
		if len(names) == 0 {
			continue // captureless: a code pointer already, nothing to do
		}
		if len(lit.Parameters) == 0 && lit.ReturnType == nil || lit.Body == nil {
			return nil, false
		}
		if !parameterFlowsIntoCalls(callee, i, functions, map[string]bool{}) || assignsAny(lit.Body, names) {
			return nil, false
		}
		literals[i] = lit
		literalNames[i] = names
		for _, name := range names {
			captureSet[name] = true
		}
	}
	if len(literals) == 0 {
		return nil, false
	}
	positions := make([]int, 0, len(literals))
	for position := range literals {
		positions = append(positions, position)
	}
	sort.Ints(positions)

	// What each literal reads from the body around it, as the scope finds
	// it where the literal stands (and, for a literal that was bound to a
	// local, as it was found where the literal was written). A capture is
	// passed by the call. Any other name is read by the lifted function in
	// the package, so it must be the package's there too: a binder of the
	// body under that spelling, an arm's, a quantifier's, another
	// literal's, a local that is no capture, would be left behind and the
	// spelling would find a declaration of the package or none. A function
	// declared in the body goes with the literal when it can.
	free := map[int][]readName{}
	meant := map[string]any{}
	var called []*ast.FunctionStatement
	repairs := site.moved.repairs(passClosures)
	at := site.scope(call)
	// The callee is a function of the package (the shape has no other):
	// under a function the body declares with its name, the call is of
	// that function, and is not to be turned into a call of a clone of the
	// package's.
	if repairs && at.find(calleeIdent.Value) != nil {
		return nil, false
	}
	for _, position := range positions {
		names := namesOf(literals[position], at)
		for i, id := range names.uses {
			found := names.found[i]
			if names.inside[found] {
				continue
			}
			if _, typeParameter := found.(*ast.TypeParameter); typeParameter {
				continue // a specialization of the function has it
			}
			read := readName{id: id, binder: found, capture: slices.Contains(literalNames[position], id.Value)}
			if recorded, wasMoved := site.moved.meant(id); wasMoved {
				read.binder = recorded
			}
			if read.capture {
				// The call passes the value at the type the name is
				// declared with as a parameter or a local of the function,
				// so that declaration is what the literal must have read.
				// The binder of an arm spelled like it has a type of its
				// own: `.Some8(k)` over a u8, under a parameter `k: u32`,
				// was passed as a u32 and `k + k` no longer wrapped.
				if repairs && !site.captures(found) {
					return nil, false
				}
				if _, seen := meant[id.Value]; !seen {
					meant[id.Value] = read.binder
				}
			} else if declared, isFunction := found.(*ast.FunctionStatement); isFunction {
				if !slices.Contains(called, declared) {
					called = append(called, declared)
				}
			} else if found != nil && repairs {
				return nil, false
			}
			free[position] = append(free[position], read)
		}
	}
	var moving []*ast.FunctionStatement
	if repairs {
		for _, declared := range called {
			if !site.closed(declared, at, &moving) {
				return nil, false
			}
		}
		for _, declared := range moving {
			site.hoist(declared)
		}
		// A parameter of a literal may be spelled like a declaration of
		// the package, and a parameter of a function of the package may
		// not (OAK-T1003): the lifted function would be refused for a name
		// the program wrote where it may.
		for _, position := range positions {
			for _, param := range literals[position].Parameters {
				if param != nil && param.Name != nil && site.declared[param.Name.Value] {
					site.rename(param, "__clos")
				}
			}
		}
	}

	captures := make([]string, 0, len(captureSet))
	for name := range captureSet {
		captures = append(captures, name)
	}
	sort.Strings(captures)

	spec := &specialization{
		functions:  functions,
		candidates: candidates,
		captures:   captures,
		counter:    counter,
		tok:        literals[positions[0]].Token,
		clones:     map[string]string{},
	}

	// Each lifted literal takes the same ordered capture list. Only the
	// names it uses belong in its scope.
	mapping := map[int]string{}
	for n, position := range positions {
		literal := literals[position]
		litName := fmt.Sprintf("0clos_lit_%d", counter)
		if n != 0 {
			litName = fmt.Sprintf("0clos_lit_%d_%d", counter, n)
		}
		mapping[position] = litName
		lifted := &ast.FunctionStatement{
			Token:      literal.Token,
			EndToken:   literal.Token,
			Name:       spec.ident(litName),
			Parameters: append(append([]*ast.FunctionParameter{}, literal.Parameters...), spec.captureParams(literalNames[position])...),
			ReturnType: literal.ReturnType,
			Body:       &ast.BlockExpression{Token: literal.Token, Block: literal.Body},
		}
		spec.added = append(spec.added, lifted)
		site.moved.touch(lifted)
		// In the lifted function a capture is the parameter of its name,
		// and every other name the literal read is the package's, a
		// function that moved there with it included.
		for _, read := range free[position] {
			binder := read.binder
			if read.capture {
				for _, param := range lifted.Parameters[len(literal.Parameters):] {
					if param.Name.Value == read.id.Value {
						binder = param
					}
				}
			} else if declared, isFunction := binder.(*ast.FunctionStatement); isFunction && slices.Contains(site.hoisted, declared) {
				binder = nil
			}
			site.moved.record(passClosures, read.id, binder)
		}
	}

	cloneName := spec.cloneOf(callee, mapping)

	// The call site: the literals' slots removed, the captured values passed.
	call.Function = spec.ident(cloneName)
	args := make([]ast.Expression, 0, len(call.Arguments)+len(captures))
	for i, arg := range call.Arguments {
		if _, dropped := mapping[i]; !dropped {
			args = append(args, arg)
		}
	}
	for _, name := range captures {
		// The captured value is read at the call, under the name the
		// literal read it by.
		written := spec.ident(name)
		site.moved.record(passClosures, written, meant[name])
		args = append(args, written)
	}
	call.Arguments = args
	site.moved.touch(site.enclosing)
	return spec.added, true
}

// literalSite is the function a call with a capturing literal stands in.
type literalSite struct {
	enclosing *ast.FunctionStatement
	moved     *movedNames
	// scopes is the scope each expression of the body stands in, resolved
	// when the first capturing literal is met (a function with none pays
	// nothing) and again after the pass has changed what the body binds.
	scopes map[ast.Expression]*nameScope
	// renamed counts, across the program, the binders the pass has given a
	// spelling of its own.
	renamed *int
	// hoisted are the functions declared in this body that go to the
	// package with a lifted literal; they leave the body when it has been
	// walked.
	hoisted []*ast.FunctionStatement
	// types is the names of the types the body declares, which a function
	// of the package cannot name; nil until it is asked for.
	types map[string]bool
	// declared is the names the package declares.
	declared map[string]bool
}

// captures reports whether a binder is one whose value a call can pass
// under its declared type: a parameter of the function, or a local.
func (site *literalSite) captures(binder any) bool {
	switch b := binder.(type) {
	case *ast.VariableDeclaration:
		return true
	case *ast.FunctionParameter:
		return slices.Contains(site.enclosing.Parameters, b)
	}
	return false
}

// scope returns the scope an expression of the body stands in.
func (site *literalSite) scope(e ast.Expression) *nameScope {
	if site.scopes == nil {
		site.scopes = scopesOf(site.enclosing)
	}
	return site.scopes[e]
}

// carry reports whether the literal a local is bound to may stand where
// the local is passed, and makes it so where it can. Every name the
// literal reads from the body must find at the argument the binder it
// found at the binding. A binder that stands in the way and may be spelled
// like a name already in scope (the binder of an arm or of a quantifier, a
// parameter of another literal, a function declared in between) takes a
// spelling of the compiler's, with the names that mean it, and is in the
// way no more. Anything else in the way is a declaration the checker
// refuses, and the literal stays for the checker to refuse with it.
func (site *literalSite) carry(decl *ast.VariableDeclaration, lit *ast.FunctionLiteral, argument ast.Expression) bool {
	repairs := site.moved.repairs(passClosures)
	for round := 0; round < 64; round++ {
		landing := site.scope(argument)
		if repairs && landing.find(decl.Name.Value) != any(decl) {
			return false
		}
		names := namesOf(lit, site.scope(lit))
		var hiding []any
		for i, id := range names.uses {
			found := names.found[i]
			if names.inside[found] || !repairs {
				continue
			}
			there := landing.entry(id.Value)
			switch {
			case there == nil && found == nil, there != nil && there.binder == found:
			case there != nil && there.hides:
				if !slices.Contains(hiding, there.binder) {
					hiding = append(hiding, there.binder)
				}
			default:
				return false
			}
		}
		if len(hiding) == 0 {
			for i, id := range names.uses {
				if !names.inside[names.found[i]] {
					site.moved.record(passClosures, id, names.found[i])
				}
			}
			site.moved.touch(site.enclosing)
			return true
		}
		for _, binder := range hiding {
			site.rename(binder, "__clos")
		}
	}
	return false
}

// rename gives a binder of the body a spelling of the compiler's.
func (site *literalSite) rename(binder any, stem string) {
	*site.renamed++
	renameBinder(site.enclosing, binder, fmt.Sprintf("%s%d_", stem, *site.renamed))
	site.scopes = nil
}

// closed reports whether a function declared in the body can stand in the
// package, and adds it to moving with the functions of the body it calls
// in turn: it reads nothing of the body but itself and such functions
// (docs/spec/60-effects-allocation.md section 11: what a declared function
// may read on every lane), it is a plain function, and it names no type
// the body declares. at is a scope the function is visible in.
func (site *literalSite) closed(fn *ast.FunctionStatement, at *nameScope, moving *[]*ast.FunctionStatement) bool {
	if slices.Contains(site.hoisted, fn) || slices.Contains(*moving, fn) {
		return true
	}
	if site.types == nil {
		site.types = map[string]bool{}
		walkStatements(site.enclosing.Body, func(s ast.Statement) {
			if declared, declaresType := s.(*ast.ADTType); declaresType && declared.Name != nil {
				site.types[declared.Name.Value] = true
			}
		})
	}
	// A generic function holds no declaration yet (OAK-T1007), and is not
	// to hold one by losing it here.
	if len(site.enclosing.TypeParams) != 0 || !specializable(fn) || fn.Operator != "" || fn.ExportSymbol != "" || len(fn.Dispatch) != 0 {
		return false
	}
	if len(site.types) != 0 {
		named := false
		walkSyntax(reflect.ValueOf(fn), func(node any) bool {
			if id, isName := node.(*ast.Identifier); isName && site.types[id.Value] {
				named = true
			}
			return !named
		})
		if named {
			return false
		}
	}
	var declared *nameScope
	for scope := at; scope != nil; scope = scope.parent {
		if scope.binder == any(fn) {
			declared = scope
			break
		}
	}
	if declared == nil {
		return false
	}
	*moving = append(*moving, fn)
	closed := true
	inside := map[any]bool{}
	walk := nameWalk{
		use: func(id *ast.Identifier, scope *nameScope, callee bool) {
			found := scope.find(id.Value)
			if found == nil || inside[found] || !closed {
				return
			}
			if other, isFunction := found.(*ast.FunctionStatement); isFunction && site.closed(other, scope, moving) {
				return
			}
			closed = false
		},
		bound: func(binder any) { inside[binder] = true },
	}
	walk.function(fn, declared)
	return closed
}

// hoist names a function of the body for the package: it and every name
// that means it take a spelling no program writes, and the function leaves
// the body when the body has been walked.
func (site *literalSite) hoist(fn *ast.FunctionStatement) {
	if slices.Contains(site.hoisted, fn) {
		return
	}
	site.rename(fn, "0clos_fn_")
	site.hoisted = append(site.hoisted, fn)
}

// readName is one name a literal reads from the body around it.
type readName struct {
	id *ast.Identifier
	// binder is what the name meant where the literal was written; nil for
	// a name of the package.
	binder  any
	capture bool
}

// specializable reports whether a callee may be cloned: a top-level Oak
// function with a body, no type parameters, no receiver, no foreign, asm,
// kernel or theorem body.
func specializable(callee *ast.FunctionStatement) bool {
	return callee != nil && callee.Body != nil && callee.ExternSymbol == "" && !callee.AsmBacked && !callee.Kernel &&
		!callee.Theorem && len(callee.TypeParams) == 0 && callee.Receiver == nil && callee.Name != nil
}

// specialization carries one call site's rewrite: the captures and the
// clones made so far (callee name and parameter→literal mapping → clone
// name), so a forwarding chain is cloned once and a recursive forward
// resolves to the clone under construction.
type specialization struct {
	functions  map[string]*ast.FunctionStatement
	candidates map[string]ast.Expression
	captures   []string
	counter    int
	tok        token.Token
	clones     map[string]string
	added      []ast.Statement
}

func (s *specialization) ident(name string) *ast.Identifier {
	t := s.tok
	t.Literal = name
	return &ast.Identifier{Token: t, Value: name}
}

// Forwarded parameters live in the reserved compiler namespace. Only the
// captures a lifted literal actually references keep their lexical names.
func forwardedCapture(name string) string { return "__oak_capture_" + name }

func (s *specialization) captureParams(used []string) []*ast.FunctionParameter {
	params := make([]*ast.FunctionParameter, 0, len(s.captures))
	for _, name := range s.captures {
		param := forwardedCapture(name)
		if slices.Contains(used, name) {
			param = name
		}
		params = append(params, &ast.FunctionParameter{Token: s.tok, Name: s.ident(param), Type: cloneExpression(s.candidates[name])})
	}
	return params
}

// mappingKey spells a callee and a parameter→literal mapping for the memo.
func mappingKey(callee string, mapping map[int]string) string {
	positions := make([]int, 0, len(mapping))
	for position := range mapping {
		positions = append(positions, position)
	}
	sort.Ints(positions)
	key := callee
	for _, position := range positions {
		key += fmt.Sprintf("#%d=%s", position, mapping[position])
	}
	return key
}

// cloneOf returns the name of the callee's clone for the given function
// parameters (position → lifted literal), making it if needed: those
// parameters removed, the captures appended, every call through one of
// them a direct call to its lifted literal, every forward of them a call to
// the target's clone for the forwarded sub-mapping.
func (s *specialization) cloneOf(callee *ast.FunctionStatement, mapping map[int]string) string {
	key := mappingKey(callee.Name.Value, mapping)
	if name, done := s.clones[key]; done {
		return name
	}
	cloneName := fmt.Sprintf("0clos_%d_%s", s.counter, callee.Name.Value)
	if len(s.clones) != 0 {
		cloneName = fmt.Sprintf("0clos_%d_%d_%s", s.counter, len(s.clones), callee.Name.Value)
	}
	s.clones[key] = cloneName
	byName := map[string]string{} // parameter name → lifted literal
	for position, litName := range mapping {
		byName[callee.Parameters[position].Name.Value] = litName
	}

	clone := cloneSyntax(reflect.ValueOf(callee)).Interface().(*ast.FunctionStatement)
	clone.Name = s.ident(cloneName)
	clone.Exported, clone.Opaque = false, false
	// A call through one of the parameters is a name that finds that
	// parameter, not one that is spelled like it: under a function the
	// callee declares with the parameter's name, `g(x)` calls that
	// function (docs/spec/90-backend.md section 17).
	replaced := map[any]bool{}
	for position := range mapping {
		replaced[clone.Parameters[position]] = true
	}
	found := bodyBinders(clone)
	means := func(id *ast.Identifier) bool { return replaced[found[id]] }
	params := make([]*ast.FunctionParameter, 0, len(clone.Parameters)+len(s.captures))
	for i, p := range clone.Parameters {
		if _, dropped := mapping[i]; !dropped {
			params = append(params, p)
		}
	}
	clone.Parameters = append(params, s.captureParams(nil)...)
	_ = transformSyntax(reflect.ValueOf(&clone.Body).Elem(), func(e ast.Expression) (ast.Expression, error) {
		inner, isCall := e.(*ast.InvocationExpression)
		if !isCall {
			return e, nil
		}
		head, isHead := inner.Function.(*ast.Identifier)
		if !isHead {
			return e, nil
		}
		if litName, direct := byName[head.Value]; direct && means(head) {
			inner.Function = s.ident(litName)
			for _, name := range s.captures {
				inner.Arguments = append(inner.Arguments, s.ident(forwardedCapture(name)))
			}
			return inner, nil
		}
		// A forward: parameters passed on to another function at some
		// positions — that function's clone for the sub-mapping takes the
		// captures instead.
		forwarded := map[int]string{}
		for i, arg := range inner.Arguments {
			if id, ok := arg.(*ast.Identifier); ok && means(id) {
				if litName, isParam := byName[id.Value]; isParam {
					forwarded[i] = litName
				}
			}
		}
		if len(forwarded) == 0 {
			return e, nil
		}
		target := s.functions[head.Value]
		if target == nil || found[head] != nil {
			return e, nil
		}
		inner.Function = s.ident(s.cloneOf(target, forwarded))
		args := make([]ast.Expression, 0, len(inner.Arguments)+len(s.captures))
		for i, arg := range inner.Arguments {
			if _, dropped := forwarded[i]; !dropped {
				args = append(args, arg)
			}
		}
		for _, name := range s.captures {
			args = append(args, s.ident(forwardedCapture(name)))
		}
		inner.Arguments = args
		return inner, nil
	})
	s.added = append(s.added, clone)
	return cloneName
}

// parameterFlowsIntoCalls reports whether every mention of the callee's
// function parameter at position is either the head of a call or a direct
// argument to a call of another specializable top-level function at a
// position whose own parameter flows into calls the same way. The
// parameter is never stored, returned, compared, or captured. A cycle —
// self-recursion passing the parameter along — is accepted: its clone
// resolves to itself. A call passing the parameter twice is refused.
func parameterFlowsIntoCalls(callee *ast.FunctionStatement, position int, functions map[string]*ast.FunctionStatement, visiting map[string]bool) bool {
	if !specializable(callee) || position < 0 || position >= len(callee.Parameters) {
		return false
	}
	param := callee.Parameters[position]
	if param == nil || param.Name == nil || param.Variadic {
		return false
	}
	if _, isFunctionType := param.Type.(*ast.FunctionTypeExpression); !isFunctionType {
		return false
	}
	key := fmt.Sprintf("%s#%d", callee.Name.Value, position)
	if visiting[key] {
		return true
	}
	visiting[key] = true
	// The mentions are the names that find the parameter, by scope: one
	// spelled like it under a binder of the body is no mention of it. And
	// a forward is to a function of the package: a name the body binds, a
	// function it declares under the name of one, is not that function.
	found := bodyBinders(callee)
	means := func(id *ast.Identifier) bool { return found[id] == any(param) }
	mentions, accounted := 0, 0
	ok := true
	body := callee.Body
	_ = transformSyntax(reflect.ValueOf(&body).Elem(), func(e ast.Expression) (ast.Expression, error) {
		switch x := e.(type) {
		case *ast.Identifier:
			if means(x) {
				mentions++
			}
		case *ast.InvocationExpression:
			if head, isHead := x.Function.(*ast.Identifier); isHead && means(head) {
				accounted++
				return e, nil
			}
			forwards := 0
			forwardAt := -1
			for i, arg := range x.Arguments {
				if id, isIdent := arg.(*ast.Identifier); isIdent && means(id) {
					forwards++
					forwardAt = i
				}
			}
			if forwards == 0 {
				return e, nil
			}
			var target *ast.FunctionStatement
			if head, isHead := x.Function.(*ast.Identifier); isHead && found[head] == nil {
				target = functions[head.Value]
			}
			if forwards != 1 || target == nil || len(target.Parameters) != len(x.Arguments) ||
				!parameterFlowsIntoCalls(target, forwardAt, functions, visiting) {
				ok = false
				return e, nil
			}
			accounted++
		}
		return e, nil
	})
	return ok && mentions > 0 && mentions == accounted
}

// bodyBinders resolves a function of the package and returns, for each name
// of its body that a declaration of the body binds, that declaration. A
// name it does not hold is the package's.
func bodyBinders(fn *ast.FunctionStatement) map[*ast.Identifier]any {
	found := map[*ast.Identifier]any{}
	walk := nameWalk{use: func(id *ast.Identifier, scope *nameScope, callee bool) {
		if binder := scope.find(id.Value); binder != nil {
			found[id] = binder
		}
	}}
	walk.function(fn, nil)
	return found
}

// literalCaptures returns the candidate names the literal reads without
// declaring them itself, sorted. A name the literal binds — a parameter, a
// local, a pattern binding — shadows the enclosing one and is not a
// capture; the checker's own analysis (typechecker.closureCaptures) is the
// authority for the rejection, this is the pass's conservative view.
func literalCaptures(lit *ast.FunctionLiteral, candidates map[string]ast.Expression) []string {
	bound := map[string]bool{}
	for _, p := range lit.Parameters {
		if p != nil && p.Name != nil {
			bound[p.Name.Value] = true
		}
	}
	for _, a := range lit.Arguments {
		if a != nil {
			bound[a.Value] = true
		}
	}
	walkStatements(lit.Body, func(s ast.Statement) {
		if decl, ok := s.(*ast.VariableDeclaration); ok && decl.Name != nil {
			bound[decl.Name.Value] = true
		}
	})
	walkPatterns(lit.Body, func(name string) { bound[name] = true })
	used := map[string]bool{}
	_ = transformSyntax(reflect.ValueOf(&lit.Body).Elem(), func(e ast.Expression) (ast.Expression, error) {
		if id, ok := e.(*ast.Identifier); ok {
			if _, candidate := candidates[id.Value]; candidate && !bound[id.Value] {
				used[id.Value] = true
			}
		}
		return e, nil
	})
	names := make([]string, 0, len(used))
	for name := range used {
		names = append(names, name)
	}
	sort.Strings(names)
	return names
}

// walkPatterns reports every name a match pattern binds anywhere under node.
func walkPatterns(node ast.Node, visit func(string)) {
	if node == nil {
		return
	}
	var walk func(v reflect.Value)
	walk = func(v reflect.Value) {
		switch v.Kind() {
		case reflect.Interface, reflect.Pointer:
			if v.IsNil() {
				return
			}
			if p, ok := v.Interface().(*ast.BindingPattern); ok && p.Name != nil {
				visit(p.Name.Value)
			}
			walk(v.Elem())
		case reflect.Struct:
			for _, i := range syntaxFields(v.Type()) {
				walk(v.Field(i))
			}
		case reflect.Slice:
			for i := 0; i < v.Len(); i++ {
				walk(v.Index(i))
			}
		}
	}
	walk(reflect.ValueOf(node))
}

// assignsAny reports whether the body rebinds any of the names: a by-value
// capture would then diverge from the caller's variable. An element store
// through a captured span (`s[i] = v`) is a write through the borrow, not a
// rebinding, and stays allowed; on a scalar or view it is the checker's
// ordinary type error.
func assignsAny(body ast.Node, names []string) bool {
	set := map[string]bool{}
	for _, n := range names {
		set[n] = true
	}
	found := false
	walkStatements(body, func(s ast.Statement) {
		if a, ok := s.(*ast.AssignmentStatement); ok && a.Name != nil && set[a.Name.Value] {
			found = true
		}
	})
	return found
}
