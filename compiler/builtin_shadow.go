package compiler

import (
	"fmt"
	"reflect"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/token"
	"github.com/SCKelemen/oak/typechecker"
)

// Functions of the root package spelled like a compiler builtin
// (docs/spec/83-modules.md section 3.4).
//
// An unqualified name means a declaration of the package before it means a
// compiler builtin, so a root function `assert` is what `assert(a, b)`
// calls in the root. The members of every other package get internal names
// when the package is elaborated, which is why a package could always
// declare `len`; the root's keep their spelling, and a call to the root's
// `len` was typed, lowered and emitted as the builtin, by the checker and
// by each stage after it. The function could be declared and not called.
//
// So the root's functions of such names are renamed too, before anything
// reads the tree: the declaration and every use of the name in the root
// package take ast.BuiltinShadowName. A use is every identifier of that
// spelling that is not a member label, binders included, exactly as the
// elaborator renames a package's members, so what a binder hides stays
// hidden. The C name is the one the program's spelling gives
// (codegen.cSymbolAt), and a diagnostic names the function as the program
// does (diagnostic.newDiagnostic).
//
// A binding of function type is called by its name as a function is: a
// parameter `len: (u32) -> u32`, a local or a top-level binding that holds
// a function. It is renamed the same way, a top-level binding through the
// package and a parameter or a local through the function that binds it.
// A function declared inside a body is renamed from its declaration to the
// end of its block (shadowFunctionsDeclaredInBodies).
// A binding that holds no function is never called, so it keeps its name
// and the builtin keeps its calls: `len: u32 = len(v)` means what it did.
//
// A primitive type is a name in scope in every package, and its
// constructor is a call of that name. A function may not take it, generic
// or not, in any package: the declaration is OAK-T1003. (A value may: it
// is not called, and a type position never names it.)

// builtinShadowRename is the internal name a root declaration takes, or ""
// when the declaration keeps its spelling: a function, with a body, bound
// to a C symbol or left to an asm unit (which names it as the program
// does, stitchAsmUnits), or a top-level binding of function type.
func builtinShadowRename(stmt ast.Statement) string {
	switch decl := stmt.(type) {
	case *ast.FunctionStatement:
		if decl.Name == nil || decl.Receiver != nil {
			return ""
		}
		if calledLikeBuiltin(decl.Name.Value, decl.Body != nil && decl.ExternSymbol == "") {
			return ast.BuiltinShadowName(decl.Name.Value)
		}
	case *ast.VariableDeclaration:
		if decl.Name != nil && holdsFunction(decl.Type, decl.Value) && calledLikeBuiltin(decl.Name.Value, false) {
			return ast.BuiltinShadowName(decl.Name.Value)
		}
	}
	return ""
}

// A type or a value of the root package under a name the language means
// (docs/spec/83-modules.md section 3.4; library request D94).
//
// The root's declarations stand in the flat program under the names the
// program gave them, and every other text of the program writes a
// builtin's name for the builtin: a package, an instance of a generic
// package, the standard library, a generator. Three things of the checker
// are one for the whole program and are asked by the spelling: whether a
// callee names a refinement, which is asked before any builtin form; what
// type a record literal, a variant or a pattern names; what value a name
// read as a value is. So a refinement of the root under `u8_trunc_u32`
// took a package's conversion, which then converted nothing; one under
// `u8` took `u8(x)` in every package and in the library; a struct of the
// root under `u8` was what `u8 { v: 1 }` made in a package, and a binding
// of the root under `u8` what `u8 + 35` read there.
//
// The identifier of the other text cannot be given another spelling, as
// an identifier spelled like any other member of the root is
// (compiler/modules.go, elaborate): it means the language's and must stay
// what every stage knows the language's by. So the root gives the name
// up, as a function of the root under a builtin's name does above: the
// declaration takes ast.GivenUpName, and so does every identifier of the
// root's own text that means the declaration. The flat program then
// holds no declaration under the builtin's spelling, and what any other
// text writes with it is the builtin's, or names nothing.
//
// The spelling is not the function's (ast.BuiltinShadowName). A binder of
// function type under a called builtin's name takes that one in every
// package, where its type is written (shadowCallableBinders) and where
// the checker infers it (typechecker/called_binders.go), and a function
// declared in a body does: under one spelling, a parameter
// `len: (u32) -> u32` of any package stood in the scope of the root's
// record `len` and was a second declaration of it (OAK-T1003).
//
// Which identifiers of the root's own text mean the declaration is what
// one file reads today, and is not changed (rootReading): the root's own
// reading of its own text is whatever the checker gives it, and whether a
// declaration may take such a name at all is not settled
// (docs/spec/20-types.md section 11.0c).
//
// The names: a builtin type's, under which the root declares a type or a
// value, and the name of a builtin that is called by its name or of a
// layout query, under which it declares a type. A query is written with a
// type argument and is no plain call (typechecker.LayoutQueryName), but
// the pass that finds the applications of a generic refinement reads the
// whole program by spelling: a package that declares nothing under
// `size_of` and wrote `size_of[50](42)` constructed the root's
// `size_of[N: u32]: type = u32 where value < N`, where the package's own
// file is refused. The names of the floating-point intrinsics
// and of the compiler-known libraries are not among them: beside a
// declaration of such a name the checker asks its scope what a call
// means, and the syntax does not say what the answer is for a type.

// givenUpName is the internal name a declaration of the root takes
// because another text means the language's by its name, or "" where the
// declaration keeps its spelling: a type under a builtin type's name,
// under the name of a builtin called by its name or under a layout
// query's, and a value under a builtin type's name. A value under a
// layout query's name keeps its spelling: a value has elements, and the
// name before one bracket of a call is the query's whatever it holds. A
// value under a name the checker's first scope
// holds for itself is refused where it is declared and keeps its
// spelling (typechecker.ScopeAlias).
func givenUpName(stmt ast.Statement) string {
	switch decl := stmt.(type) {
	case *ast.ADTType:
		if decl.Name != nil && (typechecker.BuiltinType(decl.Name.Value) || typechecker.CallBuiltinName(decl.Name.Value) || typechecker.LayoutQueryName(decl.Name.Value)) {
			return ast.GivenUpName(decl.Name.Value)
		}
	case *ast.VariableDeclaration:
		if decl.Name != nil && typechecker.BuiltinType(decl.Name.Value) && !typechecker.ScopeAlias(decl.Name.Value) {
			return ast.GivenUpName(decl.Name.Value)
		}
	}
	return ""
}

// rootReading says, for the identifiers of the root's own text that are
// spelled like a declaration of the root that gave its name up, which
// mean the declaration and which the language's.
type rootReading struct {
	// types, values and refinements are the names the root gave up, by
	// what it declares under each.
	types, values, refinements map[string]bool
	// alone, bracketed and called are the identifiers of one file that
	// spell a builtin type where a type stands, as the whole of a
	// bracket, and as the callee of a call (builtinTypesWrittenAlone).
	alone, bracketed, called map[*ast.Identifier]bool
	// queried are the identifiers that are the bracket of a layout
	// query or of a reinterpreting cast, which holds a type, and
	// calledByName the callees that spell a builtin called by its name.
	queried, calledByName map[*ast.Identifier]bool
	// queries are the callees of a layout query and of a reinterpreting
	// cast: the name before the bracket of the call.
	queries map[*ast.Identifier]bool
	// parameters are the identifiers that are a type parameter: the one
	// that declares it, and every identifier of its spelling inside the
	// declaration that has it.
	parameters map[*ast.Identifier]bool
}

// noteGivenUp records a declaration of the root that gave its name up.
func (r *rootReading) noteGivenUp(stmt ast.Statement) {
	internal := givenUpName(stmt)
	if internal == "" {
		return
	}
	name, _ := ast.GivenUp(internal)
	if r.types == nil {
		r.types, r.values, r.refinements = map[string]bool{}, map[string]bool{}, map[string]bool{}
	}
	if decl, isType := stmt.(*ast.ADTType); isType {
		r.types[name] = true
		// A call of a refinement's name constructs it. A generic
		// refinement has no instance without its arguments
		// (docs/spec/20-types.md section 12.1): a call of its name
		// without a bracket constructs nothing and is the builtin's,
		// `u8(7)` beside `u8[K: u32]: type = u32 where value < K`. So
		// is a call beside a refinement written over its own name
		// (refinesItsOwnName), which one file refuses where it stands.
		if decl.Refinement != nil && len(decl.TypeParams) == 0 && !refinesItsOwnName(decl, name) {
			r.refinements[name] = true
		}
		return
	}
	r.values[name] = true
}

// refinesItsOwnName reports a refinement whose base is written as the
// declaration's own name, `u8: type = u8 where value >= u8(1)`. One file
// refuses the declaration as a type that holds itself (OAK-T0902), and
// nothing is constructed under the name: a call of it is the builtin's
// conversion there, as beside any type that is no refinement, and is
// told nothing more. Read as the declaration's construction, each call
// of the name was an undefined name after the declaration's refusal, and
// the predicate of `u8: type = u8 where value + u8(1)` lost what one
// file says of it, that it is no Bool (OAK-T0602).
func refinesItsOwnName(decl *ast.ADTType, name string) bool {
	if decl == nil || len(decl.Variants) != 1 || decl.Variants[0] == nil {
		return false
	}
	base, isName := decl.Variants[0].Payload.(*ast.Identifier)
	return isName && base != nil && base.Value == name
}

// gaveUp reports a name the root gave up.
func (r *rootReading) gaveUp(name string) bool {
	return r != nil && (r.types[name] || r.values[name])
}

// read collects the places of one file of the root that decide what an
// identifier of a given-up spelling means. alone, bracketed and called
// are what builtinTypesWrittenAlone gives for the file.
func (r *rootReading) read(file *ast.Program, alone, bracketed, called map[*ast.Identifier]bool) {
	r.alone, r.bracketed, r.called = alone, bracketed, called
	r.queried, r.calledByName = map[*ast.Identifier]bool{}, map[*ast.Identifier]bool{}
	r.queries = map[*ast.Identifier]bool{}
	r.parameters = map[*ast.Identifier]bool{}
	// Inside the declaration that has it, the name of a type parameter is
	// the parameter in every use (docs/spec/20-types.md section 11.0b):
	// where a type stands, and as a callee, a value, the name of a record
	// literal, a variant's type and the base of an application. An
	// instance is the declaration's syntax with each parameter replaced by
	// its argument, and the replacement asks the parameter's name first:
	// in `g[len]: (x: len): u32 { len(xs) }` at `u16` the callee is
	// `u16`. So every identifier of the parameter's spelling inside the
	// declaration keeps the spelling the program wrote, and none of them
	// names the root's declaration. Read each by its own place, the
	// callee kept the builtin's spelling beside a parameter that took
	// the root's, the name of a record literal and a value took the
	// root's beside a parameter that kept the builtin type's, and an
	// instance read another program than one file: accepted where one
	// file is refused, and refused where it builds.
	//
	// A value parameter is a value of its function (`[N: u32]`), and a
	// binder like any other.
	syntaxStructs(reflect.ValueOf(file), func(node reflect.Value) {
		switch node.Type() {
		case functionStmtType, adtTypeType, interfaceDeclType:
		default:
			return
		}
		parameters, _ := node.FieldByName("TypeParams").Interface().([]*ast.TypeParameter)
		var names map[string]bool
		for _, parameter := range parameters {
			if parameter == nil || parameter.Name == nil || !r.gaveUp(parameter.Name.Value) {
				continue
			}
			if kind, isName := parameter.Constraint.(*ast.Identifier); isName && kind != nil && typechecker.ConstParameterKind(kind.Value) {
				continue
			}
			if names == nil {
				names = map[string]bool{}
			}
			names[parameter.Name.Value] = true
		}
		if names == nil || !node.CanAddr() {
			return
		}
		// The declaration's own name is the declaration, whatever its
		// parameters are called: `u8[u8, B]: type = | Hold: u8 | Other: B`
		// declares a type `u8` whose first parameter is spelled like it.
		// Kept as the parameter, the declaration stood under the name the
		// program wrote while every use of it took the name the root
		// gives up, and the program one file accepts was refused
		// ("unknown type u8").
		declared, _ := node.FieldByName("Name").Interface().(*ast.Identifier)
		(&syntaxVisitor{ident: func(id *ast.Identifier, label bool) {
			if !label && names[id.Value] && id != declared {
				r.parameters[id] = true
			}
		}}).walk(node.Addr(), false)
	})
	(&syntaxVisitor{expr: func(slot reflect.Value) {
		switch node := slot.Interface().(type) {
		case *ast.InvocationExpression:
			if node == nil {
				return
			}
			if callee, isName := node.Function.(*ast.Identifier); isName && callee != nil && typechecker.CallBuiltinName(callee.Value) {
				r.calledByName[callee] = true
			}
			// A layout query and a reinterpreting cast are calls,
			// `size_of[T]()` and `view_as[U](v)`: the name before the
			// bracket of a call is the query's, and that bracket holds
			// a type. The same spelling without a call is an index
			// expression like any other, which one file reads as the
			// declaration's: the application of a type declared under
			// the name where a type stands (`b: size_of[u32]`), and the
			// subscript of a value (`size_of[1]`). Read as a query's
			// bracket, the bracket of such a subscript kept a builtin
			// type's spelling beside a binding of the root under it,
			// `size_of[u8]`, and one file was refused.
			query, applied := calleeHead(node)
			if !applied || query == nil || !(typechecker.LayoutQueryName(query.Value) || typechecker.ReinterpretingCastName(query.Value)) {
				return
			}
			r.queries[query] = true
			// The bracket that stands next to the name.
			for head := node.Function; ; {
				application, isApplication := head.(*ast.IndexExpression)
				if !isApplication || application == nil || application.Dot {
					break
				}
				if application.Left == ast.Expression(query) {
					if argument, isArgument := application.Index.(*ast.Identifier); isArgument && argument != nil {
						r.queried[argument] = true
					}
				}
				head = application.Left
			}
		}
	}}).walk(reflect.ValueOf(file), false)
}

// meansTheLanguage reports whether an identifier of the root that is
// spelled like a declaration the root gave up means the language's where
// it stands, and so keeps its spelling. It is what one file reads
// (docs/spec/20-types.md section 11.0c, docs/spec/83-modules.md section
// 3.4):
//
//   - where a type stands, and in the bracket of a layout query or of a
//     reinterpreting cast, the name is the builtin type, beside a type
//     and beside a value;
//   - as the whole of any other bracket it is the declaration, which a
//     subscript reads, and takes the declaration's spelling here: the
//     checker, which tells a generic function from a value that has
//     elements, gives the builtin's back where the bracket holds a type
//     argument (typechecker, writtenWhereATypeStands);
//   - the callee of a layout query and of a reinterpreting cast, the name
//     before the bracket of the call, is the query's and the cast's. A
//     query and a cast are calls: the same spelling without a call is an
//     index expression like any other, whose bracket is any other
//     bracket and whose base is the declaration;
//   - called, it is the declaration's where that is a refinement, whose
//     construction a call is, and the builtin's beside any other type and
//     beside a value. A builtin type without a constructor (`Bool`,
//     `never`, `any`) is not called: the name is looked up, and finds the
//     declaration;
//   - everywhere else it is the declaration: the name of a record
//     literal, of a variant's type and of a pattern's type, the base of
//     an application, and the name read as a value. A binder of the
//     root's own text under the name is renamed with its uses, so that
//     what it hides and what it is refused beside stay what they were.
//
// An identifier that is a label and no name in scope (labelsOf) is not
// asked about: no walk gives it another spelling.
func (r *rootReading) meansTheLanguage(id *ast.Identifier) bool {
	name := id.Value
	// A type parameter under the name is the parameter in every use
	// inside the declaration that has it, and keeps the spelling the
	// program wrote (read).
	if r.parameters[id] {
		return true
	}
	// The callee of a layout query and of a reinterpreting cast, the
	// name before the bracket of the call, is the query's and the cast's
	// beside a type of the root under the name: a call of the name with
	// a type argument before it constructs nothing, so `view_as[U](v)`
	// beside a refinement `view_as` is the cast too.
	if r.queries[id] {
		return true
	}
	switch {
	case r.types[name]:
		// The bracket of a layout query or of a reinterpreting cast holds
		// a type, and there a builtin type's name is the builtin type.
		// The name of a builtin that is called is no type of the
		// language: `size_of[len]()` beside a type `len` of the root asks
		// the size of that type.
		if r.alone[id] || (r.queried[id] && typechecker.BuiltinType(name)) {
			return true
		}
		if r.called[id] || r.calledByName[id] {
			return !r.refinements[name] && callReadAsTheBuiltins(name)
		}
	case r.values[name]:
		if r.alone[id] || r.queried[id] {
			return true
		}
		if r.called[id] {
			return typechecker.ConstructorTypeName(name)
		}
	}
	return false
}

// callReadAsTheBuiltins reports a name whose call the checker types by a
// builtin's rule before it asks any scope: the construction of a
// primitive type, and a builtin called by its name.
func callReadAsTheBuiltins(name string) bool {
	return typechecker.ConstructorTypeName(name) || typechecker.CallBuiltinName(name)
}

// interfaceDeclType is the node of an interface declaration, which may
// have type parameters as a function and a type do.
var interfaceDeclType = reflect.TypeOf(ast.InterfaceType{})

// labelsOf are the identifiers under a syntax that are a label and no name
// in scope (unscopedNames): the field an offset_of query names, the
// names a protocol declaration gives its own vocabulary, a transition, a
// state, a fact and its markers, and the quantifier form of a protocol's
// line, its callee and the field its two-argument form names. The checker
// and the projection of a protocol read them off the syntax and look none
// of them up, so the spelling the program wrote is what they mean, beside
// any declaration.
//
// The walks of this file give a name of the root another spelling, a
// function's, a callable binder's or a declaration's that gave its name
// up, and rewrite the identifiers that mean it. Each met a label as it
// met any other identifier. Beside `len: (x: u32): u32` of the root,
// `offset_of[Rec](len)` asked for a field the record does not have
// ("Rec has no field len"), and a transition `len(to: u16): Idle -> Idle`
// was a step under another name ("variant Len not found in ADT
// GateStep"): one file was refused that is accepted with the function
// under any other name. Beside a type or a value of the root under a
// builtin's name it was the same, and a state `Bool` beside a binding
// `Bool` lost its capital. Each walk asks this set and leaves its
// identifiers as they are written.
//
// The lowering of a protocol reads `count`, `all`, `any` and `none`
// called in a guard, in an effect and in a side of a liveness property by
// the callee's spelling, and writes a call of a function it projects in
// its place (docs/spec/112-protocols.md section 1). `any` is a builtin
// type's name too, and no construction: a call of it is looked up
// (meansTheLanguage). Beside a value or a type of the root under `any`,
// which gives the name up, the callee of `any(data.acks)` took the
// declaration's spelling, the lowering met no form, and one file that is
// accepted with the declaration under any other name was refused in the
// words of a call of the declaration ("attempting to call non-function
// type: u32"). The second argument of the two-argument form,
// `all(data.peers, len)`, names a Bool field of the element: read as a
// value it took the spelling of a function `len`, of a type or of a value
// of the root, and the form asked for a field the record does not have.
//
// The custody state of an owned buffer, `S` in Buffer[T, S], is a marker
// and keeps its spelling too. The checker looks it up among the
// declarations in scope, to refuse a state that names a record or a
// refinement (docs/spec/92-ffi.md section 2.8.5), and asks for the root's
// declaration of the spelling under its internal name as well
// (typechecker, the resolver of Buffer). Renamed with a declaration under
// a called builtin's name it found the declaration and nothing else; read
// as a type written alone under a builtin type's name it missed the
// root's, and `Buffer[f32, u8]` beside a record `u8` of the root was
// accepted where one file is refused.
func labelsOf(syntax reflect.Value) map[*ast.Identifier]bool {
	labels := map[*ast.Identifier]bool{}
	note := func(names []unscopedName) {
		for _, unscoped := range names {
			switch unscoped.form {
			case offsetOfField, custodyState, protocolTransition, protocolState, protocolFact, protocolQuantifier, protocolQuantifierField:
				labels[unscoped.id] = true
			}
		}
	}
	syntaxStructs(syntax, func(node reflect.Value) {
		if node.Type() == protocolDeclType && node.CanAddr() {
			note(unscopedNames(node.Addr().Interface().(*ast.ProtocolDeclaration)))
		}
	})
	(&syntaxVisitor{expr: func(slot reflect.Value) {
		if expression, isExpression := slot.Interface().(ast.Expression); isExpression {
			note(unscopedNames(expression))
		}
	}}).walk(syntax, false)
	return labels
}

// calledLikeBuiltin reports whether some stage would read a plain call of
// this name as a builtin, so that a callable of the name takes the internal
// spelling. bodied is a function of the package with an Oak body. The
// layout queries are written with a type argument (`size_of[T]()`), which
// a call of a function is not, so such a function and the query each keep
// their form: the function takes the internal spelling by a walk of its
// own, which leaves the queries alone (shadowLayoutNamedFunctions), and
// not with the names that take a builtin's name whole.
func calledLikeBuiltin(name string, bodied bool) bool {
	return typechecker.CallBuiltinName(name) || (!bodied && typechecker.LayoutQueryName(name))
}

// layoutNamedFunction reports a function of a package, with an Oak body,
// that is spelled like a layout query.
func layoutNamedFunction(stmt ast.Statement) (string, bool) {
	fn, isFunction := stmt.(*ast.FunctionStatement)
	if !isFunction || fn.Name == nil || fn.Receiver != nil || fn.Body == nil || fn.ExternSymbol != "" {
		return "", false
	}
	return fn.Name.Value, typechecker.LayoutQueryName(fn.Name.Value)
}

// shadowLayoutNamedFunctions renames the functions of the root package
// that have a body and are spelled like a layout query, `size_of`,
// `align_of` or `offset_of`: the declaration and every use of the name in
// the files given, which are the files of the root, except the callee of a
// query, the name before a type argument in `size_of[T]()`.
//
// The checker read a plain call of such a function as the function, and
// two stages after it read the callee's spelling: the C backend wrote the
// marker of a query nobody recorded, which the C compiler refused, and the
// discipline analysis left the call out of the call graph, so a function
// that called itself through the name passed `oak vet`. Under the internal
// spelling every stage has a function, and the query keeps its name
// (docs/spec/83-modules.md section 3.4).
//
// It returns the names it renamed, each with its internal name. The label
// of a uniform call, `v.size_of()`, is no identifier and keeps its
// spelling here as everywhere; the checker finds the function a label
// names through that table in a program of packages
// (typechecker.TypeChecker.SetPackageRenames), and in a file compiled
// alone by asking the scope for the internal name.
func shadowLayoutNamedFunctions(files []*ast.Program) map[string]string {
	renames := map[string]string{}
	for _, file := range files {
		if file == nil {
			continue
		}
		for _, stmt := range file.Statements {
			if name, layoutNamed := layoutNamedFunction(stmt); layoutNamed {
				renames[name] = ast.BuiltinShadowName(name)
			}
		}
	}
	if len(renames) == 0 {
		return nil
	}
	for _, file := range files {
		if file == nil {
			continue
		}
		// The callees of the queries first: a query is a call whose callee
		// is the name applied to a type argument.
		queries := map[*ast.Identifier]bool{}
		finder := &syntaxVisitor{
			expr: func(slot reflect.Value) {
				call, isCall := slot.Interface().(*ast.InvocationExpression)
				if !isCall {
					return
				}
				applied, isApplied := call.Function.(*ast.IndexExpression)
				if !isApplied || applied.Dot {
					return
				}
				if callee, named := applied.Left.(*ast.Identifier); named {
					queries[callee] = true
				}
			},
		}
		finder.walk(reflect.ValueOf(file), false)
		labels := labelsOf(reflect.ValueOf(file))
		visitor := &syntaxVisitor{
			ident: func(id *ast.Identifier, label bool) {
				if label || queries[id] || labels[id] {
					return
				}
				if internal, renamed := renames[id.Value]; renamed {
					id.Value = internal
				}
			},
			tag: renamedRealization(renames),
		}
		visitor.walk(reflect.ValueOf(file), false)
	}
	return renames
}

// renamedRealization is the part of a rename that is no identifier: a
// dispatch slot names its realization as a string
// (docs/spec/93-simd.md section 6), and the slot follows the function it
// names. The visitor hands a field tag's namespace over the same way, with
// the token it was written at; a tag names no function and is left.
func renamedRealization(renames map[string]string) func(name *string, at *token.Token) {
	return func(name *string, at *token.Token) {
		if at != nil {
			return
		}
		if internal, renamed := renames[*name]; renamed {
			*name = internal
		}
	}
}

// holdsFunction reports whether a binding of this annotation and
// initializer is a function: its type is a function type, or it is
// initialized with a function literal.
func holdsFunction(annotation, value ast.Expression) bool {
	if _, isFunctionType := annotation.(*ast.FunctionTypeExpression); isFunctionType {
		return true
	}
	_, isLiteral := value.(*ast.FunctionLiteral)
	return isLiteral
}

// shadowCallableBinders renames, in each function of the root, the
// parameters and locals of function type that are spelled like a builtin:
// the binder and every use of the name in that function.
func shadowCallableBinders(root *ast.Program) {
	if root == nil {
		return
	}
	// The labels of the file, read the first time a walk renames
	// something: almost no file has a binder to rename.
	var read map[*ast.Identifier]bool
	labels := func() map[*ast.Identifier]bool {
		if read == nil {
			read = labelsOf(reflect.ValueOf(root))
		}
		return read
	}
	for _, stmt := range root.Statements {
		fn, isFunction := stmt.(*ast.FunctionStatement)
		if !isFunction {
			continue
		}
		renames := map[string]string{}
		note := func(name *ast.Identifier, annotation, value ast.Expression) {
			if name != nil && holdsFunction(annotation, value) && calledLikeBuiltin(name.Value, false) {
				renames[name.Value] = ast.BuiltinShadowName(name.Value)
			}
		}
		var find func(reflect.Value)
		find = func(value reflect.Value) {
			switch value.Kind() {
			case reflect.Pointer, reflect.Interface:
				if value.IsNil() {
					return
				}
				switch node := value.Interface().(type) {
				case *ast.FunctionParameter:
					note(node.Name, node.Type, nil)
				case *ast.VariableDeclaration:
					note(node.Name, node.Type, node.Value)
				}
				find(value.Elem())
			case reflect.Struct:
				if value.Type() == tokenType {
					return
				}
				for i := 0; i < value.NumField(); i++ {
					if value.Type().Field(i).IsExported() {
						find(value.Field(i))
					}
				}
			case reflect.Slice, reflect.Array:
				for i := 0; i < value.Len(); i++ {
					find(value.Index(i))
				}
			}
		}
		find(reflect.ValueOf(fn))
		shadowFunctionsDeclaredInBodies(reflect.ValueOf(fn), labels)
		if len(renames) == 0 {
			continue
		}
		visitor := &syntaxVisitor{
			ident: func(id *ast.Identifier, label bool) {
				// A name the module pass resolved is no use of a binder
				// of the function (ast.ResolvedIdentifier), and a label
				// is no name (labelsOf).
				if label || id.Origin == ast.ResolvedIdentifier || labels()[id] {
					return
				}
				if internal, renamed := renames[id.Value]; renamed {
					id.Value = internal
				}
			},
		}
		visitor.walk(reflect.ValueOf(fn), false)
	}
}

// shadowFunctionsDeclaredInBodies renames each function declared inside a
// body under the name of a builtin, and every use of the name from the
// declaration to the end of the block that holds it, which is where the
// function is in scope (docs/spec/10-syntax.md section 3). Before the
// declaration, and after the block, the name is the builtin's.
//
// A function declared inside a body is called by its name, and was not the
// one called: `len` declared in a body was typed, lowered and emitted as
// the builtin, on every lane, while the same declaration at package level
// is the function (docs/spec/83-modules.md section 3.4). The C backend
// took a plain call of one spelled like a layout query for the query, body
// or not, and wrote a marker, so the name is taken whatever the function's
// body.
//
// A floating-point intrinsic is no builtin of that kind: it steps aside
// for a binding of the program, and each stage that knows it asks its own
// scope whether there is one (typechecker/call_builtins.go). The checker
// and the backends ask where the call stands. The interpreter asks the
// scope the call runs in, which holds what the body declared later too:
// `use`, declared above a `min` of the body, ran that `min` there, where
// every build ran the intrinsic, and `oak prove` decided a theorem the
// built program contradicts. So a function declared in a body under an
// intrinsic's name takes the internal spelling as well, from its
// declaration on: above it the name is the intrinsic's for every stage,
// and below it no stage has a binding of that spelling to ask about. A
// function of the package under such a name keeps its spelling.
//
// labels gives the identifiers of the file that are a label and no name
// (labelsOf), which the walk leaves as they are written.
func shadowFunctionsDeclaredInBodies(value reflect.Value, labels func() map[*ast.Identifier]bool) {
	switch value.Kind() {
	case reflect.Pointer, reflect.Interface:
		if value.IsNil() {
			return
		}
		if block, isBlock := value.Interface().(*ast.BlockStatement); isBlock {
			for i, stmt := range block.Statements {
				declared, isFunction := stmt.(*ast.FunctionStatement)
				if !isFunction || declared.Name == nil || declared.Receiver != nil {
					continue
				}
				if !calledLikeBuiltin(declared.Name.Value, false) && !typechecker.FloatIntrinsicName(declared.Name.Value) {
					continue
				}
				name, internal := declared.Name.Value, ast.BuiltinShadowName(declared.Name.Value)
				visitor := &syntaxVisitor{
					ident: func(id *ast.Identifier, label bool) {
						if !label && id.Value == name && id.Origin != ast.ResolvedIdentifier && !labels()[id] {
							id.Value = internal
						}
					},
				}
				// A block inside these statements that declares the name
				// again is renamed with them, and keeps its own scope.
				for _, later := range block.Statements[i:] {
					visitor.walk(reflect.ValueOf(later), false)
				}
			}
		}
		shadowFunctionsDeclaredInBodies(value.Elem(), labels)
	case reflect.Struct:
		if value.Type() == tokenType {
			return
		}
		for i := 0; i < value.NumField(); i++ {
			if value.Type().Field(i).IsExported() {
				shadowFunctionsDeclaredInBodies(value.Field(i), labels)
			}
		}
	case reflect.Slice, reflect.Array:
		for i := 0; i < value.Len(); i++ {
			shadowFunctionsDeclaredInBodies(value.Index(i), labels)
		}
	}
}

// constructorNameDiagnostic reports a root function declared under the
// name of a primitive type.
func constructorNameDiagnostic(stmt ast.Statement) *diagnostic.Diagnostic {
	fn, isFunction := stmt.(*ast.FunctionStatement)
	if !isFunction || fn.Name == nil || fn.Receiver != nil || !typechecker.ConstructorTypeName(fn.Name.Value) {
		return nil
	}
	d := diagnostic.NewDiagnosticFromNodeWithCode(fn.Name, "typechecker", typechecker.CodeRedeclared,
		fmt.Sprintf("%s names a primitive type, and %s(x) constructs one in every package; a function may not take the name (Oak does not allow shadowing)", fn.Name.Value, fn.Name.Value))
	d.AddHelp("give the function another name; a method, a field, a parameter or a local may be spelled like the type")
	return d
}

// constructorNamesInBodies reports each function declared inside a body
// under the name of a primitive type, as constructorNameDiagnostic reports
// one of a package: the name is a constructor in every scope, so the
// declaration was accepted and never called, and where the constructor
// took the call's argument the program ran with the conversion.
func constructorNamesInBodies(root *ast.Program) []*diagnostic.Diagnostic {
	if root == nil {
		return nil
	}
	var diags []*diagnostic.Diagnostic
	var find func(value reflect.Value, inside bool)
	find = func(value reflect.Value, inside bool) {
		switch value.Kind() {
		case reflect.Pointer, reflect.Interface:
			if value.IsNil() {
				return
			}
			if fn, isFunction := value.Interface().(*ast.FunctionStatement); isFunction {
				if inside {
					if d := constructorNameDiagnostic(fn); d != nil {
						diags = append(diags, d)
					}
				}
				if fn.Body != nil {
					find(reflect.ValueOf(&fn.Body).Elem(), true)
				}
				return
			}
			find(value.Elem(), inside)
		case reflect.Struct:
			if value.Type() == tokenType {
				return
			}
			for i := 0; i < value.NumField(); i++ {
				if value.Type().Field(i).IsExported() {
					find(value.Field(i), inside)
				}
			}
		case reflect.Slice, reflect.Array:
			for i := 0; i < value.Len(); i++ {
				find(value.Index(i), inside)
			}
		}
	}
	for _, stmt := range root.Statements {
		find(reflect.ValueOf(stmt), false)
	}
	return diags
}

// shadowBuiltinFunctions renames the functions of a single-file root that
// are spelled like a builtin, in the declaration and at every use, and
// reports the ones spelled like a primitive type.
func shadowBuiltinFunctions(root *ast.Program) []*diagnostic.Diagnostic {
	if root == nil {
		return nil
	}
	renames := map[string]string{}
	// The types and the values that give their names up to the other
	// texts of the program, which for a single file are the spliced
	// library and what a generator writes (rootReading).
	reading := &rootReading{}
	var diags []*diagnostic.Diagnostic
	for _, stmt := range root.Statements {
		if internal := builtinShadowRename(stmt); internal != "" {
			name, _ := ast.BuiltinShadowed(internal)
			renames[name] = internal
		}
		if internal := givenUpName(stmt); internal != "" {
			name, _ := ast.GivenUp(internal)
			renames[name] = internal
			reading.noteGivenUp(stmt)
		}
		if d := constructorNameDiagnostic(stmt); d != nil {
			diags = append(diags, d)
		}
	}
	diags = append(diags, constructorNamesInBodies(root)...)
	shadowCallableBinders(root)
	shadowLayoutNamedFunctions([]*ast.Program{root})
	if len(renames) == 0 {
		return diags
	}
	if reading.types != nil {
		// The one variant of a type that is another type keeps its
		// label where the declaration takes another spelling
		// (compiler/own_variant.go).
		ownVariantLabels(root)
		alone, bracketed, called := builtinTypesWrittenAlone(root)
		reading.read(root, alone, bracketed, called)
	}
	labels := labelsOf(reflect.ValueOf(root))
	visitor := &syntaxVisitor{
		ident: func(id *ast.Identifier, label bool) {
			// A label is no name, whatever the root declares under its
			// spelling (labelsOf).
			if label || labels[id] {
				return
			}
			if reading.gaveUp(id.Value) && reading.meansTheLanguage(id) {
				return
			}
			if internal, renamed := renames[id.Value]; renamed {
				id.Value = internal
			}
		},
		tag: renamedRealization(renames),
	}
	visitor.walk(reflect.ValueOf(root), false)
	return diags
}
