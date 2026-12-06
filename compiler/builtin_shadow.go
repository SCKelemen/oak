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
// value, and the name of a builtin that is called by its name, under
// which it declares a type. The names of the floating-point intrinsics
// and of the compiler-known libraries are not among them: beside a
// declaration of such a name the checker asks its scope what a call
// means, and the syntax does not say what the answer is for a type.

// givenUpName is the internal name a declaration of the root takes
// because another text means the language's by its name, or "" where the
// declaration keeps its spelling: a type under a builtin type's name or
// under the name of a builtin called by its name, and a value under a
// builtin type's name. A value under a name the checker's first scope
// holds for itself is refused where it is declared and keeps its
// spelling (typechecker.ScopeAlias).
func givenUpName(stmt ast.Statement) string {
	switch decl := stmt.(type) {
	case *ast.ADTType:
		if decl.Name != nil && (typechecker.BuiltinType(decl.Name.Value) || typechecker.CallBuiltinName(decl.Name.Value)) {
			return ast.GivenUpName(decl.Name.Value)
		}
	case *ast.VariableDeclaration:
		if decl.Name != nil && typechecker.BuiltinType(decl.Name.Value) && !typechecker.ScopeAlias(decl.Name.Value) {
			return ast.GivenUpName(decl.Name.Value)
		}
	}
	return ""
}

// ownReading says what a package's own text means by a name the language
// means and the package declares something under: the declaration, or the
// language's. It is what the checker reads in one file, where a
// declaration keeps its spelling and the checker decides
// (docs/spec/20-types.md section 11.0c, docs/spec/83-modules.md sections
// 3.4 and 7). A package's declaration stands in the flat program under
// another spelling, the root's where it gave the name up and any other
// package's always, and the identifiers of the package's own text that
// mean it are given that spelling before the checker runs
// (compiler/modules.go, elaborate). Which identifiers those are is asked
// here, by the root and by every other package alike, so that the same
// text means one thing wherever it stands (library request D103: a walk
// of its own for the packages read a binding in the bracket of a layout
// query, and `size_of[i16]()` beside `i16: u32 = 7` was 4 in a package and
// 2 in one file).
//
// The reading has two parts. The kinds, by the name the program wrote,
// are a package's: what it declares under each name. The places are a
// file's: where each identifier stands. A name a file imports by name is
// read at the file's places with the kinds of the package that declares
// it.
type ownReading struct {
	// types, values and refinements are the names the reading answers
	// for, by what the package declares under each.
	types, values, refinements map[string]bool
	// records are the types that are a record or a record composition,
	// whose name the checker's scope of values holds; callables the
	// values a call of the name calls, a function or a binding that holds
	// one; bodied the functions with a body of their own.
	records, callables, bodied map[string]bool
	// alone, bracketed and called are the identifiers of one file that
	// spell a builtin type where a type stands, as the whole of a
	// bracket, and as the callee of a call (builtinTypesWrittenAlone).
	alone, bracketed, called map[*ast.Identifier]bool
	// queried are the identifiers that are the bracket of a layout
	// query or of a reinterpreting cast, which holds a type, and
	// calledByName the callees that spell a builtin called by its name.
	queried, calledByName map[*ast.Identifier]bool
	// parameters are the identifiers that declare a type parameter.
	parameters map[*ast.Identifier]bool
	// stepped are the callees that spell a floating-point intrinsic, and
	// queries the callees of a layout query and of a reinterpreting
	// cast: the name before the bracket.
	stepped, queries map[*ast.Identifier]bool
}

// languageName reports a name the language means without a declaration,
// where it is called or where a type stands: a builtin type, a builtin
// called by its name, a layout query and a floating-point intrinsic. The
// name of a compiler-known library is not among them (it is read before a
// dot, and the checker asks its scope).
func languageName(name string) bool {
	return typechecker.BuiltinType(name) || typechecker.CallBuiltinName(name) ||
		typechecker.LayoutQueryName(name) || typechecker.FloatIntrinsicName(name)
}

// note records what a top-level statement declares under name, the name
// the program wrote.
func (r *ownReading) note(name string, stmt ast.Statement) {
	if r.types == nil {
		r.types, r.values, r.refinements = map[string]bool{}, map[string]bool{}, map[string]bool{}
		r.records, r.callables, r.bodied = map[string]bool{}, map[string]bool{}, map[string]bool{}
	}
	switch decl := stmt.(type) {
	case *ast.ADTType:
		r.types[name] = true
		if decl.Refinement != nil {
			r.refinements[name] = true
		} else if len(decl.Variants) == 1 && decl.Variants[0] != nil && decl.Variants[0].Literal != nil {
			r.records[name] = true
		}
	case *ast.FunctionStatement:
		r.values[name] = true
		r.callables[name] = true
		if decl.Body != nil && decl.ExternSymbol == "" {
			r.bodied[name] = true
		}
	case *ast.VariableDeclaration:
		r.values[name] = true
		if holdsFunction(decl.Type, decl.Value) {
			r.callables[name] = true
		}
	}
}

// noteGivenUp records a declaration of the root that gave its name up.
func (r *ownReading) noteGivenUp(stmt ast.Statement) {
	if internal := givenUpName(stmt); internal != "" {
		name, _ := ast.GivenUp(internal)
		r.note(name, stmt)
	}
}

// declares reports a name the reading answers for: one the root gave up,
// or one a package that is not the root declares something under.
func (r *ownReading) declares(name string) bool {
	return r != nil && (r.types[name] || r.values[name])
}

// leftToTheBuiltin reports a name of the package whose call the builtin
// keeps, before a dot and after one: a declaration under the name of a
// builtin that a call does not mean, a type that is no refinement and a
// value that holds no function. The checker asks it for the label of a
// uniform call, which is not renamed where it stands (typechecker,
// labelSpelling).
func (r *ownReading) leftToTheBuiltin(name string) bool {
	if !r.declares(name) || r.refinements[name] || r.callables[name] {
		return false
	}
	return callReadAsTheBuiltins(name)
}

// read collects the places of one file that decide what an identifier
// means. alone, bracketed and called are what builtinTypesWrittenAlone
// gives for the file.
func (r *ownReading) read(file *ast.Program, alone, bracketed, called map[*ast.Identifier]bool) {
	r.alone, r.bracketed, r.called = alone, bracketed, called
	r.queried, r.calledByName = map[*ast.Identifier]bool{}, map[*ast.Identifier]bool{}
	r.parameters = map[*ast.Identifier]bool{}
	r.stepped, r.queries = map[*ast.Identifier]bool{}, map[*ast.Identifier]bool{}
	syntaxStructs(reflect.ValueOf(file), func(node reflect.Value) {
		if node.Type() != typeParameterType {
			return
		}
		// A value parameter is a value of its function (`[N: u32]`), and
		// a binder like any other.
		if kind, isName := node.FieldByName("Constraint").Interface().(*ast.Identifier); isName && kind != nil && typechecker.ConstParameterKind(kind.Value) {
			return
		}
		if name, isName := node.FieldByName("Name").Interface().(*ast.Identifier); isName && name != nil {
			r.parameters[name] = true
		}
	})
	(&syntaxVisitor{expr: func(slot reflect.Value) {
		switch node := slot.Interface().(type) {
		case *ast.InvocationExpression:
			if node == nil {
				return
			}
			if callee, isName := node.Function.(*ast.Identifier); isName && callee != nil {
				if typechecker.CallBuiltinName(callee.Value) {
					r.calledByName[callee] = true
				}
				if typechecker.FloatIntrinsicName(callee.Value) {
					r.stepped[callee] = true
				}
			}
			// A layout query and a reinterpreting cast are calls,
			// `size_of[T]()` and `view_as[U](v)`: the name before the
			// bracket of a call is the query's, and that bracket holds
			// a type. The same spelling without a call is an index
			// expression like any other, which one file reads as the
			// declaration's: the application of a type declared under
			// the name where a type stands (`b: size_of[u32]`), and the
			// subscript of a value (`size_of[1]`). Read as a query's,
			// each was refused in a package, and under a cast's name,
			// which the root gives up, in one file too.
			//
			// And a query is written with ONE bracket: the checker reads
			// none through two, where `size_of[u8, i64](r, 0)` calls a
			// generic function of two type parameters declared under the
			// name and `size_of[0][0](x)` an element of a value. The
			// root's own walk asks the same of its functions under a
			// query's name (shadowLayoutNamedFunctions).
			application, isApplication := node.Function.(*ast.IndexExpression)
			if !isApplication || application == nil || application.Dot {
				return
			}
			query, isName := application.Left.(*ast.Identifier)
			if !isName || query == nil || !(typechecker.LayoutQueryName(query.Value) || typechecker.ReinterpretingCastName(query.Value)) {
				return
			}
			r.queries[query] = true
			// The bracket holds a type.
			if argument, isArgument := application.Index.(*ast.Identifier); isArgument && argument != nil {
				r.queried[argument] = true
			}
		}
	}}).walk(reflect.ValueOf(file), false)
}

// meansTheLanguage reports whether an identifier of a file that is
// spelled like a declaration of declared, the reading of the package
// that declares it, means the language's where it stands, and so keeps
// its spelling. r is the reading of the file's own package, which holds
// the file's places; declared is r itself for a name of the package's
// own. It is what one file reads:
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
//     before the bracket, is the query's and the cast's beside every
//     declaration but a callable that has no body of its own, or for the
//     cast any callable, which one file renames whole
//     (builtinShadowRename);
//   - called, it is the declaration's where that is a refinement, whose
//     construction a call is, and where it is a function or a binding
//     that holds one. Beside any other type and beside a value that
//     holds no function it is the builtin's ("a binding that holds no
//     function is never called"). A builtin type without a constructor
//     (`Bool`, `never`, `any`) is not called: the name is looked up, and
//     finds the declaration. A floating-point intrinsic steps aside for
//     what the checker's scope of values holds under the name, a value
//     and the name of a record, and for nothing else
//     (docs/spec/20-types.md section 11.3.5);
//   - everywhere else it is the declaration: the name of a record
//     literal, of a variant's type and of a pattern's type, the base of
//     an application, and the name read as a value. A binder of the
//     package's own text under the name is renamed with its uses, so
//     that what it hides and what it is refused beside stay what they
//     were. A callee beside such a binder is read as any callee: where
//     the binder holds a function the checker, which knows its type,
//     gives the binder and the call one name
//     (typechecker/called_binders.go).
func (r *ownReading) meansTheLanguage(id *ast.Identifier, declared *ownReading) bool {
	name := id.Value
	// A builtin type's name is a type wherever one stands, whatever is
	// declared under it; the name of a builtin that is called is no type
	// by itself, and where a type stands it names the declaration.
	typeByItself := typechecker.BuiltinType(name)
	// A type parameter under a builtin type's name is the parameter in
	// its function, where a type stands and where the name is called:
	// its declaration keeps the spelling those keep. Under any other
	// name the parameter is renamed with its uses.
	if r.parameters[id] && typeByItself {
		return true
	}
	if r.queries[id] {
		if typechecker.LayoutQueryName(name) {
			return !declared.callables[name] || declared.bodied[name]
		}
		return !declared.callables[name]
	}
	switch {
	case declared.types[name]:
		// The bracket of a layout query holds a type: the builtin type
		// under its name, and the declaration under any other
		// (`size_of[len]()` beside a type `len`).
		if r.alone[id] || (r.queried[id] && typeByItself) {
			return true
		}
		if r.called[id] || r.calledByName[id] {
			return !declared.refinements[name] && callReadAsTheBuiltins(name)
		}
		if r.stepped[id] {
			return !declared.refinements[name] && !declared.records[name]
		}
	case declared.values[name]:
		if r.alone[id] || (r.queried[id] && typeByItself) {
			return true
		}
		if declared.callables[name] {
			return false
		}
		if r.called[id] {
			return typechecker.ConstructorTypeName(name)
		}
		if r.calledByName[id] {
			return true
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
		visitor := &syntaxVisitor{
			ident: func(id *ast.Identifier, label bool) {
				if label || queries[id] {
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
// the binder and every use of the name in that function. declared are the
// callables a package that is not the root declares at its top: a binder
// of such a spelling is left, and takes the package's internal name with
// its uses (compiler/modules.go, elaborate), so that it stands under the
// name of the package's callable and is refused as a second declaration
// of it, as one file refuses it, where both take the spelling above.
func shadowCallableBinders(root *ast.Program, declared map[string]bool) {
	if root == nil {
		return
	}
	for _, stmt := range root.Statements {
		fn, isFunction := stmt.(*ast.FunctionStatement)
		if !isFunction {
			continue
		}
		renames := map[string]string{}
		note := func(name *ast.Identifier, annotation, value ast.Expression) {
			if name != nil && holdsFunction(annotation, value) && calledLikeBuiltin(name.Value, false) && !declared[name.Value] {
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
		shadowFunctionsDeclaredInBodies(reflect.ValueOf(fn))
		if len(renames) == 0 {
			continue
		}
		visitor := &syntaxVisitor{
			ident: func(id *ast.Identifier, label bool) {
				// A name the module pass resolved is no use of a binder
				// of the function (ast.ResolvedIdentifier).
				if label || id.Origin == ast.ResolvedIdentifier {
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
func shadowFunctionsDeclaredInBodies(value reflect.Value) {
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
						if !label && id.Value == name && id.Origin != ast.ResolvedIdentifier {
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
		shadowFunctionsDeclaredInBodies(value.Elem())
	case reflect.Struct:
		if value.Type() == tokenType {
			return
		}
		for i := 0; i < value.NumField(); i++ {
			if value.Type().Field(i).IsExported() {
				shadowFunctionsDeclaredInBodies(value.Field(i))
			}
		}
	case reflect.Slice, reflect.Array:
		for i := 0; i < value.Len(); i++ {
			shadowFunctionsDeclaredInBodies(value.Index(i))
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
	reading := &ownReading{}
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
	shadowCallableBinders(root, nil)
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
	visitor := &syntaxVisitor{
		ident: func(id *ast.Identifier, label bool) {
			if label {
				return
			}
			if reading.declares(id.Value) && reading.meansTheLanguage(id, reading) {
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
