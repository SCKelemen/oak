package typechecker

import (
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/modules"
)

const (
	// Bound recursive generic function specialization so polymorphic
	// recursion (e.g. grow[T] calling grow[Wrap[T]]) fails closed with a
	// diagnostic instead of exhausting memory.
	maxFunctionInstantiationDepth = 32
	maxFunctionInstantiations     = 2048
	maxRecursiveTypeCheckDepth    = 64
)

// orderTypeDeclarations returns top-level ADTType statements sorted so that
// referenced declarations precede the declarations that reference them
// (order-independent package scope, fixing forward references to records,
// refinements, and generic templates).
//
// Declarations that name each other cannot all come first. What a
// declaration stores is declared before it, whatever the source order: a
// record field or a payload held by value has its type when the
// declaration is checked. What it only points at, behind a view, a span, a
// Buffer or in a function type, yields: the name is kept and resolved
// where the type is read (forward_records.go). With
//
//	Forest: type = struct { trees: []Tree, n: u32 }
//	Tree: type = Leaf: u8 | Fork: Forest
//
// Forest is checked first, and Tree's payload is the record Forest, with
// its view. Visiting in source order alone checked Tree first there, left
// its payload a name, and the analyses that ask what a value stores (the
// borrows it carries, for one) saw none in a Tree.
func orderTypeDeclarations(program *ast.Program) []*ast.ADTType {
	if program == nil {
		return nil
	}
	byName := make(map[string]*ast.ADTType)
	var all []*ast.ADTType
	for _, stmt := range program.Statements {
		adt, ok := stmt.(*ast.ADTType)
		if !ok || adt == nil {
			continue
		}
		all = append(all, adt)
		if adt.Name != nil {
			if _, exists := byName[adt.Name.Value]; !exists {
				byName[adt.Name.Value] = adt
			}
		}
	}
	// references are the declarations one declaration names, in the order
	// it names them, and which of them it may store: every one it names
	// outside a view, a span, a Buffer and a function type. A generic
	// application counts as storing its arguments; a parameter the
	// template does not store is told apart where sizes are checked
	// (checkRecursiveValueTypes), and counting it here only keeps the
	// source order for it.
	type references struct {
		names  []string
		stored map[string]bool
	}
	known := make(map[*ast.ADTType]references, len(all))
	depsOf := func(adt *ast.ADTType) references {
		if found, ok := known[adt]; ok {
			return found
		}
		params := make(map[string]bool, len(adt.TypeParams))
		for _, tp := range adt.TypeParams {
			if tp != nil && tp.Name != nil {
				params[tp.Name.Value] = true
			}
		}
		refs := references{stored: make(map[string]bool)}
		seen := make(map[string]bool)
		var walk func(expr ast.Expression, stored bool)
		walk = func(expr ast.Expression, stored bool) {
			if expr == nil {
				return
			}
			switch e := expr.(type) {
			case *ast.Identifier:
				if params[e.Value] {
					return
				}
				// A declaration of the root under a builtin type's name
				// stands under an internal spelling (ast.GivenUpName), and
				// so does the declaration that a builtin's name written
				// inside it is followed to.
				name, under := e.Value, adt.Name != nil && builtinTypeNames[adt.Name.Value]
				if adt.Name != nil && builtinTypeNames[name] && gaveUpABuiltinTypesName(adt.Name.Value) {
					name, under = ast.GivenUpName(name), true
				}
				if byName[name] == nil || (adt.Name != nil && name == adt.Name.Value) {
					return
				}
				// A name the resolver reads as a builtin type is that type
				// where a type is written, whatever the program declares
				// under it (section 11.0c of docs/spec/20-types.md): it
				// names no declaration to check first. As in the search
				// for a cycle (findByValueCycle), the rule is applied where
				// the name is written in a declaration under a name of its
				// own.
				if builtinTypeNames[e.Value] && adt.Name != nil && !under {
					return
				}
				if !seen[name] {
					seen[name] = true
					refs.names = append(refs.names, name)
				}
				if stored {
					refs.stored[name] = true
				}
			case *ast.RecordLiteral:
				for _, f := range e.FieldOrder {
					walk(f.Value, stored)
				}
			case *ast.InfixExpression:
				walk(e.Left, stored)
				walk(e.Right, stored)
			case *ast.PrefixExpression:
				walk(e.Right, stored)
			case *ast.IndexExpression:
				if e.Dot {
					return
				}
				// []T and [*]T point at their elements, and so do the
				// applications View, Span, Buffer and Ptr.
				pointsAt := isIndirectTypeSyntax(e)
				if head, _, isApplication := lenientFlattenApplication(e); isApplication && isIndirectGenericName(head) {
					pointsAt = true
				}
				walk(e.Left, stored && !pointsAt)
				walk(e.Index, stored && !pointsAt)
			case *ast.FunctionTypeExpression:
				for _, p := range e.Parameters {
					walk(p, false)
				}
				walk(e.Return, false)
			}
		}
		for _, v := range adt.Variants {
			if v == nil || isUnitSingletonVariant(adt, v) {
				continue
			}
			walk(v.Literal, true)
			walk(v.Payload, true)
		}
		known[adt] = refs
		return refs
	}

	visited := make(map[*ast.ADTType]bool, len(all))
	visiting := make(map[*ast.ADTType]bool, len(all))
	ordered := make([]*ast.ADTType, 0, len(all))
	// storesVisited reports a declaration that stores, itself or through
	// what it stores, a declaration that is being visited: it has to come
	// after that one.
	var storesVisited func(adt *ast.ADTType, seen map[*ast.ADTType]bool) bool
	storesVisited = func(adt *ast.ADTType, seen map[*ast.ADTType]bool) bool {
		if visiting[adt] {
			return true
		}
		if seen[adt] || visited[adt] {
			return false
		}
		seen[adt] = true
		refs := depsOf(adt)
		for _, dep := range refs.names {
			if target := byName[dep]; target != nil && refs.stored[dep] && storesVisited(target, seen) {
				return true
			}
		}
		return false
	}
	var visit func(adt *ast.ADTType)
	visit = func(adt *ast.ADTType) {
		if visited[adt] || visiting[adt] {
			return
		}
		visiting[adt] = true
		refs := depsOf(adt)
		for _, dep := range refs.names {
			target := byName[dep]
			if target == nil {
				continue
			}
			// A declaration that is only pointed at need not come first,
			// and must not when it stores one on the way here.
			if !refs.stored[dep] && storesVisited(target, map[*ast.ADTType]bool{}) {
				continue
			}
			visit(target)
		}
		delete(visiting, adt)
		visited[adt] = true
		ordered = append(ordered, adt)
	}
	for _, adt := range all {
		visit(adt)
	}
	return ordered
}

// zeroContainsNever reports whether a zero-initialized binding of typ would
// fabricate a value of the uninhabited type never.
func (tc *TypeChecker) zeroContainsNever(typ Type) bool {
	return tc.zeroContainsNeverSeen(typ, map[Type]bool{})
}

func (tc *TypeChecker) zeroContainsNeverSeen(typ Type, seen map[Type]bool) bool {
	if typ == nil || seen[typ] {
		return false
	}
	switch t := typ.(type) {
	case *NeverType:
		return true
	case *ArrayType:
		if t.IsSlice || t.IsSpan || t.Length == 0 {
			return false
		}
		return tc.zeroContainsNeverSeen(t.ElementType, seen)
	case *RecordType:
		seen[t] = true
		for _, field := range t.Fields {
			if tc.zeroContainsNeverSeen(field, seen) {
				return true
			}
		}
	}
	return false
}

// checkRecursiveValueTypes rejects by-value recursive type declarations whose
// storage size is infinite: self- or mutually-recursive records, non-empty
// fixed arrays of a recursive type, recursive sum payloads, generic-mediated
// value cycles (e.g. Chain containing Option[Chain]), and type alias cycles.
// Indirect references (views, spans, pointers, buffers, function types) and
// phantom generic parameters (e.g. Idx[Node] where T is not stored by value)
// remain finite and are admitted.
func (tc *TypeChecker) checkRecursiveValueTypes(program *ast.Program) {
	if program == nil {
		return
	}
	decls := make(map[string]*ast.ADTType)
	order := make([]*ast.ADTType, 0)
	for _, stmt := range program.Statements {
		adt, ok := stmt.(*ast.ADTType)
		if !ok || adt == nil || adt.Name == nil {
			continue
		}
		if _, exists := decls[adt.Name.Value]; !exists {
			decls[adt.Name.Value] = adt
			order = append(order, adt)
		}
	}
	if len(decls) == 0 {
		return
	}
	// The value-type judgment reads the same declarations (value_types.go).
	tc.noteTypeDeclarations(decls)
	// Precompute which type parameters of each generic ADT are actually stored
	// by value, so phantom parameters (Idx[Node] storing only raw: u32) do not
	// create false containment edges.
	//
	// The answer is asked of an argument's place. A constructor result that
	// names a parameter at another place than its own gives the payload the
	// argument of that place (docs/spec/30-adts-patterns.md section 9.4), so
	// a parameter stored in such a payload makes the argument there stored,
	// as the layout reads it (VariantArgumentPlaces). The argument at the
	// parameter's own place stays stored: an instance that excludes the
	// variant lays its payload out in the declaration's order. Paired by
	// position alone, `Node: type = struct { next: One[u32, Node] }` with
	// `Swap: A => One[B, A]` was no cycle, and the zero value of a Node,
	// which holds a Node, never ended.
	valueParams := make(map[string][]bool, len(decls))
	var computeValueParams func(name string, visiting map[string]bool) []bool
	computeValueParams = func(name string, visiting map[string]bool) []bool {
		if cached, ok := valueParams[name]; ok {
			return cached
		}
		decl := decls[name]
		if decl == nil || len(decl.TypeParams) == 0 {
			return nil
		}
		used := make([]bool, len(decl.TypeParams))
		if visiting[name] {
			return used
		}
		visiting[name] = true
		defer delete(visiting, name)
		paramIdx := make(map[string]int, len(decl.TypeParams))
		for i, tp := range decl.TypeParams {
			if tp != nil && tp.Name != nil && !isConstParameter(tp) {
				paramIdx[tp.Name.Value] = i
			}
		}
		// places are the places the variant being walked takes its
		// parameters' arguments from, nil for the declaration's order.
		var places []int
		var walk func(expr ast.Expression)
		walk = func(expr ast.Expression) {
			if expr == nil {
				return
			}
			switch e := expr.(type) {
			case *ast.Identifier:
				if idx, ok := paramIdx[e.Value]; ok {
					used[idx] = true
					if places != nil {
						used[places[idx]] = true
					}
				}
			case *ast.RecordLiteral:
				for _, f := range e.FieldOrder {
					walk(f.Value)
				}
			case *ast.InfixExpression:
				if e.Operator == "&" {
					walk(e.Left)
					walk(e.Right)
				}
			case *ast.IndexExpression:
				if e.Dot || isIndirectTypeSyntax(e) {
					return
				}
				if fixedElem, isFixed := fixedArrayElementSyntax(e, decls); isFixed {
					walk(fixedElem)
					return
				}
				if head, args, ok := lenientFlattenApplication(e); ok && len(args) > 0 {
					if isIndirectGenericName(head) {
						return
					}
					if head == "Atomic" {
						walk(args[0])
						return
					}
					if target := decls[head]; target != nil && len(target.TypeParams) == len(args) {
						targetUsed := computeValueParams(head, visiting)
						for i, arg := range args {
							if i < len(targetUsed) && targetUsed[i] {
								walk(arg)
							}
						}
					}
				}
			}
		}
		for _, v := range decl.Variants {
			if v == nil {
				continue
			}
			places = VariantArgumentPlaces(decl, v)
			walk(v.Literal)
			walk(v.Payload)
			places = nil
		}
		valueParams[name] = used
		return used
	}
	for _, adt := range order {
		if len(adt.TypeParams) > 0 {
			computeValueParams(adt.Name.Value, map[string]bool{})
		}
	}

	reported := make(map[string]bool)
	for _, adt := range order {
		name := adt.Name.Value
		if reported[name] {
			continue
		}
		if cycle := findByValueCycle(name, decls, valueParams, tc.builtinNameInside); len(cycle) > 0 {
			tc.addCodedError(adt, CodeRecursiveValueType, "recursive value type %s has infinite size (%s); use a view, span, or index handle for indirection", name, strings.Join(cycle, " -> "))
			reported[name] = true
		}
	}
}

func isIndirectGenericName(name string) bool {
	switch name {
	case "View", "Span", "Buffer", "Ptr", "Str":
		return true
	}
	return false
}

// isUnitSingletonVariant recognizes Oak's singleton unit enum spelling
// (`Overflow: type = Overflow`), which the parser records as a single variant
// whose name and payload identifier both equal the declared type name.
func isUnitSingletonVariant(decl *ast.ADTType, v *ast.ADTVariant) bool {
	if decl == nil || v == nil || decl.Refinement != nil || len(decl.Variants) != 1 || v.Literal != nil || v.Name == nil || decl.Name == nil {
		return false
	}
	if !VariantNamesDeclaration(v, decl.Name.Value) {
		return false
	}
	id, ok := v.Payload.(*ast.Identifier)
	// The payload names the declaration as the program wrote it. A
	// declaration of the root under a builtin type's name stands under an
	// internal spelling (ast.GivenUpName), and its payload, written where
	// a type stands, keeps the builtin's: `u8: type = u8` is the spelling
	// it was, and is refused where it was, for the lanes that lay a type
	// out and in their words.
	return ok && (id.Value == decl.Name.Value || id.Value == WrittenTypeName(decl.Name.Value))
}

// VariantNamesDeclaration reports whether a variant stands under the name
// of its declaration: the one variant of a type that is another type
// (`Ow: type = u16`), of a declaration that names itself, of a record and
// of a record composition. declared is the declaration's name as a stage
// reads it: the written name in the root, the internal name in any other
// package, and the spelling a declaration of the root takes under a name
// the language means, where the variant of a type that is another type
// keeps the written name as its label, as every variant does
// (docs/spec/83-modules.md section 7; compiler/own_variant.go). Every
// stage that tells such a declaration by its variant's name asks here: a
// comparison of the two names alone takes the declaration for a sum type
// in every package but the root (requests note, D88).
func VariantNamesDeclaration(variant *ast.ADTVariant, declared string) bool {
	if variant == nil || variant.Name == nil {
		return false
	}
	if variant.Name.Value == declared {
		return true
	}
	// So does the variant of a type of the root that gave its name up
	// (ast.GivenUpName, compiler/builtin_shadow.go).
	if written, givenUp := ast.GivenUp(declared); givenUp {
		return written == variant.Name.Value
	}
	_, written, internal := modules.Demangle(declared)
	return internal && written == variant.Name.Value
}

// DeclaredAsItself reports whether decl is the spelling `X: type = X`: the
// one declaration that names itself by value and that the check above lets
// through (isUnitSingletonVariant). The checker's verdict on it is the
// same for every command; the compilation asks for the lanes that lay a
// type out, which have no layout for it (compiler/self_named_types.go,
// docs/spec/90-backend.md section 5).
func DeclaredAsItself(decl *ast.ADTType) bool {
	return decl != nil && len(decl.Variants) == 1 && isUnitSingletonVariant(decl, decl.Variants[0])
}

func isIndirectTypeSyntax(e *ast.IndexExpression) bool {
	if e.Left == nil {
		return true // legacy []T
	}
	if ident, ok := e.Index.(*ast.Identifier); ok && (ident.Value == "" || ident.Value == "*") {
		return true // []T or [*]T
	}
	return false
}

// fixedArrayElementSyntax recognizes [N]T with N > 0 (or symbolic const length
// when not a declared generic ADT application). [0]T has zero size and creates
// no infinite-size cycle.
func fixedArrayElementSyntax(e *ast.IndexExpression, decls map[string]*ast.ADTType) (ast.Expression, bool) {
	if intLit, ok := e.Index.(*ast.IntegerLiteral); ok {
		if intLit.Value > 0 {
			return e.Left, true
		}
		return nil, true // [0]T: finite zero-sized array
	}
	if head, _, ok := lenientFlattenApplication(e); ok {
		if decls[head] != nil || isIndirectGenericName(head) || head == "Atomic" {
			return nil, false
		}
	}
	if isArrayTypeSyntax(e) {
		return e.Left, true
	}
	return nil, false
}

// builtinNameInside is the declaration that the search for a type which
// holds itself follows a builtin type's name to, where the name is
// written inside the declaration within; it reports false where the name
// holds no declaration there (findByValueCycle).
//
// Inside a declaration under a name of its own a builtin's name is the
// builtin. Inside a declaration under a builtin's name the search follows
// the name to the declaration in scope under that spelling, as it did
// before section 11.0c of docs/spec/20-types.md was true of it: in one
// file, and in the root package, that is the declaration of the spelling.
// In a package that is not the root a declaration stands under an
// internal name, and the scope is the package's: its own declaration of
// the spelling, or the one it imports under it (SetPackageRenames). So
// `pub u8: type = u8 where value > 5` is refused in a package as it is
// in one file, and so are two declarations of a package under each
// other's builtin names (requests note, D85).
func (tc *TypeChecker) builtinNameInside(within, written string) (string, bool) {
	if builtinTypeNames[within] {
		return written, true
	}
	// The root's declaration under a builtin type's name stands under an
	// internal spelling, and so does its declaration of the spelling
	// written (ast.GivenUpName, compiler/builtin_shadow.go): the search
	// is what it was in one file.
	if gaveUpABuiltinTypesName(within) {
		return ast.GivenUpName(written), true
	}
	if path, name, mangled := modules.Demangle(within); mangled && builtinTypeNames[name] {
		if internal, bound := tc.packageRenames[path][written]; bound {
			return internal, true
		}
	}
	return "", false
}

// gaveUpABuiltinTypesName reports the internal name of a declaration of
// the root under a builtin type's name (ast.GivenUpName).
func gaveUpABuiltinTypesName(internal string) bool {
	name, givenUp := ast.GivenUp(internal)
	return givenUp && builtinTypeNames[name]
}

func findByValueCycle(start string, decls map[string]*ast.ADTType, valueParams map[string][]bool, builtinNameInside func(within, written string) (string, bool)) []string {
	var dfs func(cur string, path []string, active map[string]bool, depth int) []string
	var walkExpr func(expr ast.Expression, params map[string]bool, path []string, active map[string]bool, depth int) []string
	// walking is the declarations whose definitions are being read, the
	// innermost last: the declaration a name under the search is written in.
	var walking []string

	walkExpr = func(expr ast.Expression, params map[string]bool, path []string, active map[string]bool, depth int) []string {
		if expr == nil || depth > maxRecursiveTypeCheckDepth {
			return nil
		}
		switch e := expr.(type) {
		case *ast.Identifier:
			if params[e.Value] {
				return nil
			}
			// A name the resolver reads as a builtin type holds no
			// declaration, whatever the program declares under it
			// (section 11.0c of docs/spec/20-types.md): a field annotated
			// `u32` is four bytes beside a sum type named `u32`. Followed
			// to the declaration, `Rec: type = struct { n: u32 }` beside
			// `u32: type = First | Second: Rec` was refused as a type that
			// holds itself (OAK-T0902) where the same program with the sum
			// type under another name is accepted.
			//
			// The rule is applied where the name is written in a
			// declaration under a name of its own. Inside a declaration
			// under a builtin's name the search is what it was, so a
			// declaration that writes its own builtin name (`u8: type = u8
			// where value > 5`) and a cycle among declarations under
			// builtin names (`u8` over `u16` beside `u16` over `u8`) stay
			// refused: accepted, each builds, and the default mode of
			// `oak prove` does not end on it (road map decision Q74).
			//
			// In a package that is not the root the declaration stands
			// under an internal name and the name it writes is followed
			// in the package's scope (builtinNameInside).
			name := e.Value
			if builtinTypeNames[name] && len(walking) > 0 {
				followed, held := builtinNameInside(walking[len(walking)-1], name)
				if !held {
					return nil
				}
				name = followed
			}
			if name == start {
				return append(append([]string(nil), path...), start)
			}
			if _, isDecl := decls[name]; isDecl && !active[name] {
				return dfs(name, path, active, depth+1)
			}
		case *ast.RecordLiteral:
			for _, f := range e.FieldOrder {
				if cycle := walkExpr(f.Value, params, path, active, depth); len(cycle) > 0 {
					return cycle
				}
			}
		case *ast.InfixExpression:
			if e.Operator == "&" {
				if cycle := walkExpr(e.Left, params, path, active, depth); len(cycle) > 0 {
					return cycle
				}
				return walkExpr(e.Right, params, path, active, depth)
			}
		case *ast.IndexExpression:
			if e.Dot || isIndirectTypeSyntax(e) {
				return nil
			}
			if fixedElem, isFixed := fixedArrayElementSyntax(e, decls); isFixed {
				return walkExpr(fixedElem, params, path, active, depth)
			}
			if head, args, ok := lenientFlattenApplication(e); ok && len(args) > 0 {
				if isIndirectGenericName(head) {
					return nil
				}
				if head == "Atomic" {
					return walkExpr(args[0], params, path, active, depth)
				}
				if head == start {
					return append(append([]string(nil), path...), start)
				}
				if target := decls[head]; target != nil && len(target.TypeParams) == len(args) {
					// Check any non-parameterized by-value cycle through head itself,
					// and check every argument that head stores by value.
					used := valueParams[head]
					for i, arg := range args {
						if i < len(used) && used[i] {
							if cycle := walkExpr(arg, params, append(path, head), active, depth+1); len(cycle) > 0 {
								return cycle
							}
						}
					}
					if !active[head] {
						return dfs(head, path, active, depth+1)
					}
				}
			}
		}
		return nil
	}

	dfs = func(cur string, path []string, active map[string]bool, depth int) []string {
		decl := decls[cur]
		if decl == nil || depth > maxRecursiveTypeCheckDepth {
			return nil
		}
		active[cur] = true
		defer delete(active, cur)
		walking = append(walking, cur)
		defer func() { walking = walking[:len(walking)-1] }()
		nextPath := append(path, cur)
		params := make(map[string]bool, len(decl.TypeParams))
		for _, tp := range decl.TypeParams {
			if tp != nil && tp.Name != nil {
				params[tp.Name.Value] = true
			}
		}
		for _, v := range decl.Variants {
			if v == nil || isUnitSingletonVariant(decl, v) {
				continue
			}
			if cycle := walkExpr(v.Literal, params, nextPath, active, depth); len(cycle) > 0 {
				return cycle
			}
			if cycle := walkExpr(v.Payload, params, nextPath, active, depth); len(cycle) > 0 {
				return cycle
			}
		}
		return nil
	}

	return dfs(start, nil, map[string]bool{}, 0)
}
