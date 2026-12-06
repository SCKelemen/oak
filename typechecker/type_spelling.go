package typechecker

// Type spellings in diagnostics (docs/spec/15-diagnostics.md §4).
//
// A message that names two types says that they differ, so it must not
// spell them alike. Two different types can share a spelling: an instance
// of a generic record is spelled by its symbol (Box[u8] is Box_u8), and so
// is a type position that writes Box_u8 where nothing declares that name;
// two type parameters of different declarations are both T; an open and a
// closed record shape list the same fields. Whenever one diagnostic names
// types that are different and spelled alike, each is qualified by what
// tells it apart. "Different" is the closed identity judgment
// (latticeAtomIdentical), never a comparison of spellings.

import (
	"fmt"
	"slices"
	"strings"

	"github.com/SCKelemen/oak/ast"
)

// distinctSpellings prepares the format arguments of one diagnostic: every
// type that shares its spelling with a different type among them is
// replaced by its qualified spelling. Other arguments, and the arguments
// of a diagnostic with no such pair, are returned as they are.
func (tc *TypeChecker) distinctSpellings(args []interface{}) []interface{} {
	// Two declared records that one message tells apart are named by
	// their declarations (value_types.go).
	args = declaredRecordSpellings(args)
	var types []Type
	var positions []int
	for i, arg := range args {
		if typ, isType := arg.(Type); isType {
			types = append(types, typ)
			positions = append(positions, i)
		}
	}
	if len(types) < 2 {
		return args
	}
	spellings, qualified := tc.spellTypes(types)
	if !qualified {
		return args
	}
	out := slices.Clone(args)
	for k, position := range positions {
		out[position] = spellings[k]
	}
	return out
}

// spellPair spells two types that one message names, for a diagnostic
// whose text is formatted before it is added.
func (tc *TypeChecker) spellPair(first, second Type) (string, string) {
	spellings, _ := tc.spellTypes([]Type{first, second})
	return spellings[0], spellings[1]
}

// spellTypes returns the spelling of each type as one diagnostic prints
// it, and whether any was qualified. Types that are identical keep one
// spelling; different types never share one.
func (tc *TypeChecker) spellTypes(types []Type) ([]string, bool) {
	spellings := make([]string, len(types))
	for i, typ := range types {
		// As the program spells it: a type the root declares under a
		// builtin's name stands under an internal spelling
		// (ast.GivenUpName), and is one of the two types a diagnostic
		// then prints alike.
		spellings[i] = ast.SourceSpelling(fmt.Sprint(typ))
	}
	qualified := false
	done := make([]bool, len(types))
	for i := range types {
		if done[i] {
			continue
		}
		// The types spelled like types[i], split into the different types
		// among them, in order of appearance.
		plain := spellings[i]
		var classes [][]int
		for j := i; j < len(types); j++ {
			if done[j] || spellings[j] != plain {
				continue
			}
			done[j] = true
			placed := false
			for c, members := range classes {
				if latticeAtomIdentical(types[members[0]], types[j]) {
					classes[c] = append(members, j)
					placed = true
					break
				}
			}
			if !placed {
				classes = append(classes, []int{j})
			}
		}
		if len(classes) < 2 {
			continue
		}
		qualified = true
		texts := make([]string, len(classes))
		distinct := true
		for c, members := range classes {
			texts[c] = plain
			if origin := tc.spellingOrigin(types[members[0]], plain); origin != "" {
				texts[c] = plain + " (" + origin + ")"
			}
			distinct = distinct && !slices.Contains(texts[:c], texts[c])
		}
		for c, members := range classes {
			if !distinct {
				// Nothing nameable tells them apart (two type parameters
				// called T): say that they are different types.
				texts[c] = fmt.Sprintf("%s (type %d of the %d spelled this way)", plain, c+1, len(classes))
			}
			for _, member := range members {
				spellings[member] = texts[c]
			}
		}
	}
	return spellings, qualified
}

// spellingOrigin says where the names inside a type come from, for the
// names whose origin is not their spelling: an instance of a generic
// record, and a name that no declaration introduces. whole is the type's
// plain spelling; a note about the whole type does not repeat it.
func (tc *TypeChecker) spellingOrigin(root Type, whole string) string {
	var notes []string
	note := func(name, origin string) {
		if name != whole {
			origin = name + " is " + origin
		}
		if !slices.Contains(notes, origin) {
			notes = append(notes, origin)
		}
	}
	var visit func(typ Type)
	visitAll := func(types []Type) {
		for _, typ := range types {
			visit(typ)
		}
	}
	visit = func(typ Type) {
		switch t := typ.(type) {
		case *RecordType:
			if t == nil {
				return
			}
			if t.Struct && t.Name != "" {
				if instance, isInstance := tc.recordInstantiationArgs[t.Name]; isInstance {
					note(t.Name, "the instance "+tc.instanceSpelling(instance))
				}
				return
			}
			for _, field := range t.orderedFieldNames() {
				visit(t.Fields[field])
			}
		case *ADTType:
			if t != nil && tc.adtTypes[t.Name] == nil {
				note(t.Name, "a type name with no declaration")
			}
		case *ArrayType:
			if t != nil {
				visit(t.ElementType)
			}
		case *FunctionType:
			if t != nil {
				visitAll(t.Parameters)
				visit(t.ReturnType)
			}
		case *GenericType:
			if t != nil {
				visitAll(t.TypeArgs)
			}
		case *NarrowedADTVariantType:
			if t != nil {
				visitAll(t.TypeArgs)
			}
		case *UnionType:
			if t != nil {
				visitAll(t.Types)
			}
		case *IntersectionType:
			if t != nil {
				visitAll(t.Types)
			}
		case *BufferType:
			if t != nil {
				visit(t.Element)
			}
		case *AtomicType:
			if t != nil {
				visit(t.Element)
			}
		case *CFnType:
			if t != nil {
				visitAll(t.Parameters)
				visit(t.ReturnType)
			}
		}
	}
	visit(root)
	return strings.Join(notes, "; ")
}

// instanceSpelling is the source spelling of a record instance: the
// template applied to its arguments (docs/spec/20-types.md §11.2), with
// each argument spelled as the source writes it (SourceSpelling).
func (tc *TypeChecker) instanceSpelling(instance RecordInstantiation) string {
	args := make([]string, len(instance.Args))
	for i, arg := range instance.Args {
		args[i] = tc.SourceSpelling(arg)
	}
	return instance.Template + "[" + strings.Join(args, ", ") + "]"
}

// SourceSpelling spells a type as the source writes it, for a diagnostic
// that names one type (docs/spec/15-diagnostics.md §4): an instance of a
// generic record or sum type is the application of its template, Box[u8],
// where the type itself prints the symbol of its specialization, Box_u8.
// The arguments of an application are spelled the same way, and so is the
// element of an array, a view, a span, an atomic cell and a buffer. Any
// other type is spelled as it prints.
//
// The checker's record of its instances decides what is an instance, never
// the text of a name: Box_u8 can also be a type the program declares.
func (tc *TypeChecker) SourceSpelling(typ Type) string {
	return ast.SourceSpelling(tc.sourceSpelling(typ))
}

// sourceSpelling is SourceSpelling before the names of the compiler's own
// are written as the program wrote them.
func (tc *TypeChecker) sourceSpelling(typ Type) string {
	switch t := typ.(type) {
	case *RecordType:
		if t != nil && t.Name != "" {
			// An instance is its application whatever it prints as; any
			// other record prints its name only when it is a nominal one.
			if spelling := tc.sourceSpellingOfName(t.Name); spelling != t.Name || t.Struct {
				return spelling
			}
		}
	case *ADTType:
		if t != nil {
			return tc.sourceSpellingOfName(t.Name)
		}
	case *PrimitiveType:
		if t != nil && t.Refinement != "" {
			return tc.sourceSpellingOfName(t.Refinement)
		}
	case *GenericType:
		if t != nil && len(t.TypeArgs) != 0 {
			args := make([]string, len(t.TypeArgs))
			for i, arg := range t.TypeArgs {
				args[i] = tc.SourceSpelling(arg)
			}
			return t.Name + "[" + strings.Join(args, ", ") + "]"
		}
	case *ArrayType:
		if t != nil && t.ElementType != nil {
			// Everything before the element is the array's own: its
			// length, its marker, its alignment fact.
			return strings.TrimSuffix(t.String(), t.ElementType.String()) + tc.SourceSpelling(t.ElementType)
		}
	case *AtomicType:
		if t != nil && t.Element != nil {
			return "Atomic[" + tc.SourceSpelling(t.Element) + "]"
		}
	case *BufferType:
		if t != nil && t.Element != nil {
			opening := "Buffer[" + t.Element.String()
			return "Buffer[" + tc.SourceSpelling(t.Element) + strings.TrimPrefix(t.String(), opening)
		}
	}
	return fmt.Sprint(typ)
}

// SourceSpellingOfName spells a type that is known by its name in the
// checked program, as a backend knows a record or a tagged union: the
// symbol the checker chose for an instance is the application the source
// writes (Opt_u8 is Opt[u8], and Opt_Box_u8 is Opt[Box[u8]]), and any other
// name is itself. A specialization of a generic function is spelled the
// same way, f[u64].
func (tc *TypeChecker) SourceSpellingOfName(name string) string {
	return ast.SourceSpelling(tc.sourceSpellingOfName(name))
}

// sourceSpellingOfName is SourceSpellingOfName with a declaration the
// compiler holds under a spelling of its own named by that spelling: the
// checker asks it whether a name is an instance's, by whether its
// spelling is another than the name. What leaves the checker, for a
// message, a report or the language server, is said as the program wrote
// it (ast.SourceSpelling): a type the root declares under a name the
// language means was `0own_len` in a hover.
func (tc *TypeChecker) sourceSpellingOfName(name string) string {
	if instance, isInstance := tc.recordInstantiationArgs[name]; isInstance {
		return tc.instanceSpelling(instance)
	}
	if instance, isInstance := tc.specializationNames[name]; isInstance && len(instance.Args) != 0 {
		// The arguments are names too: a primitive, a declared type, a
		// constant, or the symbol of another instance.
		args := make([]string, len(instance.Args))
		for i, arg := range instance.Args {
			args[i] = tc.sourceSpellingOfName(arg)
		}
		return instance.ADT + "[" + strings.Join(args, ", ") + "]"
	}
	return name
}

// SourceSpellingOfTypeExpression spells a type expression of the checked
// program the same way, for a stage that reads the declarations: there the
// field of an instance is typed by the symbol of another (the payload of
// Opt[Box[u8]] is Box_u8), with an array, a view or a span written around
// it. A name is spelled by SourceSpellingOfName, an application by the
// instance the checker recorded for it, and the element of an array, a
// view or a span and the arguments of any other application by this
// function. Everything else is printed as the expression prints.
func (tc *TypeChecker) SourceSpellingOfTypeExpression(expr ast.Expression) string {
	switch node := expr.(type) {
	case nil:
		return ""
	case *ast.Identifier:
		if node == nil {
			return ""
		}
		return tc.sourceSpellingOfName(node.Value)
	case *ast.IndexExpression:
		if node == nil {
			return ""
		}
		if node.Dot || node.Left == nil || node.Index == nil {
			break
		}
		if node.TypeForm == ast.IndexArrayType {
			// [N]T, []T and [*]T. Everything before the element is the
			// array's own: its length, its marker, its alignment fact.
			return strings.TrimSuffix(node.String(), node.Left.String()) + tc.SourceSpellingOfTypeExpression(node.Left)
		}
		if symbol, isInstance := tc.ADTApplicationName(node); isInstance {
			return tc.sourceSpellingOfName(symbol)
		}
		if symbol, isRefinement := tc.RefinementApplicationName(node); isRefinement {
			return tc.sourceSpellingOfName(symbol)
		}
		if node.TypeForm == ast.IndexGenericType {
			if name, args, isApplication := lenientFlattenApplication(node); isApplication {
				spelled := make([]string, len(args))
				for i, arg := range args {
					spelled[i] = tc.SourceSpellingOfTypeExpression(arg)
				}
				return name + "[" + strings.Join(spelled, ", ") + "]"
			}
		}
	}
	return expr.String()
}

// InstanceSymbols lists every symbol the checker chose for an instance of a
// generic declaration, with the application the source writes for it. A
// diagnostic prints the application (docs/spec/15-diagnostics.md §4).
func (tc *TypeChecker) InstanceSymbols() map[string]string {
	symbols := make(map[string]string, len(tc.recordInstantiationArgs)+len(tc.specializationNames))
	for symbol := range tc.recordInstantiationArgs {
		symbols[symbol] = tc.sourceSpellingOfName(symbol)
	}
	for symbol, instance := range tc.specializationNames {
		if len(instance.Args) != 0 {
			symbols[symbol] = tc.sourceSpellingOfName(symbol)
		}
	}
	return symbols
}
