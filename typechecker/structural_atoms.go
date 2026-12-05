package typechecker

// Type arguments that have no name of their own (docs/spec/20-types.md
// section 11.2, docs/spec/30-adts-patterns.md section 1a).
//
// A template and its ordered arguments identify an instance, and the
// registry of specializations compares the arguments as atoms: the name of
// a primitive, of a declared type or of another instance, and the digits of
// a constant (typeAtom). An owned array, a view, a span and a function type
// have no name. The atom of each is its spelling over the atoms of its
// components:
//
//	[4]u8            an owned array
//	[]u8, [*]u8      a view, a span
//	(u8,u16)->u32    a function type; ()->() takes nothing and returns unit
//
// No declaration can be spelled that way, so the instance at [4]u8 is never
// the instance at a type the program declares as arr_u8_4, whatever their
// symbols look like. An instance at one of these had no atom and so no
// symbol: the C backend had nothing to emit for `o: Opt[[4]u8]` and wrote
// `void o`, and a generic record refused the argument.
//
// An atom is read back in two ways. A backend reads it as type syntax
// (StructuralAtomSyntax), which is what it substitutes into the template's
// payloads and fields. The customary symbol reads it as an identifier
// fragment (Instantiation.MangledName): arr_u8_4, view_u8, span_u8,
// fn_u8_u16_to_u32. The fragment is not injective, and it need not be: two
// instances that share a customary symbol are told apart by their atoms,
// and the second takes the escaped symbol (Instantiation.ChooseName).
//
// The alignment fact of a view or a span (docs/spec/50-borrowing.md section
// 2a) is not part of its atom. The fact says nothing about representation,
// so Opt[[align 64]f32] and Opt[[]f32] are one instance with one symbol
// and one struct. The checker still tells the two sums apart: neither is
// assignable to the other (languageAdmitsFlow), and a use whose argument
// carries a fact reads its payload from the declaration under that
// argument, as every use did before the instance had a symbol
// (instancePayload), so it keeps the fact. What the instance itself keeps
// is built from a spelling with no fact (spellArgument): the payload the
// backends lay out, and the fields of a record instance, which is one
// nominal record for both applications and claims no alignment. The effect
// row of a function type is syntax the checked type does not hold, and is
// in neither.

import (
	"strconv"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/token"
)

// typeArgumentAtom is the atom of one argument of a generic type: the atom
// of a named type (argumentAtom), or the spelling above for a type that has
// no name. register is argumentAtom's: an instance met inside the argument
// is recorded with the instance that names it.
func (tc *TypeChecker) typeArgumentAtom(arg Type, register bool) (string, bool) {
	switch t := arg.(type) {
	case *ArrayType:
		if t == nil || t.ElementType == nil {
			return "", false
		}
		element, ok := tc.typeArgumentAtom(t.ElementType, register)
		if !ok {
			return "", false
		}
		switch {
		case t.IsSpan:
			return "[*]" + element, true
		case t.IsSlice:
			return "[]" + element, true
		case t.Length >= 0:
			return "[" + strconv.FormatInt(t.Length, 10) + "]" + element, true
		}
		return "", false
	case *FunctionType:
		// A variadic function type has no syntax (the trailing view is how
		// a body sees it), so it has no spelling to be read back as.
		if t == nil || t.Variadic || t.ReturnType == nil {
			return "", false
		}
		var atom strings.Builder
		atom.WriteByte('(')
		for i, parameter := range t.Parameters {
			if i > 0 {
				atom.WriteByte(',')
			}
			spelled, ok := tc.typeArgumentAtom(parameter, register)
			if !ok {
				return "", false
			}
			atom.WriteString(spelled)
		}
		atom.WriteString(")->")
		switch t.ReturnType.(type) {
		case *UnitType:
			atom.WriteString("()")
		case *NeverType:
			atom.WriteString("never")
		default:
			result, ok := tc.typeArgumentAtom(t.ReturnType, register)
			if !ok {
				return "", false
			}
			atom.WriteString(result)
		}
		return atom.String(), true
	}
	return tc.argumentAtom(arg, register)
}

// applicationArgumentAtom is typeArgumentAtom for an argument as type
// syntax writes it, which is how a backend names the instance of an
// annotation (ADTApplicationName). It records nothing.
func (tc *TypeChecker) applicationArgumentAtom(arg ast.Expression) (string, bool) {
	switch node := arg.(type) {
	case *ast.Identifier:
		if node.Value == "" || node.Value == "*" {
			return "", false // the marker of a view or a span, not a type
		}
		return normalizePrimitiveName(node.Value), true
	case *ast.IndexExpression:
		if node.Dot || node.Index == nil {
			return "", false
		}
		if atom, ok := tc.RefinementApplicationName(node); ok {
			return atom, true
		}
		// An application before an array, as the resolver reads the shape
		// they share: Ring[u8, 4] is Ring at two arguments where Ring
		// declares two, and an array of four Ring[u8] where it declares one
		// (parseTypeExpression).
		if atom, ok := tc.ADTApplicationName(node); ok {
			return atom, true
		}
		var prefix string
		switch index := node.Index.(type) {
		case *ast.IntegerLiteral:
			if index.Value < 0 {
				return "", false
			}
			prefix = "[" + strconv.FormatInt(index.Value, 10) + "]"
		case *ast.Identifier:
			switch index.Value {
			case "":
				prefix = "[]"
			case "*":
				prefix = "[*]"
			default:
				return "", false
			}
		default:
			return "", false
		}
		element, ok := tc.applicationArgumentAtom(node.Left)
		if !ok {
			return "", false
		}
		return prefix + element, true
	case *ast.FunctionTypeExpression:
		if node.Return == nil {
			return "", false
		}
		var atom strings.Builder
		atom.WriteByte('(')
		for i, parameter := range node.Parameters {
			if i > 0 {
				atom.WriteByte(',')
			}
			spelled, ok := tc.applicationArgumentAtom(parameter)
			if !ok {
				return "", false
			}
			atom.WriteString(spelled)
		}
		atom.WriteString(")->")
		result, ok := tc.applicationArgumentAtom(node.Return)
		if !ok {
			return "", false
		}
		atom.WriteString(result)
		return atom.String(), true
	}
	return "", false
}

// spellStructuralArgument renders an array, a view, a span or a function
// type as the type syntax the parser builds for it, each component spelled
// by spell. structural is false for any other type.
func spellStructuralArgument(arg Type, spell func(Type) (ast.Expression, bool)) (expr ast.Expression, structural, ok bool) {
	switch t := arg.(type) {
	case *ArrayType:
		if t == nil || t.ElementType == nil {
			return nil, true, false
		}
		element, spelled := spell(t.ElementType)
		if !spelled {
			return nil, true, false
		}
		var index ast.Expression
		switch {
		case t.IsSpan:
			index = &ast.Identifier{Value: "*"}
		case t.IsSlice:
			index = &ast.Identifier{Value: ""}
		case t.Length >= 0:
			index = lengthLiteral(t.Length)
		default:
			return nil, true, false
		}
		return &ast.IndexExpression{TypeForm: ast.IndexArrayType, Left: element, Index: index}, true, true
	case *FunctionType:
		if t == nil || t.Variadic || t.ReturnType == nil {
			return nil, true, false
		}
		function := &ast.FunctionTypeExpression{}
		for _, parameter := range t.Parameters {
			spelled, ok := spell(parameter)
			if !ok {
				return nil, true, false
			}
			function.Parameters = append(function.Parameters, spelled)
		}
		switch t.ReturnType.(type) {
		case *UnitType:
			function.Return = &ast.Identifier{Value: "()"}
		case *NeverType:
			function.Return = &ast.Identifier{Value: "never"}
		default:
			result, ok := spell(t.ReturnType)
			if !ok {
				return nil, true, false
			}
			function.Return = result
		}
		return function, true, true
	}
	return nil, false, false
}

// alignmentFree is typ without the alignment facts of the views and spans
// it names: the type an instance's symbol identifies. It is typ itself
// when there is none.
func alignmentFree(typ Type) Type {
	list := func(types []Type) ([]Type, bool) {
		var out []Type
		for i, inner := range types {
			free := alignmentFree(inner)
			if free != inner && out == nil {
				out = append([]Type(nil), types...)
			}
			if out != nil {
				out[i] = free
			}
		}
		return out, out != nil
	}
	switch t := typ.(type) {
	case *ArrayType:
		if t == nil || t.ElementType == nil {
			return typ
		}
		element := alignmentFree(t.ElementType)
		if t.Align == 0 && element == t.ElementType {
			return typ
		}
		free := *t
		free.Align, free.ElementType = 0, element
		return &free
	case *FunctionType:
		if t == nil || t.ReturnType == nil {
			return typ
		}
		parameters, changed := list(t.Parameters)
		result := alignmentFree(t.ReturnType)
		if !changed && result == t.ReturnType {
			return typ
		}
		free := *t
		if changed {
			free.Parameters = parameters
		}
		free.ReturnType = result
		return &free
	case *GenericType:
		if t == nil {
			return typ
		}
		if arguments, changed := list(t.TypeArgs); changed {
			return &GenericType{Name: t.Name, TypeArgs: arguments}
		}
	}
	return typ
}

// carriesAlignmentFact reports an argument that names a view or a span
// with an alignment fact.
func carriesAlignmentFact(types ...Type) bool {
	for _, typ := range types {
		if alignmentFree(typ) != typ {
			return true
		}
	}
	return false
}

func lengthLiteral(length int64) *ast.IntegerLiteral {
	digits := strconv.FormatInt(length, 10)
	return &ast.IntegerLiteral{Token: token.Token{TokenKind: token.INT, Literal: digits}, Value: length}
}

// StructuralAtomSyntax reads the atom of an array, a view, a span or a
// function type back as type syntax. It reports false for the atom of a
// named type and for a constant, which a backend spells as it always has:
// an identifier, an integer literal.
func StructuralAtomSyntax(atom string) (ast.Expression, bool) {
	expr, _, ok := readStructuralAtom(atom)
	return expr, ok
}

// structuralAtomFragment is the atom's part of a customary symbol.
func structuralAtomFragment(atom string) (string, bool) {
	_, fragment, ok := readStructuralAtom(atom)
	return fragment, ok
}

func readStructuralAtom(atom string) (ast.Expression, string, bool) {
	if atom == "" || (atom[0] != '[' && atom[0] != '(') {
		return nil, "", false
	}
	reader := atomReader{text: atom}
	expr, fragment, ok := reader.atom()
	if !ok || reader.pos != len(atom) {
		return nil, "", false
	}
	// Unit is a function's result and no argument of its own.
	if _, unit := expr.(*ast.Identifier); unit {
		return nil, "", false
	}
	return expr, fragment, true
}

// atomReader reads one atom of the grammar at the head of this file.
//
//	atom   = "[" [ digits | "*" ] "]" atom
//	       | "(" [ atom { "," atom } ] ")" "->" atom
//	       | "(" ")"                              unit, a function's result
//	       | name
//
// A name runs to the next "," or ")" or to the end: it is an identifier, a
// package-qualified name or the symbol of an instance, none of which holds
// either character.
type atomReader struct {
	text string
	pos  int
}

func (r *atomReader) atom() (ast.Expression, string, bool) {
	if r.pos >= len(r.text) {
		return nil, "", false
	}
	switch r.text[r.pos] {
	case '[':
		end := strings.IndexByte(r.text[r.pos:], ']')
		if end < 0 {
			return nil, "", false
		}
		inner := r.text[r.pos+1 : r.pos+end]
		r.pos += end + 1
		element, fragment, ok := r.atom()
		if !ok {
			return nil, "", false
		}
		array := &ast.IndexExpression{TypeForm: ast.IndexArrayType, Left: element}
		switch inner {
		case "":
			array.Index = &ast.Identifier{Value: ""}
			return array, "view_" + fragment, true
		case "*":
			array.Index = &ast.Identifier{Value: "*"}
			return array, "span_" + fragment, true
		}
		length, err := strconv.ParseInt(inner, 10, 64)
		if err != nil || length < 0 || strconv.FormatInt(length, 10) != inner {
			return nil, "", false
		}
		array.Index = lengthLiteral(length)
		return array, "arr_" + fragment + "_" + inner, true
	case '(':
		r.pos++
		function := &ast.FunctionTypeExpression{}
		fragments := []string{"fn"}
		for r.pos < len(r.text) && r.text[r.pos] != ')' {
			if len(function.Parameters) > 0 {
				if r.text[r.pos] != ',' {
					return nil, "", false
				}
				r.pos++
			}
			parameter, fragment, ok := r.atom()
			if !ok {
				return nil, "", false
			}
			function.Parameters = append(function.Parameters, parameter)
			fragments = append(fragments, fragment)
		}
		if r.pos >= len(r.text) {
			return nil, "", false
		}
		r.pos++
		if !strings.HasPrefix(r.text[r.pos:], "->") {
			if len(function.Parameters) != 0 {
				return nil, "", false
			}
			return &ast.Identifier{Value: "()"}, "unit", true
		}
		r.pos += len("->")
		result, fragment, ok := r.atom()
		if !ok {
			return nil, "", false
		}
		function.Return = result
		return function, strings.Join(append(fragments, "to", fragment), "_"), true
	}
	start := r.pos
	for r.pos < len(r.text) && r.text[r.pos] != ',' && r.text[r.pos] != ')' {
		r.pos++
	}
	name := r.text[start:r.pos]
	if name == "" || strings.ContainsAny(name, "[](") {
		return nil, "", false
	}
	// The fragment is a part of a symbol, which is made from the name the
	// program gave the type (Instantiation.MangledName); the syntax names
	// the type as the tree holds it.
	return &ast.Identifier{Value: name}, WrittenTypeName(name), true
}
