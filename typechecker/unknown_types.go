package typechecker

// Unknown type names (OAK-T1002). An identifier in a type position that
// names no type used to become a sum type of that name, and the program
// failed later with a mismatch far from the misspelling (`p: Pointt` read
// as fine until a field access said `Pointt` has no field `x`). The
// fallback in parseTypeExpression records each such identifier. Once the
// whole program is checked, with every declaration registered and every
// template instantiated, a recorded name that still names no type, and is
// no declaration's type parameter, is reported where it was written.
//
// Type parameters are matched by name across the program rather than by
// scope: an unconstrained generic is checked through its instantiations,
// where its parameters are already substituted, so a scope is not at hand
// everywhere the fallback runs. The cost is a missed report for a misspelling
// that happens to spell some declaration's type parameter.

import (
	"sort"

	"github.com/SCKelemen/oak/ast"
)

// noteUnresolvedTypeName records an identifier the type fallback read as a
// sum type it has not seen declared.
func (tc *TypeChecker) noteUnresolvedTypeName(ident *ast.Identifier) {
	if ident == nil || ident.Token.Line <= 0 {
		return // synthesized by the compiler: no source position to report
	}
	tc.unresolvedTypeNames = append(tc.unresolvedTypeNames, ident)
}

// reportUnknownTypeNames reports the recorded names that name no type.
func (tc *TypeChecker) reportUnknownTypeNames(program *ast.Program) {
	if len(tc.unresolvedTypeNames) == 0 {
		return
	}
	parameters := tc.typeParameterNames(program)
	type site struct {
		line, column int
		name         string
	}
	seen := map[site]bool{}
	var unknown, values []*ast.Identifier
	for _, ident := range tc.unresolvedTypeNames {
		key := site{ident.Token.Line, ident.Token.Column, ident.Value}
		if seen[key] || parameters[ident.Value] {
			continue
		}
		if tc.namesAType(ident.Value) {
			// A name that only a binding of a value has was read before
			// the binding was declared, as a type of that name. It is no
			// type for the compiled lanes (type_names.go).
			if !tc.declaresTypeNamed(ident.Value) {
				seen[key] = true
				values = append(values, ident)
			}
			continue
		}
		seen[key] = true
		unknown = append(unknown, ident)
	}
	// Source order, so the report is the same on every run
	// (docs/spec/15-diagnostics.md section 11).
	sort.SliceStable(unknown, func(i, j int) bool {
		a, b := unknown[i].Token, unknown[j].Token
		if a.Line != b.Line {
			return a.Line < b.Line
		}
		return a.Column < b.Column
	})
	for _, ident := range unknown {
		tc.addCodedError(ident, CodeUnknownType, "unknown type %s", ident.Value)
	}
	for _, ident := range values {
		if found, bound := tc.env.GetType(ident.Value); bound {
			tc.refuseValueNameAsType(ident, found)
		}
	}
}

// DeclareTypeMarkers records names a type position may use without a type
// declaration: a protocol's states and facts, which index a typestate
// resource as phantom markers (docs/spec/112-protocols.md section 5a) even
// where the projection declares no marker type for them.
func (tc *TypeChecker) DeclareTypeMarkers(names []string) {
	if tc.typeMarkers == nil {
		tc.typeMarkers = map[string]bool{}
	}
	for _, name := range names {
		tc.typeMarkers[name] = true
	}
}

// namesAType reports a name the checker knows as a type by the end of the
// program: an alias or other type binding, a sum type, a record or record
// template, a tag schema, a refinement, an opaque or abstract type, or a
// declared marker (DeclareTypeMarkers).
func (tc *TypeChecker) namesAType(name string) bool {
	if _, ok := tc.env.GetType(name); ok {
		return true
	}
	return tc.declaresTypeNamed(name)
}

// declaresTypeNamed reports a name that a declaration of a type has, by
// the end of the program: namesAType without the bindings of values, which
// the one environment holds beside the types (type_names.go).
func (tc *TypeChecker) declaresTypeNamed(name string) bool {
	if tc.typeMarkers[name] {
		return true
	}
	if scheme, ok := tc.env.Get(name); ok && scheme != nil && scheme.declaresType {
		return true
	}
	if _, ok := tc.adtTypes[name]; ok {
		return true
	}
	if _, ok := tc.recordDecls[name]; ok {
		return true
	}
	if _, ok := tc.recordTemplates[name]; ok {
		return true
	}
	if _, ok := tc.tagSchemas[name]; ok {
		return true
	}
	if _, ok := tc.refinements[name]; ok {
		return true
	}
	if _, ok := tc.opaqueTypes[name]; ok {
		return true
	}
	if _, ok := tc.abstractTypes[name]; ok {
		return true
	}
	return false
}

// typeParameterNames is every type parameter any declaration of the program
// binds, generic function templates included.
func (tc *TypeChecker) typeParameterNames(program *ast.Program) map[string]bool {
	names := map[string]bool{}
	add := func(params []*ast.TypeParameter) {
		for _, param := range params {
			if param != nil && param.Name != nil {
				names[param.Name.Value] = true
			}
		}
	}
	for _, stmt := range program.Statements {
		switch d := stmt.(type) {
		case *ast.FunctionStatement:
			add(d.TypeParams)
		case *ast.ADTType:
			add(d.TypeParams)
		case *ast.InterfaceType:
			add(d.TypeParams)
		case *ast.PackageStatement:
			add(d.TypeParams)
		}
	}
	for _, template := range tc.functionTemplates {
		if template != nil {
			add(template.TypeParams)
		}
	}
	return names
}
