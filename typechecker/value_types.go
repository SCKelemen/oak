package typechecker

// Value types (docs/spec/20-types.md section 3.2).
//
// A value type is a type whose values have a runtime representation. Only a
// value type may be the type of a binding, a parameter, a result, a record
// field, an array, view or span element, a sum-type payload, or a type
// argument that the generic declaration puts in one of those positions.
// This file holds the judgment and the one diagnostic that reports it, and
// the checker calls it at each of those positions, where the type is
// written.
//
// The judgment has two parts, and section 3.2 keeps them apart.
//
// The first is the language. The specification gives these no
// representation, so they are refused for every command: any, never
// outside a result, a meet in an annotation, an interface.
//
// The second is a restriction of the compiled lanes. These have a meaning,
// and the interpreter runs them; no compiled lane represents them yet, and
// what the language says of them is undecided: an anonymous record value,
// an extensible record as the type of a binding, a composed record as a
// value, a zero-sized value, and a record value at a position of another
// declared record (compiledLanesRefuseFlow; section 5.1 has the open
// decision). They are refused so that no backend is asked to lay out what
// it cannot, which is what makes `oak vet` and `oak build` agree. The whole
// second part is behind one switch, SetCompiledLaneChecks, so that a
// command that generates no code can run without it.

import (
	"fmt"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/lsp"
)

// CodeNotValueType rejects a type that has no runtime representation where
// it is written as the type of a value (docs/spec/20-types.md section 3.2).
const CodeNotValueType = "OAK-T0901"

// valueTypeState is what the value-type judgment remembers about one
// program.
type valueTypeState struct {
	// composed names the record a composition declared (`A & { ... }`),
	// keyed by the record type the declaration put in the environment.
	composed map[*RecordType]string
	// declarations holds the generic type declarations by name, and held
	// caches, for each, which type parameters it writes in a field or a
	// payload (typeParameterHoldsValue).
	declarations map[string]*ast.ADTType
	held         map[string][]bool
	// admitUncompiled turns the restrictions of the compiled lanes off
	// (SetCompiledLaneChecks). The zero value keeps them on.
	admitUncompiled bool
}

// SetCompiledLaneChecks sets whether the checker refuses what has a
// meaning and no compiled representation yet: the second table of
// docs/spec/20-types.md section 3.2. It is on unless a caller turns it
// off. With it off the checker admits those values as the interpreter
// runs them, and refuses only what the language rules out.
func (tc *TypeChecker) SetCompiledLaneChecks(on bool) {
	tc.valueTypes.admitUncompiled = !on
}

// CompiledLaneChecks reports whether the restrictions of the compiled
// lanes are on (SetCompiledLaneChecks).
func (tc *TypeChecker) CompiledLaneChecks() bool {
	return !tc.valueTypes.admitUncompiled
}

type valueTypeDefectKind int

const (
	// The language: refused for every command.
	defectAny valueTypeDefectKind = iota
	defectNever
	defectIntersection
	defectInterface
	// The compiled lanes: refused while CompiledLaneChecks is on. Every
	// one of these is a record, and recordValueTypeDefect reports them.
	defectAnonymousRecord
	defectExtensibleRecord
	defectComposedRecord
	defectEmptyRecord
)

// valueTypeDefect is the component of a written type that is not a value
// type: how the message names it, why no value has it, and what to write
// instead.
type valueTypeDefect struct {
	kind      valueTypeDefectKind
	component string
	reason    string
	help      string
	// whole is true when the component is the written type itself, and
	// false when it sits inside it (an element, a type argument).
	whole bool
	// spelled is how the component prints inside the written type, where
	// that differs from component: a record prints as its shape.
	spelled string
}

// valueTypeDefect returns the first component of typ that is not a value
// type, or nil when typ is one. admitNever is true for the two positions
// the bottom type may be written in: a result, which is what `never` is
// for (docs/spec/20-types.md section 2), and a binding whose initializer
// does not return.
func (tc *TypeChecker) valueTypeDefect(typ Type, admitNever bool) *valueTypeDefect {
	// A component is reported as the written type itself until an enclosing
	// type says that it sits inside it.
	nested := func(defect *valueTypeDefect) *valueTypeDefect {
		if defect != nil {
			defect.whole = false
		}
		return defect
	}
	switch t := typ.(type) {
	case *AnyType:
		return &valueTypeDefect{
			kind:      defectAny,
			whole:     true,
			component: "any",
			reason:    "it has no runtime representation (docs/spec/20-types.md section 2)",
			help:      "write the type the value has, or declare a sum type of the alternatives",
		}
	case *NeverType:
		if admitNever {
			return nil
		}
		return &valueTypeDefect{
			kind:      defectNever,
			whole:     true,
			component: "never",
			reason:    "it has no values: it is the type of a result that is never produced (docs/spec/20-types.md section 2)",
			help:      "write the type of the value this position holds; a function that does not return declares never as its result",
		}
	case *IntersectionType:
		if t == nil {
			return nil
		}
		return &valueTypeDefect{
			kind:      defectIntersection,
			whole:     true,
			component: t.String(),
			reason:    "an intersection joins constraints or composes records in a type declaration, and no value has it (docs/spec/20-types.md sections 3.1 and 7)",
			help:      "declare a struct with the fields of both and use its name, or constrain a type parameter: [T: " + t.String() + "]",
		}
	case *InterfaceType:
		if t == nil {
			return nil
		}
		return &valueTypeDefect{
			kind:      defectInterface,
			whole:     true,
			component: t.Name,
			reason:    "an interface is a constraint on a type, and no value has it (docs/spec/20-types.md section 8)",
			help:      "constrain a type parameter: [T: " + t.Name + "]",
		}
	case *RecordType:
		return tc.recordValueTypeDefect(t)
	case *ArrayType:
		if t == nil {
			return nil
		}
		return nested(tc.valueTypeDefect(t.ElementType, false))
	case *FunctionType:
		if t == nil {
			return nil
		}
		for _, parameter := range t.Parameters {
			if defect := tc.valueTypeDefect(parameter, false); defect != nil {
				return nested(defect)
			}
		}
		return nested(tc.valueTypeDefect(t.ReturnType, true))
	case *GenericType:
		if t == nil {
			return nil
		}
		for index, argument := range t.TypeArgs {
			if !tc.typeParameterHoldsValue(t.Name, index) {
				continue
			}
			if defect := tc.valueTypeDefect(argument, false); defect != nil {
				return nested(defect)
			}
		}
	}
	return nil
}

// recordValueTypeDefect is the record part of the judgment, and all of it
// is a restriction of the compiled lanes: the interpreter runs every record
// value. A declared record with fields is a value type on every lane: a
// struct by its declared layout, a named semantic record by the natural
// layout it receives when it crosses into runtime. Its fields were checked
// where the record was declared.
func (tc *TypeChecker) recordValueTypeDefect(record *RecordType) *valueTypeDefect {
	if record == nil || !tc.CompiledLaneChecks() {
		return nil
	}
	if name, composed := tc.valueTypes.composed[record]; composed {
		return &valueTypeDefect{
			kind:      defectComposedRecord,
			whole:     true,
			spelled:   record.String(),
			component: name,
			reason:    "it is a record composition, which selects no representation, and no compiled lane stores one (docs/spec/20-types.md section 3.2)",
			help:      fmt.Sprintf("declare the storage as a struct with those fields, `%s`; a composition is a constraint, [T: %s]", structDeclarationSpelling(name, record), name),
		}
	}
	if record.Open {
		return &valueTypeDefect{
			kind:      defectExtensibleRecord,
			whole:     true,
			spelled:   record.String(),
			component: "the extensible record " + shapeSpelling(record),
			reason:    "no compiled lane stores an extensible record; it constrains the parameter of a function declaration (docs/spec/20-types.md section 3.2)",
			help:      "name a declared record, or take the value through a function declared with this parameter type",
		}
	}
	if record.Name == "" {
		if len(record.Fields) == 0 {
			return nil
		}
		return &valueTypeDefect{
			kind:      defectAnonymousRecord,
			whole:     true,
			spelled:   record.String(),
			component: "the record shape " + shapeSpelling(record),
			reason:    "no compiled lane lays out a shape that no declaration names (docs/spec/20-types.md section 3.2)",
			help:      fmt.Sprintf("declare it and use the name, `%s`; to accept any record with these fields, constrain a type parameter with the declared shape", structDeclarationSpelling("Name", record)),
		}
	}
	if len(record.Fields) == 0 {
		return &valueTypeDefect{
			kind:      defectEmptyRecord,
			whole:     true,
			component: record.Name,
			reason:    "it has no fields, and no compiled lane represents a zero-sized value (docs/spec/20-types.md section 3.2)",
			help:      fmt.Sprintf("use %s as a phantom type argument, write () for the unit value, or give the record a field", record.Name),
		}
	}
	return nil
}

// shapeSpelling writes a record shape as source does: { a: u8, b: u8 }.
func shapeSpelling(record *RecordType) string {
	var out strings.Builder
	out.WriteString("{ ")
	if record.Open {
		row := record.Row
		if row == "" {
			row = "r"
		}
		out.WriteString(row + " | ")
	}
	for i, name := range record.orderedFieldNames() {
		if i > 0 {
			out.WriteString(", ")
		}
		out.WriteString(name + ": ")
		if field := record.Fields[name]; field != nil {
			out.WriteString(field.String())
		} else {
			out.WriteString("?")
		}
	}
	out.WriteString(" }")
	return out.String()
}

// structDeclarationSpelling writes the struct declaration that gives the
// members of record a layout.
func structDeclarationSpelling(name string, record *RecordType) string {
	closed := *record
	closed.Open = false
	return name + ": type = struct " + shapeSpelling(&closed)
}

// requireValueType reports typ when it cannot be the type of the value
// that node declares, and reports whether it can. subject names the
// position as the checker's other messages do ("variable x", "parameter n
// of f").
func (tc *TypeChecker) requireValueType(node ast.Node, subject string, typ Type, admitNever bool) bool {
	defect := tc.valueTypeDefect(typ, admitNever)
	if defect == nil {
		return true
	}
	tc.reportValueTypeDefect(node, subject, typ, defect)
	return false
}

func (tc *TypeChecker) reportValueTypeDefect(node ast.Node, subject string, typ Type, defect *valueTypeDefect) {
	component := defect.component
	if !defect.whole && typ != nil {
		// The written type names the component as source does: a record
		// by its declaration or its shape, not by the struct it would be.
		written := typ.String()
		if defect.spelled != "" {
			shown := defect.component
			if defect.kind != defectComposedRecord {
				shown = strings.TrimPrefix(strings.TrimPrefix(shown, "the record shape "), "the extensible record ")
			}
			written = strings.ReplaceAll(written, defect.spelled, shown)
		}
		component += " (in " + written + ")"
	}
	title := fmt.Sprintf("%s: %s is not a value type: %s", subject, component, defect.reason)
	var d *diagnostic.Diagnostic
	if node != nil {
		d = diagnostic.NewDiagnosticFromNodeWithCode(node, "typechecker", CodeNotValueType, title)
		if function, isFunctionType := node.(*ast.FunctionTypeExpression); isFunctionType && function != nil {
			// A function type's position is its opening token.
			d.SetPrimary(diagnostic.TokenToRange(&function.Token), "")
		}
	} else {
		d = diagnostic.NewDiagnosticWithCode(lsp.Range{}, "typechecker", CodeNotValueType, title)
	}
	// One written type is reported once: a position the checker resolves
	// more than once, and a literal that is reported where it is
	// constructed and is then the type of the binding it initializes.
	for _, earlier := range tc.Diagnostics() {
		if earlier.Code != CodeNotValueType || earlier.Range != d.Range {
			continue
		}
		if earlier.Title == d.Title || d.Range != (lsp.Range{}) {
			return
		}
	}
	d.AddHelp(defect.help)
	tc.diagnostics.AddDiagnostic(d)
}

// requireFieldType is requireValueType for a record's field, with one
// difference: a field may have a record type that has no fields. Such a
// field is the zero-sized field of the layout laws (docs/spec/40-records.md
// section 6). The interpreter and the prover carry a record that has one.
// No compiled lane places it: the layout model gives the record no layout
// (a layout builtin over it is OAK-R0303), and the C backend fails the
// record closed, as section 6 says of every field it cannot place.
func (tc *TypeChecker) requireFieldType(node ast.Node, subject string, typ Type) bool {
	defect := tc.valueTypeDefect(typ, false)
	if defect == nil || (defect.kind == defectEmptyRecord && defect.whole) {
		return true
	}
	tc.reportValueTypeDefect(node, subject, typ, defect)
	return false
}

// requireFunctionTypeArgument checks a type argument of a generic function
// where the call names or infers it. A function's type parameter becomes
// the type of whatever the body declares with it, so an argument that is
// never a value type is refused here. A record with no fields is admitted:
// it may be a phantom, and the specialized function is checked like any
// other, so a parameter or a binding of that type is reported there.
func (tc *TypeChecker) requireFunctionTypeArgument(node ast.Node, function string, index int, argument Type) bool {
	defect := tc.valueTypeDefect(argument, false)
	if defect == nil || defect.kind == defectEmptyRecord {
		return true
	}
	tc.reportValueTypeDefect(node, fmt.Sprintf("type argument %d of %s", index+1, function), argument, defect)
	return false
}

// requireValueTypeArguments checks the arguments of a generic record's
// application, where it is written: each argument the declaration puts in a
// field must be a value type. A phantom argument is not checked
// (docs/spec/20-types.md section 9). A record with no fields is left to the
// instantiated fields, where it may be a zero-sized field (requireFieldType)
// and is reported when the template stores it any other way.
func (tc *TypeChecker) requireValueTypeArguments(node ast.Node, name string, arguments []Type) bool {
	for index, argument := range arguments {
		if !tc.typeParameterHoldsValue(name, index) {
			continue
		}
		defect := tc.valueTypeDefect(argument, false)
		if defect == nil || (defect.kind == defectEmptyRecord && defect.whole) {
			continue
		}
		tc.reportValueTypeDefect(node, fmt.Sprintf("type argument %d of %s", index+1, name), argument, defect)
		return false
	}
	return true
}

// noteComposedRecord remembers that record is what the composition
// declared as name evaluates to. Composition forms a semantic record and
// selects no representation (docs/spec/40-records.md section 10), so the
// record is a constraint on every lane, and as the type of a value it has
// no compiled representation.
func (tc *TypeChecker) noteComposedRecord(name string, record *RecordType) {
	if record == nil {
		return
	}
	if tc.valueTypes.composed == nil {
		tc.valueTypes.composed = make(map[*RecordType]string)
	}
	tc.valueTypes.composed[record] = name
}

// noteTypeDeclarations records the program's generic type declarations for
// typeParameterHoldsValue.
func (tc *TypeChecker) noteTypeDeclarations(declarations map[string]*ast.ADTType) {
	for name, declaration := range declarations {
		if declaration == nil || len(declaration.TypeParams) == 0 {
			continue
		}
		if tc.valueTypes.declarations == nil {
			tc.valueTypes.declarations = make(map[string]*ast.ADTType)
		}
		tc.valueTypes.declarations[name] = declaration
	}
	tc.valueTypes.held = nil
}

// typeParameterHoldsValue reports whether the generic declaration name
// writes its index-th type parameter in a field or a payload, directly, as
// an element, in a function type, or as an argument another declaration
// holds. An argument for such a parameter becomes the type of a value. A
// parameter the declaration never writes there is a phantom: its argument
// distinguishes identities and adds no storage (docs/spec/20-types.md
// section 9). A name with no recorded declaration is assumed to hold every
// argument.
func (tc *TypeChecker) typeParameterHoldsValue(name string, index int) bool {
	declaration := tc.valueTypes.declarations[name]
	if declaration == nil || index < 0 || index >= len(declaration.TypeParams) {
		return true
	}
	return tc.heldTypeParameters(name, map[string]bool{})[index]
}

func (tc *TypeChecker) heldTypeParameters(name string, visiting map[string]bool) []bool {
	if held, known := tc.valueTypes.held[name]; known {
		return held
	}
	declaration := tc.valueTypes.declarations[name]
	held := make([]bool, len(declaration.TypeParams))
	if visiting[name] {
		// A declaration that names itself holds a parameter only through a
		// field or payload that writes it, which the outer visit sees.
		return held
	}
	visiting[name] = true
	defer delete(visiting, name)
	positions := make(map[string]int, len(declaration.TypeParams))
	for i, parameter := range declaration.TypeParams {
		if parameter != nil && parameter.Name != nil {
			positions[parameter.Name.Value] = i
		}
	}
	var walk func(expr ast.Expression)
	walk = func(expr ast.Expression) {
		switch e := expr.(type) {
		case *ast.Identifier:
			if e == nil {
				return
			}
			if position, isParameter := positions[e.Value]; isParameter {
				held[position] = true
			}
		case *ast.RecordLiteral:
			if e == nil {
				return
			}
			for _, field := range e.FieldOrder {
				walk(field.Value)
			}
		case *ast.InfixExpression:
			if e == nil {
				return
			}
			walk(e.Left)
			walk(e.Right)
		case *ast.FunctionTypeExpression:
			if e == nil {
				return
			}
			for _, parameter := range e.Parameters {
				walk(parameter)
			}
			walk(e.Return)
		case *ast.IndexExpression:
			if e == nil || e.Dot {
				return
			}
			if head, arguments, ok := lenientFlattenApplication(e); ok && len(arguments) > 0 {
				if target := tc.valueTypes.declarations[head]; target != nil && len(target.TypeParams) == len(arguments) {
					inner := tc.heldTypeParameters(head, visiting)
					for i, argument := range arguments {
						if inner[i] {
							walk(argument)
						}
					}
					return
				}
			}
			walk(e.Left)
			walk(e.Index)
		}
	}
	for _, variant := range declaration.Variants {
		if variant == nil {
			continue
		}
		walk(variant.Literal)
		walk(variant.Payload)
	}
	if len(visiting) == 1 {
		// Only an answer computed from the outside is complete; one computed
		// inside another declaration's visit may have stopped at a cycle.
		if tc.valueTypes.held == nil {
			tc.valueTypes.held = make(map[string][]bool)
		}
		tc.valueTypes.held[name] = held
	}
	return held
}

// declaredRecordFlowRefused reports a record value offered to a position
// of a different declared record type: two declarations, both closed. An
// extensible-record requirement is a constraint, and a record literal that
// no declaration names takes the type of its position, so neither is a
// flow between two declarations.
func declaredRecordFlowRefused(valueType, targetType Type) bool {
	value, valueIsRecord := valueType.(*RecordType)
	target, targetIsRecord := targetType.(*RecordType)
	if !valueIsRecord || !targetIsRecord || value == nil || target == nil {
		return false
	}
	return !target.Open && !value.Open && value.Name != "" && target.Name != "" && value.Name != target.Name
}

// compiledLanesRefuseFlow is the restriction of the compiled lanes on
// record flow. Each declared record is its own representation, and no
// compiled lane converts one to another or specializes the function that
// receives it, so while CompiledLaneChecks is on a record value is refused
// at a position of another declared record. The interpreter runs the flow
// into a declared shape, and whether the language has it is undecided
// (docs/spec/20-types.md section 5.1: constraint-only, or implicit
// specialization). The form every lane runs is the constraint, where the
// function is specialized for the record. A struct position refuses every
// other record with the switch off as well: that is the language (section
// 5.1, nominal identity).
func (tc *TypeChecker) compiledLanesRefuseFlow(valueType, targetType Type) bool {
	return tc.CompiledLaneChecks() && declaredRecordFlowRefused(valueType, targetType)
}

// shapeFlowWithoutRestriction reports whether value would flow to target
// if the compiled lanes had no restriction: target is a declared shape and
// value lists exactly its fields at its types, in any order. It is the
// flow the restriction refuses and the language may come to admit.
func shapeFlowWithoutRestriction(value, target *RecordType) bool {
	if target.Struct || len(value.Fields) != len(target.Fields) {
		return false
	}
	for name, required := range target.Fields {
		actual, present := value.Fields[name]
		if !present || !latticeAtomIdentical(actual, required) {
			return false
		}
	}
	return true
}

// mismatchedRecordPair finds the two declared records of a diagnostic
// that reports one where the other is required, in the order the message
// names them. A struct against a struct is an ordinary nominal mismatch
// and is not one of these.
func mismatchedRecordPair(args []interface{}) (first, second *RecordType, found bool) {
	var records []*RecordType
	for _, arg := range args {
		if record, isRecord := arg.(*RecordType); isRecord && record != nil {
			records = append(records, record)
		}
	}
	if len(records) != 2 || !declaredRecordFlowRefused(records[1], records[0]) {
		return nil, nil, false
	}
	if records[0].Struct && records[1].Struct {
		return nil, nil, false
	}
	return records[0], records[1], true
}

// declaredRecordSpellings spells the two records of a mismatch by the
// names of their declarations. A semantic record prints as its shape, which
// two declarations with the same fields share, and a message that says the
// two differ must not spell them alike (docs/spec/15-diagnostics.md
// section 4).
func declaredRecordSpellings(args []interface{}) []interface{} {
	first, second, found := mismatchedRecordPair(args)
	if !found {
		return args
	}
	out := make([]interface{}, len(args))
	copy(out, args)
	for i, arg := range out {
		if record, isRecord := arg.(*RecordType); isRecord && (record == first || record == second) {
			out[i] = record.Name
		}
	}
	return out
}

// explainRecordFlow adds, to a diagnostic that reports a flow the compiled
// lanes refuse, that it is their restriction and what to write instead. A
// mismatch says what its position expects, naming the position's type
// before the value's, or what cannot be assigned to it, naming the value
// first when it reads "cannot assign V to"; a message of another kind that
// happens to name two records is left as it is, and so is a mismatch the
// language makes, such as any record at a struct position.
func (tc *TypeChecker) explainRecordFlow(d *diagnostic.Diagnostic, format string, args []interface{}) {
	if !tc.CompiledLaneChecks() {
		return
	}
	if !strings.Contains(format, "expect") && !strings.Contains(format, "cannot assign") {
		return
	}
	target, value, found := mismatchedRecordPair(args)
	if !found {
		return
	}
	if strings.Contains(format, "cannot assign %s to") {
		target, value = value, target
	}
	if !shapeFlowWithoutRestriction(value, target) {
		return
	}
	d.AddNote(fmt.Sprintf("%s and %s are separate declared records: no compiled lane converts one to the other, and the flow is refused where code is generated until the language decides it (docs/spec/20-types.md section 5.1)", value.Name, target.Name))
	d.AddHelp(fmt.Sprintf("build the %s from the fields, `%s { ... }`, or accept every record with those fields through a constraint on a type parameter, [T: %s]", target.Name, target.Name, target.Name))
}
