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
// The second is a restriction of the compiled lanes
// (docs/spec/90-backend.md section 5b): the lanes that lower for the code
// generator, which are the C backend and the native lanes beside it. These
// values have a meaning, and the interpreter runs them; the C backend does
// not represent them yet, and what the language says of them is undecided:
// an anonymous record value, an extensible record as the type of a binding,
// a composed record as a value, a zero-sized value, and a record value at a
// position of another declared record (compiledLanesRefuseFlow; section 5.1
// has the open decision). They are refused so that no backend is asked to
// lay out what it cannot, which is what makes `oak vet` and `oak build`
// agree. The whole second part is behind one switch, SetCompiledLaneChecks,
// which the compilation sets from whether it is held to what the code
// generator lowers; a command that generates no code (`oak prove`, the
// REPL) checks without it, and so does the core/wasm32 lane, which has its
// own admission. The checker remembers which of its diagnostics are the
// second part's (CompiledLaneRefusal), and the compilation reports those
// as a phase of their own.

import (
	"fmt"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/lsp"
	"github.com/SCKelemen/oak/modules"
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
	// refusals holds the diagnostics that report a restriction of the
	// compiled lanes: the ones a check with the restrictions off does not
	// make (CompiledLaneRefusal).
	refusals map[*diagnostic.Diagnostic]bool
	// ruledOut holds the calls of a builtin the compiled lanes have no
	// lowering for that had an error of their own when they were typed,
	// by where they stand: such a call is not refused for the lanes as
	// well when the checker types it again
	// (refuseBuiltinWithoutLowering).
	ruledOut map[callPlace]bool
	// reportedAtApplication counts the applications being instantiated
	// whose argument was reported where the application is written
	// (instantiateApplication).
	reportedAtApplication int
	// refusedFlow is the record flow that the last assignability decision
	// refused for the compiled lanes alone, until the diagnostic that
	// reports it takes it (explainRecordFlow); nil when the last decision
	// was the language's.
	refusedFlow *refusedRecordFlow
}

// refusedRecordFlow is a record value at a position of another declared
// record, which the language admits and the compiled lanes refuse.
type refusedRecordFlow struct {
	value, target *RecordType
}

// CodeUnitBinding refuses a value of type `()`, or an array of it, where a
// compiled lane would need storage for it (docs/spec/90-backend.md section
// 5b): a binding, a parameter, the value a match inspects, and an argument
// made by a conditional of blocks or by a match. Unit is a value type: a
// function returns it, and the interpreter holds its one value in each of
// these places. No compiled lane declares storage for it, so the place is
// theirs to refuse, as a zero-sized record value is; it is not OAK-T0901,
// because the type is not what is refused.
const CodeUnitBinding = "OAK-C0302"

// SetCompiledLaneChecks sets whether the checker refuses what has a
// meaning and no compiled representation yet: the restriction of
// docs/spec/90-backend.md section 5b, which docs/spec/20-types.md section
// 3.2 lists beside the rule. It is on unless a caller turns it off, so a
// checker made without a compilation is held to what the code generator
// lowers; the compilation sets it for every checker it makes
// (compiler/value_types.go). With it off the checker admits those values
// as the interpreter runs them, and refuses only what the language rules
// out.
func (tc *TypeChecker) SetCompiledLaneChecks(on bool) {
	tc.valueTypes.admitUncompiled = !on
}

// CompiledLaneChecks reports whether the restrictions of the compiled
// lanes are on (SetCompiledLaneChecks).
func (tc *TypeChecker) CompiledLaneChecks() bool {
	return !tc.valueTypes.admitUncompiled
}

// CompiledLaneRefusal reports whether d is one of this checker's
// diagnostics that reports a restriction of the compiled lanes and not a
// rule of the language: a diagnostic the same program does not receive when
// it is checked with SetCompiledLaneChecks(false). The compilation reports
// these as a phase of their own (compiler/value_types.go).
func (tc *TypeChecker) CompiledLaneRefusal(d *diagnostic.Diagnostic) bool {
	return d != nil && tc.valueTypes.refusals[d]
}

// noteCompiledLaneRefusal records d as a restriction of the compiled lanes.
func (tc *TypeChecker) noteCompiledLaneRefusal(d *diagnostic.Diagnostic) {
	if d == nil {
		return
	}
	if tc.valueTypes.refusals == nil {
		tc.valueTypes.refusals = make(map[*diagnostic.Diagnostic]bool)
	}
	tc.valueTypes.refusals[d] = true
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

// compiledLanes reports whether the defect is a restriction of the
// compiled lanes, and not the language's.
func (kind valueTypeDefectKind) compiledLanes() bool {
	return kind >= defectAnonymousRecord
}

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
			reason:    "it is a record composition, which selects no representation, and no compiled lane stores one (docs/spec/90-backend.md section 5b)",
			help:      fmt.Sprintf("declare the storage as a struct with those fields, `%s`; a composition is a constraint, [T: %s]", structDeclarationSpelling(name, record), name),
		}
	}
	if record.Open {
		return &valueTypeDefect{
			kind:      defectExtensibleRecord,
			whole:     true,
			spelled:   record.String(),
			component: "the extensible record " + shapeSpelling(record),
			reason:    "no compiled lane stores an extensible record; it constrains the parameter of a function declaration (docs/spec/90-backend.md section 5b)",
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
			reason:    "no compiled lane lays out a shape that no declaration names (docs/spec/90-backend.md section 5b)",
			help:      fmt.Sprintf("declare it and use the name, `%s`; to accept any record with these fields, constrain a type parameter with the declared shape", structDeclarationSpelling("Name", record)),
		}
	}
	if len(record.Fields) == 0 {
		return &valueTypeDefect{
			kind:      defectEmptyRecord,
			whole:     true,
			component: record.Name,
			reason:    "it has no fields, and no compiled lane represents a zero-sized value (docs/spec/90-backend.md section 5b)",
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
	if defect.kind.compiledLanes() && tc.valueTypes.reportedAtApplication > 0 {
		return
	}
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
	if node = tc.placeOf(node); node != nil {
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
	if defect.kind.compiledLanes() {
		tc.noteCompiledLaneRefusal(d)
	}
	tc.diagnostics.AddDiagnostic(d)
}

// refuseUnitBinding reports a binding whose type is `()`, or an array, view
// or span of it, while CompiledLaneChecks is on: the last restriction of
// docs/spec/90-backend.md section 5b. The value has a meaning, and the
// interpreter binds it; a compiled lane has nothing to declare for the
// name, and the C backend handed `void x`, or an `i32` initialized from a
// call that returns nothing, to the C compiler. It is reported at the
// binding's name, once, for a local and a global, for a written and an
// inferred type. The binding is declared all the same, as it is with the
// restriction off, so the restriction is the only error it causes.
func (tc *TypeChecker) refuseUnitBinding(stmt *ast.VariableDeclaration, typ Type) {
	if !tc.CompiledLaneChecks() || stmt == nil || stmt.Name == nil {
		return
	}
	element := typ
	for {
		array, isArray := element.(*ArrayType)
		if !isArray || array == nil {
			break
		}
		element = array.ElementType
	}
	if _, unit := element.(*UnitType); !unit {
		return
	}
	d := diagnostic.NewDiagnosticFromNodeWithCode(stmt.Name, "typechecker", CodeUnitBinding,
		fmt.Sprintf("variable %s: no compiled lane stores a binding of type %s: unit has one value and no storage (docs/spec/90-backend.md section 5b)", stmt.Name.Value, typ))
	// A generic function is checked once for each instance, at the
	// template's positions.
	for _, earlier := range tc.Diagnostics() {
		if earlier.Code == CodeUnitBinding && earlier.Range == d.Range {
			return
		}
	}
	switch _, unit := typ.(*UnitType); {
	case stmt.Value != nil:
		d.AddHelp("write the expression alone, without a binding")
	case unit && tc.env == tc.globalEnv:
		// `name: () { ... }` begins with this declaration, and a file
		// holds no block: the author may have meant a function, as the
		// entry-point check says of main (compiler/entry_point.go). The
		// declaration of an imported package carries its internal name;
		// the help spells what its file writes.
		name := stmt.Name.Value
		if _, written, mangled := modules.Demangle(name); mangled {
			name = written
		}
		d.AddHelp(fmt.Sprintf("remove the binding: it holds nothing; a function names its result after the parameter list: `%s: (): () { ... }`", name))
	default:
		d.AddHelp("remove the binding: it holds nothing")
	}
	tc.noteCompiledLaneRefusal(d)
	tc.diagnostics.AddDiagnostic(d)
}

// A value of type `()` in the three other places where a compiled lane
// would need storage for it (library request D78).
//
// The restriction above was asked of a binding alone. A parameter of type
// `()`, the value a match inspects, and an argument that only statements
// can make were accepted by `oak vet`, and every build stopped in the C
// compiler: `void u` in a parameter list, `void` as the element of an
// array, a temporary declared with the type of an expression that has
// none, a statement written where C wants an expression. They are the same
// lack, storage for a value that has no bytes, and are refused with the
// same code, each at the place the program writes it. The interpreter
// holds the value in each, so `oak prove` and the session go on deciding
// and answering these programs, as for every restriction of section 5b.
// A result of type `()`, a payload of it and a call that makes it where a
// statement stands need no storage, and are built as they were.

// unitStored reports a type whose value a compiled lane has no storage
// for when a name is bound to it: `()`, or a fixed array or a span of it.
// A view of it is a pointer and a length, and the C backend declares it.
func unitStored(typ Type) bool {
	for {
		array, isArray := typ.(*ArrayType)
		if !isArray || array == nil || array.IsSlice {
			break
		}
		typ = array.ElementType
	}
	_, unit := typ.(*UnitType)
	return unit
}

// refuseUnitStorage reports one such place, once, while
// CompiledLaneChecks is on.
func (tc *TypeChecker) refuseUnitStorage(node ast.Node, title, help string) {
	if !tc.CompiledLaneChecks() || node == nil {
		return
	}
	d := diagnostic.NewDiagnosticFromNodeWithCode(node, "typechecker", CodeUnitBinding, title+": unit has one value and no storage (docs/spec/90-backend.md section 5b)")
	// A generic function is checked once for each instance, at the
	// template's positions, and a signature is read before its body.
	for _, earlier := range tc.Diagnostics() {
		if earlier.Code == CodeUnitBinding && earlier.Range == d.Range {
			return
		}
	}
	d.AddHelp(help)
	tc.noteCompiledLaneRefusal(d)
	tc.diagnostics.AddDiagnostic(d)
}

// refuseUnitParameter reports a parameter of type `()`, or of a fixed
// array or a span of it: of a function, a method, a function literal, a
// kernel or a theorem. where is the type as it is written.
func (tc *TypeChecker) refuseUnitParameter(where ast.Node, name string, typ Type) {
	if typ == nil || !unitStored(typ) {
		return
	}
	tc.refuseUnitStorage(where, fmt.Sprintf("parameter %s: no compiled lane stores a parameter of type %s", name, typ),
		"remove the parameter, and write the expression that makes its argument alone, before the call")
}

// refuseUnitParameterOfType reports a function type written with such a
// parameter: the type of a binding, a parameter or a result. where is the
// parameter's type as it is written.
func (tc *TypeChecker) refuseUnitParameterOfType(where ast.Node, typ Type) {
	if typ == nil || !unitStored(typ) {
		return
	}
	tc.refuseUnitStorage(where, fmt.Sprintf("function type: no compiled lane stores a parameter of type %s", typ),
		"write the function type without the parameter")
}

// refuseUnitScrutinee reports a match that inspects a value of type `()`:
// the value is held while the arms are tried, and there is one arm it can
// take.
func (tc *TypeChecker) refuseUnitScrutinee(scrutinee ast.Expression, typ Type) {
	if _, unit := typ.(*UnitType); !unit || scrutinee == nil {
		return
	}
	tc.refuseUnitStorage(scrutinee, "match: no compiled lane stores the value of type () that this match inspects",
		"write the expression alone, and then what the arm does")
}

// refuseUnitArgument reports an argument of type `()` that the C backend
// cannot write as an expression: one made by a conditional whose arm is a
// block of statements, or by a match that is written as statements (a
// match with a pattern that binds or names a variant, or one whose
// inspected value is held). A call, and a conditional or a match on
// literals whose arms are calls, is an expression: it is evaluated where
// it stands, for what it does, and nothing is stored.
func (tc *TypeChecker) refuseUnitArgument(argument ast.Expression, expected Type) {
	if _, unit := expected.(*UnitType); !unit || argument == nil || !tc.CompiledLaneChecks() {
		return
	}
	if at, made := madeByStatements(argument); made != "" {
		tc.refuseUnitStorage(at, "argument: no compiled lane stores a value of type () made by "+made,
			"write the "+strings.TrimPrefix(strings.TrimPrefix(made, "a "), "an ")+" alone, before the expression that takes its value")
	}
}

// madeByStatements finds, in an expression of type `()`, the part the C
// backend writes as statements, and says what it is. It follows the arms
// of the conditionals and matches the backend writes as one expression
// (codegen/sequence.go: literal and wildcard patterns over a value that
// needs no holding).
func madeByStatements(expr ast.Expression) (ast.Expression, string) {
	switch e := expr.(type) {
	case *ast.BlockExpression:
		if e == nil || e.Block == nil {
			return nil, ""
		}
		if result := e.Result(); result != nil && len(e.Block.Statements) == 1 {
			return madeByStatements(result)
		}
		return e, "a block of statements"
	case *ast.MatchExpression:
		if e == nil {
			return nil, ""
		}
		if _, _, conditional := e.BoolBranches(); !conditional {
			for _, arm := range e.Arms {
				switch arm.Pattern.(type) {
				case *ast.LiteralPattern, *ast.WildcardPattern:
				default:
					return e, "a match"
				}
			}
			switch e.Scrutinee.(type) {
			case *ast.Identifier, *ast.IntegerLiteral, *ast.Boolean:
			default:
				return e, "a match"
			}
		}
		for _, arm := range e.Arms {
			if at, made := madeByStatements(arm.Body); made != "" {
				if made == "a block of statements" {
					made = "a conditional of blocks"
				}
				return at, made
			}
		}
	}
	return nil, ""
}

// requireFieldType is requireValueType for a record's field. A field whose
// type is a record with no fields is the zero-sized field of the layout
// laws (docs/spec/40-records.md section 6): the interpreter and the prover
// carry a record that has one, and no compiled lane places it, so it is
// refused with the other zero-sized values while CompiledLaneChecks is on.
// Before the restriction the layout model gave the enclosing record no
// layout and the C backend failed it closed, in the C compiler.
func (tc *TypeChecker) requireFieldType(node ast.Node, subject string, typ Type) bool {
	return tc.requireValueType(node, subject, typ, false)
}

// requireFunctionTypeArgument checks a type argument of a generic function
// where the call names or infers it. A function's type parameter becomes
// the type of whatever the body declares with it, so an argument the
// language rules out is refused here. An argument that only the compiled
// lanes refuse is not: the function may never make a value of it (a record
// with no fields is a phantom there), and the specialized function is
// checked like any other, so a parameter, a result or a binding of that
// type is reported in it.
func (tc *TypeChecker) requireFunctionTypeArgument(node ast.Node, function string, index int, argument Type) bool {
	defect := tc.valueTypeDefect(argument, false)
	if defect == nil || defect.kind.compiledLanes() {
		return true
	}
	tc.reportValueTypeDefect(node, fmt.Sprintf("type argument %d of %s", index+1, function), argument, defect)
	return false
}

// requireValueTypeArguments checks the arguments of a generic record's
// application, where it is written: each argument the declaration puts in a
// field must be a value type. A phantom argument is not checked
// (docs/spec/20-types.md section 9). It reports whether the language admits
// the application, and whether it reported an argument that only the
// compiled lanes refuse. Such an application is still a type, as it is with
// the restriction off, so the caller instantiates it and no error of the
// language's follows from the refusal (instantiateApplication).
func (tc *TypeChecker) requireValueTypeArguments(node ast.Node, name string, arguments []Type) (admitted, restricted bool) {
	for index, argument := range arguments {
		if !tc.typeParameterHoldsValue(name, index) {
			continue
		}
		defect := tc.valueTypeDefect(argument, false)
		if defect == nil {
			continue
		}
		tc.reportValueTypeDefect(node, fmt.Sprintf("type argument %d of %s", index+1, name), argument, defect)
		if !defect.kind.compiledLanes() {
			return false, restricted
		}
		restricted = true
	}
	return true, restricted
}

// instantiateApplication instantiates a generic record's application whose
// arguments requireValueTypeArguments admitted. When an argument was
// reported there as the compiled lanes' to refuse, the fields that hold it
// are the same cause, and are not reported a second time at the template.
func (tc *TypeChecker) instantiateApplication(template *ast.ADTType, arguments []Type, restricted bool) *RecordType {
	if restricted {
		tc.valueTypes.reportedAtApplication++
		defer func() { tc.valueTypes.reportedAtApplication-- }()
	}
	return tc.instantiateRecordTemplate(template, arguments)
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
//
// The question is asked of an argument's place. A constructor result that
// names a parameter at another place than its own gives the payload the
// argument of that place (docs/spec/30-adts-patterns.md section 9.4), so
// the place a payload fills is read off the result, as the layout reads it
// (ResultArgumentPlaces). Paired by position alone, the judgment took the
// payload's argument for a phantom: One[u32, E], with
// `Swap: A => One[B, A]` and a struct E without fields, passed `oak vet`
// and stopped in the C compiler on the payload no compiled lane lays out.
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
	// places are the places the variant being walked takes its parameters'
	// arguments from, nil for the declaration's order.
	var places []int
	var walk func(expr ast.Expression)
	walk = func(expr ast.Expression) {
		switch e := expr.(type) {
		case *ast.Identifier:
			if e == nil {
				return
			}
			if position, isParameter := positions[e.Value]; isParameter {
				held[position] = true
				if places != nil {
					held[places[position]] = true
				}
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
		// The payload of a variant whose result names a parameter at
		// another place takes the argument of that place
		// (payload_arguments.go): in One[u32, E], with
		// `Swap: A => One[B, A]`, the payload is the second argument,
		// which the declaration's order takes for a phantom. That
		// argument is held. So is the one at the parameter's own place:
		// an instance that excludes the variant lays its payload out in
		// the declaration's order (docs/spec/90-backend.md section 5c).
		places = VariantArgumentPlaces(declaration, variant)
		walk(variant.Literal)
		walk(variant.Payload)
		places = nil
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
// record flow. Each declared record is its own representation in the C
// backend, which neither converts one to another nor specializes the
// function that receives it, so while CompiledLaneChecks is on a record
// value is refused at a position of another declared record. The
// interpreter runs the flow into a declared shape, and so do the two lanes
// that lower a record to its fields, the native lane linked by the Oak
// assembler alone and core/wasm32; whether the language has it is undecided
// (docs/spec/20-types.md section 5.1: constraint-only, or implicit
// specialization). The form every lane runs is the constraint, where the
// function is specialized for the record. A struct position refuses every
// other record with the switch off as well: that is the language (section
// 5.1, nominal identity).
func (tc *TypeChecker) compiledLanesRefuseFlow(valueType, targetType Type) bool {
	return tc.CompiledLaneChecks() && declaredRecordFlowRefused(valueType, targetType)
}

// compiledLanesAloneRefused reports whether the assignability decision
// just made refused a flow that the language admits. A position that
// reports the mismatch and would otherwise leave its expression without a
// type goes on as the language has it, so the restriction is the only error
// the flow receives and no error of the language's follows from it.
func (tc *TypeChecker) compiledLanesAloneRefused() bool {
	return tc.valueTypes.refusedFlow != nil
}

// refuseDeclaredRecordComparison reports `==` or `!=` between values of two
// declared records, which is the same restriction as compiledLanesRefuseFlow
// at the one position where no value flows: the operands have the same
// fields, the interpreter compares them field by field, and a compiled lane
// compares through the equality function of one declared type
// (docs/spec/30-adts-patterns.md section 14.1), to which the other operand
// is a different representation. It reports whether it refused.
func (tc *TypeChecker) refuseDeclaredRecordComparison(expr *ast.InfixExpression, leftType, rightType Type) bool {
	if !tc.compiledLanesRefuseFlow(rightType, leftType) {
		return false
	}
	left, right := leftType.(*RecordType), rightType.(*RecordType)
	d := tc.addTypeDiagnostic(expr, CodeOperandTypes, fmt.Sprintf("[type error] operator %s requires operands of one declared record, got %s and %s", expr.Operator, left.Name, right.Name))
	tc.noteCompiledLaneRefusal(d)
	d.AddNote(fmt.Sprintf("%s and %s are separate declared records, and no compiled lane compares one with the other: the comparison is refused for every command held to the code generator, until the language decides it (docs/spec/90-backend.md section 5b)", left.Name, right.Name))
	d.AddHelp(fmt.Sprintf("give both operands one declared type: build one record from the fields of the other, `%s { ... }` or `%s { ... }`, or compare the fields", left.Name, right.Name))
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

// explainRecordFlow marks the diagnostic that reports a flow the compiled
// lanes refused as their restriction, and adds what the restriction is and
// what to write instead. The flow is the one the last assignability
// decision refused for the lanes alone, and d reports it when it names the
// two records of that decision, whatever its position's wording: an
// argument, a binding, a field, an operand of a bound operator. Any other
// diagnostic leaves the decision behind, so a mismatch the language makes,
// such as any record at a struct position, is never explained as the
// lanes'.
func (tc *TypeChecker) explainRecordFlow(d *diagnostic.Diagnostic, args []interface{}) {
	refused := tc.valueTypes.refusedFlow
	tc.valueTypes.refusedFlow = nil
	if refused == nil || !tc.CompiledLaneChecks() {
		return
	}
	namesValue, namesTarget := false, false
	for _, arg := range args {
		if record, isRecord := arg.(*RecordType); isRecord && record != nil {
			namesValue = namesValue || record.Name == refused.value.Name
			namesTarget = namesTarget || record.Name == refused.target.Name
		}
	}
	if !namesValue || !namesTarget {
		return
	}
	value, target := refused.value, refused.target
	tc.noteCompiledLaneRefusal(d)
	d.AddNote(fmt.Sprintf("%s and %s are separate declared records, and the C backend converts neither to the other: the flow is refused for every command held to the code generator, until the language decides it (docs/spec/90-backend.md section 5b)", value.Name, target.Name))
	d.AddHelp(fmt.Sprintf("build the %s from the fields, `%s { ... }`, or accept every record with those fields through a constraint on a type parameter, [T: %s]", target.Name, target.Name, target.Name))
}
