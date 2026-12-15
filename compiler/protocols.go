package compiler

// Protocol declarations (docs/spec/112-protocols.md). `Name: protocol = {
// initial S; t: A -> B; ... }` is one fact — a finite control-state machine —
// projected into ordinary Oak the same way derived declarations are
// (compiler/synth.go): the state and step sum types, the initial-state,
// legality and transition functions checked by every gate, the resource
// protocol facts for `via`-bound transitions, and (compiler/protocol_tla.go)
// a TLA+ module whose actions are the transitions. One declaration, every
// view; the compiler never reconstructs a machine from code.

import (
	"fmt"
	"reflect"
	"sort"
	"strings"
	"unicode"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/typechecker"
)

const (
	// CodeProtocolShape reports a protocol declaration that does not describe
	// a machine: no initial state, an unknown state, a repeated transition, a
	// payload that changes between lines of one step, or a `via` without a
	// resource.
	CodeProtocolShape = "OAK-M0301"
)

// protocolStep is one step name: its payload (shared by every line naming
// it) and its (from, to) pairs in declaration order.
type protocolStep struct {
	name    string
	payload *ast.FunctionParameter
	from    []string
	to      []string
	lines   []*ast.ProtocolTransition
	node    *ast.ProtocolTransition
}

// livenessState reads a liveness term that names a state: an identifier
// with an initial capital (states are spelled like variants).
func livenessState(expr ast.Expression) (string, bool) {
	ident, isIdent := expr.(*ast.Identifier)
	if !isIdent {
		return "", false
	}
	r := []rune(ident.Value)
	if len(r) == 0 || !unicode.IsUpper(r[0]) {
		return "", false
	}
	return ident.Value, true
}

// protocolMachine is the checked shape of one declaration.
type protocolMachine struct {
	decl    *ast.ProtocolDeclaration
	name    string
	states  []string
	initial string
	steps   []*protocolStep
	// typestate names the governed resource types that are record
	// templates with one type parameter: their handles carry the protocol
	// state in the type (docs/spec/112-protocols.md section 5a).
	typestate map[string]bool
	// quantifiers are the count/all/any/none forms the guards and effects
	// use over array data fields (docs/spec/112-protocols.md section 1),
	// each projected as one bounded helper function.
	quantifiers []quantifierUse
	// records are the program's plain record declarations, for the element
	// type of an array-of-records data field.
	records map[string]*ast.RecordLiteral
	// refinements are the program's refinement types, so a payload or a
	// record payload's field may be a refinement of a command scalar: the
	// predicate is the domain every gate reads (section 1).
	refinements map[string]*ast.ADTType
}

// quantifierUse is one count/all/any/none form over a data field: the
// field, its length, and for an array of records the Bool field read.
type quantifierUse struct {
	form   string
	field  string
	sub    string
	length int64
	// A predicate form — count(data.peers, p, p.acked && p.view == data.view)
	// — binds each element to binder and folds pred over it; element is
	// the element type's spelling, ordinal numbers the distinct predicates
	// of one machine (helperName), and key is the predicate's text.
	binder  string
	pred    ast.Expression
	element string
	ordinal int
	key     string
}

func (q quantifierUse) helperName(prefix string) string {
	name := prefix + "_" + q.form + "_" + q.field
	if q.pred != nil {
		return fmt.Sprintf("%s_p%d", name, q.ordinal)
	}
	if q.sub != "" {
		name += "_" + q.sub
	}
	return name
}

// predicateKey identifies one predicate form textually, so every use of
// the same predicate over the same field shares one helper.
func predicateKey(form, field, binder string, pred ast.Expression) string {
	return form + "|" + field + "|" + binder + "|" + pred.String()
}

var quantifierForms = map[string]bool{"count": true, "all": true, "any": true, "none": true}

// protocolCalleeName is the name a call is written under: a bare identifier,
// or the member of a qualified name. The module pass normally rewrites a
// qualified member to its internal name before a protocol is read, so a
// package refinement and a root refinement are told apart here by the name
// the checker looks up, not by its spelling (docs/spec/20-types.md section
// 11.0c).
func protocolCalleeName(call *ast.InvocationExpression) string {
	if call == nil {
		return ""
	}
	switch fn := call.Function.(type) {
	case *ast.Identifier:
		return fn.Value
	case *ast.IndexExpression:
		if fn.Dot {
			member, isIdent := fn.Index.(*ast.Identifier)
			if isIdent {
				return member.Value
			}
		}
	}
	return ""
}

// protocolRefinement is the refinement declaration the checker binds call
// to, when it binds one. A call the compiler wrote as a builtin's is not the
// program's to answer for: the checker asks refinement construction only of
// a call the program wrote (typechecker/checkInvocationExpression).
func protocolRefinement(call *ast.InvocationExpression, refinements map[string]*ast.ADTType) (*ast.ADTType, bool) {
	if call == nil || call.Written == ast.CallIntrinsic {
		return nil, false
	}
	decl, ok := refinements[protocolCalleeName(call)]
	return decl, ok
}

// protocolConversion reports whether the checker binds call to a width
// conversion. A refinement of the same name takes the call first; a call the
// compiler wrote as the builtin's keeps the conversion beside any
// declaration, as the checker holds it.
func protocolConversion(call *ast.InvocationExpression, refinements map[string]*ast.ADTType) bool {
	if call == nil {
		return false
	}
	name := protocolCalleeName(call)
	if !conversionNames[name] {
		return false
	}
	if call.Written == ast.CallIntrinsic {
		return true
	}
	_, refined := refinements[name]
	return !refined
}

// bindProtocolCalls records on a protocol declaration's expressions what the
// checker will make of the calls that protocol readers would otherwise read
// by spelling: a refinement's construction and a width conversion. The
// checker never types the kept declaration (it types the projection's
// copies), so without this record every reader of the declaration — the
// lowering, the model-checker module, the prover, the interpreter of a
// theorem — would resolve `u16(x)` by the callee's spelling.
func bindProtocolCalls(node ast.Node, refinements map[string]*ast.ADTType) {
	rewriteExpressions(node, func(e ast.Expression) ast.Expression {
		call, isCall := e.(*ast.InvocationExpression)
		if !isCall {
			return nil
		}
		if _, refined := protocolRefinement(call, refinements); refined {
			call.CheckedBinding = ast.CallRefinement
		} else if protocolConversion(call, refinements) {
			call.CheckedBinding = ast.CallIntrinsic
		}
		return nil
	})
}

// RecordDeclarations collects a program's plain (non-generic) record
// declarations by name: the element types array-of-records protocol data
// may use.
// RefinementDeclarations collects a program's refinement types — `Name:
// type = Base where <pred>` (docs/spec/20-types.md section 12) — by name,
// for payloads whose domain is the refinement's (docs/spec/112-protocols.md
// section 1).
func RefinementDeclarations(program *ast.Program) map[string]*ast.ADTType {
	out := map[string]*ast.ADTType{}
	for _, stmt := range program.Statements {
		if adt, ok := stmt.(*ast.ADTType); ok && adt.Refinement != nil && adt.Name != nil && len(adt.TypeParams) == 0 {
			out[adt.Name.Value] = adt
		}
	}
	return out
}

// ProtocolDeclarations is what a protocol's analysis and projections read
// from the rest of the program: the plain records (element records, record
// payloads) and the refinement types (refined payloads and fields).
type ProtocolDeclarations struct {
	Records     map[string]*ast.RecordLiteral
	Refinements map[string]*ast.ADTType
}

// ProtocolDeclarationsOf collects both from a program.
func ProtocolDeclarationsOf(program *ast.Program) ProtocolDeclarations {
	return ProtocolDeclarations{Records: RecordDeclarations(program), Refinements: RefinementDeclarations(program)}
}

// declaredRecord is the record a type written as name is: the record the
// program declares under the name, and none where the checker reads the
// name as a builtin type. Where a type is written such a name is the
// builtin, whatever the program declares under it (docs/spec/20-types.md
// section 11.0c), and every form a protocol is read in holds to that: its
// projection into Oak, which the checker types, and the model checker's
// module, which was written from the declaration (requests note, D75).
func declaredRecord(records map[string]*ast.RecordLiteral, name string) (*ast.RecordLiteral, bool) {
	if typechecker.BuiltinType(name) {
		return nil, false
	}
	record, declared := records[name]
	return record, declared
}

// declaredRefinement is the refinement a type written as name is, by the
// rule of declaredRecord.
func declaredRefinement(refinements map[string]*ast.ADTType, name string) (*ast.ADTType, bool) {
	if typechecker.BuiltinType(name) {
		return nil, false
	}
	refinement, declared := refinements[name]
	return refinement, declared
}

// refinementBase is the base scalar of a refinement declaration, "" when
// the declaration is not a refinement of a named type.
func refinementBase(decl *ast.ADTType) string {
	if decl == nil || decl.Refinement == nil || len(decl.Variants) != 1 || decl.Variants[0].Payload == nil {
		return ""
	}
	if base, ok := decl.Variants[0].Payload.(*ast.Identifier); ok {
		return base.Value
	}
	return ""
}

func RecordDeclarations(program *ast.Program) map[string]*ast.RecordLiteral {
	records := map[string]*ast.RecordLiteral{}
	if program == nil {
		return records
	}
	for _, stmt := range program.Statements {
		adt, isADT := stmt.(*ast.ADTType)
		if !isADT || adt.Name == nil || len(adt.TypeParams) != 0 || len(adt.Variants) != 1 {
			continue
		}
		if literal, isRecord := adt.Variants[0].Literal.(*ast.RecordLiteral); isRecord {
			records[adt.Name.Value] = literal
		}
	}
	return records
}

// rewriteExpressions replaces every expression below node (and node's own
// expression fields) with f's result, descending into the replacement.
func rewriteExpressions(node ast.Node, f func(ast.Expression) ast.Expression) {
	if node == nil {
		return
	}
	rewriteValue(reflect.ValueOf(node), f)
}

var expressionType = reflect.TypeOf((*ast.Expression)(nil)).Elem()

func rewriteValue(v reflect.Value, f func(ast.Expression) ast.Expression) {
	switch v.Kind() {
	case reflect.Ptr:
		if !v.IsNil() {
			rewriteValue(v.Elem(), f)
		}
	case reflect.Interface:
		if v.IsNil() {
			return
		}
		if v.Type() == expressionType && v.CanSet() {
			replaced := f(v.Interface().(ast.Expression))
			if replaced != nil {
				v.Set(reflect.ValueOf(replaced))
			}
		}
		rewriteValue(v.Elem(), f)
	case reflect.Struct:
		// A replacement of a record literal's field is made once, and
		// stands in both views (compiler/record_fields.go).
		if literal, isLiteral := recordLiteralAt(v); isLiteral {
			rewriteRecordLiteral(literal, v, f)
			return
		}
		for i := 0; i < v.NumField(); i++ {
			if v.Field(i).CanSet() {
				rewriteValue(v.Field(i), f)
			}
		}
	case reflect.Slice:
		for i := 0; i < v.Len(); i++ {
			rewriteValue(v.Index(i), f)
		}
	case reflect.Map:
		iter := v.MapRange()
		for iter.Next() {
			value := iter.Value()
			if value.Kind() == reflect.Interface && value.Type() == expressionType && !value.IsNil() {
				replaced := f(value.Interface().(ast.Expression))
				if replaced != nil {
					v.SetMapIndex(iter.Key(), reflect.ValueOf(replaced))
					rewriteValue(reflect.ValueOf(replaced), f)
					continue
				}
			}
			rewriteValue(value, f)
		}
	}
}

// quantifierCall recognizes count/all/any/none over `data.field` or
// `data.field, sub`; the shape is validated by analyzeProtocol.
func quantifierCall(e ast.Expression) (form, field, sub string, ok bool) {
	form, field, sub, _, _, ok = quantifierCallFull(e)
	return form, field, sub, ok
}

// quantifierCallFull reads every quantifier spelling: `form(data.f)`,
// `form(data.f, sub)`, and the predicate form `form(data.f, x, pred)` —
// binder x, predicate pred over x and data (112-protocols.md section 1).
func quantifierCallFull(e ast.Expression) (form, field, sub, binder string, pred ast.Expression, ok bool) {
	call, isCall := e.(*ast.InvocationExpression)
	if !isCall || call == nil {
		return "", "", "", "", nil, false
	}
	fn, isIdent := call.Function.(*ast.Identifier)
	if !isIdent || fn == nil || !quantifierForms[fn.Value] || len(call.Arguments) == 0 || len(call.Arguments) > 3 {
		return "", "", "", "", nil, false
	}
	if len(call.Arguments) == 3 {
		target, isIndex := call.Arguments[0].(*ast.IndexExpression)
		binderIdent, isBinder := call.Arguments[1].(*ast.Identifier)
		if !isIndex || !isBinder || binderIdent == nil {
			return fn.Value, "", "", "", nil, true
		}
		name, isField := dataField(target)
		if !isField {
			return fn.Value, "", "", "", nil, true
		}
		return fn.Value, name, "", binderIdent.Value, call.Arguments[2], true
	}
	target, isIndex := call.Arguments[0].(*ast.IndexExpression)
	if !isIndex {
		return fn.Value, "", "", "", nil, true
	}
	name, isField := dataField(target)
	if !isField {
		return fn.Value, "", "", "", nil, true
	}
	if len(call.Arguments) == 2 {
		subIdent, isSub := call.Arguments[1].(*ast.Identifier)
		if !isSub || subIdent == nil {
			return fn.Value, name, "", "", nil, true
		}
		return fn.Value, name, subIdent.Value, "", nil, true
	}
	return fn.Value, name, "", "", nil, true
}

// checkQuantifiers validates the quantifier forms in a guard or effect
// block and records each distinct use. A one-argument form needs an
// [N]Bool field; a two-argument form needs an [N]R field with R a declared
// record whose named field is Bool.
func (m *protocolMachine) checkQuantifiers(node ast.Node, where string, report func(code string, node ast.Node, format string, args ...interface{})) bool {
	ok := true
	fieldTypes := map[string]ast.Expression{}
	if m.decl.Data != nil {
		for _, f := range m.decl.Data.FieldOrder {
			fieldTypes[f.Name] = f.Value
		}
	}
	seen := map[string]bool{}
	for _, q := range m.quantifiers {
		seen[q.helperName("")] = true
	}
	rewriteExpressions(node, func(e ast.Expression) ast.Expression {
		call, isCall := e.(*ast.InvocationExpression)
		if !isCall {
			return nil
		}
		fn, isIdent := call.Function.(*ast.Identifier)
		if !isIdent || fn == nil || !quantifierForms[fn.Value] {
			return nil
		}
		form, field, sub, binder, pred, _ := quantifierCallFull(e)
		if field == "" {
			report(CodeProtocolShape, e, "%s: %s takes data.field (an [N]Bool field), data.field, sub (an [N]R field and a Bool field of R), or data.field, x, predicate (x bound to each element)", where, form)
			ok = false
			return nil
		}
		typ, declared := fieldTypes[field]
		if !declared {
			report(CodeProtocolShape, e, "%s: %s over data.%s, which data does not declare", where, form, field)
			ok = false
			return nil
		}
		length, element, isArray := arrayShape(typ)
		if !isArray {
			report(CodeProtocolShape, e, "%s: %s over data.%s, which is not a fixed array", where, form, field)
			ok = false
			return nil
		}
		if pred != nil {
			// The predicate form: the binder is a fresh name, and the
			// predicate reads only the element and data (no payload, no
			// nested quantifier), so the helper's one parameter suffices.
			if binder == "data" || binder == "state" || binder == "step" || fieldTypes[binder] != nil {
				report(CodeProtocolShape, e, "%s: %s over data.%s binds %s, which is not a fresh name", where, form, field, binder)
				ok = false
				return nil
			}
			if reason := predicateShape(pred, binder, m.refinements); reason != "" {
				report(CodeProtocolShape, e, "%s: %s over data.%s: the predicate %s", where, form, field, reason)
				ok = false
				return nil
			}
			key := predicateKey(form, field, binder, pred)
			if !seen[key] {
				seen[key] = true
				m.quantifiers = append(m.quantifiers, quantifierUse{form: form, field: field, length: length, binder: binder, pred: pred, element: element, ordinal: m.predicateOrdinal(), key: key})
			}
			return nil
		}
		if sub == "" {
			if element != "Bool" {
				report(CodeProtocolShape, e, "%s: %s over data.%s needs an [N]Bool field; name the Bool field of its %s elements as a second argument", where, form, field, element)
				ok = false
				return nil
			}
		} else {
			record, isRecord := declaredRecord(m.records, element)
			if !isRecord {
				report(CodeProtocolShape, e, "%s: %s over data.%s, %s: %s is not a declared record", where, form, field, sub, element)
				ok = false
				return nil
			}
			subType, hasSub := record.Fields[sub]
			subIdent, isIdent := subType.(*ast.Identifier)
			if !hasSub || !isIdent || subIdent.Value != "Bool" {
				report(CodeProtocolShape, e, "%s: %s over data.%s, %s: %s has no Bool field %s", where, form, field, sub, element, sub)
				ok = false
				return nil
			}
		}
		use := quantifierUse{form: form, field: field, sub: sub, length: length}
		if !seen[use.helperName("")] {
			seen[use.helperName("")] = true
			m.quantifiers = append(m.quantifiers, use)
		}
		return nil
	})
	return ok
}

// rewriteQuantifiers replaces quantifier forms in a cloned guard or effect
// block with calls to the projected helpers, which take the data record.
func (m *protocolMachine) rewriteQuantifiers(node ast.Node, prefix string, s *synth) {
	rewriteExpressions(node, func(e ast.Expression) ast.Expression {
		form, field, sub, binder, pred, isQuantifier := quantifierCallFull(e)
		if !isQuantifier || field == "" {
			return nil
		}
		if pred != nil {
			key := predicateKey(form, field, binder, pred)
			for _, q := range m.quantifiers {
				if q.key == key {
					return s.callOfHelper(q.helperName(prefix), s.id("data"))
				}
			}
			return nil
		}
		use := quantifierUse{form: form, field: field, sub: sub}
		return s.callOfHelper(use.helperName(prefix), s.id("data"))
	})
}

// quantifierHelpers projects one bounded helper per quantifier use, as
// parsed Oak: `name_count_acks: (data: NameData): u32` folds the array.
func (m *protocolMachine) quantifierHelpers(prefix, dataType string) []ast.Statement {
	var out []ast.Statement
	for _, q := range m.quantifiers {
		element := fmt.Sprintf("data.%s[i]", q.field)
		if q.sub != "" {
			element += "." + q.sub
		}
		bind := ""
		if q.pred != nil {
			// The element is bound and the predicate, spliced in after
			// parsing, reads it: `x: Peer = data.peers[i]`. The text binds
			// it under a name of the compiler's, and the name the program
			// gave it is written on the declaration once the helper's own
			// locals have the compiler's spelling: the text does not hold
			// the program's name beside them. With the name in the text,
			// `count(data.peers, i, i.acked)` declared the element under
			// the name of the helper's index, and the program was refused
			// for a second declaration it never wrote.
			bind = fmt.Sprintf("    %s: %s = data.%s[i]\n", quantifierElementPlace, q.element, q.field)
			element = "__oak_predicate"
		}
		var src string
		switch q.form {
		case "count":
			src = fmt.Sprintf("%s: (data: %s): u32 {\n  n: u32 = u32(0)\n  i: u32 = u32(0)\n  while i < u32(%d) {\n%s    %s ? { n = n + u32(1) } | { }\n    i = i + u32(1)\n  }\n  n\n}\n", q.helperName(prefix), dataType, q.length, bind, element)
		case "all":
			src = fmt.Sprintf("%s: (data: %s): Bool {\n  ok: Bool = true\n  i: u32 = u32(0)\n  while i < u32(%d) {\n%s    ok = ok && %s\n    i = i + u32(1)\n  }\n  ok\n}\n", q.helperName(prefix), dataType, q.length, bind, element)
		case "any":
			src = fmt.Sprintf("%s: (data: %s): Bool {\n  found: Bool = false\n  i: u32 = u32(0)\n  while i < u32(%d) {\n%s    found = found || %s\n    i = i + u32(1)\n  }\n  found\n}\n", q.helperName(prefix), dataType, q.length, bind, element)
		case "none":
			src = fmt.Sprintf("%s: (data: %s): Bool {\n  ok: Bool = true\n  i: u32 = u32(0)\n  while i < u32(%d) {\n%s    ok = ok && !%s\n    i = i + u32(1)\n  }\n  ok\n}\n", q.helperName(prefix), dataType, q.length, bind, element)
		}
		if m.decl.Exported {
			src = "pub " + src
		}
		// The helper's own locals take the compiler's spelling before the
		// predicate is spliced in; `data` and the element are what the
		// predicate reads.
		declaration, parsed := parseGeneratedDeclaration(src, "data", quantifierElementPlace)
		if !parsed {
			continue
		}
		if q.pred != nil {
			nameQuantifierElement(declaration, q.binder)
			pred := q.pred
			rewriteExpressions(declaration, func(e ast.Expression) ast.Expression {
				if ident, isIdent := e.(*ast.Identifier); isIdent && ident.Value == "__oak_predicate" {
					return cloneExpression(pred)
				}
				return nil
			})
		}
		out = append(out, declaration)
	}
	return out
}

// quantifierElementPlace stands in the text of a quantifier's helper where
// the element of a predicate form is declared.
const quantifierElementPlace = "__oak_element"

// nameQuantifierElement gives the element of a helper the name the program
// bound it under.
func nameQuantifierElement(helper ast.Statement, name string) {
	walkSyntax(reflect.ValueOf(helper), func(node any) bool {
		if declaration, isDeclaration := node.(*ast.VariableDeclaration); isDeclaration && declaration.Name != nil && declaration.Name.Value == quantifierElementPlace {
			declaration.Name.Value = name
			declaration.Name.Token.Literal = name
		}
		return true
	})
}

// predicateOrdinal numbers the next predicate form of the machine.
func (m *protocolMachine) predicateOrdinal() int {
	n := 0
	for _, q := range m.quantifiers {
		if q.pred != nil {
			n++
		}
	}
	return n + 1
}

// predicateShape checks a predicate form's body: it reads the bound
// element and data, applies operators and width conversions, and nothing
// else — no payload, no step, no nested quantifier — so it is one fold
// over the array in both gates. It returns the reason it does not fit.
func predicateShape(pred ast.Expression, binder string, refinements map[string]*ast.ADTType) string {
	reason := ""
	var walk func(e ast.Expression, callee bool)
	walk = func(e ast.Expression, callee bool) {
		if reason != "" || e == nil {
			return
		}
		switch n := e.(type) {
		case *ast.Identifier:
			if callee {
				_, refined := refinements[n.Value]
				if !conversionNames[n.Value] && !refined {
					reason = fmt.Sprintf("calls %s; only width conversions apply inside it", n.Value)
				}
				return
			}
			if n.Value != binder && n.Value != "data" {
				reason = fmt.Sprintf("reads %s; it may read only %s and data", n.Value, binder)
			}
		case *ast.InvocationExpression:
			if _, _, _, isQuantifier := quantifierCall(n); isQuantifier {
				reason = "nests a quantifier form"
				return
			}
			walk(n.Function, true)
			for _, arg := range n.Arguments {
				walk(arg, false)
			}
		case *ast.IndexExpression:
			walk(n.Left, false)
			if !n.Dot {
				walk(n.Index, false)
			}
		case *ast.InfixExpression:
			walk(n.Left, false)
			walk(n.Right, false)
		case *ast.PrefixExpression:
			walk(n.Right, false)
		case *ast.IntegerLiteral, *ast.Boolean, *ast.VariantExpression:
		default:
			reason = fmt.Sprintf("contains %T, which the predicate form does not admit", e)
		}
	}
	walk(pred, false)
	return reason
}

// livenessPredicates projects the two sides of every `eventually` entry as
// Bool functions over the state (and data) — `prefix_liveK_from`,
// `prefix_liveK_to` (ProtocolLivenessName) — a state name as the test
// that the state is it, a data expression with the quantifier rewriting a
// guard gets. `oak prove` evaluates them on the reachable states
// (docs/spec/125-verification.md section 2b).
func (m *protocolMachine) livenessPredicates(s *synth, prefix, stateType, dataType string, withData, exported bool, isState func(string) ast.Expression) []ast.Statement {
	var out []ast.Statement
	for k, entry := range m.decl.Liveness {
		for _, side := range []struct {
			suffix string
			term   ast.Expression
		}{{"from", entry.From}, {"to", entry.Target}} {
			if side.term == nil {
				continue
			}
			var body ast.Expression
			if state, isName := livenessState(side.term); isName {
				body = isState(state)
			} else {
				holder := &ast.ExpressionStatement{Expression: cloneExpression(side.term)}
				m.rewriteQuantifiers(holder, prefix, s)
				body = holder.Expression
			}
			params := []*ast.FunctionParameter{s.param("state", s.id(stateType))}
			if withData {
				params = append(params, s.programParam("data", s.id(dataType)))
			}
			fn := s.fnExpr(ProtocolLivenessName(m.name, k+1, side.suffix), params, s.id("Bool"), body)
			fn.Exported = exported
			out = append(out, fn)
		}
	}
	return out
}

// ProtocolLivenessName names the projected predicate of one side ("from"
// or "to") of the k-th (1-based) `eventually` entry of a protocol.
func ProtocolLivenessName(protocol string, k int, side string) string {
	return fmt.Sprintf("%s_live%d_%s", ProtocolPrefix(protocol), k, side)
}

// variantName spells a transition name as its step variant: inject -> Inject.
// Transitions are named like functions; variants are named like types, and a
// lowercase `.inject` in argument position would read as a field accessor.
func variantName(transition string) string {
	if transition == "" {
		return transition
	}
	return strings.ToUpper(transition[:1]) + transition[1:]
}

// snakeCase spells CamelCase as snake_case for the generated functions:
// VirtualIrq -> virtual_irq.
// ProtocolPrefix is the snake_case prefix of a protocol's projected
// functions: `Turnstile` -> `turnstile` (docs/spec/112-protocols.md §2).
//
// The declaration of a protocol of a package that is not the root carries
// the package's internal name for it after the lowering (lowerProtocols),
// and what it projects are members of the package under their internal
// names (ProtocolProjection). For such a name the prefix is that of the
// functions' second names (protocolSecondNames), so that a reader that
// writes `ProtocolPrefix(decl.Name.Value) + "_legal"` finds a function
// that calls the member, as it found the member while a projection's name
// was the same in every package.
func ProtocolPrefix(name string) string {
	if path, member, internal := modules.Demangle(name); internal && path != "" && member != "" {
		return protocolSecondNames + modules.Escape(path) + modules.Separator + snakeCase(member)
	}
	return snakeCase(name)
}

// protocolSecondNames begins the second name of a function that a protocol
// of a package that is not the root projects: the prefix, the package's
// escaped path, the separator, and the name the source spells the
// projection by (`__oak_protocol__example_dcom_sm__virtual_irq_legal`).
//
// A program cannot write such a name: it holds the reserved sequence. It
// meets no other name the compiler makes: it begins with the separator,
// which no member's internal name does (a package has a path), and no
// other family of generated names begins with this prefix
// (TestASecondNameOfAProjectionMeetsNoOtherName). And two of them are one
// name only for one projection: an escaped path holds no separator, so
// the first one after the prefix ends the path, and what follows is a
// projected name, of which a package has each once (lowerProtocols).
const protocolSecondNames = "__oak_protocol__"

// ProtocolProjection is the name, in the elaborated program, of what a
// protocol projects under the spelling `<Name><suffix>` (a type: suffix
// "State") or `<name><suffix>` (a function: suffix "_legal"): the
// spelling itself for a protocol of the root, and the package's internal
// name for it elsewhere. It is the one place that says where a projection
// stands: a reader of a protocol asks it, and does not make the name from
// the declaration's (docs/spec/112-protocols.md section 2).
func ProtocolProjection(decl *ast.ProtocolDeclaration, suffix string) string {
	path, name := protocolPackage(decl)
	written := name + suffix
	if strings.HasPrefix(suffix, "_") {
		written = snakeCase(name) + suffix
	}
	if path == "" {
		return written
	}
	return modules.Mangle(path, written)
}

// ProtocolName is the name the source gives a protocol, whichever package
// declares it.
func ProtocolName(decl *ast.ProtocolDeclaration) string {
	_, name := protocolPackage(decl)
	return name
}

// protocolPackage is the package of a protocol that is not the root's,
// and the name its source gives it. The declaration of such a protocol
// carries the internal name after the lowering.
func protocolPackage(decl *ast.ProtocolDeclaration) (path, name string) {
	if decl == nil || decl.Name == nil {
		return "", ""
	}
	if path, member, internal := modules.Demangle(decl.Name.Value); internal && path != "" && member != "" {
		return path, member
	}
	return "", decl.Name.Value
}

func snakeCase(name string) string {
	var out strings.Builder
	for i, r := range name {
		if unicode.IsUpper(r) {
			if i > 0 {
				out.WriteByte('_')
			}
			out.WriteRune(unicode.ToLower(r))
		} else {
			out.WriteRune(r)
		}
	}
	return out.String()
}

// analyzeProtocol checks one declaration and returns its machine.
func analyzeProtocol(decl *ast.ProtocolDeclaration, report func(code string, node ast.Node, format string, args ...interface{})) (*protocolMachine, bool) {
	return analyzeProtocolWith(decl, nil, report)
}

// analyzeProtocolWith is analyzeProtocol with the program's record
// declarations, which array-of-records data and two-argument quantifier
// forms need.
func analyzeProtocolWith(decl *ast.ProtocolDeclaration, records map[string]*ast.RecordLiteral, report func(code string, node ast.Node, format string, args ...interface{})) (*protocolMachine, bool) {
	return analyzeProtocolDecls(decl, ProtocolDeclarations{Records: records}, report)
}

// payloadScalar resolves a payload or payload-field type name to the
// command scalar that carries it: the name itself, or the base of a
// refinement of u8 or u16 (a u32 base is too wide for the typed-command
// generator to scan, and Bool has no refinements).
func (m *protocolMachine) payloadScalar(name string) (base string, refined bool, ok bool) {
	if _, scalar := commandScalars[name]; scalar {
		return name, false, true
	}
	if decl, isRefinement := declaredRefinement(m.refinements, name); isRefinement {
		base := refinementBase(decl)
		if base == "u8" || base == "u16" {
			return base, true, true
		}
	}
	return "", false, false
}

func analyzeProtocolDecls(decl *ast.ProtocolDeclaration, decls ProtocolDeclarations, report func(code string, node ast.Node, format string, args ...interface{})) (*protocolMachine, bool) {
	ok := true
	m := &protocolMachine{decl: decl, name: decl.Name.Value, records: decls.Records, refinements: decls.Refinements}
	if m.records == nil {
		m.records = map[string]*ast.RecordLiteral{}
	}
	if m.refinements == nil {
		m.refinements = map[string]*ast.ADTType{}
	}
	bindProtocolCalls(decl, m.refinements)
	seen := map[string]bool{}
	stateNodes := map[string]*ast.Identifier{}
	addState := func(id *ast.Identifier) {
		if !seen[id.Value] {
			seen[id.Value] = true
			stateNodes[id.Value] = id
			m.states = append(m.states, id.Value)
			if r := []rune(id.Value); len(r) > 0 && !unicode.IsUpper(r[0]) {
				report(CodeProtocolShape, id, "state %s: states are spelled like variants, with an initial capital", id.Value)
				ok = false
			}
		}
	}
	if decl.Initial == nil {
		report(CodeProtocolShape, decl.Name, "protocol %s declares no initial state (`initial S`)", decl.Name.Value)
		ok = false
	} else {
		m.initial = decl.Initial.Value
		addState(decl.Initial)
	}
	if len(decl.Transitions) == 0 {
		report(CodeProtocolShape, decl.Name, "protocol %s declares no transitions", decl.Name.Value)
		ok = false
	}
	if (decl.Data == nil) != (decl.Init == nil) {
		report(CodeProtocolShape, decl.Name, "protocol %s declares `data` and `init` together or not at all", decl.Name.Value)
		ok = false
	}
	if decl.Data != nil && decl.Init != nil {
		fields := map[string]bool{}
		for _, f := range decl.Data.FieldOrder {
			fields[f.Name] = true
			// The control state is the module's `state` variable and the
			// projection's `state` parameter; a field of that name would
			// shadow both.
			if f.Name == "state" || f.Name == "step" || f.Name == "data" {
				report(CodeProtocolShape, decl.Data, "protocol %s: data field %s is reserved by the projection (the control state, the step, the record)", decl.Name.Value, f.Name)
				ok = false
			}
		}
		for _, f := range decl.Init.FieldOrder {
			if !fields[f.Name] {
				report(CodeProtocolShape, decl.Init, "protocol %s: init names %s, which data does not declare", decl.Name.Value, f.Name)
				ok = false
			}
		}
		for _, f := range decl.Data.FieldOrder {
			if _, set := decl.Init.Fields[f.Name]; !set {
				report(CodeProtocolShape, decl.Init, "protocol %s: init does not set %s", decl.Name.Value, f.Name)
				ok = false
			}
		}
	}
	steps := map[string]*protocolStep{}
	pairs := map[string]bool{}
	guarded := map[string]bool{}
	defer func() {
		// Fairness names declared steps; liveness names reached states or
		// Bool data expressions in the guard subset (checked after the
		// transitions, which declare both).
		for _, f := range decl.Fairness {
			if _, known := steps[f.Step.Value]; !known {
				report(CodeProtocolShape, f.Step, "fairness names step %s, which protocol %s does not declare", f.Step.Value, decl.Name.Value)
				ok = false
			}
		}
		reachable := m.reachableStates()
		for _, l := range decl.Liveness {
			for _, side := range []ast.Expression{l.From, l.Target} {
				if side == nil {
					continue
				}
				if state, isState := livenessState(side); isState {
					if !reachable[state] {
						report(CodeProtocolShape, side, "eventually names state %s, which protocol %s does not reach", state, decl.Name.Value)
						ok = false
					}
					continue
				}
				if decl.Data == nil {
					report(CodeProtocolShape, side, "eventually refers to data, but protocol %s declares none", decl.Name.Value)
					ok = false
					continue
				}
				if !m.checkQuantifiers(&ast.ExpressionStatement{Expression: side}, "eventually", report) {
					ok = false
				}
			}
		}
	}()
	for _, t := range decl.Transitions {
		addState(t.From)
		addState(t.To)
		if t.Param != nil {
			// A payload is one command scalar, or a declared record whose
			// fields are command scalars (docs/spec/112-protocols.md
			// section 1): the shape typed test commands carry, quantified
			// as a record set in the model-checker module.
			typeName, isIdent := t.Param.Type.(*ast.Identifier)
			if !isIdent {
				report(CodeProtocolShape, t.Param.Name, "transition %s: a payload is one of u8, u16, u32, Bool, or a record of those", t.Name.Value)
				ok = false
			} else if _, _, scalar := m.payloadScalar(typeName.Value); !scalar {
				if record, isRecord := declaredRecord(m.records, typeName.Value); isRecord {
					for _, field := range record.FieldOrder {
						fieldType, fieldIsIdent := field.Value.(*ast.Identifier)
						if _, _, fieldScalar := m.payloadScalar(fieldTypeName(fieldType, fieldIsIdent)); !fieldScalar {
							report(CodeProtocolShape, t.Param.Type, "transition %s: payload record %s: field %s is %s; a record payload's fields are u8, u16, u32, Bool, or a refinement of u8 or u16", t.Name.Value, typeName.Value, field.Name, field.Value.String())
							ok = false
						}
					}
				} else {
					report(CodeProtocolShape, t.Param.Type, "transition %s: payload type %s is not one of u8, u16, u32, Bool, or a declared record of those (a refinement of u8 or u16 is admitted too)", t.Name.Value, typeName.Value)
					ok = false
				}
			}
		}
		if t.Param != nil && reservedPayloadName(t.Param.Name.Value) {
			// The projections bind the state, the step, the data record,
			// the handle, and the monitor under these names, and their
			// own locals under the oak_ prefix; a payload of the same name
			// would capture a generated reference (section 2).
			report(CodeProtocolShape, t.Param.Name, "transition %s: payload name %s is reserved by the projection (state, step, data, handle, m, and names starting with oak_)", t.Name.Value, t.Param.Name.Value)
			ok = false
		}
		if t.Callable != nil && t.Guard != nil {
			// The resource checker reads the callable's contract, never a
			// guard; a guarded via line would be enforced by the dynamic
			// projection alone (section 5).
			report(CodeProtocolShape, t.Guard, "transition %s: a `via` line carries no `when` guard; the callable's contract decides the step", t.Name.Value)
			ok = false
		}
		if t.Callable != nil && len(decl.Resources) == 0 {
			report(CodeProtocolShape, t.Callable, "transition %s names a callable, but protocol %s governs no resource type (`resource T`)", t.Name.Value, decl.Name.Value)
			ok = false
		}
		// The indexes of the effect are read in order (readEffect): one
		// that reads what an earlier statement stored is a constant where
		// the stored value is one.
		reader := newSynth(helperContext(decl.Name.Token.SemanticContext, m.name+"Effect"), generatedFor(decl.Name, "protocol %s", m.name))
		reading := m.readEffect(reader, t)
		for _, use := range append(m.dataIndexes(t.Guard), reading.indexes...) {
			value, isLiteral := literalIndex(use.index)
			switch {
			case !isLiteral || value < use.length:
			case use.inOrder:
				report(CodeProtocolShape, use.written, "transition %s: index %d is out of range for a field of %d elements: the index %s is %d as the statements before it leave it", t.Name.Value, value, use.length, use.writtenAs, value)
				ok = false
			default:
				report(CodeProtocolShape, use.index, "transition %s: index %d is out of range for a field of %d elements", t.Name.Value, value, use.length)
				ok = false
			}
		}
		// A line bounds its indexes in its guard, which is evaluated before
		// the effect (lineGuard). An index that names what an arm or a
		// function of the effect binds has no bound that can stand there.
		for _, refusal := range reading.refusals {
			report(CodeProtocolShape, refusal.node, "transition %s: the index %s of the effect %s; a line bounds its indexes in its guard, which is evaluated before the effect: write the index over the payload and data, or give the case a line of its own with its condition as the guard", t.Name.Value, refusal.index, refusal.message)
			ok = false
		}
		if t.Guard != nil {
			m.guardBounds(reader, cloneExpression(t.Guard), func(index ast.Expression, name string) {
				if name == guardStores {
					report(CodeProtocolShape, index, "transition %s: the index %s of the guard holds a statement that stores or assigns: its bound would make it before the guard makes it again: write the statement outside the index", t.Name.Value, index.String())
				} else if name == guardRefers {
					report(CodeProtocolShape, index, "transition %s: the index %s of the guard takes a reference: its bound would take it before the guard takes it again, and what a call does through it would be done twice: write the call outside the index", t.Name.Value, index.String())
				} else if name != "" {
					report(CodeProtocolShape, index, "transition %s: the index %s of the guard names %s, which a quantifier of the guard binds; a line bounds its indexes in front of its guard, where the name is not the quantifier's: write the index over the payload and data", t.Name.Value, index.String(), name)
				} else {
					report(CodeProtocolShape, index, "transition %s: the index %s stands under an arm of the guard that yields no Bool, so its bound cannot stand with the arm: write the comparison inside the arm", t.Name.Value, index.String())
				}
				ok = false
			})
		}
		if decl.Data == nil && mentionsIdentifier(t.Guard, "data") || decl.Data == nil && t.Effects != nil && mentionsIdentifier(t.Effects, "data") {
			report(CodeProtocolShape, t.Name, "transition %s refers to data, but protocol %s declares none", t.Name.Value, decl.Name.Value)
			ok = false
		}
		if t.Guard != nil && !m.checkQuantifiers(&ast.ExpressionStatement{Expression: t.Guard}, fmt.Sprintf("transition %s: guard", t.Name.Value), report) {
			ok = false
		}
		if t.Effects != nil && !m.checkQuantifiers(t.Effects, fmt.Sprintf("transition %s: effects", t.Name.Value), report) {
			ok = false
		}
		key := t.Name.Value + "\x00" + t.From.Value
		if pairs[key] && (!guarded[key] || t.Guard == nil) {
			report(CodeProtocolShape, t.Name, "transition %s from %s is declared twice; several lines from one state must each carry a `when` guard", t.Name.Value, t.From.Value)
			ok = false
			continue
		}
		pairs[key] = true
		guarded[key] = t.Guard != nil
		step, exists := steps[t.Name.Value]
		if !exists {
			step = &protocolStep{name: t.Name.Value, payload: t.Param, node: t}
			steps[t.Name.Value] = step
			m.steps = append(m.steps, step)
		} else if !sameOptionalParam(step.payload, t.Param) {
			report(CodeProtocolShape, t.Name, "transition %s carries a different payload than its earlier line", t.Name.Value)
			ok = false
		}
		step.from = append(step.from, t.From.Value)
		step.to = append(step.to, t.To.Value)
		step.lines = append(step.lines, t)
	}
	if ok && decl.Initial != nil {
		reachable := false
		for _, t := range decl.Transitions {
			if t.From.Value == m.initial {
				reachable = true
			}
		}
		if !reachable {
			report(CodeProtocolShape, decl.Initial, "protocol %s: no transition leaves the initial state %s", decl.Name.Value, m.initial)
			ok = false
		}
	}
	if ok && decl.Initial != nil {
		// Every state is reached from the initial one by some path of
		// transitions: a state no path reaches is a machine the model
		// checker never explores, a theorem that holds vacuously, and a
		// monitor that never moves (section 1).
		reached := m.reachableStates()
		for _, state := range m.states {
			if !reached[state] {
				report(CodeProtocolShape, stateNodes[state], "protocol %s: no path of transitions leads from %s to state %s", decl.Name.Value, m.initial, state)
				ok = false
			}
		}
	}
	return m, ok
}

// reachableStates is the set of states some path of transitions reaches
// from the initial state, the initial state included.
func (m *protocolMachine) reachableStates() map[string]bool {
	reached := map[string]bool{}
	if m.initial == "" {
		return reached
	}
	reached[m.initial] = true
	frontier := []string{m.initial}
	for len(frontier) > 0 {
		from := frontier[0]
		frontier = frontier[1:]
		for _, t := range m.decl.Transitions {
			if t.From.Value == from && !reached[t.To.Value] {
				reached[t.To.Value] = true
				frontier = append(frontier, t.To.Value)
			}
		}
	}
	return reached
}

// reservedPayloadName reports whether a payload parameter name is one the
// projections bind themselves (docs/spec/112-protocols.md section 2): the
// state, the step, the data record or span, the static handle, the
// monitor span, and the generated locals under the oak_ prefix.
func reservedPayloadName(name string) bool {
	switch name {
	case "state", "step", "data", "handle", "m":
		return true
	}
	return strings.HasPrefix(name, "oak_")
}

// dataIndex is one index into an [N]T data path a line reads or stores:
// `data.f[i]`, `data.f[i].sub`, `data.replicas[i].log[j]` (two uses).
type dataIndex struct {
	index  ast.Expression
	length int64
	// inOrder marks an index of an effect that reads what a statement
	// before it stored or declared (readEffect): the index is evaluated
	// where the statement is, under the line's guard. written is then the
	// index where the effect writes it, and writtenAs its text there:
	// index itself is what the reading made of it.
	inOrder   bool
	written   ast.Node
	writtenAs string
}

// dataIndexes collects every index into an array data path in the given
// subtrees, in walk order, one per distinct spelling.
func (m *protocolMachine) dataIndexes(nodes ...ast.Node) []dataIndex {
	var out []dataIndex
	seen := map[string]bool{}
	for _, node := range nodes {
		if node == nil {
			continue
		}
		visitIndexExpressions(node, func(idx *ast.IndexExpression) {
			if idx.Dot {
				return
			}
			length, _, isArray := arrayShape(m.dataPathType(idx.Left))
			if !isArray {
				return
			}
			key := fmt.Sprintf("%s<%d", idx.Index.String(), length)
			if !seen[key] {
				seen[key] = true
				out = append(out, dataIndex{index: idx.Index, length: length})
			}
		})
	}
	return out
}

// visitIndexExpressions calls f on every index expression of a subtree in
// post-order, including a store's target, which is a concrete pointer
// rather than an expression slot and so invisible to rewriteExpressions.
func visitIndexExpressions(node ast.Node, f func(*ast.IndexExpression)) {
	var walk func(v reflect.Value)
	walk = func(v reflect.Value) {
		switch v.Kind() {
		case reflect.Interface, reflect.Pointer:
			if v.IsNil() {
				return
			}
			idx, isIdx := v.Interface().(*ast.IndexExpression)
			walk(v.Elem())
			// Post-order: the indexes inside a path are reported before
			// the path's own, so a bound is checked only after the
			// bounds its index expression relies on.
			if isIdx && v.Kind() == reflect.Pointer {
				f(idx)
			}
		case reflect.Struct:
			for i := 0; i < v.NumField(); i++ {
				if v.Type().Field(i).IsExported() && !ast.MapRepeatsOrder(v, i) {
					walk(v.Field(i))
				}
			}
		case reflect.Slice:
			for i := 0; i < v.Len(); i++ {
				walk(v.Index(i))
			}
		case reflect.Map:
			iter := v.MapRange()
			for iter.Next() {
				walk(iter.Value())
			}
		}
	}
	walk(reflect.ValueOf(node))
}

// dataPathType is the declared type of a data path (`data.f`, `data.f[i]`,
// `data.f[i].sub`, ...), nil for anything else.
func (m *protocolMachine) dataPathType(e ast.Expression) ast.Expression {
	idx, isIdx := e.(*ast.IndexExpression)
	if !isIdx || m.decl.Data == nil {
		return nil
	}
	if idx.Dot {
		field, isIdent := idx.Index.(*ast.Identifier)
		if !isIdent {
			return nil
		}
		if root, isRoot := idx.Left.(*ast.Identifier); isRoot {
			if root.Value != "data" {
				return nil
			}
			return m.decl.Data.Fields[field.Value]
		}
		if element, isIdent := m.dataPathType(idx.Left).(*ast.Identifier); isIdent {
			if record, isRecord := declaredRecord(m.records, element.Value); isRecord {
				return record.Fields[field.Value]
			}
		}
		return nil
	}
	if _, element, isArray := arrayShape(m.dataPathType(idx.Left)); isArray {
		return &ast.Identifier{Value: element}
	}
	return nil
}

// literalIndex reads a constant index: an integer literal, possibly under
// a conversion (`u32(1)`). A call the checker binds to a refinement is not a
// conversion: it is a checked construction, and it may trap, so it is no
// constant index (docs/spec/20-types.md section 11.0c).
// literalIndex reads a constant index: an integer literal, possibly under
// a conversion (`u32(1)`).
func literalIndex(e ast.Expression) (int64, bool) {
	switch n := e.(type) {
	case *ast.IntegerLiteral:
		return n.Value, true
	case *ast.InvocationExpression:
		if fn, isIdent := n.Function.(*ast.Identifier); isIdent && conversionNames[fn.Value] && len(n.Arguments) == 1 {
			return literalIndex(n.Arguments[0])
		}
	}
	return 0, false
}

func (m *protocolMachine) literalIndex(e ast.Expression) (int64, bool) {
	switch n := e.(type) {
	case *ast.IntegerLiteral:
		return n.Value, true
	case *ast.InvocationExpression:
		if len(n.Arguments) == 1 && protocolConversion(n, m.refinements) {
			return m.literalIndex(n.Arguments[0])
		}
	}
	return 0, false
}

// lineGuard is a line's effective guard, freshly built: a bound `i <
// u32(N)` for every non-constant index `i` into an [N]T data path the
// line's guard or effects use, conjoined with the declared `when` guard
// (docs/spec/112-protocols.md section 1 "An index is bounded by its
// line"). Every reading of the declaration — name_legal and name_next, the
// static projection, the exclusivity theorems, the model-checker module —
// takes its guard from here, so an out-of-range step is illegal in all of
// them rather than a trap in some. nil when the line has neither.
//
// A bound says what the line will index, and it is evaluated where the
// index is:
//
//   - The bounds of the guard's own indexes come first, inner indexes
//     before the paths that use them, so evaluating the guard never
//     indexes out of range; a bound the guard also spells is stated twice
//     rather than trusted to be evaluated first. The bound of an index
//     that an arm of the guard binds stands at the head of that arm,
//     where its name means what the index reads.
//   - The guard is evaluated before the effect, so the bound of an index
//     of the effect is written over the record before the effect, with
//     what the statements before the index stored (readEffect,
//     compiler/protocol_effect.go). It stands behind the guard, in the
//     order of the statements: the effect evaluates its indexes and what
//     it stores under the guard, so a guard that keeps a statement from
//     trapping (`when data.d != 0 then { data.cells[n / data.d] = v }`)
//     keeps the bound from it, and name_legal says no where the guard
//     does. Where nothing traps the conjunction is the same either way.
//     A bound the guard's indexes already state is not stated again.
func (m *protocolMachine) lineGuard(s *synth, line *ast.ProtocolTransition) ast.Expression {
	var terms []ast.Expression
	seen := map[string]bool{}
	states := func(use dataIndex) bool {
		key := fmt.Sprintf("%s<%d", use.index.String(), use.length)
		if _, isLiteral := literalIndex(use.index); isLiteral || seen[key] {
			return false
		}
		seen[key] = true
		return true
	}
	var guard ast.Expression
	if line.Guard != nil {
		guard = cloneExpression(line.Guard)
		for _, use := range m.guardIndexes(s, guard) {
			if states(use) {
				terms = append(terms, s.lt(cloneExpression(use.index), s.u32(use.length)))
			}
		}
	}
	// The effect is read by a builder of its own: the reading writes more
	// than a line uses (the value of every store, for the module), and
	// what is not used must mint no token of this function's builder, or
	// the text around it would carry other tokens than it has without it.
	// What is used takes this builder's tokens (adopt).
	reader := newSynth(s.context+" effect", s.generated)
	var behind []ast.Expression
	for _, use := range m.readEffect(reader, line).indexes {
		if states(use) {
			behind = append(behind, s.lt(s.adopt(reader, cloneExpression(use.index)), s.u32(use.length)))
		}
	}
	if guard != nil {
		terms = append(terms, guard)
	}
	terms = append(terms, behind...)
	if len(terms) == 0 {
		return nil
	}
	return s.and(terms...)
}

// guardIndexes returns the indexes into [N]T data paths that a guard
// uses and whose bounds stand in front of it, and writes the bound of
// each index that an arm of the guard binds a name of at the head of that
// arm, in the guard given (a copy of the line's). unbounded, when not
// nil, is told an index whose bound has no place: one under an arm whose
// body the bound cannot be conjoined to (with no name), one whose text
// holds a statement that stores or assigns (with guardStores) or takes a
// reference to what it does not declare itself (with guardRefers), and one
// that reads a name a quantifier of the guard binds (with the name). A
// quantifier's binder may be spelled as an outer name is, so in front of
// the guard the index would read another binding; where the bound of such
// an index should stand is not decided, and the line is refused.
func (m *protocolMachine) guardIndexes(s *synth, guard ast.Expression) []dataIndex {
	front, _ := m.guardBounds(s, guard, nil)
	return front
}

func (m *protocolMachine) guardBounds(s *synth, guard ast.Expression, unbounded func(index ast.Expression, name string)) ([]dataIndex, ast.Expression) {
	var front []dataIndex
	// under are the arms the walk stands in, innermost last, each with
	// the names it binds and the bounds to write at its head.
	// A scope with no arm is a quantifier's: its names are the binders.
	type scope struct {
		arm    *ast.MatchArm
		names  map[string]bool
		bounds []dataIndex
	}
	var under []*scope
	var walk func(e ast.Expression)
	walk = func(e ast.Expression) {
		switch n := e.(type) {
		case nil:
			return
		case *ast.MatchExpression:
			walk(n.Scrutinee)
			for _, arm := range n.Arms {
				if arm == nil {
					continue
				}
				sc := &scope{arm: arm, names: map[string]bool{}}
				for _, name := range patternNames(arm.Pattern) {
					sc.names[name] = true
				}
				under = append(under, sc)
				walk(arm.Body)
				under = under[:len(under)-1]
				var terms []ast.Expression
				seen := map[string]bool{}
				for _, use := range sc.bounds {
					key := fmt.Sprintf("%s<%d", use.index.String(), use.length)
					if _, isLiteral := literalIndex(use.index); isLiteral || seen[key] {
						continue
					}
					seen[key] = true
					terms = append(terms, s.lt(cloneExpression(use.index), s.u32(use.length)))
				}
				if len(terms) > 0 {
					if !yieldsBool(arm.Body) {
						if unbounded != nil {
							unbounded(sc.bounds[0].index, "")
						}
						continue
					}
					arm.Body = s.and(append(terms, arm.Body)...)
				}
			}
			return
		case *ast.QuantifierExpression:
			// `forall (binders) { body }` and `exists`.
			sc := &scope{names: map[string]bool{}}
			for _, binder := range n.Binders {
				if binder != nil && binder.Name != nil {
					sc.names[binder.Name.Value] = true
				}
			}
			under = append(under, sc)
			if n.Body != nil {
				walk(n.Body)
			}
			under = under[:len(under)-1]
			return
		case *ast.InvocationExpression:
			// A quantifier form with a predicate, `any(data.f, x, pred)`:
			// x is bound in pred.
			if _, field, _, binder, predicate, isForm := quantifierCallFull(n); isForm && field != "" && predicate != nil {
				walk(n.Arguments[0])
				under = append(under, &scope{names: map[string]bool{binder: true}})
				walk(predicate)
				under = under[:len(under)-1]
				return
			}
		case *ast.IndexExpression:
			walk(n.Left)
			if n.Dot {
				return
			}
			walk(n.Index)
			length, _, isArray := arrayShape(m.dataPathType(n.Left))
			if !isArray {
				return
			}
			use := dataIndex{index: n.Index, length: length}
			if holdsAStore(n.Index) {
				// The bound is the index written again, and would make
				// the store before the guard makes it.
				if unbounded != nil {
					unbounded(n.Index, guardStores)
				}
				return
			}
			if takesAReference(n.Index) {
				// And would take the reference before the guard takes it.
				if unbounded != nil {
					unbounded(n.Index, guardRefers)
				}
				return
			}
			// The innermost scope that binds a name the index reads takes
			// the bound: an arm at its head, and a quantifier nowhere.
			for i := len(under) - 1; i >= 0; i-- {
				var names []string
				for name := range under[i].names {
					if mentionsIdentifier(n.Index, name) {
						names = append(names, name)
					}
				}
				if len(names) == 0 {
					continue
				}
				if under[i].arm == nil {
					sort.Strings(names)
					if unbounded != nil {
						unbounded(n.Index, names[0])
					}
					return
				}
				under[i].bounds = append(under[i].bounds, use)
				return
			}
			front = append(front, use)
			return
		}
		visitChildExpressions(e, walk)
	}
	walk(guard)
	// A record literal holds the value of a field in two places, and the
	// guard is a copy, which holds two nodes: the arm whose body was given
	// its bound is in one of them, and the checker reads the other.
	syncRecordFields(guard)
	return front, guard
}

// yieldsBool reports an expression that is a Bool by its form: a
// comparison, a conjunction, a negation, a literal.
func yieldsBool(e ast.Expression) bool {
	switch n := e.(type) {
	case *ast.Boolean:
		return true
	case *ast.PrefixExpression:
		return n.Operator == "!"
	case *ast.InfixExpression:
		switch n.Operator {
		case "==", "!=", "<", "<=", ">", ">=", "&&", "||":
			return true
		}
	}
	return false
}

// visitChildExpressions calls f on the expressions a node holds directly,
// the target of a store among them, which stands where no other
// expression can be put.
func visitChildExpressions(e ast.Expression, f func(ast.Expression)) {
	var fields func(v reflect.Value, top bool)
	fields = func(v reflect.Value, top bool) {
		switch v.Kind() {
		case reflect.Pointer:
			if v.IsNil() {
				return
			}
			if !top && v.CanInterface() {
				if target, isIndex := v.Interface().(*ast.IndexExpression); isIndex {
					f(target)
					return
				}
			}
			fields(v.Elem(), top)
		case reflect.Interface:
			if v.IsNil() {
				return
			}
			if !top && v.Type() == expressionType {
				f(v.Interface().(ast.Expression))
				return
			}
			fields(v.Elem(), top)
		case reflect.Struct:
			for i := 0; i < v.NumField(); i++ {
				if v.Type().Field(i).IsExported() {
					fields(v.Field(i), false)
				}
			}
		case reflect.Slice:
			for i := 0; i < v.Len(); i++ {
				fields(v.Index(i), false)
			}
		}
	}
	fields(reflect.ValueOf(e), true)
}

// lineGuardWithBindings is lineGuard with every match it holds bound to a
// Bool local first. The C backend has no operand position for a match on
// a sum type, and an effect's arm condition is one; the bindings are
// statements of the function the guard stands in.
func (m *protocolMachine) lineGuardWithBindings(s *synth, line *ast.ProtocolTransition) (ast.Expression, []ast.Statement) {
	guard := m.lineGuard(s, line)
	if guard == nil {
		return nil, nil
	}
	bindings, rewritten := hoistMatches(s, guard)
	return rewritten, bindings
}

// hoistMatches moves every match of a Bool expression into a Bool local,
// recursively through operators, calls and indexes. A match inside an arm
// is bound in that arm, where its binders are in scope.
func hoistMatches(s *synth, e ast.Expression) ([]ast.Statement, ast.Expression) {
	return hoistMatchesIn(s, e, true)
}

// hoistMatchesIn is hoistMatches with whether the expression's value is a
// Bool where it stands. A match in a comparison or an index yields the
// type of its arms, not Bool, so it is left as written rather than bound
// to a Bool local the checker would reject.
func hoistMatchesIn(s *synth, e ast.Expression, boolean bool) ([]ast.Statement, ast.Expression) {
	switch n := e.(type) {
	case *ast.MatchExpression:
		cloned := &ast.MatchExpression{BaseNode: n.BaseNode, Token: n.Token, Scrutinee: n.Scrutinee, Try: n.Try}
		_, scrutinee := hoistMatchesIn(s, n.Scrutinee, false)
		cloned.Scrutinee = scrutinee
		for _, arm := range n.Arms {
			if arm == nil {
				continue
			}
			bindings, body := hoistMatchesIn(s, arm.Body, boolean)
			if len(bindings) > 0 {
				statements := append([]ast.Statement{}, bindings...)
				body = s.block(append(statements, s.expr(body))...)
			}
			cloned.Arms = append(cloned.Arms, &ast.MatchArm{Token: arm.Token, Pattern: clonePattern(arm.Pattern), Body: body})
		}
		if !boolean {
			return nil, cloned
		}
		tok := s.tok(0, "oak_match")
		name := fmt.Sprintf("oak_match_%d", tok.Column)
		return []ast.Statement{s.decl(name, s.id("Bool"), cloned)}, s.id(name)
	case *ast.InfixExpression:
		operandBool := n.Operator == "&&" || n.Operator == "||"
		leftBindings, left := hoistMatchesIn(s, n.Left, operandBool)
		rightBindings, right := hoistMatchesIn(s, n.Right, operandBool)
		copied := *n
		copied.Left, copied.Right = left, right
		return append(leftBindings, rightBindings...), &copied
	case *ast.PrefixExpression:
		bindings, operand := hoistMatchesIn(s, n.Right, n.Operator == "!")
		copied := *n
		copied.Right = operand
		return bindings, &copied
	case *ast.InvocationExpression:
		copied := *n
		var bindings []ast.Statement
		args := make([]ast.Expression, len(n.Arguments))
		for i, arg := range n.Arguments {
			more, rewritten := hoistMatchesIn(s, arg, false)
			bindings = append(bindings, more...)
			args[i] = rewritten
		}
		copied.Arguments = args
		return bindings, &copied
	case *ast.IndexExpression:
		copied := *n
		leftBindings, left := hoistMatchesIn(s, n.Left, false)
		copied.Left = left
		if !n.Dot {
			indexBindings, index := hoistMatchesIn(s, n.Index, false)
			copied.Index = index
			return append(leftBindings, indexBindings...), &copied
		}
		return leftBindings, &copied
	}
	return nil, e
}

// effectScope is what an effect's statements have bound where an index is
// read: its locals with their values, substituted to expressions over the
// record, the payload and the globals. Names an arm of a match binds are
// not locals: the bound of an index that reads one is written inside that
// arm, where the name means the arm's storage.
type effectScope struct {
	locals map[string]ast.Expression
}

func (s *effectScope) clone() *effectScope {
	out := &effectScope{locals: map[string]ast.Expression{}}
	for name, value := range s.locals {
		out.locals[name] = value
	}
	return out
}

// conjoin is s.and of the non-nil terms, nil when there are none.
func conjoin(s *synth, terms ...ast.Expression) ast.Expression {
	kept := make([]ast.Expression, 0, len(terms))
	for _, term := range terms {
		if term != nil {
			kept = append(kept, term)
		}
	}
	if len(kept) == 0 {
		return nil
	}
	return s.and(kept...)
}

// guardPath is `path -> condition`, or condition when there is no path.
func guardPath(s *synth, path, condition ast.Expression) ast.Expression {
	if condition == nil {
		return nil
	}
	if path == nil {
		return condition
	}
	// A match is a statement-position value for the backends. As the arm of
	// a conditional it stays one; as an operand of || it would not be.
	if _, isMatch := condition.(*ast.MatchExpression); isMatch {
		return s.cond(path, condition, s.boolean(true))
	}
	return s.or(s.not(path), condition)
}

// substituteEffectLocals rewrites the local names of an effect to their
// values. Field labels and the member of a qualified name are labels, not
// reads of a local.
func substituteEffectLocals(e ast.Expression, locals map[string]ast.Expression) ast.Expression {
	if e == nil || len(locals) == 0 {
		return e
	}
	switch n := e.(type) {
	case *ast.Identifier:
		if value, bound := locals[n.Value]; bound {
			return cloneExpression(value)
		}
		return n
	case *ast.IndexExpression:
		copied := *n
		copied.Left = substituteEffectLocals(n.Left, locals)
		if !n.Dot {
			copied.Index = substituteEffectLocals(n.Index, locals)
		}
		return &copied
	case *ast.InvocationExpression:
		copied := *n
		copied.Function = substituteEffectLocals(n.Function, locals)
		args := make([]ast.Expression, len(n.Arguments))
		for i, arg := range n.Arguments {
			args[i] = substituteEffectLocals(arg, locals)
		}
		copied.Arguments = args
		return &copied
	case *ast.InfixExpression:
		copied := *n
		copied.Left = substituteEffectLocals(n.Left, locals)
		copied.Right = substituteEffectLocals(n.Right, locals)
		return &copied
	case *ast.PrefixExpression:
		copied := *n
		copied.Right = substituteEffectLocals(n.Right, locals)
		return &copied
	case *ast.MatchExpression:
		copied := *n
		copied.Scrutinee = substituteEffectLocals(n.Scrutinee, locals)
		return &copied
	}
	return e
}

// patternBinders lists the names a pattern binds.
func patternBinders(pattern ast.Pattern) []string {
	switch p := pattern.(type) {
	case *ast.BindingPattern:
		if p.Name != nil {
			return []string{p.Name.Value}
		}
	case *ast.VariantPattern:
		return patternBinders(p.Payload)
	}
	return nil
}

func clonePattern(pattern ast.Pattern) ast.Pattern {
	if pattern == nil {
		return nil
	}
	cloned, _ := cloneSyntax(reflect.ValueOf(pattern)).Interface().(ast.Pattern)
	return cloned
}

// effectCondition is the condition under which every index the effect
// reads is in range, as an expression over the record, the payload and the
// globals. path is the condition under which the statements run in the
// scope they stand in; an index an arm binds is bounded inside a copy of
// that arm's match, so the name it reads is the arm's.
func (m *protocolMachine) effectCondition(s *synth, node ast.Node, env *effectScope, path ast.Expression) ast.Expression {
	if node == nil {
		return nil
	}
	switch n := node.(type) {
	case *ast.BlockStatement:
		var terms []ast.Expression
		for _, stmt := range n.Statements {
			terms = append(terms, m.effectCondition(s, stmt, env, path))
		}
		return conjoin(s, terms...)
	case *ast.BlockExpression:
		return m.effectCondition(s, n.Block, env, path)
	case *ast.ExpressionStatement:
		return m.effectExpressionCondition(s, n.Expression, env, path)
	case *ast.VariableDeclaration:
		var terms []ast.Expression
		if n.Value != nil {
			terms = append(terms, m.effectExpressionCondition(s, n.Value, env, path))
			if n.Name != nil {
				env.locals[n.Name.Value] = substituteEffectLocals(n.Value, env.locals)
			}
		} else if n.Name != nil {
			env.locals[n.Name.Value] = s.intLit(0)
		}
		return conjoin(s, terms...)
	case *ast.AssignmentStatement:
		terms := m.effectExpressionCondition(s, n.Value, env, path)
		if n.Name != nil {
			if _, local := env.locals[n.Name.Value]; local {
				env.locals[n.Name.Value] = substituteEffectLocals(n.Value, env.locals)
			}
		}
		return terms
	case *ast.IndexAssignmentStatement:
		return conjoin(s,
			m.effectExpressionCondition(s, n.Target, env, path),
			m.effectExpressionCondition(s, n.Value, env, path))
	case *ast.ReturnStatement:
		return m.effectExpressionCondition(s, n.Value, env, path)
	case *ast.IfStatement:
		terms := []ast.Expression{m.effectExpressionCondition(s, n.Condition, env, path)}
		condition := substituteEffectLocals(cloneExpression(n.Condition), env.locals)
		thenEnv := env.clone()
		thenPath := conjoin(s, path, condition)
		terms = append(terms, m.effectCondition(s, n.Consequence, thenEnv, thenPath))
		elseEnv := env.clone()
		elsePath := conjoin(s, path, s.not(cloneExpression(condition)))
		terms = append(terms, m.effectCondition(s, n.Alternative, elseEnv, elsePath))
		return conjoin(s, terms...)
	case *ast.WhileStatement:
		terms := []ast.Expression{m.effectExpressionCondition(s, n.Condition, env, path)}
		condition := substituteEffectLocals(cloneExpression(n.Condition), env.locals)
		bodyEnv := env.clone()
		terms = append(terms, m.effectCondition(s, n.Body, bodyEnv, conjoin(s, path, condition)))
		return conjoin(s, terms...)
	}
	return nil
}

// effectExpressionCondition is effectCondition for one expression.
func (m *protocolMachine) effectExpressionCondition(s *synth, e ast.Expression, env *effectScope, path ast.Expression) ast.Expression {
	if e == nil {
		return nil
	}
	switch n := e.(type) {
	case *ast.Identifier, *ast.IntegerLiteral, *ast.Boolean, *ast.VariantExpression:
		return nil
	case *ast.IndexExpression:
		terms := m.effectExpressionCondition(s, n.Left, env, path)
		if !n.Dot {
			terms = conjoin(s, terms, m.effectExpressionCondition(s, n.Index, env, path))
		}
		length, _, isArray := arrayShape(m.dataPathType(n.Left))
		if !isArray || n.Dot {
			return terms
		}
		index := substituteEffectLocals(cloneExpression(n.Index), env.locals)
		if _, literal := m.literalIndex(index); literal {
			return terms
		}
		return conjoin(s, terms, guardPath(s, path, s.lt(index, s.u32(length))))
	case *ast.InvocationExpression:
		var terms []ast.Expression
		for _, arg := range n.Arguments {
			terms = append(terms, m.effectExpressionCondition(s, arg, env, path))
		}
		return conjoin(s, terms...)
	case *ast.InfixExpression:
		return conjoin(s,
			m.effectExpressionCondition(s, n.Left, env, path),
			m.effectExpressionCondition(s, n.Right, env, path))
	case *ast.PrefixExpression:
		return m.effectExpressionCondition(s, n.Right, env, path)
	case *ast.MatchExpression:
		return m.effectMatchCondition(s, n, env, path)
	case *ast.BlockExpression:
		return m.effectCondition(s, n.Block, env, path)
	case *ast.QuantifierExpression:
		inner := env.clone()
		binders := make([]*ast.FunctionParameter, 0, len(n.Binders))
		for _, binder := range n.Binders {
			if binder == nil {
				continue
			}
			copied := *binder
			binders = append(binders, &copied)
			if binder.Name != nil {
				delete(inner.locals, binder.Name.Value)
			}
		}
		if n.Body == nil {
			return nil
		}
		body := m.effectCondition(s, n.Body.Block, inner, nil)
		if body == nil {
			return nil
		}
		block := &ast.BlockStatement{Statements: []ast.Statement{&ast.ExpressionStatement{Expression: body}}}
		quantified := &ast.QuantifierExpression{BaseNode: n.BaseNode, Token: n.Token, Universal: true, Binders: binders, Body: &ast.BlockExpression{BaseNode: n.Body.BaseNode, Token: n.Body.Token, Block: block}}
		return guardPath(s, path, quantified)
	case *ast.RecordLiteral:
		var terms []ast.Expression
		for _, field := range n.FieldOrder {
			terms = append(terms, m.effectExpressionCondition(s, field.Value, env, path))
		}
		return conjoin(s, terms...)
	case *ast.ArrayLiteral:
		var terms []ast.Expression
		for _, element := range n.Elements {
			terms = append(terms, m.effectExpressionCondition(s, element, env, path))
		}
		return conjoin(s, terms...)
	}
	return nil
}

// effectMatchCondition is the condition of an index under a match: a copy
// of the match whose arm bodies are the conditions of their arms. An arm
// binds its names there, so a bound reads the arm's storage.
func (m *protocolMachine) effectMatchCondition(s *synth, match *ast.MatchExpression, env *effectScope, path ast.Expression) ast.Expression {
	terms := m.effectExpressionCondition(s, match.Scrutinee, env, path)
	scrutinee := substituteEffectLocals(cloneExpression(match.Scrutinee), env.locals)
	cloned := &ast.MatchExpression{BaseNode: match.BaseNode, Token: match.Token, Scrutinee: scrutinee, Try: match.Try}
	constrained := false
	for _, arm := range match.Arms {
		if arm == nil {
			continue
		}
		armEnv := env.clone()
		for _, name := range patternBinders(arm.Pattern) {
			delete(armEnv.locals, name)
		}
		body := m.effectCondition(s, arm.Body, armEnv, nil)
		if body == nil {
			body = s.boolean(true)
		} else {
			constrained = true
		}
		cloned.Arms = append(cloned.Arms, &ast.MatchArm{Token: arm.Token, Pattern: clonePattern(arm.Pattern), Body: body})
	}
	// An arm with no condition constrains nothing. When every arm is like
	// that the match is a tautology, and emitting it would add a redundant
	// conjunct and a hoisted Bool local to the projection.
	if !constrained {
		return terms
	}
	return conjoin(s, terms, guardPath(s, path, cloned))
}

// fieldTypeName is the spelling of a field's type when it is a plain name.
func fieldTypeName(ident *ast.Identifier, isIdent bool) string {
	if !isIdent || ident == nil {
		return ""
	}
	return ident.Value
}

func sameOptionalParam(a, b *ast.FunctionParameter) bool {
	if (a == nil) != (b == nil) {
		return false
	}
	if a == nil {
		return true
	}
	ta, okA := a.Type.(*ast.Identifier)
	tb, okB := b.Type.(*ast.Identifier)
	return okA && okB && ta.Value == tb.Value && a.Name.Value == b.Name.Value
}

// lowerProtocols replaces every protocol declaration with its projections and
// returns the resource protocol facts of `via`-bound transitions.
func lowerProtocols(tree *SyntaxTree) ([]typechecker.ResourceProtocolDeclaration, error) {
	program := tree.Root
	var diags []*diagnostic.Diagnostic
	report := func(code string, node ast.Node, format string, args ...interface{}) {
		diags = append(diags, diagnostic.NewDiagnosticFromNodeWithCode(node, "compiler", code, modules.DemangleText(fmt.Sprintf(format, args...))))
	}
	var resources []typechecker.ResourceProtocolDeclaration
	var out []ast.Statement
	found := false
	declared := map[string]bool{}
	projectedBy := map[string]string{}
	functions := map[string]*ast.FunctionStatement{}
	templates := recordTemplates(program.Statements)
	for _, stmt := range program.Statements {
		if name := declarationName(stmt); name != "" {
			declared[name] = true
		}
		if fn, isFunction := stmt.(*ast.FunctionStatement); isFunction && fn.Name != nil {
			if fn.Receiver == nil {
				functions[fn.Name.Value] = fn
			} else if receiver, isIdent := fn.Receiver.Type.(*ast.Identifier); isIdent {
				// Methods are known to the checker as Type::method; a via
				// clause spells them Type.method.
				functions[receiver.Value+"::"+fn.Name.Value] = fn
			}
		}
	}
	for _, stmt := range program.Statements {
		decl, isProtocol := stmt.(*ast.ProtocolDeclaration)
		if !isProtocol {
			out = append(out, stmt)
			continue
		}
		found = true
		// A protocol of a package that is not the root: its declaration
		// has the name the source gives it while it is analyzed and
		// projected (the module pass renames a declaration whose name is
		// a member, as a protocol's is where it projects its handle), and
		// the package's internal name for it after, as every member's
		// declaration has (ProtocolProjection, ProtocolPrefix).
		path := projectionPackage(tree, decl.Name)
		if _, written := protocolPackage(decl); decl.Name != nil {
			decl.Name.Value = written
		}
		// The package holds what the protocol projects where the module
		// pass could read the declaration among the package's own text
		// (projectedMembers). One it could not read there, a protocol
		// whose step carries a refinement of another package, keeps the
		// names of the whole build, as every protocol had.
		if path != "" {
			if _, held := tree.Modules.Exports[path][decl.Name.Value+"State"]; !held {
				path = ""
			}
		}
		if path != "" {
			ownWords(decl, path)
		}
		machine, ok := analyzeProtocolDecls(decl, ProtocolDeclarationsOf(program), report)
		if !ok {
			continue
		}
		projected, byState, staticFacts, hasStatic := machine.projections(templates)
		if path != "" {
			// The projection takes the package's names, and each function
			// of it a second name under which the readers that make a
			// projection's name from the protocol's find it (projections.go).
			names := inPackage(path, tree.Modules.Exports[path], projected, byState, &staticFacts)
			// The record of the lowering names the protocol for the
			// backends, which make the state type's name from it.
			for _, stmt := range projected {
				if fn, isFunction := stmt.(*ast.FunctionStatement); isFunction && fn.Lowering != nil {
					fn.Lowering.Protocol = modules.Mangle(path, machine.name)
				}
			}
			second := newSynth(helperContext(decl.Name.Token.SemanticContext, machine.name+"SecondNames"), generatedFor(decl.Name, "protocol %s", machine.name))
			projected = append(projected, secondNames(second, path, projected, names)...)
		}
		for _, generated := range projected {
			name := declarationName(generated)
			if name == "" {
				continue
			}
			if declared[name] {
				report(CodeProtocolShape, decl.Name, "protocol %s projects %s, which the program already declares", decl.Name.Value, name)
				ok = false
				continue
			}
			// Two projections may spell one name — a state `State`, a step
			// `initial` or `monitor`, a protocol `FooBar` beside a state
			// `Bar` of protocol `Foo` — and the checker would report the
			// second as a redeclaration of code the program never wrote
			// (section 1).
			if by, twice := projectedBy[name]; twice {
				if by == decl.Name.Value {
					report(CodeProtocolShape, decl.Name, "protocol %s projects %s twice: a state, step, or protocol name spells the same declaration as another", decl.Name.Value, name)
				} else {
					report(CodeProtocolShape, decl.Name, "protocol %s projects %s, which protocol %s already projects", decl.Name.Value, name, by)
				}
				ok = false
				continue
			}
			projectedBy[name] = decl.Name.Value
		}
		if !ok {
			continue
		}
		out = append(out, projected...)
		if hasStatic {
			resources = append(resources, staticFacts)
		}
		if facts, has := machine.resourceFacts(functions, report); has {
			resources = append(resources, facts)
		}
		if path != "" {
			decl.Name.Value = modules.Mangle(path, machine.name)
		}
	}
	if len(diags) != 0 {
		return nil, &DiagnosticError{Phase: "protocol", Diagnostics: diags}
	}
	if found {
		tree.Protocols = append(tree.Protocols, Protocols(tree)...)
		program.Statements = out
	}
	return resources, nil
}

// resourceFacts projects `via`-bound transitions into the typestate facts
// the resource checker enforces (typechecker/resource_resolution.go). The
// parameter modes, callable contracts, and result identity written on the
// via clause resolve against the callable's declaration in the elaborated
// program — parameter names to zero-based indices, `receiver` to the
// receiver slot, `Type.method` to the checker's `Type::method` identity —
// so the same declaration reads identically whether the callable lives in
// this package or an imported one (internal names are already substituted
// by the module loader). Every name is resolved here and every failure is
// a protocol shape error: nothing reaches the checker half-resolved.
func (m *protocolMachine) resourceFacts(functions map[string]*ast.FunctionStatement, report func(code string, node ast.Node, format string, args ...interface{})) (typechecker.ResourceProtocolDeclaration, bool) {
	if len(m.decl.Resources) == 0 {
		return typechecker.ResourceProtocolDeclaration{}, false
	}
	facts := typechecker.ResourceProtocolDeclaration{Name: m.name, States: append([]string(nil), m.states...), Initial: m.initial}
	if len(m.typestate) > 0 {
		facts.TypestateArity = 1 + len(m.decl.Facts)
	}
	for _, r := range m.decl.Resources {
		facts.ResourceTypes = append(facts.ResourceTypes, r.Value)
	}
	ok := true
	for _, t := range m.decl.Transitions {
		if t.Callable == nil {
			continue
		}
		callable := t.Callable.Value
		if t.CallableType != nil {
			callable = t.CallableType.Value + "::" + t.Callable.Value
		}
		spelled := strings.ReplaceAll(callable, "::", ".")
		transition := typechecker.ResourceTransitionDeclaration{
			Name: t.Name.Value + "@" + t.From.Value, Callable: callable, From: t.From.Value, To: t.To.Value, Trusted: t.Trusted,
		}
		// Typestate-indexed resources (112-protocols.md section 5a): a
		// transition that consumes a Handle[From] and returns a Handle[To]
		// hands back the same resource in its next state — an alias of the
		// consumed argument by construction. A result clause written on the
		// same line must agree with that.
		typestateAlias := -1
		if len(m.typestate) > 0 {
			if fn := functions[callable]; fn != nil {
				if !m.checkTypestateSignature(t, fn, report) {
					ok = false
					continue
				}
				if index := m.typestateAliasIndex(t, fn); index >= 0 {
					transition.ReturnsAlias, transition.AliasesArgument = true, index
					typestateAlias = index
				}
			}
		}
		if len(t.Modes) == 0 && t.Result == nil && !t.Trusted {
			facts.Transitions = append(facts.Transitions, transition)
			continue
		}
		fn := functions[callable]
		if fn == nil {
			if t.CallableType != nil {
				report(CodeProtocolShape, t.Callable, "transition %s: via %s names a method, but %s declares no method %s in this program", t.Name.Value, spelled, t.CallableType.Value, t.Callable.Value)
			} else {
				report(CodeProtocolShape, t.Callable, "transition %s: via %s names parameter modes or a result identity, but %s is not a function declared in this program", t.Name.Value, spelled, spelled)
			}
			ok = false
			continue
		}
		// parameterIndex resolves a parameter name of the callable; -1 when
		// the name is not one of its parameters.
		parameterIndex := func(name string) int {
			for i, parameter := range fn.Parameters {
				if parameter != nil && parameter.Name != nil && parameter.Name.Value == name {
					return i
				}
			}
			return -1
		}
		modeOf := func(word string) typechecker.ResourceParameterMode {
			switch word {
			case "borrowed mut":
				return typechecker.ResourceParameterBorrowedMut
			case "consumed":
				return typechecker.ResourceParameterConsumed
			}
			return typechecker.ResourceParameterBorrowed
		}
		seen := map[string]bool{}
		for _, entry := range t.Modes {
			if seen[entry.Name.Value] {
				report(CodeProtocolShape, entry.Name, "transition %s: via %s marks %s twice", t.Name.Value, spelled, entry.Name.Value)
				ok = false
				continue
			}
			seen[entry.Name.Value] = true
			if entry.Name.Value == "receiver" {
				if entry.Contract != nil {
					report(CodeProtocolShape, entry.Name, "transition %s: via %s gives the receiver a callable contract; a receiver carries a mode", t.Name.Value, spelled)
					ok = false
					continue
				}
				if fn.Receiver == nil {
					report(CodeProtocolShape, entry.Name, "transition %s: via %s marks a receiver mode, but %s has no receiver", t.Name.Value, spelled, spelled)
					ok = false
					continue
				}
				transition.Receiver = modeOf(entry.Mode)
				continue
			}
			index := parameterIndex(entry.Name.Value)
			if index < 0 {
				report(CodeProtocolShape, entry.Name, "transition %s: via %s marks %s, which is not a parameter of %s", t.Name.Value, spelled, entry.Name.Value, spelled)
				ok = false
				continue
			}
			if entry.Contract == nil {
				transition.Parameters = append(transition.Parameters, typechecker.ResourceParameterDeclaration{Index: index, Mode: modeOf(entry.Mode)})
				continue
			}
			// A callable contract is positional over the function type of
			// the parameter it constrains: one word per parameter of that
			// type, `_` leaving the position unmarked.
			functionType, isFunction := fn.Parameters[index].Type.(*ast.FunctionTypeExpression)
			if !isFunction {
				report(CodeProtocolShape, entry.Name, "transition %s: via %s gives %s a callable contract, but %s is not a function-typed parameter", t.Name.Value, spelled, entry.Name.Value, entry.Name.Value)
				ok = false
				continue
			}
			if len(entry.Contract.Modes) != len(functionType.Parameters) {
				report(CodeProtocolShape, entry.Name, "transition %s: via %s: the contract on %s lists %d modes, but its function type has %d parameters (write `_` for an unmarked parameter)", t.Name.Value, spelled, entry.Name.Value, len(entry.Contract.Modes), len(functionType.Parameters))
				ok = false
				continue
			}
			contract := &typechecker.ResourceCallableContract{ReturnsFresh: entry.Contract.ReturnsFresh}
			for position, word := range entry.Contract.Modes {
				if word == "_" {
					continue
				}
				contract.Parameters = append(contract.Parameters, typechecker.ResourceParameterDeclaration{Index: position, Mode: modeOf(word)})
			}
			if len(contract.Parameters) == 0 && !contract.ReturnsFresh {
				report(CodeProtocolShape, entry.Name, "transition %s: via %s: the contract on %s marks nothing; drop it or mark a parameter or `: fresh`", t.Name.Value, spelled, entry.Name.Value)
				ok = false
				continue
			}
			transition.Parameters = append(transition.Parameters, typechecker.ResourceParameterDeclaration{Index: index, Callable: contract})
		}
		if t.Result != nil {
			resultIndices := make([]int, 0, len(t.Result.Names))
			resultOK := true
			seenOrigin := map[string]bool{}
			for _, name := range t.Result.Names {
				if name.Value == "receiver" {
					report(CodeProtocolShape, name, "transition %s: via %s: a result identity names explicit parameters; identities over the receiver are not admitted yet", t.Name.Value, spelled)
					resultOK = false
					continue
				}
				if seenOrigin[name.Value] {
					report(CodeProtocolShape, name, "transition %s: via %s names %s twice in its result identity", t.Name.Value, spelled, name.Value)
					resultOK = false
					continue
				}
				seenOrigin[name.Value] = true
				index := parameterIndex(name.Value)
				if index < 0 {
					report(CodeProtocolShape, name, "transition %s: via %s: result identity names %s, which is not a parameter of %s", t.Name.Value, spelled, name.Value, spelled)
					resultOK = false
					continue
				}
				resultIndices = append(resultIndices, index)
			}
			if resultOK && typestateAlias >= 0 && !(t.Result.Kind == "alias" && len(resultIndices) == 1 && resultIndices[0] == typestateAlias) {
				report(CodeProtocolShape, t.Result.Names[0], "transition %s: via %s: a typestate transition already returns an alias of its consumed handle; the result clause must be `: alias %s` or be omitted", t.Name.Value, spelled, fn.Parameters[typestateAlias].Name.Value)
				resultOK = false
			}
			if !resultOK {
				ok = false
			} else {
				switch t.Result.Kind {
				case "fresh":
					transition.ReturnsFresh = true
				case "alias":
					transition.ReturnsAlias, transition.AliasesArgument = true, resultIndices[0]
				case "borrow":
					transition.ReturnsBorrow, transition.BorrowsArguments = true, resultIndices
				case "borrow mut":
					transition.ReturnsBorrow, transition.BorrowsArguments, transition.BorrowMutable = true, resultIndices, true
				}
			}
		} else if t.Trusted {
			report(CodeProtocolShape, t.Callable, "transition %s: via unsafe %s trusts a result identity, but the line declares none (`: fresh`, `: alias h`, `: borrow h`)", t.Name.Value, spelled)
			ok = false
		}
		facts.Transitions = append(facts.Transitions, transition)
	}
	return facts, ok && len(facts.Transitions) > 0
}

// project builds the Oak declarations: NameState, NameStep, name_initial,
// name_legal, name_next — and, with data, NameData, name_initial_data, a
// legality predicate that reads the data record and a transition function
// that mutates it through a span.
func (m *protocolMachine) project() []ast.Statement {
	ctx := m.decl.Name.Token.SemanticContext
	s := newSynth(helperContext(ctx, m.name), generatedFor(m.decl.Name, "protocol %s", m.name))
	stateType := m.name + "State"
	stepType := m.name + "Step"
	dataType := m.name + "Data"
	prefix := snakeCase(m.name)
	exported := m.decl.Exported
	withData := m.decl.Data != nil

	adt := func(name string, variants []*ast.ADTVariant) *ast.ADTType {
		return &ast.ADTType{Token: s.tok(0, "type"), EndToken: s.tok(0, ""), Name: s.id(name), Variants: variants, Exported: exported}
	}
	var stateVariants []*ast.ADTVariant
	for _, st := range m.states {
		stateVariants = append(stateVariants, &ast.ADTVariant{Token: s.tok(0, st), Name: s.id(st)})
	}
	var stepVariants []*ast.ADTVariant
	for _, step := range m.steps {
		v := &ast.ADTVariant{Token: s.tok(0, step.name), Name: s.id(variantName(step.name))}
		if step.payload != nil {
			v.Payload = s.id(step.payload.Type.(*ast.Identifier).Value)
		}
		stepVariants = append(stepVariants, v)
	}
	out := []ast.Statement{adt(stateType, stateVariants), adt(stepType, stepVariants)}

	stateParam := func() *ast.FunctionParameter { return s.param("state", s.id(stateType)) }
	stepParam := func() *ast.FunctionParameter { return s.param("step", s.id(stepType)) }
	// The payload binding is the declared parameter name when any line of
	// the step mentions it, else the discard binding.
	binding := func(step *protocolStep) string {
		if step.payload == nil {
			return ""
		}
		for _, line := range step.lines {
			if mentionsIdentifier(line.Guard, step.payload.Name.Value) || line.Effects != nil && mentionsIdentifier(line.Effects, step.payload.Name.Value) {
				return step.payload.Name.Value
			}
		}
		return "_"
	}
	isState := func(from string) ast.Expression {
		return s.match(s.id("state"), s.arm(from, "", s.boolean(true)), s.wildcardArm(s.boolean(false)))
	}

	initial := s.fnExpr(prefix+"_initial", nil, s.id(stateType), s.variant(m.initial, nil))
	initial.Exported = exported
	out = append(out, initial)

	if !withData {
		covers := func(step *protocolStep) bool { return len(step.from) == len(m.states) }
		guarded := func(step *protocolStep) bool {
			for _, line := range step.lines {
				if line.Guard != nil {
					return true
				}
			}
			return false
		}
		var legalArms, nextArms []*ast.MatchArm
		for si, step := range m.steps {
			if guarded(step) {
				// Lines with payload guards: the first line whose source
				// state and guard hold, in declaration order — the same
				// sequential shape the data-carrying projection uses.
				var legalBody, nextBody []ast.Statement
				var terms []ast.Expression
				for k, line := range step.lines {
					fromName := fmt.Sprintf("oak_from_%d_%d", si, k)
					legalBody = append(legalBody, s.decl(fromName, s.id("Bool"), isState(line.From.Value)))
					nextBody = append(nextBody, s.decl(fromName, s.id("Bool"), isState(line.From.Value)))
					var term ast.Expression = s.id(fromName)
					condition := s.and(s.not(s.id("oak_done")), s.id(fromName))
					if line.Guard != nil {
						term = s.and(term, cloneExpression(line.Guard))
						condition = s.and(condition, cloneExpression(line.Guard))
					}
					terms = append(terms, term)
					nextBody = append(nextBody, s.expr(s.cond(condition, s.block(s.assign("oak_result", s.variant(line.To.Value, nil)), s.assign("oak_done", s.boolean(true))), nil)))
				}
				legalBody = append(legalBody, s.expr(s.or(terms...)))
				legalArms = append(legalArms, s.programArm(variantName(step.name), binding(step), s.block(legalBody...)))
				nextBody = append(nextBody, s.expr(s.id("oak_result")))
				nextArms = append(nextArms, s.programArm(variantName(step.name), binding(step), s.block(nextBody...)))
				continue
			}
			var legalInner, nextInner []*ast.MatchArm
			for i, from := range step.from {
				legalInner = append(legalInner, s.arm(from, "", s.boolean(true)))
				nextInner = append(nextInner, s.arm(from, "", s.variant(step.to[i], nil)))
			}
			if !covers(step) {
				legalInner = append(legalInner, s.wildcardArm(s.boolean(false)))
				nextInner = append(nextInner, s.wildcardArm(s.id("state")))
			}
			legalArms = append(legalArms, s.programArm(variantName(step.name), binding(step), s.match(s.id("state"), legalInner...)))
			nextArms = append(nextArms, s.programArm(variantName(step.name), binding(step), s.match(s.id("state"), nextInner...)))
		}
		legal := s.fnExpr(prefix+"_legal", []*ast.FunctionParameter{stateParam(), stepParam()}, s.id("Bool"), s.match(s.id("step"), legalArms...))
		anyGuarded := false
		for _, step := range m.steps {
			anyGuarded = anyGuarded || guarded(step)
		}
		var next *ast.FunctionStatement
		if anyGuarded {
			next = s.fn(prefix+"_next", []*ast.FunctionParameter{stateParam(), stepParam()}, s.id(stateType),
				s.expr(s.callOfBuiltin("assert", s.callOfHelper(prefix+"_legal", s.id("state"), s.id("step")))),
				s.decl("oak_result", s.id(stateType), s.id("state")),
				s.decl("oak_done", s.id("Bool"), s.boolean(false)),
				s.expr(s.match(s.id("step"), nextArms...)))
		} else {
			next = s.fn(prefix+"_next", []*ast.FunctionParameter{stateParam(), stepParam()}, s.id(stateType),
				s.expr(s.callOfBuiltin("assert", s.callOfHelper(prefix+"_legal", s.id("state"), s.id("step")))),
				s.expr(s.match(s.id("step"), nextArms...)))
		}
		legal.Exported, next.Exported = exported, exported
		out = append(out, legal, next)
		// The compiler-known lowering (docs/spec/112-protocols.md section
		// 2a): a transition table, or a shift DFA when the machine is small
		// enough, computed here from the declaration; the Oak bodies above
		// stay the meaning. A byte-driven machine also gets `name_run`.
		if lowering := m.lowering(); lowering != nil {
			// The branch-tree realization stays beside the lowered one
			// (`name_legal_tree`, `name_next_tree`, never lowered), so a
			// program holds both realizations of the declaration and
			// spec/oak/protocols.oak can state that they agree
			// (docs/spec/125-verification.md section 6).
			legalTree := cloneSyntax(reflect.ValueOf(legal)).Interface().(*ast.FunctionStatement)
			legalTree.Name = s.id(prefix + "_legal_tree")
			nextTree := cloneSyntax(reflect.ValueOf(next)).Interface().(*ast.FunctionStatement)
			nextTree.Name = s.id(prefix + "_next_tree")
			renameIdentifier(nextTree, prefix+"_legal", prefix+"_legal_tree")
			out = append(out, legalTree, nextTree)
			legal.Lowering = loweringKind(lowering, "legal")
			next.Lowering = loweringKind(lowering, "next")
			if lowering.Shift {
				stateADT := out[0].(*ast.ADTType)
				for i := range m.states {
					stateADT.TagValues = append(stateADT.TagValues, 6*i)
				}
			}
			if lowering.Bases != nil {
				// The lowered step reads every classed payload member
				// through the union and selects on the tag; the
				// constructors zero the value first (ADTType.ZeroInit).
				out[1].(*ast.ADTType).ZeroInit = true
			}
			if lowering.ByteSymbol {
				step := m.steps[0]
				run := s.fn(prefix+"_run", []*ast.FunctionParameter{stateParam(), s.param("bytes", s.view(s.id("u8")))}, s.id(stateType),
					s.decl("current", s.id(stateType), s.id("state")),
					s.decl("i", s.id("u32"), s.u32(0)),
					s.loop(s.lt(s.id("i"), s.callOfBuiltin("len", s.id("bytes"))),
						s.assign("current", s.callOfHelper(prefix+"_next", s.id("current"), s.variant(variantName(step.name), s.index(s.id("bytes"), s.id("i"))))),
						s.assign("i", s.add(s.id("i"), s.u32(1)))),
					s.expr(s.id("current")))
				run.Exported = exported
				run.Lowering = loweringKind(lowering, "run")
				out = append(out, run)
			}
		}
		out = append(out, m.livenessPredicates(s, prefix, stateType, dataType, false, exported, isState)...)
		return append(out, m.monitorProjection(s, prefix, stateType, stepType, dataType, false, exported)...)
	}

	// NameData and its initial value.
	dataShape := cloneSyntax(reflect.ValueOf(m.decl.Data)).Interface().(*ast.RecordLiteral)
	out = append(out, adt(dataType, []*ast.ADTVariant{{Token: s.tok(0, dataType), Name: s.id(dataType), Literal: dataShape}}))
	initValues := cloneSyntax(reflect.ValueOf(m.decl.Init)).Interface().(*ast.RecordLiteral)
	initValues.TypeName = s.id(dataType)
	initialData := s.fnExpr(prefix+"_initial_data", nil, s.id(dataType), initValues)
	initialData.Exported = exported
	out = append(out, initialData)

	// name_legal(state, data, step): per step, OR over its lines of
	// (state is From) && guard; the guard reads the data record by value.
	dataValue := func() *ast.FunctionParameter { return s.programParam("data", s.id(dataType)) }
	// A match expression cannot be an operand in the backend, so every
	// "state is From" test is hoisted into a Bool binding first; names are
	// unique across the whole function (one declaration per name).
	var legalArms []*ast.MatchArm
	for si, step := range m.steps {
		var body []ast.Statement
		var terms []ast.Expression
		for k, line := range step.lines {
			fromName := fmt.Sprintf("oak_from_%d_%d", si, k)
			body = append(body, s.decl(fromName, s.id("Bool"), isState(line.From.Value)))
			var term ast.Expression = s.id(fromName)
			if guard, bindings := m.lineGuardWithBindings(s, line); guard != nil {
				for _, bound := range bindings {
					m.rewriteQuantifiers(bound, prefix, s)
					body = append(body, bound)
				}
				holder := &ast.ExpressionStatement{Expression: guard}
				m.rewriteQuantifiers(holder, prefix, s)
				term = s.and(term, holder.Expression)
			}
			terms = append(terms, term)
		}
		body = append(body, s.expr(s.or(terms...)))
		legalArms = append(legalArms, s.programArm(variantName(step.name), binding(step), s.block(body...)))
	}
	legal := s.fnExpr(prefix+"_legal", []*ast.FunctionParameter{stateParam(), dataValue(), stepParam()}, s.id("Bool"), s.match(s.id("step"), legalArms...))
	legal.Exported = exported
	out = append(out, legal)

	// name_next(state, data: [*]NameData, step): the first line whose state
	// and guard hold applies its effects and names the target. Effects run
	// on a local copy of the record (`data.x` rewritten to `record.x`) that
	// is written back through the span once: a plain local admits every
	// field and element assignment, while an element store through a span
	// into a record field does not lower yet (oak #80).
	// The copy is the compiler's, under its spelling from the start: the
	// program's `data` in a guard and an effect is written to mean it
	// (recordAs below), and what the program wrote is otherwise never
	// respelled (compiler/own_binders.go).
	local := ast.CompilerBinder(ast.BinderOfGeneratedText, "oak_record")
	var nextArms []*ast.MatchArm
	for si, step := range m.steps {
		var body []ast.Statement
		for k, line := range step.lines {
			fromName := fmt.Sprintf("oak_from_%d_%d", si, k)
			body = append(body, s.decl(fromName, s.id("Bool"), isState(line.From.Value)))
			condition := s.and(s.not(s.id("oak_done")), s.id(fromName))
			if effective, bindings := m.lineGuardWithBindings(s, line); effective != nil {
				for _, bound := range bindings {
					m.rewriteQuantifiers(bound, prefix, s)
					body = append(body, renameIdentifier(bound, "data", local).(ast.Statement))
				}
				guard := &ast.ExpressionStatement{Expression: effective}
				m.rewriteQuantifiers(guard, prefix, s)
				condition = s.and(condition, recordAs(guard.Expression, local).(ast.Expression))
			}
			var effects []ast.Statement
			if line.Effects != nil {
				cloned := cloneSyntax(reflect.ValueOf(line.Effects)).Interface().(*ast.BlockStatement)
				m.rewriteQuantifiers(cloned, prefix, s)
				rewritten := recordAs(cloned, local).(*ast.BlockStatement)
				effects = append(effects, rewritten.Statements...)
			}
			effects = append(effects, s.assign("oak_result", s.variant(line.To.Value, nil)), s.assign("oak_done", s.boolean(true)))
			body = append(body, s.expr(s.cond(condition, s.block(effects...), nil)))
		}
		nextArms = append(nextArms, s.programArm(variantName(step.name), binding(step), s.block(body...)))
	}
	next := s.fn(prefix+"_next", []*ast.FunctionParameter{stateParam(), s.programParam("data", s.span(s.id(dataType))), stepParam()}, s.id(stateType),
		s.expr(s.callOfBuiltin("assert", s.callOfHelper(prefix+"_legal", s.id("state"), s.index(s.id("data"), s.intLit(0)), s.id("step")))),
		s.decl(local, s.id(dataType), s.index(s.id("data"), s.intLit(0))),
		s.decl("oak_result", s.id(stateType), s.id("state")),
		s.decl("oak_done", s.id("Bool"), s.boolean(false)),
		s.expr(s.match(s.id("step"), nextArms...)),
		s.store(s.index(s.id("data"), s.intLit(0)), s.id(local)),
		s.expr(s.id("oak_result")))
	next.Exported = exported
	out = append(out, next)
	out = append(out, m.livenessPredicates(s, prefix, stateType, dataType, true, exported, isState)...)
	return append(out, m.monitorProjection(s, prefix, stateType, stepType, dataType, true, exported)...)
}

// monitorProjection is the declaration's machine run beside an
// implementation (docs/spec/112-protocols.md section 2c; TigerBeetle's
// state checker): `NameMonitor` holds the machine's state and a violation
// count, `name_monitor()` is the initial one, `name_observe(m, [data,]
// step)` advances it with `name_next` when `name_legal` admits the step
// and otherwise counts a violation and stays put, and `name_conforms(m)`
// says no violation was observed. Built from the same declaration that
// drives the projection, the model-checker module, the prover, and the
// typed-command derive.
func (m *protocolMachine) monitorProjection(s *synth, prefix, stateType, stepType, dataType string, withData, exported bool) []ast.Statement {
	monitorType := m.name + "Monitor"
	record := s.recordType(monitorType, nil, s.set("state", s.id(stateType)), s.set("violations", s.id("u32")))
	record.Exported = exported
	initial := s.fnExpr(prefix+"_monitor", nil, s.id(monitorType),
		s.record(monitorType, s.set("state", s.callOfHelper(prefix+"_initial")), s.set("violations", s.u32(0))))
	initial.Exported = exported

	monitorState := func() *ast.IndexExpression { return s.field(s.index(s.id("m"), s.u32(0)), "state") }
	violations := func() *ast.IndexExpression { return s.field(s.index(s.id("m"), s.u32(0)), "violations") }
	params := []*ast.FunctionParameter{s.param("m", s.span(s.id(monitorType)))}
	legalArgs := []ast.Expression{monitorState()}
	nextArgs := []ast.Expression{monitorState()}
	if withData {
		params = append(params, s.programParam("data", s.span(s.id(dataType))))
		legalArgs = append(legalArgs, s.index(s.id("data"), s.u32(0)))
		nextArgs = append(nextArgs, s.id("data"))
	}
	params = append(params, s.param("step", s.id(stepType)))
	legalArgs = append(legalArgs, s.id("step"))
	nextArgs = append(nextArgs, s.id("step"))
	observe := s.fnExpr(prefix+"_observe", params, s.id("Bool"),
		s.cond(s.callOfHelper(prefix+"_legal", legalArgs...),
			s.block(s.store(monitorState(), s.callOfHelper(prefix+"_next", nextArgs...)), s.expr(s.boolean(true))),
			s.block(s.expr(s.cond(s.lt(violations(), s.u32(4294967295)),
				s.block(s.store(violations(), s.add(violations(), s.u32(1))), s.expr(s.boolean(false))),
				s.block(s.expr(s.boolean(false))))))))
	observe.Exported = exported
	conforms := s.fnExpr(prefix+"_conforms", []*ast.FunctionParameter{s.param("m", s.span(s.id(monitorType)))}, s.id("Bool"),
		s.eq(violations(), s.u32(0)))
	conforms.Exported = exported
	return []ast.Statement{record, initial, observe, conforms}
}

// cloneExpression deep-copies an expression so a guard can appear in more
// than one projection.
func cloneExpression(e ast.Expression) ast.Expression {
	return cloneSyntax(reflect.ValueOf(e)).Interface().(ast.Expression)
}

// mentionsIdentifier reports whether a syntax subtree names `name`.
func mentionsIdentifier(node ast.Node, name string) bool {
	if node == nil {
		return false
	}
	found := false
	var walk func(v reflect.Value)
	walk = func(v reflect.Value) {
		if found {
			return
		}
		switch v.Kind() {
		case reflect.Interface, reflect.Pointer:
			if v.IsNil() {
				return
			}
			if id, ok := v.Interface().(*ast.Identifier); ok {
				if id.Value == name {
					found = true
				}
				return
			}
			walk(v.Elem())
		case reflect.Struct:
			for i := 0; i < v.NumField(); i++ {
				if v.Type().Field(i).IsExported() && !ast.MapRepeatsOrder(v, i) {
					walk(v.Field(i))
				}
			}
		case reflect.Slice:
			for i := 0; i < v.Len(); i++ {
				walk(v.Index(i))
			}
		case reflect.Map:
			iter := v.MapRange()
			for iter.Next() {
				walk(iter.Value())
			}
		}
	}
	walk(reflect.ValueOf(node))
	return found
}

// renameIdentifier rewrites every identifier `from` in a (freshly cloned)
// subtree to `to`, by its spelling, wherever it stands. It is for text the
// compiler wrote all of: a clause of the program is rewritten by what its
// names mean (recordAs, compiler/own_binders.go).
func renameIdentifier(node ast.Node, from, to string) ast.Node {
	var walk func(v reflect.Value)
	walk = func(v reflect.Value) {
		switch v.Kind() {
		case reflect.Interface, reflect.Pointer:
			if v.IsNil() {
				return
			}
			if id, ok := v.Interface().(*ast.Identifier); ok {
				if id.Value == from {
					id.Value = to
					id.Token.Literal = to
				}
				return
			}
			walk(v.Elem())
		case reflect.Struct:
			for i := 0; i < v.NumField(); i++ {
				if v.Type().Field(i).IsExported() && !ast.MapRepeatsOrder(v, i) {
					walk(v.Field(i))
				}
			}
		case reflect.Slice:
			for i := 0; i < v.Len(); i++ {
				walk(v.Index(i))
			}
		case reflect.Map:
			iter := v.MapRange()
			for iter.Next() {
				walk(iter.Value())
			}
		}
	}
	walk(reflect.ValueOf(node))
	return node
}

// Protocols returns the protocol declarations of a parsed tree, in order.
// protocolMarkerNames lists the states and fact markers the protocols
// declare: names a type position may use as typestate markers.
func protocolMarkerNames(protocols []*ast.ProtocolDeclaration) []string {
	var names []string
	add := func(ident *ast.Identifier) {
		if ident != nil {
			names = append(names, ident.Value)
		}
	}
	for _, decl := range protocols {
		if decl == nil {
			continue
		}
		add(decl.Initial)
		for _, transition := range decl.Transitions {
			if transition != nil {
				add(transition.From)
				add(transition.To)
			}
		}
		for _, fact := range decl.Facts {
			if fact != nil {
				for _, marker := range fact.Markers {
					add(marker)
				}
			}
		}
	}
	return names
}

func Protocols(tree *SyntaxTree) []*ast.ProtocolDeclaration {
	var decls []*ast.ProtocolDeclaration
	for _, stmt := range tree.Root.Statements {
		if decl, ok := stmt.(*ast.ProtocolDeclaration); ok {
			decls = append(decls, decl)
		}
	}
	if len(decls) == 0 {
		// After lowering the declarations live beside the tree.
		return tree.Protocols
	}
	return decls
}

// sortedKeys is a small helper for deterministic emission.
func sortedKeys(m map[string]bool) []string {
	keys := make([]string, 0, len(m))
	for k := range m {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	return keys
}

// stateMarkers declares one marker type per state of a typestate-indexed
// protocol (docs/spec/112-protocols.md section 5a): `Offloaded: type =
// struct { offloaded_: u8 }`. Markers are distinct nominal islands, so
// `Segment[Offloaded]` and `Segment[Published]` are distinct types; they
// are never instantiated as values, so they cost nothing at run time.
func (m *protocolMachine) stateMarkers() []ast.Statement {
	var out []ast.Statement
	names := append([]string(nil), m.states...)
	for _, fact := range m.decl.Facts {
		for _, marker := range fact.Markers {
			if marker != nil {
				names = append(names, marker.Value)
			}
		}
	}
	for _, state := range names {
		src := fmt.Sprintf("%s: type = struct { %s_: u8 }\n", state, snakeCase(state))
		declaration, parsed := parseGeneratedDeclaration(src)
		if !parsed {
			continue
		}
		out = append(out, declaration)
	}
	return out
}

// typestateIndex reads Segment[X] from a type expression: the template and
// the state it names. A bare template or an unrelated type is not indexed.
func typestateIndex(typ ast.Expression) (template, state string, ok bool) {
	template, indices, ok := typestateIndices(typ)
	if !ok {
		return "", "", false
	}
	return template, indices[0], true
}

// typestateIndices reads Segment[S, F, ...] — which the parser spells as
// nested indexes, `(Segment[S])[F]` — as the template and its indices in
// order: the state first, then the facts. An index that is not a name, or
// a bare template, is not indexed.
func typestateIndices(typ ast.Expression) (template string, indices []string, ok bool) {
	node, isIndex := typ.(*ast.IndexExpression)
	for isIndex && node != nil && !node.Dot {
		name, isIdent := node.Index.(*ast.Identifier)
		if !isIdent || name == nil {
			return "", nil, false
		}
		indices = append([]string{name.Value}, indices...)
		switch left := node.Left.(type) {
		case *ast.Identifier:
			if left == nil {
				return "", nil, false
			}
			return left.Value, indices, true
		case *ast.IndexExpression:
			node = left
		default:
			return "", nil, false
		}
	}
	return "", nil, false
}

// checkFactIndices holds the fact positions of an indexed type to the
// protocol's fact clauses: as many as declared, each a marker of its set
// or a type variable of the callable (a fact-polymorphic transition).
func (m *protocolMachine) checkFactIndices(t *ast.ProtocolTransition, fn *ast.FunctionStatement, typ ast.Expression, indices []string, typeVars map[string]bool, report func(code string, node ast.Node, format string, args ...interface{})) bool {
	if len(indices) != len(m.decl.Facts) {
		report(CodeProtocolShape, typ, "transition %s: via %s spells %s with %d fact indices; the protocol declares %d", t.Name.Value, fn.Name.Value, typ.String(), len(indices), len(m.decl.Facts))
		return false
	}
	for i, index := range indices {
		if typeVars[index] {
			continue
		}
		fact := m.decl.Facts[i]
		known := false
		for _, marker := range fact.Markers {
			known = known || (marker != nil && marker.Value == index)
		}
		if !known {
			var names []string
			for _, marker := range fact.Markers {
				names = append(names, marker.Value)
			}
			report(CodeProtocolShape, typ, "transition %s: via %s spells %s with %s for fact %s, which is one of %s", t.Name.Value, fn.Name.Value, typ.String(), index, fact.Name.Value, strings.Join(names, " | "))
			return false
		}
	}
	return true
}

// typestateResult reads a fallible transition's result type,
// `Result[Handle[To], Handle[From]]` (docs/spec/112-protocols.md section
// 5a): the template, the Ok arm's state and the Err arm's state. The name
// at its head is read as the lowering of `try` reads it, by the
// declaration it names and not by the identifier's text (declaredName,
// compiler/try.go): the Result of a package that is not the root stands
// under an internal name, and a transition over it was read as no
// fallible one, so the handle that an arm of its result binds had no
// provenance for the next transition (OAK-B0112, "requires consuming
// authority, but its resource provenance is not traceable") where the
// same text builds in the root (library request D86).
func typestateResult(typ ast.Expression) (template, okState, errState string, ok bool) {
	// The parser spells `Result[A, B]` as `(Result[A])[B]`: the outer index
	// is the Err arm, the inner one the Ok arm.
	outer, isIndex := typ.(*ast.IndexExpression)
	if !isIndex || outer == nil || outer.Dot {
		return "", "", "", false
	}
	inner, innerIsIndex := outer.Left.(*ast.IndexExpression)
	if !innerIsIndex || inner == nil || inner.Dot {
		return "", "", "", false
	}
	result, isIdent := inner.Left.(*ast.Identifier)
	if !isIdent || result == nil || declaredName(result.Value) != "Result" {
		return "", "", "", false
	}
	okTemplate, okState, okIndexed := typestateIndex(inner.Index)
	errTemplate, errState, errIndexed := typestateIndex(outer.Index)
	// The fact indices of both arms are held to the fact clauses by the
	// signature check's parameter walk; here the states are what matter.
	if !okIndexed || !errIndexed || okTemplate != errTemplate {
		return "", "", "", false
	}
	return okTemplate, okState, errState, true
}

// checkTypestateSignature holds a via callable to its line: every parameter
// of a typestate-indexed resource type must name the line's source state,
// a return of that type must name its target state, a bare template or a
// type-variable index is rejected (docs/spec/112-protocols.md section 5a).
func (m *protocolMachine) checkTypestateSignature(t *ast.ProtocolTransition, fn *ast.FunctionStatement, report func(code string, node ast.Node, format string, args ...interface{})) bool {
	ok := true
	typeVars := map[string]bool{}
	for _, tp := range fn.TypeParams {
		if tp != nil && tp.Name != nil {
			typeVars[tp.Name.Value] = true
		}
	}
	check := func(typ ast.Expression, want, role string) {
		if typ == nil {
			return
		}
		if ident, isIdent := typ.(*ast.Identifier); isIdent && ident != nil && m.typestate[ident.Value] {
			report(CodeProtocolShape, typ, "transition %s: via %s %s %s without its state; a typestate-indexed handle is spelled %s[%s]", t.Name.Value, fn.Name.Value, role, ident.Value, ident.Value, want)
			ok = false
			return
		}
		template, indices, indexed := typestateIndices(typ)
		if !indexed || !m.typestate[template] {
			return
		}
		state := indices[0]
		if !m.checkFactIndices(t, fn, typ, indices[1:], typeVars, report) {
			ok = false
			return
		}
		if typeVars[state] {
			report(CodeProtocolShape, typ, "transition %s: via %s %s %s[%s] with a type variable; a transition names the concrete state %s", t.Name.Value, fn.Name.Value, role, template, state, want)
			ok = false
			return
		}
		if state != want {
			report(CodeProtocolShape, typ, "transition %s: %s -> %s via %s %s %s[%s], but the line requires %s[%s]", t.Name.Value, t.From.Value, t.To.Value, fn.Name.Value, role, template, state, template, want)
			ok = false
		}
	}
	for _, parameter := range fn.Parameters {
		if parameter != nil {
			check(parameter.Type, t.From.Value, "takes")
		}
	}
	if fn.Receiver != nil {
		check(fn.Receiver.Type, t.From.Value, "takes receiver")
	}
	if template, okState, errState, fallible := typestateResult(fn.ReturnType); fallible && m.typestate[template] {
		// A fallible transition: success hands back the handle in the
		// target state, failure the same handle in the source state.
		if typeVars[okState] || typeVars[errState] {
			report(CodeProtocolShape, fn.ReturnType, "transition %s: via %s returns Result[%s[%s], %s[%s]] with a type variable; a transition names the concrete states", t.Name.Value, fn.Name.Value, template, okState, template, errState)
			return false
		}
		if okState != t.To.Value || errState != t.From.Value {
			report(CodeProtocolShape, fn.ReturnType, "transition %s: %s -> %s via %s returns Result[%s[%s], %s[%s]], but a fallible transition returns Result[%s[%s], %s[%s]]: the handle in the target state on success, in the source state on failure", t.Name.Value, t.From.Value, t.To.Value, fn.Name.Value, template, okState, template, errState, template, t.To.Value, template, t.From.Value)
			return false
		}
		return ok
	}
	check(fn.ReturnType, t.To.Value, "returns")
	return ok
}

// typestateAliasIndex finds the parameter a typestate transition rebuilds:
// the one consumed parameter of the indexed type when the callable returns
// that type in the target state. -1 when the callable is not that shape.
func (m *protocolMachine) typestateAliasIndex(t *ast.ProtocolTransition, fn *ast.FunctionStatement) int {
	returned, _, indexedReturn := typestateIndex(fn.ReturnType)
	if !indexedReturn {
		// A fallible transition returns the handle inside a Result.
		returned, _, _, indexedReturn = typestateResult(fn.ReturnType)
	}
	if !indexedReturn || !m.typestate[returned] {
		return -1
	}
	consumed := map[string]bool{}
	for _, entry := range t.Modes {
		if entry.Mode == "consumed" && entry.Name != nil {
			consumed[entry.Name.Value] = true
		}
	}
	index := -1
	for i, parameter := range fn.Parameters {
		if parameter == nil || parameter.Name == nil {
			continue
		}
		if template, _, indexed := typestateIndex(parameter.Type); indexed && template == returned && consumed[parameter.Name.Value] {
			if index >= 0 {
				return -1
			}
			index = i
		}
	}
	return index
}

// lowering computes the transition table of a machine without a data
// record (docs/spec/112-protocols.md section 2a). Symbols are the step tags
// when no step carries a payload, or the 256 values of the single step's
// u8 payload, with every guard evaluated for every value. It returns nil —
// the branch-tree projection stands — when the machine has another shape,
// when a guard is outside the evaluator's vocabulary, or when the table
// would not fit a u8 (more than 254 states or 64 KiB of entries).
func (m *protocolMachine) lowering() *ast.ProtocolLowering {
	if m.decl.Data != nil || len(m.states) == 0 || len(m.states) > 254 {
		return nil
	}
	stateIndex := map[string]int{}
	for i, st := range m.states {
		stateIndex[st] = i
	}
	sink := len(m.states)
	// A payload that no guard reads does not affect transitions: the step
	// is one symbol. Only a payload some guard mentions makes the payload
	// values the symbols; widths[i] is that payload's mask, 0 for a step
	// whose payload no guard reads. A read payload outside u8 and u16
	// (wider, signed, or not a scalar) leaves the branch tree in place.
	widths := make([]uint64, len(m.steps))
	payloads := 0
	for i, step := range m.steps {
		if step.payload == nil {
			continue
		}
		read := false
		for _, line := range step.lines {
			if mentionsIdentifier(line.Guard, step.payload.Name.Value) {
				read = true
				break
			}
		}
		if !read {
			continue
		}
		payloadType, isIdent := step.payload.Type.(*ast.Identifier)
		if !isIdent {
			return nil
		}
		switch payloadType.Value {
		case "u8":
			widths[i] = 0xFF
		case "u16":
			widths[i] = 0xFFFF
		default:
			return nil
		}
		payloads++
	}
	lowering := &ast.ProtocolLowering{Protocol: m.name, States: len(m.states)}
	// firstLine resolves (state, step, payload value) to the target of the
	// first line whose source and guard hold; ok is false when a guard is
	// outside the compile-time vocabulary.
	payloadName := func(step *protocolStep) string {
		if step.payload == nil {
			return ""
		}
		return step.payload.Name.Value
	}
	firstLine := func(state string, i int, payload uint64) (target int, legal bool, ok bool) {
		step := m.steps[i]
		for _, line := range step.lines {
			if line.From.Value != state {
				continue
			}
			if line.Guard != nil {
				holds, evaluable := evalPayloadGuard(line.Guard, payloadName(step), payload, widths[i], m.refinements)
				if !evaluable {
					return 0, false, false
				}
				if !holds {
					continue
				}
			}
			return stateIndex[line.To.Value], true, true
		}
		return sink, false, true
	}
	switch {
	case payloads == 0:
		lowering.Symbols = len(m.steps)
		if len(m.states)*len(m.steps) > 65536 {
			return nil
		}
		for _, state := range m.states {
			for i := range m.steps {
				target, _, ok := firstLine(state, i, 0)
				if !ok {
					return nil
				}
				lowering.Table = append(lowering.Table, target)
			}
		}
	case payloads == 1 && len(m.steps) == 1 && widths[0] == 0xFF:
		// One byte-driven step: the byte indexes the table directly, no
		// class lookup in between.
		lowering.Symbols, lowering.ByteSymbol, lowering.StepName = 256, true, variantName(m.steps[0].name)
		if len(m.states)*256 > 65536 {
			return nil
		}
		for _, state := range m.states {
			for value := 0; value < 256; value++ {
				target, _, ok := firstLine(state, 0, uint64(value))
				if !ok {
					return nil
				}
				lowering.Table = append(lowering.Table, target)
			}
		}
	default:
		// Mixed symbols (docs/spec/112-protocols.md section 2a): every step
		// owns a range of symbols starting at Bases[i]. A step whose payload
		// no guard reads owns one. A step whose guards read its payload owns
		// one symbol per class of payload values, where two values are in
		// the same class when every guard of the step decides them alike —
		// so the first line that fires is the same for both from every
		// state (Oak.Protocol.Classes.lowering_correct), and one
		// representative per class fills the table. Classes[i] maps each
		// payload value to its class.
		lowering.Bases = make([]int, len(m.steps))
		lowering.Classes = make([][]int, len(m.steps))
		lowering.ClassVariant = make([]string, len(m.steps))
		var reps [][]uint64
		for i, step := range m.steps {
			lowering.Bases[i] = lowering.Symbols
			if widths[i] == 0 {
				lowering.Symbols++
				reps = append(reps, []uint64{0})
				continue
			}
			lowering.ClassVariant[i] = variantName(step.name)
			classes := make([]int, widths[i]+1)
			classOf := map[string]int{}
			var stepReps []uint64
			outcomes := make([]byte, len(step.lines))
			for value := uint64(0); value <= widths[i]; value++ {
				for j, line := range step.lines {
					outcomes[j] = 't'
					if line.Guard == nil {
						continue
					}
					holds, evaluable := evalPayloadGuard(line.Guard, step.payload.Name.Value, value, widths[i], m.refinements)
					if !evaluable {
						return nil
					}
					if !holds {
						outcomes[j] = 'f'
					}
				}
				key := string(outcomes)
				class, seen := classOf[key]
				if !seen {
					class = len(stepReps)
					classOf[key] = class
					stepReps = append(stepReps, value)
				}
				classes[value] = class
			}
			// The class table is a byte table.
			if len(stepReps) > 255 {
				return nil
			}
			lowering.Classes[i] = classes
			lowering.Symbols += len(stepReps)
			reps = append(reps, stepReps)
		}
		if len(m.states)*lowering.Symbols > 65536 {
			return nil
		}
		for _, state := range m.states {
			for i := range m.steps {
				for _, rep := range reps[i] {
					target, _, ok := firstLine(state, i, rep)
					if !ok {
						return nil
					}
					lowering.Table = append(lowering.Table, target)
				}
			}
		}
	}
	// The sink row: every symbol keeps the sink (Oak.Protocol.runSink_sink).
	for t := 0; t < lowering.Symbols; t++ {
		lowering.Table = append(lowering.Table, sink)
	}
	lowering.Shift = len(m.states)+1 <= 10
	return lowering
}

// kind copies the lowering for one projected function.
func loweringKind(l *ast.ProtocolLowering, kind string) *ast.ProtocolLowering {
	copied := *l
	copied.Kind = kind
	return &copied
}

// evalPayloadGuard evaluates a guard over a scalar payload at compile time:
// the payload name, integer and Boolean literals, width conversions
// (`u8(128)`), `+ - * / %`, comparisons, and `&& || !` — the guard
// vocabulary of docs/spec/112-protocols.md section 1 without data fields.
// Arithmetic is unsigned modulo 2^64 with the result masked to the payload
// width (`width` is the payload type's mask: 0xFF for u8, 0xFFFF for u16),
// matching the total machine arithmetic of 20-types.md; division by zero
// is not evaluable (it would trap at run time). A call of a name the
// program declares as a refinement is a construction, not a width
// conversion (docs/spec/20-types.md section 11.0c): it is not evaluable
// here either, since the construction may trap, and the lowering falls
// back to the branch tree, whose code constructs it as the program does.
// Anything else is reported not evaluable the same way.
func evalPayloadGuard(guard ast.Expression, payload string, value uint64, width uint64, refinements map[string]*ast.ADTType) (bool, bool) {
	var num func(e ast.Expression) (uint64, bool)
	var boolean func(e ast.Expression) (bool, bool)
	num = func(e ast.Expression) (uint64, bool) {
		switch x := e.(type) {
		case *ast.Identifier:
			if x.Value == payload {
				return value & width, true
			}
			return 0, false
		case *ast.IntegerLiteral:
			return uint64(x.Value), true
		case *ast.InvocationExpression:
			if len(x.Arguments) != 1 {
				return 0, false
			}
			// A call the checker binds to a refinement is a checked construction:
			// it can trap, and its predicate is not a width mask. Leave the guard to
			// the branch-tree projection, which runs the construction as written.
			if _, refined := protocolRefinement(x, refinements); refined {
				return 0, false
			}
			if !protocolConversion(x, refinements) {
				return 0, false
			}
			name := protocolCalleeName(x)
			v, ok := num(x.Arguments[0])
			if !ok {
				return 0, false
			}
			switch name {
			case "u8", "i8":
				return v & 0xFF, true
			case "u16", "i16":
				return v & 0xFFFF, true
			case "u32", "i32":
				return v & 0xFFFFFFFF, true
			}
			return v, true
		case *ast.InfixExpression:
			l, okL := num(x.Left)
			r, okR := num(x.Right)
			if !okL || !okR {
				return 0, false
			}
			switch x.Operator {
			case "+":
				return (l + r) & width, true
			case "-":
				return (l - r) & width, true
			case "*":
				return (l * r) & width, true
			case "/":
				if r == 0 {
					return 0, false
				}
				return l / r, true
			case "%":
				if r == 0 {
					return 0, false
				}
				return l % r, true
			}
			return 0, false
		}
		return 0, false
	}
	boolean = func(e ast.Expression) (bool, bool) {
		switch x := e.(type) {
		case *ast.Boolean:
			return x.Value, true
		case *ast.PrefixExpression:
			if x.Operator != "!" {
				return false, false
			}
			v, ok := boolean(x.Right)
			return !v, ok
		case *ast.InfixExpression:
			switch x.Operator {
			case "&&", "||":
				l, okL := boolean(x.Left)
				r, okR := boolean(x.Right)
				if !okL || !okR {
					return false, false
				}
				if x.Operator == "&&" {
					return l && r, true
				}
				return l || r, true
			case "==", "!=", "<", "<=", ">", ">=":
				l, okL := num(x.Left)
				r, okR := num(x.Right)
				if !okL || !okR {
					return false, false
				}
				switch x.Operator {
				case "==":
					return l == r, true
				case "!=":
					return l != r, true
				case "<":
					return l < r, true
				case "<=":
					return l <= r, true
				case ">":
					return l > r, true
				}
				return l >= r, true
			}
		}
		return false, false
	}
	return boolean(guard)
}
