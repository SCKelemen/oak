package compiler

import (
	"reflect"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/typechecker"
)

// An identifier of the tree is not always a name. Some forms of the
// grammar hold one that refers to nothing in scope: it is a label or a
// marker by what it means, and the same spelling beside a declaration of
// the program still means the label. The passes that give a declaration
// another spelling and rewrite the identifiers that mean it (the walk of
// elaborate over a package's text, compiler/modules.go; the reading of the
// root's own text, compiler/builtin_shadow.go) meet such an identifier as
// they meet any other, and each must leave it the spelling the program
// wrote. One file does, where no pass renames: `offset_of[Rec](count)`
// beside `count: u32 = 7` asks the offset of the field `count`
// (docs/spec/83-modules.md section 3.4). The forms are told here, in one
// place, so that every such pass asks the same question:
//
//   - the field an offset_of query names, `count` in
//     offset_of[Rec](count), which is a field's label;
//   - the custody state of an owned buffer, `Device` in
//     Buffer[f32, Device], which is a marker and never a declaration
//     (docs/spec/92-ffi.md section 2.8.5, typechecker.BufferCustodyState);
//   - the names a protocol declaration gives its own vocabulary
//     (docs/spec/112-protocols.md section 1): a transition, where it is
//     declared and where a fairness assumption names its step; a state,
//     where it is the initial one, where a transition leaves or reaches
//     it, and where a liveness property names it; a fact and its markers.
//     The projection makes the variants of the machine's state and step
//     types from these spellings;
//   - the subject of a refinement's predicate, `value` in
//     `Small: type = u32 where value < 50`, which the checker binds for
//     the predicate under that spelling (typechecker.RefinementSubject,
//     docs/spec/20-types.md section 12);
//   - the data of a protocol in a transition's guard and effects, `data`
//     in `when data.level < 9 then { data.level = to }`, which the
//     lowering of the protocol binds under that spelling
//     (protocolDataName, docs/spec/112-protocols.md).
//
// What a pass does with an identifier it is given is the pass's to say,
// by the form. A label is kept as written. A marker that the checker
// looks up among the declarations, to refuse one that names a
// declaration, is the custody state: beside a declaration of its
// spelling in the same package it names that declaration, as it does in
// one file. The subject of a predicate and the data of a protocol are
// bound by the compiler for the one declaration and are kept as written.
//
// Not told here, because each is a name in scope: the function a
// transition goes `via`, and the type before its dot; a `resource` type;
// a transition's parameter, which is a binder; and the parameter of the
// callable that a mode or a result clause names (`borrowed h`,
// `: borrow a`), which is the binder of that function under whatever
// spelling a pass gave it with its uses.

// unscopedForm is the form in which an identifier is no name in scope.
type unscopedForm uint8

const (
	// offsetOfField is the field an offset_of query names.
	offsetOfField unscopedForm = iota + 1
	// custodyState is the custody state of an owned buffer.
	custodyState
	// protocolTransition is the name of a transition of a protocol: in
	// its declaration, and as the step of a fairness assumption.
	protocolTransition
	// protocolState is a state of a protocol: the initial one, the two
	// ends of a transition, and a side of a liveness property that
	// names a state.
	protocolState
	// protocolFact is a fact of a protocol, or one of its markers.
	protocolFact
	// refinementSubject is the subject of a refinement's predicate.
	refinementSubject
	// protocolData is the data of a protocol in a guard and in an effect.
	protocolData
)

// unscopedName is an identifier that is no name in scope, and its form.
type unscopedName struct {
	id   *ast.Identifier
	form unscopedForm
	// query is the callee of the call that a field is the argument of,
	// the `offset_of` of offset_of[Rec](count), and nil in every other
	// form. The field is a label where that callee is the layout query's.
	// The pass that asks knows what the callee means: beside a
	// declaration of the program that a call of the spelling calls, the
	// call is no query, and its argument is an expression.
	query *ast.Identifier
}

// unscopedNames are the identifiers that are no name in scope among the
// parts of node: of the one expression or declaration, not of what stands
// inside its parts, but for the predicate of a refinement and the guards
// and effects of a protocol, which are read whole. A pass asks it of
// every expression, and of every declaration of a protocol and of a type,
// before it reaches the identifiers inside, and treats the ones it is
// given by their form.
func unscopedNames(node ast.Node) []unscopedName {
	var names []unscopedName
	add := func(id *ast.Identifier, form unscopedForm) {
		if id != nil {
			names = append(names, unscopedName{id: id, form: form})
		}
	}
	switch n := node.(type) {
	case *ast.ProtocolDeclaration:
		if n == nil {
			return nil
		}
		add(n.Initial, protocolState)
		for _, transition := range n.Transitions {
			if transition == nil {
				continue
			}
			add(transition.Name, protocolTransition)
			add(transition.From, protocolState)
			add(transition.To, protocolState)
		}
		for _, fairness := range n.Fairness {
			if fairness != nil {
				add(fairness.Step, protocolTransition)
			}
		}
		for _, liveness := range n.Liveness {
			if liveness == nil {
				continue
			}
			// A side is a state's name or a Bool expression over the
			// data (livenessState).
			for _, side := range []ast.Expression{liveness.From, liveness.Target} {
				if _, isState := livenessState(side); isState {
					add(side.(*ast.Identifier), protocolState)
				}
			}
		}
		for _, fact := range n.Facts {
			if fact == nil {
				continue
			}
			add(fact.Name, protocolFact)
			for _, marker := range fact.Markers {
				add(marker, protocolFact)
			}
		}
		// `set(to: u16): Idle -> Idle when data.level < 9 then { data.level = to }`:
		// every `data` of a guard and of an effect is the protocol's data.
		// A label of that spelling, `cell.data`, is a label.
		data := &syntaxVisitor{ident: func(id *ast.Identifier, label bool) {
			if !label && id.Value == protocolDataName {
				add(id, protocolData)
			}
		}}
		for _, transition := range n.Transitions {
			if transition == nil {
				continue
			}
			if transition.Guard != nil {
				data.walk(reflect.ValueOf(transition.Guard), false)
			}
			if transition.Effects != nil {
				data.walk(reflect.ValueOf(transition.Effects), false)
			}
		}
		return names
	case *ast.ADTType:
		// `Small: type = u32 where value < 50`: every `value` of the
		// predicate is the value the refinement holds. A label of that
		// spelling, `p.value`, is a label.
		if n == nil || n.Refinement == nil {
			return nil
		}
		(&syntaxVisitor{ident: func(id *ast.Identifier, label bool) {
			if !label && id.Value == typechecker.RefinementSubject {
				add(id, refinementSubject)
			}
		}}).walk(reflect.ValueOf(n.Refinement), false)
		return names
	case ast.Expression:
		if state := typechecker.BufferCustodyState(n); state != nil {
			add(state, custodyState)
		}
		// offset_of[T](field): the argument is a field's label where the
		// call is the query, which the checker reads at one bracket
		// (typechecker.OffsetOfField).
		if call, isCall := n.(*ast.InvocationExpression); isCall {
			if callee, field := typechecker.OffsetOfField(call); field != nil {
				names = append(names, unscopedName{id: field, form: offsetOfField, query: callee})
			}
		}
	}
	return names
}
