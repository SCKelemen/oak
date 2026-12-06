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
//   - the quantifier form of a protocol's line, `count`, `all`, `any` or
//     `none` called in a transition's guard, in its effects and in a side
//     of a liveness property that is no state's name: the lowering reads
//     the callee by its spelling, whatever the program declares under it
//     (quantifierForms, docs/spec/112-protocols.md section 1), and writes
//     a call of a function it projects in its place. In the two-argument
//     form, `any(data.peers, acked)`, the second argument names a Bool
//     field of the element and is a field's label;
//   - the subject of a refinement's predicate, `value` in
//     `Small: type = u32 where value < 50`, which the checker binds for
//     the predicate under that spelling (typechecker.RefinementSubject,
//     docs/spec/20-types.md section 12);
//   - the data of a protocol in a transition's guard and effects and in
//     a side of a liveness property that is no state's name, `data` in
//     `when data.level < 9 then { data.level = to }` and in
//     `eventually Idle -> data.level == 9`, which the lowering of the
//     protocol binds under that spelling in the functions it writes
//     (protocolDataName, docs/spec/112-protocols.md);
//   - the word `receiver` in the clause of the function a transition
//     goes `via`, `via Handle.close(consumed receiver)`, which marks the
//     receiver of a method and is no parameter's name
//     (docs/spec/112-protocols.md section 5.1).
//
// What a pass does with an identifier it is given is the pass's to say,
// by the form. A label is kept as written. A marker that the checker
// looks up among the declarations, to refuse one that names a
// declaration, is the custody state: beside a declaration of its
// spelling in the same package it names that declaration, as it does in
// one file. The subject of a predicate and the data of a protocol are
// bound by the compiler for the one declaration and are kept as written,
// and so is the word `receiver`, which the lowering reads by its
// spelling.
//
// Given a declaration's spelling, the callee of a quantifier form is a
// call of that declaration: a guard `count(data.acks) >= u32(2)` beside a
// function `count` of the same package called the function, and the
// program built to another value than the same text in one file. The
// field of the two-argument form was a field the element does not have.
//
// Not told here, because each is a name in scope: the function a
// transition goes `via`, and the type before its dot; a `resource` type;
// a transition's parameter, which is a binder; the parameter of the
// callable that a mode or a result clause names (`borrowed h`,
// `: borrow a`), which is the binder of that function under whatever
// spelling a pass gave it with its uses; and the binder of the predicate
// form of a quantifier, `p` in count(data.peers, p, p.acked), which binds
// its uses in the predicate.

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
	// protocolQuantifier is the callee of a quantifier form in a
	// protocol's guard, effects or liveness side: `count`, `all`, `any`
	// or `none`.
	protocolQuantifier
	// protocolQuantifierField is the second argument of the two-argument
	// quantifier form, which names a Bool field of the element.
	protocolQuantifierField
	// refinementSubject is the subject of a refinement's predicate.
	refinementSubject
	// protocolData is the data of a protocol in a guard, in an effect and
	// in a side of a liveness property.
	protocolData
	// protocolReceiver is the word `receiver` in the modes and in the
	// result identity of the function a transition goes `via`.
	protocolReceiver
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
// inside its parts, but for the predicate of a refinement and the
// guards, the effects and the liveness sides of a protocol, which are
// read whole. A pass asks it of every expression, and of every
// declaration of a protocol and of a type, before it reaches the
// identifiers inside, and treats the ones it is given by their form.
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
		// The quantifier forms, where the lowering reads them
		// (checkQuantifiers): a guard, the effects, and a side of a
		// liveness property that is no state's name.
		quantifiers := func(node ast.Node) {
			rewriteExpressions(node, func(e ast.Expression) ast.Expression {
				callee, field := quantifierForm(e)
				add(callee, protocolQuantifier)
				add(field, protocolQuantifierField)
				return nil
			})
		}
		for _, transition := range n.Transitions {
			if transition == nil {
				continue
			}
			if transition.Guard != nil {
				quantifiers(&ast.ExpressionStatement{Expression: transition.Guard})
			}
			if transition.Effects != nil {
				quantifiers(transition.Effects)
			}
		}
		for _, liveness := range n.Liveness {
			if liveness == nil {
				continue
			}
			for _, side := range []ast.Expression{liveness.From, liveness.Target} {
				if side == nil {
					continue
				}
				if _, isState := livenessState(side); !isState {
					quantifiers(&ast.ExpressionStatement{Expression: side})
				}
			}
		}
		// `set(to: u16): Idle -> Idle when data.level < 9 then { data.level = to }`:
		// every `data` of a guard and of an effect is the protocol's data,
		// and so is every one of a side of a liveness property that is no
		// state's name, `eventually Idle -> data.level == 9`, which the
		// lowering writes as a function of the state and the data
		// (livenessPredicates). A label of that spelling, `cell.data`, is
		// a label.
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
		for _, liveness := range n.Liveness {
			if liveness == nil {
				continue
			}
			for _, side := range []ast.Expression{liveness.From, liveness.Target} {
				if side == nil {
					continue
				}
				if _, isState := livenessState(side); !isState {
					data.walk(reflect.ValueOf(side), false)
				}
			}
		}
		// `shut: Open -> Closed via Handle.close(consumed receiver)`: the
		// word marks the receiver of the method, in a mode and in a
		// result identity, where the lowering reads it by its spelling
		// before it looks for a parameter of the name. Any other name
		// there is a parameter of the function, a binder renamed with
		// its uses.
		for _, transition := range n.Transitions {
			if transition == nil {
				continue
			}
			for _, mode := range transition.Modes {
				if mode != nil && mode.Name != nil && mode.Name.Value == protocolReceiverWord {
					add(mode.Name, protocolReceiver)
				}
			}
			if transition.Result != nil {
				for _, name := range transition.Result.Names {
					if name != nil && name.Value == protocolReceiverWord {
						add(name, protocolReceiver)
					}
				}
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

// quantifierForm reads an expression of a protocol's line as a quantifier
// form and gives its callee, and in the two-argument form the identifier
// that names the element's Bool field; nil for both where the expression
// is no call of `count`, `all`, `any` or `none` by that name. It is how
// the lowering reads the form: every call of such a name is one, and a
// call that has not the form's shape is refused in the form's words
// (checkQuantifiers); the field is the one quantifierCallFull reads.
func quantifierForm(e ast.Expression) (callee, field *ast.Identifier) {
	call, isCall := e.(*ast.InvocationExpression)
	if !isCall || call == nil {
		return nil, nil
	}
	callee, isName := call.Function.(*ast.Identifier)
	if !isName || callee == nil || !quantifierForms[callee.Value] {
		return nil, nil
	}
	if _, _, sub, _, _, isForm := quantifierCallFull(e); isForm && sub != "" && len(call.Arguments) == 2 {
		field, _ = call.Arguments[1].(*ast.Identifier)
	}
	return callee, field
}
