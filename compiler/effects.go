package compiler

// Effect clauses (docs/spec/60-effects-allocation.md section 2). A function
// may declare the effects it performs (`effects { Memory.Allocate }`) and
// forbid classes of effect (`forbids { Memory.Allocate, Os.Syscall }`). The
// forbidden set is checked against everything reachable through the call
// graph, after specialization, so the check sees concrete callees. Facts
// are never guessed: an extern or asm-backed function without an `effects`
// clause has unknown effects and violates any `forbids` that reaches it
// (declare `effects { }` to assert none), and a call through a function
// value cannot be followed and is treated the same way unless the value's
// type carries an effect row.

import (
	"fmt"
	"reflect"
	"slices"
	"sort"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/internal/stats"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/semir"
	"github.com/SCKelemen/oak/typechecker"
)

const (
	// CodeEffectForbidden reports a forbidden effect reachable from the
	// forbidding function, with the call path that carries it.
	CodeEffectForbidden = "OAK-E0101"
	// CodeEffectContradiction reports a function that declares an effect it
	// also forbids.
	CodeEffectContradiction = "OAK-E0102"
	// CodeEffectUnknown reports a forbidding function that reaches code whose
	// effects the compiler cannot know: an extern or asm-backed declaration
	// without an effects clause, or a call through a function value.
	CodeEffectUnknown = "OAK-E0103"
	// CodeSteadyAllocation reports a steady-state entry point (oak.mod
	// `steady`, docs/spec/85-discipline.md section 4) that reaches an
	// allocation, or code whose effects cannot be known.
	CodeSteadyAllocation = "OAK-E0104"
	// CodeEffectRow reports a function value that does not fit the effect
	// row of the function type it is passed or bound to
	// (docs/spec/60-effects-allocation.md section 2a): it performs an
	// effect outside the row, or its effects cannot be known.
	CodeEffectRow = "OAK-E0105"
	// CodeEffectUndeclared reports an effect name, in a forbids clause or in
	// the effect row of a function type, that nothing in the build declares
	// (docs/spec/60-effects-allocation.md section 2c): a misspelling, or an
	// effect of a package the build does not import.
	CodeEffectUndeclared = "OAK-E0106"
	// CodeEffectBody reports a function with an Oak body whose declared
	// `effects { ... }` clause omits an effect reachable from its body
	// (effects-discipline-memory F9): on an Oak body, `effects { ... }` is a
	// checked upper bound, matching effect rows on function types.
	CodeEffectBody = "OAK-E0107"
)

const allocateEffect = "Memory.Allocate"

type effectSet map[string]bool

func effectKey(e *ast.EffectName) string { return e.Namespace + "." + e.Name }

// effectFacts is what the analysis knows about one function.
type effectFacts struct {
	fn       *ast.FunctionStatement
	declared effectSet
	// carried maps each effect a call through a rowed function value may
	// perform to the value's name: the row is the fact the call contributes.
	carried map[string]string
	// performed maps each effect the body performs through an operation of
	// the language itself, a machine member or a builtin, to the operation
	// as source writes it (`arm64.mmio_write_rw_u64`). The effect is the
	// class of the one the semantic IR gives the operation
	// (semir.LookupOperationEffect; docs/spec/60-effects-allocation.md
	// section 2).
	performed map[string]string
	// unknownSites are the reasons the function's effects are not fully
	// known: its own undeclared foreign body, or calls through values.
	unknownSites []string
	callees      []string
	// localRows records the binding at each use of a function value the
	// body can name: a parameter, a local, a pattern binder, a function
	// declared inside the body, or a package-level binding. A present nil
	// row is an unbounded callback.
	localRows map[*ast.Identifier]effectSet
	// asDeclared marks facts read off a declaration the checker has not
	// typed: a generic function as the package declares it, which is
	// checked only as its instances (collectDeclaredEffectFacts).
	asDeclared bool
}

// effectBinding is one binding of a function value in scope, innermost
// first.
type effectBinding struct {
	name string
	row  effectSet
	// pattern marks the binder of a match pattern. Its type is not
	// written, so it is a function value only where the checker typed a
	// use of it as one, and it is the one binding that may share the name
	// of an enclosing binding or of a function of the program.
	pattern bool
	outer   *effectBinding
	// far is what a long walk from this binding found for a name: the
	// binding of it, or nil where nothing binds it (lookup).
	far map[string]*effectBinding
	// names is the names bound by this binding and every binding made
	// around it or under one around it: one set for all the bindings that
	// share an outermost one.
	names map[string]bool
}

// bind puts a binding of name inside b, which may be no binding at all.
func (b *effectBinding) bind(name string, row effectSet, pattern bool) *effectBinding {
	inner := &effectBinding{name: name, row: row, pattern: pattern, outer: b}
	if b != nil {
		inner.names = b.names
	} else {
		inner.names = make(map[string]bool)
	}
	inner.names[name] = true
	return inner
}

// farEffectBinding is the number of bindings a lookup passes before what
// it finds is kept in the binding it started from, and
// countedEffectBinding the number it passes before they are counted
// (internal/stats: scope-steps).
const (
	farEffectBinding     = 32
	countedEffectBinding = 8
)

// lookup finds the nearest binding of name from b outward, or nil. The
// binders of a row of matches, one in the arm of another, are a chain as
// long as the row (docs/spec/10-syntax.md section 15), and every
// identifier at its end walked it: the square of the row for the body.
// Most identifiers name no function value and no binder, and a name that
// no binding has (names) is bound nowhere, without a walk. For the rest, a
// binding and what is around it never change once made, so what a walk
// found from a binding is what every later walk from it finds: a walk
// that passed more than farEffectBinding bindings leaves its answer where
// it started, and a walk that comes to such a binding ends there.
func (b *effectBinding) lookup(name string) *effectBinding {
	if b == nil || !b.names[name] {
		return nil
	}
	steps := 0
	for cur := b; cur != nil; cur = cur.outer {
		if cur.name == name {
			b.keep(name, cur, steps)
			return cur
		}
		if cur.far != nil {
			if found, kept := cur.far[name]; kept {
				b.keep(name, found, steps)
				return found
			}
		}
		steps++
	}
	b.keep(name, nil, steps)
	return nil
}

// keep records what a walk of steps bindings from b found for name.
func (b *effectBinding) keep(name string, found *effectBinding, steps int) {
	if steps <= countedEffectBinding {
		return
	}
	stats.ScopeSteps.Add(uint64(steps))
	if steps <= farEffectBinding {
		return
	}
	if b.far == nil {
		b.far = make(map[string]*effectBinding)
	}
	b.far[name] = found
}

// isFunctionType reports whether a checked type is a function value's: an
// Oak function type or a foreign function pointer (docs/spec/92-ffi.md
// section 2.10).
func isFunctionType(typ typechecker.Type) bool {
	switch typ.(type) {
	case *typechecker.FunctionType, *typechecker.CFnType:
		return true
	}
	return false
}

// functionTypeSyntax reports whether an annotation is written as a function
// type or as a foreign function pointer type.
func functionTypeSyntax(typ ast.Expression) bool {
	if _, isFn := typ.(*ast.FunctionTypeExpression); isFn {
		return true
	}
	_, isForeign := typechecker.CFnTypeExpression(typ)
	return isForeign
}

// bindsFunctionValue reports whether a declaration binds a function value:
// its annotation is a function type, its initializer is a literal, or it
// has no annotation and the checker typed its initializer as a function.
func bindsFunctionValue(decl *ast.VariableDeclaration, tc *typechecker.TypeChecker) bool {
	if functionTypeSyntax(decl.Type) {
		return true
	}
	if _, literal := decl.Value.(*ast.FunctionLiteral); literal {
		return true
	}
	return decl.Type == nil && decl.Value != nil && tc != nil && isFunctionType(tc.Env().CheckedExpressionType(decl.Value))
}

// globalEffectBindings lists the package-level bindings that hold function
// values. A call through one is a call through a value like a local one
// (`G: (u32) -> u32 = f`, then `G(x)`); the review found it read as a
// builtin with no effect (effects-discipline-memory F2).
func globalEffectBindings(program *ast.Program, tc *typechecker.TypeChecker) *effectBinding {
	var globals *effectBinding
	for _, stmt := range program.Statements {
		if decl, ok := stmt.(*ast.VariableDeclaration); ok && decl.Name != nil && bindsFunctionValue(decl, tc) {
			row, _ := rowOf(decl.Type)
			globals = globals.bind(decl.Name.Value, row, false)
		}
	}
	return globals
}

// rowOf returns the effect row of a function type, if it declares one.
func rowOf(typ ast.Expression) (effectSet, bool) {
	ft, ok := typ.(*ast.FunctionTypeExpression)
	if !ok || !ft.EffectsDeclared {
		return nil, false
	}
	row := effectSet{}
	for _, e := range ft.Effects {
		row[effectKey(e)] = true
	}
	return row, true
}

func rowText(row effectSet) string {
	keys := make([]string, 0, len(row))
	for k := range row {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	return strings.Join(keys, ", ")
}

// applySteadyEntries gives each steady-state entry point (internal name ->
// source spelling) the implicit forbids { Memory.Allocate }, keeping any
// clause it declares itself. Returns the entry points found.
func applySteadyEntries(program *ast.Program, steady map[string]string) map[string]string {
	found := map[string]string{}
	if len(steady) == 0 {
		return found
	}
	for _, stmt := range program.Statements {
		fn, ok := stmt.(*ast.FunctionStatement)
		if !ok || fn.Name == nil || fn.Receiver != nil {
			continue
		}
		label, isEntry := steady[fn.Name.Value]
		if !isEntry {
			continue
		}
		found[fn.Name.Value] = label
		declared := false
		for _, e := range fn.Forbids {
			if effectKey(e) == allocateEffect {
				declared = true
			}
		}
		if !declared {
			fn.Forbids = append(fn.Forbids, &ast.EffectName{Token: fn.Name.Token, Namespace: "Memory", Name: "Allocate"})
		}
	}
	return found
}

// Use the same receiver-qualified identity as type checking and code emission.
func effectFunctions(program *ast.Program) (map[string]*ast.FunctionStatement, []string) {
	functions := map[string]*ast.FunctionStatement{}
	var order []string
	for _, stmt := range program.Statements {
		fn, _ := stmt.(*ast.FunctionStatement)
		name := fn.BindingName()
		if name != "" && functions[name] == nil {
			functions[name] = fn
			order = append(order, name)
		}
	}
	return functions, order
}

// analyzeEffects checks every forbids clause and every declared effects
// upper bound on functions with Oak bodies. `steady` names the entry points
// whose Memory.Allocate clause the manifest implied; their findings carry the
// steady-state diagnostic and spelling. `anyRows` says whether the program as
// written has an effect row on a function type (readEffectNames); no later
// phase adds one, so without it the row checks have nothing to judge.
func analyzeEffects(program *ast.Program, steady map[string]string, anyRows bool, tc *typechecker.TypeChecker) []*diagnostic.Diagnostic {
	anyForbids := false
	anyBodyEffects := false
	for _, stmt := range program.Statements {
		fn, ok := stmt.(*ast.FunctionStatement)
		if !ok {
			continue
		}
		if len(fn.Forbids) > 0 {
			anyForbids = true
		}
		if fn.EffectsDeclared && fn.Body != nil && fn.ExternSymbol == "" && !fn.AsmBacked {
			anyBodyEffects = true
		}
	}
	if !anyForbids && !anyRows && !anyBodyEffects {
		return nil
	}
	functions, order := effectFunctions(program)
	globals := globalEffectBindings(program, tc)
	facts := map[string]*effectFacts{}
	for _, name := range order {
		facts[name] = collectEffectFacts(functions[name], functions, globals, tc)
	}
	var diags []*diagnostic.Diagnostic
	report := func(code string, node ast.Node, format string, args ...interface{}) {
		diags = append(diags, diagnostic.NewDiagnosticFromNodeWithCode(node, "compiler", code, fmt.Sprintf(format, args...)))
	}
	formatDeclared := func(declared effectSet) string {
		text := rowText(declared)
		if text == "" {
			return "effects { }"
		}
		return "effects { " + text + " }"
	}
	for _, name := range order {
		fn := functions[name]
		checkForbids := len(fn.Forbids) > 0
		checkBody := fn.EffectsDeclared && fn.Body != nil && fn.ExternSymbol == "" && !fn.AsmBacked
		if !checkForbids && !checkBody {
			continue
		}
		own := facts[name]
		label, isSteady := steady[name]
		reachable := reachableEffects(name, own, facts)
		if checkForbids {
			for _, forbidden := range fn.Forbids {
				key := effectKey(forbidden)
				if own.declared[key] {
					if isSteady && key == allocateEffect {
						report(CodeSteadyAllocation, forbidden, "steady-state entry point %s (oak.mod: steady %s) declares %s itself", name, label, key)
					} else {
						report(CodeEffectContradiction, forbidden, "%s declares %s and forbids it", name, key)
					}
					continue
				}
				if value := own.carried[key]; value != "" {
					report(CodeEffectForbidden, forbidden, "%s forbids %s, which it may perform through the function value %s (its type allows it)", name, key, value)
					continue
				}
				if origin, ok := reachable.effects[key]; ok {
					last := origin.function
					path := origin.path(reachable)
					performs := fmt.Sprintf("which %s performs", last)
					if value := origin.through; value != "" {
						performs = fmt.Sprintf("which %s may perform through the function value %s", last, value)
					}
					if isSteady && key == allocateEffect {
						report(CodeSteadyAllocation, forbidden, "steady-state entry point %s (oak.mod: steady %s) reaches %s, %s: %s", name, label, key, performs, strings.Join(path, " -> "))
					} else {
						report(CodeEffectForbidden, forbidden, "%s forbids %s, %s: %s", name, key, performs, strings.Join(path, " -> "))
					}
				}
			}
			if site := reachable.unknownSite; site != "" {
				path := reachable.path(reachable.unknownFunction)
				if isSteady {
					report(CodeSteadyAllocation, fn.Name, "steady-state entry point %s (oak.mod: steady %s) reaches %s (%s), whose effects the compiler cannot know; declare them with an effects clause", name, label, site, strings.Join(path, " -> "))
				} else {
					report(CodeEffectUnknown, fn.Name, "%s forbids effects, but the compiler cannot know the effects of %s (%s); declare them with an effects clause", name, site, strings.Join(path, " -> "))
				}
			}
		}
		if checkBody {
			keys := make([]string, 0, len(reachable.effects))
			for key := range reachable.effects {
				if !own.declared[key] {
					keys = append(keys, key)
				}
			}
			sort.Strings(keys)
			for _, key := range keys {
				origin := reachable.effects[key]
				path := origin.path(reachable)
				performs := fmt.Sprintf("which %s performs", origin.function)
				if value := origin.through; value != "" {
					performs = fmt.Sprintf("which %s may perform through the function value %s", origin.function, value)
				}
				report(CodeEffectBody, fn.Name, "%s declares %s, but reaches %s, %s: %s", name, formatDeclared(own.declared), key, performs, strings.Join(path, " -> "))
			}
			if !checkForbids && reachable.unknownSite != "" {
				path := reachable.path(reachable.unknownFunction)
				report(CodeEffectUnknown, fn.Name, "%s declares %s, but the compiler cannot know the effects of %s (%s); declare them with an effects clause", name, formatDeclared(own.declared), reachable.unknownSite, strings.Join(path, " -> "))
			}
		}
	}
	if anyRows {
		diags = append(diags, checkEffectRows(program, functions, order, facts, globals, tc)...)
	}
	return diags
}

// recordFieldSyntax maps each declared record (by its internal name) to
// the type syntax of its fields, where effect rows on function-typed
// fields live (docs/spec/60-effects-allocation.md section 2a).
func recordFieldSyntax(program *ast.Program) map[string]map[string]ast.Expression {
	records := map[string]map[string]ast.Expression{}
	for _, stmt := range program.Statements {
		adt, ok := stmt.(*ast.ADTType)
		if !ok || adt.Name == nil || len(adt.Variants) != 1 {
			continue
		}
		literal, isRecord := adt.Variants[0].Literal.(*ast.RecordLiteral)
		if !isRecord {
			continue
		}
		fields := map[string]ast.Expression{}
		for _, f := range literal.FieldOrder {
			fields[f.Name] = f.Value
		}
		records[adt.Name.Value] = fields
	}
	return records
}

// rowContext is what the row checks consult beyond the call facts: the
// checker's recorded expression types (for record literals and field
// reads) and the records' field syntax (for the rows on their fields).
type rowContext struct {
	tc      *typechecker.TypeChecker
	records map[string]map[string]ast.Expression
}

// fieldRow returns the effect row of a record field, when the field has a
// function type carrying one, and whether the field has a function type
// at all.
func (rc *rowContext) fieldRow(recordName, field string) (effectSet, bool, bool) {
	fields, known := rc.records[recordName]
	if !known {
		return nil, false, false
	}
	typ, has := fields[field]
	if !has {
		return nil, false, false
	}
	_, isFn := typ.(*ast.FunctionTypeExpression)
	row, rowed := rowOf(typ)
	return row, rowed, isFn
}

// recordTypeName is the internal name of an expression's record type as
// the checker recorded it, or "".
func (rc *rowContext) recordTypeName(expr ast.Expression) string {
	if rc == nil || rc.tc == nil {
		return ""
	}
	typ := rc.tc.Env().CheckedExpressionType(expr)
	if record, ok := typ.(*typechecker.RecordType); ok {
		return record.Name
	}
	return ""
}

// effectCallee names the function or the method of the program a call
// reaches, or "" where it reaches none by its name: a uniform free call has
// already been rewritten to an identifier, and a receiver method keeps its
// dot syntax and its resolved declaration key.
//
// Which a call by name is, the checker says (ast.CallBinding). A builtin's
// call, the construction of a refinement and a call through a value in
// scope reach no function of the program, whatever the callee is spelled
// like: the binder of an arm may carry the name of a function of the
// package (docs/spec/83-modules.md section 3.4), and the row check then
// held the arguments of a call through the binder to the rows of that
// function's parameters, an OAK-E0105 for a call that performs nothing
// the binder's type excludes. A call that carries no binding is read by
// its name: one the rewrite of an operator wrote, which names a function
// of the package, and one of a declaration the checker has not typed
// (collectDeclaredEffectFacts).
//
// One call the checker binds to a value names a function all the same.
// The checker respells the callee of a call of a generic function to the
// instance the call makes (docs/spec/20-types.md section 11.2). For a
// constrained function declared inside a body it does so after it bound
// the call to the name the body declares, a value in scope, and the
// record stays. The instance is a function of the program where the
// template reads nothing of the body, and its name is one no program can
// write (ast.InstanceName, ast.LocalTemplateName), so no binder carries
// it: the call is read by that name.
func effectCallee(call *ast.InvocationExpression) string {
	if call.ResolvedMethod != "" {
		return call.ResolvedMethod
	}
	id, named := call.Function.(*ast.Identifier)
	switch call.CheckedBinding {
	case ast.CallIntrinsic, ast.CallRefinement, ast.CallLibrary:
		return ""
	case ast.CallValue:
		if named && instanceName(id.Value) {
			return id.Value
		}
		return ""
	}
	if named {
		return id.Value
	}
	return ""
}

// instanceName reports whether name is the compiler's name of an instance
// of a generic function: of a function of the package, or of one declared
// inside a body.
func instanceName(name string) bool {
	if _, instance := ast.InstanceNamed(name); instance {
		return true
	}
	return ast.LocalTemplateNamed(name)
}

// checkEffectRows validates the function values supplied to rowed parameters,
// locals, and fields at initialization and on reassignment, in every
// function body and in the initializers of package-level bindings.
func checkEffectRows(program *ast.Program, functions map[string]*ast.FunctionStatement, order []string, facts map[string]*effectFacts, globals *effectBinding, tc *typechecker.TypeChecker) []*diagnostic.Diagnostic {
	rc := &rowContext{tc: tc, records: recordFieldSyntax(program)}
	var diags []*diagnostic.Diagnostic
	reported := map[string]bool{}
	report := func(node ast.Node, format string, args ...interface{}) {
		d := diagnostic.NewDiagnosticFromNodeWithCode(node, "compiler", CodeEffectRow, fmt.Sprintf(format, args...))
		key := d.PlainText()
		if reported[key] {
			return
		}
		reported[key] = true
		diags = append(diags, d)
	}
	// checkIn checks the positions under root, which belongs to the named
	// function or package-level binding; own resolves the function values
	// used there.
	checkIn := func(name string, own *effectFacts, root ast.Node) {
		check := func(node ast.Node, value ast.Expression, row effectSet, slot string) {
			effects, unknown, path := valueEffects(value, own, facts, functions, rc)
			at := ""
			if len(path) > 0 {
				at = " (" + strings.Join(path, " -> ") + ")"
			}
			if unknown != "" {
				report(node, "%s: the value for %s, whose type allows effects { %s }, has effects the compiler cannot know: %s%s", name, slot, rowText(row), unknown, at)
				return
			}
			keys := make([]string, 0, len(effects))
			for k := range effects {
				keys = append(keys, k)
			}
			sort.Strings(keys)
			for _, key := range keys {
				if !row[key] {
					report(node, "%s: the value for %s, whose type allows effects { %s }, performs %s: %s", name, slot, rowText(row), key, strings.Join(effects[key], " -> "))
					return
				}
			}
		}
		// A function value of a template declared in the body enters no
		// position: the positions are those of its instances
		// (templateOfBody).
		walkLoweredNodes(root, func(n ast.Node) {
			switch v := n.(type) {
			case *ast.InvocationExpression:
				// The parameters an argument enters: those of the function
				// or method called, or of a literal called where it is
				// written.
				callee := effectCallee(v)
				var parameters []*ast.FunctionParameter
				if literal, called := v.Function.(*ast.FunctionLiteral); called {
					parameters, callee = literal.Parameters, "the function literal"
				} else if target := functions[callee]; target != nil {
					parameters = target.Parameters
				}
				for i, param := range parameters {
					if i >= len(v.Arguments) || param == nil || param.Name == nil || param.Variadic {
						continue
					}
					if row, rowed := rowOf(param.Type); rowed {
						check(v.Arguments[i], v.Arguments[i], row, fmt.Sprintf("parameter %s of %s", param.Name.Value, callee))
					}
				}
			case *ast.VariableDeclaration:
				if v.Value == nil || v.Name == nil {
					return
				}
				if row, rowed := rowOf(v.Type); rowed {
					check(v, v.Value, row, "the declaration of "+v.Name.Value)
				}
			case *ast.AssignmentStatement:
				if row := own.localRows[v.Name]; row != nil {
					check(v, v.Value, row, "the assignment to "+v.Name.Value)
				}
			case *ast.IndexAssignmentStatement:
				if field, ok := v.Target.Index.(*ast.Identifier); ok && v.Target.Dot {
					recordName := rc.recordTypeName(v.Target.Left)
					if row, rowed, _ := rc.fieldRow(recordName, field.Value); rowed {
						// Reported at the value, as a field of a record
						// literal is below.
						check(v.Value, v.Value, row, fmt.Sprintf("field %s of %s", field.Value, modules.DemangleText(recordName)))
					}
				}
			case *ast.RecordLiteral:
				// A function value stored in a rowed record field (a
				// captured step) is checked where the record is built.
				recordName := rc.recordTypeName(v)
				if recordName == "" {
					return
				}
				for _, f := range v.FieldOrder {
					if row, rowed, _ := rc.fieldRow(recordName, f.Name); rowed {
						check(f.Value, f.Value, row, fmt.Sprintf("field %s of %s", f.Name, modules.DemangleText(recordName)))
					}
				}
			}
		})
	}
	for _, name := range order {
		if fn := functions[name]; fn.Body != nil {
			checkIn(name, facts[name], fn.Body)
		}
	}
	for _, stmt := range program.Statements {
		// The initializer of a package-level binding is a position like a
		// local one: `G: Step = Step { run: f }` builds a record, and
		// `G: (u32) -> u32 effects { } = f` binds a rowed value.
		if decl, ok := stmt.(*ast.VariableDeclaration); ok && decl.Name != nil && decl.Value != nil {
			own := &effectFacts{carried: map[string]string{}, localRows: scopedEffectRows(reflect.ValueOf(decl.Value), globals, tc)}
			checkIn(decl.Name.Value, own, decl)
		}
	}
	return diags
}

// valueEffects computes what a function-valued expression may perform: the
// effects (each with the call path that reaches it) and, when they cannot
// all be known, the first unknown site with its path.
func valueEffects(value ast.Expression, own *effectFacts, facts map[string]*effectFacts, functions map[string]*ast.FunctionStatement, rc *rowContext) (map[string][]string, string, []string) {
	switch v := value.(type) {
	case *ast.IndexExpression:
		// A function value read from a record field: its row is the fact,
		// enforced on construction and field assignment.
		field, isField := v.Index.(*ast.Identifier)
		if !v.Dot || !isField {
			return nil, "the expression " + v.String() + " is not a function value the analysis can follow", nil
		}
		recordName := rc.recordTypeName(v.Left)
		if recordName == "" {
			return nil, "the record of " + v.String() + " has no recorded type", nil
		}
		row, rowed, isFn := rc.fieldRow(recordName, field.Value)
		if !isFn {
			return nil, v.String() + " is not a function-typed field", nil
		}
		if !rowed {
			return nil, "the field " + v.String() + " has no effect row", nil
		}
		effects := map[string][]string{}
		for key := range row {
			effects[key] = []string{v.String()}
		}
		return effects, "", nil
	case *ast.Identifier:
		if row, local := own.localRows[v]; local {
			if row == nil {
				return nil, "the function value " + v.Value + " has no effect row", nil
			}
			effects := map[string][]string{}
			for key := range row {
				effects[key] = []string{v.Value}
			}
			return effects, "", nil
		}
		if target, known := functions[v.Value]; known {
			if param := rowedParameter(target.Parameters); param != "" {
				return nil, fmt.Sprintf("%s takes the function value %s under an effect row, which is checked only where %s is called by name", v.Value, param, v.Value), nil
			}
			return closureEffects(v.Value, facts)
		}
		return nil, "the function value " + v.Value + " cannot be followed", nil
	case *ast.FunctionLiteral:
		if v.Body == nil {
			return nil, "the function literal has no body to analyze", nil
		}
		if param := rowedParameter(v.Parameters); param != "" {
			return nil, fmt.Sprintf("the function literal takes the function value %s under an effect row, which is checked only where the literal is called directly", param), nil
		}
		lit := &effectFacts{carried: map[string]string{}, localRows: own.localRows, asDeclared: own.asDeclared}
		collectBodyFacts(lit, v.Body, functions)
		return closureFrom("the function literal", lit, facts)
	}
	return nil, "the expression is not a function name, a rowed value, or a literal", nil
}

// rowedParameter names the first parameter whose type is a function type
// with an effect row, or "". The effects of a function with such a
// parameter are known on a condition: each argument for it fits the row.
// The condition is checked where the function is called by name (or a
// literal where it is written). A call through a value of the function's
// type passes arguments that nothing checks, because a row is not part of
// type identity, so such a function is not followed as a value: admitting
// it into a row would let `k: (...) -> R effects { } = apply` and then
// `k(sys)` perform what the row excludes.
func rowedParameter(params []*ast.FunctionParameter) string {
	for _, param := range params {
		if param == nil || param.Name == nil {
			continue
		}
		if _, rowed := rowOf(param.Type); rowed {
			return param.Name.Value
		}
	}
	return ""
}

// closureEffects is valueEffects for a function named in the program.
func closureEffects(start string, facts map[string]*effectFacts) (map[string][]string, string, []string) {
	return closureFrom(start, facts[start], facts)
}

type effectOrigin struct {
	function string
	through  string // nonempty when a call through a function value carries this effect
	// operation is the machine member or builtin that performs the effect
	// in function, when one does.
	operation string
}

// path is the call path from the root to the function the effect comes
// from, ending with the machine member or builtin that performs it there.
func (o effectOrigin) path(r effectReachability) []string {
	path := r.path(o.function)
	if o.operation != "" {
		path = append(path, o.operation)
	}
	return path
}

type effectReachability struct {
	parent          map[string]string
	effects         map[string]effectOrigin
	unknownFunction string
	unknownSite     string
}

// One breadth-first traversal records the first witness of each effect and
// unknown site. Keep only predecessor links until a diagnostic needs a path.
func reachableEffects(root string, rootFacts *effectFacts, facts map[string]*effectFacts) effectReachability {
	r := effectReachability{parent: map[string]string{root: ""}, effects: map[string]effectOrigin{}}
	queue := []string{root}
	for i := 0; i < len(queue); i++ {
		name := queue[i]
		f := facts[name]
		if i == 0 {
			f = rootFacts // a function literal has no entry in the named graph
		}
		if f == nil {
			continue
		}
		if r.unknownSite == "" && len(f.unknownSites) != 0 {
			r.unknownSite = f.unknownSites[0]
			r.unknownFunction = name
		}
		for key := range f.declared {
			if _, seen := r.effects[key]; !seen {
				r.effects[key] = effectOrigin{function: name}
			}
		}
		for key, value := range f.carried {
			if _, seen := r.effects[key]; !seen {
				r.effects[key] = effectOrigin{function: name, through: value}
			}
		}
		for key, operation := range f.performed {
			if _, seen := r.effects[key]; !seen {
				r.effects[key] = effectOrigin{function: name, operation: operation}
			}
		}
		for _, callee := range f.callees {
			if _, seen := r.parent[callee]; !seen {
				r.parent[callee] = name
				queue = append(queue, callee)
			}
		}
	}
	return r
}

func (r effectReachability) path(name string) []string {
	var path []string
	for name != "" {
		path = append(path, name)
		name = r.parent[name]
	}
	slices.Reverse(path)
	return path
}

func closureFrom(root string, rootFacts *effectFacts, facts map[string]*effectFacts) (map[string][]string, string, []string) {
	r := reachableEffects(root, rootFacts, facts)
	if r.unknownSite != "" {
		return nil, r.unknownSite, r.path(r.unknownFunction)
	}
	effects := make(map[string][]string, len(r.effects))
	for key, origin := range r.effects {
		path := origin.path(r)
		if origin.through != "" {
			path = append(path, "the function value "+origin.through)
		}
		effects[key] = path
	}
	return effects, "", nil
}

// collectEffectFacts gathers a function's declared effects, its callees by
// name, and the sites whose effects cannot be known. The function is one
// of the checked program: a call of a compiler-known library in its body
// is one the checker marked (callsLibrary).
func collectEffectFacts(fn *ast.FunctionStatement, functions map[string]*ast.FunctionStatement, globals *effectBinding, tc *typechecker.TypeChecker) *effectFacts {
	return collectEffectFactsOf(fn, functions, globals, tc, false)
}

// collectDeclaredEffectFacts is collectEffectFacts for a declaration the
// checked program does not hold: a generic function as the package
// declares it, which the checker types only as its instances and replaces
// by them (typechecker.CheckProgram). The summary of a package's public
// surface reads it (apiEffectIndex.summarize). No checker marked its
// calls, so a library is known there by the spelling of its name, as a
// builtin is in a tree the checker has not seen (callsBuiltin).
func collectDeclaredEffectFacts(fn *ast.FunctionStatement, functions map[string]*ast.FunctionStatement, globals *effectBinding, tc *typechecker.TypeChecker) *effectFacts {
	return collectEffectFactsOf(fn, functions, globals, tc, true)
}

func collectEffectFactsOf(fn *ast.FunctionStatement, functions map[string]*ast.FunctionStatement, globals *effectBinding, tc *typechecker.TypeChecker, asDeclared bool) *effectFacts {
	f := &effectFacts{fn: fn, declared: effectSet{}, carried: map[string]string{}, asDeclared: asDeclared}
	for _, e := range fn.Effects {
		f.declared[effectKey(e)] = true
	}
	foreign := fn.ExternSymbol != "" || fn.AsmBacked || fn.Body == nil
	if foreign && !fn.EffectsDeclared {
		kind := "an extern"
		if fn.AsmBacked || (fn.ExternSymbol == "" && fn.Body == nil) {
			kind = "an asm-backed declaration"
		}
		f.unknownSites = append(f.unknownSites, kind+" "+fn.BindingName())
	}
	if fn.Body == nil {
		return f
	}
	f.localRows = localEffectRows(fn, globals, tc)
	collectBodyFacts(f, fn.Body, functions)
	// A dispatched function may run any of its realizations
	// (docs/spec/93-simd.md section 6): each is a callee, so the effects
	// reachable from the function are the union over the body and every
	// realization, whichever the processor selects.
	for _, slot := range fn.Dispatch {
		if _, known := functions[slot.Realization]; !known {
			continue
		}
		seen := false
		for _, callee := range f.callees {
			if callee == slot.Realization {
				seen = true
			}
		}
		if !seen {
			f.callees = append(f.callees, slot.Realization)
		}
	}
	sort.Strings(f.callees)
	return f
}

// localEffectRows resolves a callback at its use site. Sibling blocks may
// reuse the same spelling with different rows. Literal bodies inherit the
// enclosing bindings and introduce their own parameters. The package-level
// bindings are the outermost scope.
func localEffectRows(fn *ast.FunctionStatement, globals *effectBinding, tc *typechecker.TypeChecker) map[*ast.Identifier]effectSet {
	return scopedEffectRows(reflect.ValueOf(fn.Body), effectParameters(globals, fn.Parameters, true), tc)
}

// effectParameters binds the parameters that hold function values. Without
// rows, each is an unbounded callback: that is a parameter whose arguments
// nothing checks against its row.
func effectParameters(scope *effectBinding, params []*ast.FunctionParameter, rows bool) *effectBinding {
	for _, p := range params {
		if p == nil || p.Name == nil || !functionTypeSyntax(p.Type) {
			continue
		}
		var row effectSet
		if rows {
			row, _ = rowOf(p.Type)
		}
		scope = scope.bind(p.Name.Value, row, false)
	}
	return scope
}

// scopedEffectRows resolves every use of a function value under root to its
// binding, starting from scope.
func scopedEffectRows(root reflect.Value, scope *effectBinding, tc *typechecker.TypeChecker) map[*ast.Identifier]effectSet {
	var uses map[*ast.Identifier]effectSet
	var walk func(reflect.Value, *effectBinding)
	walk = func(v reflect.Value, scope *effectBinding) {
		walkSyntax(v, func(node any) bool {
			switch n := node.(type) {
			case *ast.BlockStatement:
				// The statements share this block's bindings in source order.
				walk(reflect.ValueOf(n.Statements), scope)
				return false
			case *ast.FunctionLiteral:
				// The arguments of a literal called where it is written
				// are checked against its rowed parameters
				// (checkEffectRows); one used as a value is not followed
				// when it has any (rowedParameter).
				inner := effectParameters(scope, n.Parameters, true)
				if len(n.Parameters) == 0 {
					for _, arg := range n.Arguments {
						inner = inner.bind(arg.Value, nil, false)
					}
				}
				walk(reflect.ValueOf(n.Body), inner)
				return false
			case *ast.FunctionStatement:
				// A function declared inside a body is not a node of the
				// call graph. Its body is read as part of this one, its
				// name is an unbounded callback from here on, and so are
				// its function parameters, whose arguments nothing checks.
				if n.Name == nil {
					return true
				}
				scope = scope.bind(n.Name.Value, nil, false)
				if typechecker.DeclaresTemplate(n) {
					// A template is not read: no body runs it as it is
					// declared (templateOfBody). Its name stays bound, so
					// that a call of the name which no instance took is a
					// call the analysis knows nothing of.
					return false
				}
				walk(reflect.ValueOf(n.Body), effectParameters(scope, n.Parameters, false))
				return false
			case *ast.MatchArm:
				// A pattern binds its names for the arm (`.Has(f) => f(x)`).
				inner := scope
				walkSyntax(reflect.ValueOf(n.Pattern), func(node any) bool {
					if binder, ok := node.(*ast.BindingPattern); ok && binder.Name != nil {
						inner = inner.bind(binder.Name.Value, nil, true)
					}
					return true
				})
				walk(reflect.ValueOf(n.Body), inner)
				return false
			case *ast.VariableDeclaration:
				if n.Name == nil {
					return true
				}
				if bindsFunctionValue(n, tc) {
					walk(reflect.ValueOf(n.Value), scope)
					row, _ := rowOf(n.Type)
					scope = scope.bind(n.Name.Value, row, false)
					return false
				}
			case *ast.Identifier:
				if b := scope.lookup(n.Value); b != nil {
					// A pattern binder hides whatever else has its name. It
					// is no function value only where the checker typed
					// this use as something else; a use the checker did
					// not type fails closed.
					if b.pattern && tc != nil {
						if typ := tc.Env().CheckedExpressionType(n); typ != nil && !isFunctionType(typ) {
							break
						}
					}
					if uses == nil {
						uses = make(map[*ast.Identifier]effectSet)
					}
					uses[n] = b.row
				}
			}
			return true
		})
	}
	walk(root, scope)
	return uses
}

// The declaration of a template inside a body is not read
// (templateOfBody, compiler/templates_of_bodies.go). Effects are judged
// after specialization, over the concrete call graph
// (docs/spec/60-effects-allocation.md section 2): a template is never
// checked or emitted as it is declared, and each specialization is a
// function of its own that carries the template's clauses
// (docs/spec/20-types.md section 11.2). A template of the package is gone
// from the checked program. One declared inside a body stays there beside
// its instances, and no lane lowers it: what its declaration calls is
// performed by an instance, where one is made, and by nothing where none
// is. An instance that reads nothing of the body is a function of the
// program and a node of the call graph; one that reads the body is a
// function declared in the body, and is read with it like any other.
//
// The declaration was read with the body around it, by the spelling of
// what it calls, since no checker types it: a barrier in a template that
// nothing instantiates was charged to the function around it, which
// declared `effects { }` and was refused for an effect no lane performs.

// collectBodyFacts walks one body for direct callees and calls through values.
func collectBodyFacts(f *effectFacts, body ast.Node, functions map[string]*ast.FunctionStatement) {
	seen := map[string]bool{}
	walkSyntax(reflect.ValueOf(body), func(n any) bool {
		if templateOfBody(n) {
			return false
		}
		inv, ok := n.(*ast.InvocationExpression)
		if !ok {
			return true
		}
		// Generic foreign borrows construct views/spans, not calls through
		// function values. The walker still visits their pointer and count
		// arguments, whose calls retain their own effects. The unsafe
		// memory contract is checked and recorded by the borrow checker.
		// The form is the library's where the checker says so: a call
		// through an element of a field named `borrow`, under a binding
		// named `c`, is written the same way and is a call through a value.
		if member, _, borrow := typechecker.ForeignBorrowCall(inv); borrow && (member == "borrow" || member == "borrow_mut") && f.callsLibrary(inv) {
			return true
		}
		if id, ok := inv.Function.(*ast.Identifier); ok {
			// A builtin the semantic IR gives an effect, the atomic
			// family, performs it.
			if f.callsBuiltin(inv, id, functions) && f.perform("", id.Value) {
				return true
			}
			switch inv.CheckedBinding {
			case ast.CallIntrinsic, ast.CallRefinement:
				// A plain builtin, a conversion (assert, span, u32, ...)
				// and the checked construction of a refinement carry no
				// effect, and reach no function of the program. The
				// binding is asked before the body's own scope of
				// function values: beside a value that is named like a
				// primitive type and holds a function, `u8(5)` is the
				// conversion (docs/spec/83-modules.md section 3.4), and
				// was charged as a call through the value, whose effects
				// nothing knows (OAK-E0103).
				return true
			}
			if row, local := f.localRows[id]; local {
				if row == nil {
					f.unknownSites = append(f.unknownSites, "a call through the function value "+id.Value)
				}
				for key := range row {
					if _, have := f.carried[key]; !have {
						f.carried[key] = id.Value
					}
				}
				return true
			}
		}
		if name := effectCallee(inv); name != "" {
			if functions[name] != nil {
				if !seen[name] {
					seen[name] = true
					f.callees = append(f.callees, name)
				}
			} else if inv.ResolvedMethod != "" {
				f.unknownSites = append(f.unknownSites, "the method "+name)
			}
			// A name of no function of the program, in a tree no checker
			// typed: a plain builtin, which carries no effect.
			return true
		}
		switch callee := inv.Function.(type) {
		case *ast.IndexExpression:
			if base, isIdent := callee.Left.(*ast.Identifier); isIdent && callee.Dot && typechecker.CompilerKnownLibrary(base.Value) && f.callsLibrary(inv) {
				// A machine member performs the effect the semantic IR
				// gives it (docs/spec/96-aarch64-mmio.md section 4 and its
				// neighbors). A pure instruction function, a simd
				// operation and a member of the c library carry none; what
				// a foreign function performs is its declaration's clause.
				if member, isMember := callee.Index.(*ast.Identifier); isMember {
					f.perform(base.Value, member.Value)
				}
				return true
			}
			f.unknownSites = append(f.unknownSites, "a call through a value at "+inv.Token.Literal)
		case *ast.FunctionLiteral:
			// An immediately invoked literal: its body is walked like ours.
		default:
			f.unknownSites = append(f.unknownSites, "a call through a function value")
		}
		return true
	})
	sort.Strings(f.callees)
}

// callsBuiltin reports whether a call by name is a call of a builtin, not
// of a function or a function value of the program. The type checker reads
// a builtin's name as the builtin before it looks for a declaration or a
// binding of that name and records what it chose (ast.CallIntrinsic), so a
// function that shares the spelling of `atomic_load_relaxed` does not
// stand in for the operation. A tree the checker has not seen is read by
// the name: a builtin is what no function and no binding in scope is.
func (f *effectFacts) callsBuiltin(inv *ast.InvocationExpression, id *ast.Identifier, functions map[string]*ast.FunctionStatement) bool {
	if inv.ResolvedMethod != "" {
		return false
	}
	switch inv.CheckedBinding {
	case ast.CallIntrinsic:
		return true
	case ast.CallUnresolved:
		_, local := f.localRows[id]
		return !local && functions[id.Value] == nil
	}
	return false
}

// callsLibrary reports whether a call whose callee is written as a member
// of a compiler-known library, `arm64.isb()` or `c.borrow[u8](p, n)`, is a
// call of the library, and not a call through something of the program's
// that is named like it. The type checker asks the scope where the call
// stands and records what it found (ast.CallLibrary; docs/spec/92-ffi.md
// section 2), so the analysis does not ask the spelling again:
// `arm64.wfi()` under a binding named `arm64` performs nothing of the
// machine's, and `c.borrow[0](x)` under a binding named `c` is a call
// through a value, whose effects are not known. Only a declaration the
// checker has not typed is read by the name: a generic function of the
// package, for the summary of its public surface
// (collectDeclaredEffectFacts). A template declared in a body is not typed
// either, and is not read at all (templateOfBody).
func (f *effectFacts) callsLibrary(inv *ast.InvocationExpression) bool {
	return inv.CheckedBinding == ast.CallLibrary || f.asDeclared && inv.ResolvedMethod == ""
}

// perform charges the function with the effect of one operation of the
// language, a member of a compiler-known library or a builtin, and reports
// whether the semantic IR gives it one. The effect is charged as its class:
// a clause names a class, which covers each of its instances
// (docs/spec/60-effects-allocation.md section 2c).
func (f *effectFacts) perform(library, name string) bool {
	effect, ok := semir.LookupOperationEffect(library, name)
	if !ok {
		return false
	}
	class := effect.Namespace + "." + effect.Name
	if _, have := f.performed[class]; have {
		return true
	}
	if f.performed == nil {
		f.performed = map[string]string{}
	}
	operation := name
	if library != "" {
		operation = library + "." + name
	}
	f.performed[class] = operation
	return true
}

// walkNodes visits every syntax node under root, depth first.
func walkNodes(root ast.Node, visit func(ast.Node)) {
	walkSyntaxNodes(root, visit)
}
