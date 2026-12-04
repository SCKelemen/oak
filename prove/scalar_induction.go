package prove

import (
	"errors"
	"fmt"
	"maps"
	"slices"
	"strings"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
)

// Independently specialize a scalar-data protocol directly from its lines.
// Each action gets a universal obligation. Fresh typed locals preserve the
// order and widths of writes, including reads of earlier writes. The general
// projection obligations are checked too. Other protocols use those alone.
func scalarInduction(subject *synthesisSubject, retained []string, version int) ([]evidenceFormula, error) {
	decl := subject.decl
	if decl.Data == nil || decl.Init == nil {
		return nil, nil
	}
	var params []string
	fields := map[string]string{}
	syntax := protocolScalarSyntax{version: version}
	for i, f := range decl.Data.FieldOrder {
		v := fmt.Sprintf("f%d", i)
		if !syntax.scalarType(subject.fields[f.Name]) {
			return nil, nil
		}
		params = append(params, v+": "+subject.fields[f.Name])
		fields[f.Name] = v
	}
	// Version 1 only specialized total field updates. Its certificates bind
	// the exact earlier formula set and order.
	predicates := []ast.Expression{subject.target.Body}
	for _, p := range retained {
		e, err := parseSynthesisPredicate(p)
		if err != nil {
			return nil, err
		}
		predicates = append(predicates, e)
	}
	invariant := func(vars map[string]string) (string, bool) {
		var conjuncts []string
		for _, expr := range predicates {
			txt, ok := syntax.expr(expr, subject.data, vars, "")
			if !ok {
				return "", false
			}
			conjuncts = append(conjuncts, "("+txt+")")
		}
		return strings.Join(conjuncts, " && "), true
	}
	before, ok := invariant(fields)
	if !ok {
		return nil, nil
	}
	var src strings.Builder
	var names []string
	write := func(name string, args []string, locals, claim string) {
		names = append(names, name)
		fmt.Fprintf(&src, "%s: theorem (%s) {\n%s%s\n}\n", name, strings.Join(args, ", "), locals, claim)
	}
	var init strings.Builder
	if len(decl.Init.FieldOrder) != len(fields) {
		return nil, nil
	}
	for _, f := range decl.Init.FieldOrder {
		value, ok := syntax.expr(f.Value, "", nil, "")
		if !ok || fields[f.Name] == "" {
			return nil, nil
		}
		fmt.Fprintf(&init, "%s: %s = %s\n", fields[f.Name], subject.fields[f.Name], value)
	}
	write("scalar_base", nil, init.String(), before)
	for i, line := range decl.Transitions {
		// The property is independent of the control tag. Quantifying all
		// data at the declared source of each line covers every admitted step.
		args := slices.Clone(params)
		payload := ""
		if line.Param != nil {
			payload = line.Param.Name.Value
			if !syntax.scalarType(line.Param.Type.String()) {
				return nil, nil
			}
			args = append(args, "payload_value: "+line.Param.Type.String())
		}
		guard := "true"
		if line.Guard != nil {
			guard, ok = syntax.expr(line.Guard, "data", fields, payload)
			if !ok {
				return nil, nil
			}
		}
		var updates strings.Builder
		vars := maps.Clone(fields)
		if line.Effects != nil {
			for j, stmt := range line.Effects.Statements {
				a, ok := stmt.(*ast.IndexAssignmentStatement)
				if !ok || a.Target == nil {
					return nil, nil
				}
				field, ok := protocolField(a.Target, "data")
				if !ok || vars[field] == "" {
					return nil, nil
				}
				value, ok := syntax.expr(a.Value, "data", vars, payload)
				if !ok {
					return nil, nil
				}
				id := fmt.Sprintf("updated%d", j)
				fmt.Fprintf(&updates, "%s: %s = %s\n", id, subject.fields[field], value)
				vars[field] = id
			}
		}
		after, _ := invariant(vars)
		if version == 1 {
			write(fmt.Sprintf("scalar_step_%d", i), args, updates.String(), fmt.Sprintf("!((%s) && (%s)) || (%s)", before, guard, after))
			continue
		}
		// A disabled action never evaluates its field writes or their traps.
		claim := fmt.Sprintf("((%s) && (%s)) ? {\n%s(%s)\n} | true", before, guard, updates.String(), after)
		write(fmt.Sprintf("scalar_step_%d", i), args, "", claim)
	}
	property, _ := syntax.expr(subject.target.Body, subject.data, fields, "")
	write("scalar_implies", params, "", "!("+before+") || ("+property+")")
	src.WriteString("main: (): i32 = 0\n")
	model, err := compiler.New().WithSource("scalar-obligations.oak", src.String()).Check().Get()
	if err != nil {
		return nil, err
	}
	var forms []evidenceFormula
	fns, err := proofFunctions(model.Tree.Root)
	if err != nil {
		return nil, err
	}
	for _, name := range names {
		cnf, err := asm.ScalarInductionCNF(fns[name], model.TypeChecker, version)
		if errors.Is(err, asm.ErrScalarFragment) {
			return nil, nil
		}
		if err != nil {
			return nil, err
		}
		forms = append(forms, evidenceFormula{name, cnf})
	}
	return forms, nil
}

func protocolField(e *ast.IndexExpression, data string) (string, bool) {
	id, ok := e.Left.(*ast.Identifier)
	field, fieldOK := e.Index.(*ast.Identifier)
	if !ok || !fieldOK || !e.Dot || id.Value != data {
		return "", false
	}
	return field.Value, true
}

type protocolScalarSyntax struct{ version int }

func (syntax protocolScalarSyntax) scalarType(name string) bool {
	return decidableFieldTypes[name] && (syntax.version >= 3 || name[0] != 'i')
}

// Render expressions admitted by the scalar checker. A failing shape declines this extra
// specialization before it can discard any expression or effect.
func (syntax protocolScalarSyntax) expr(expr ast.Expression, data string, fields map[string]string, payload string) (string, bool) {
	child := func(e ast.Expression) (string, bool) { return syntax.expr(e, data, fields, payload) }
	switch e := expr.(type) {
	case *ast.Boolean, *ast.IntegerLiteral:
		return expr.String(), true
	case *ast.Identifier:
		if payload != "" && e.Value == payload {
			return "payload_value", true
		}
	case *ast.IndexExpression:
		f, ok := protocolField(e, data)
		if ok && fields[f] != "" {
			return fields[f], true
		}
	case *ast.BlockExpression:
		if e.Block != nil && len(e.Block.Statements) == 1 && e.Block.DeferredFrom == 0 && e.Block.Order == "" {
			if st, ok := e.Block.Statements[0].(*ast.ExpressionStatement); ok && !st.Discard {
				return child(st.Expression)
			}
		}
	case *ast.InvocationExpression:
		id, ok := e.Function.(*ast.Identifier)
		if e.CheckedBinding == ast.CallRefinement {
			// A refinement's construction is no cast, whatever builtin its
			// callee is spelled like (synthesisPredicate).
			return "", false
		}
		if ok && len(e.Arguments) == 2 && scalarArithmeticMode(id.Value, syntax.version) != "" {
			a, aOK := child(e.Arguments[0])
			b, bOK := child(e.Arguments[1])
			return id.Value + "(" + a + ", " + b + ")", aOK && bOK
		}
		if ok && len(e.Arguments) == 1 {
			constructor := syntax.scalarType(id.Value) && id.Value != "Bool"
			if constructor || scalarConversionName(id.Value, syntax.version) {
				arg, ok := child(e.Arguments[0])
				return id.Value + "(" + arg + ")", ok
			}
		}
	case *ast.PrefixExpression:
		if e.Operator == "!" || syntax.version >= 3 && e.Operator == "-" {
			v, ok := child(e.Right)
			return e.Operator + "(" + v + ")", ok
		}
	case *ast.InfixExpression:
		if syntax.version < 2 && (e.Operator == "<<" || e.Operator == ">>") {
			return "", false
		}
		if e.Operator == "*" && syntax.version < 6 {
			return "", false
		}
		if (e.Operator == "/" || e.Operator == "%") && syntax.version < 7 {
			return "", false
		}
		switch e.Operator {
		case "==", "!=", "<", "<=", ">", ">=", "&&", "||", "+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>":
			a, ok := child(e.Left)
			b, bok := child(e.Right)
			return "(" + a + " " + e.Operator + " " + b + ")", ok && bok
		}
	}
	return "", false
}
