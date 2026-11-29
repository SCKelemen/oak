package codegen

import (
	"fmt"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/typechecker"
)

// emitQuantifierExpression realizes a bounded quantifier
// (docs/spec/10-syntax.md section 3e) as a statement expression: one loop
// per binder over its finite domain — a counted range for Bool and the
// 8- and 16-bit integers, an array of the constructors for a payload-free
// sum type — the body evaluated in the innermost loop, and the result
// decided at the first assignment that settles it, as the interpreter
// decides it: a false body under `forall`, a true one under `exists`.
func (cg *CodeGenerator) emitQuantifierExpression(expr *ast.QuantifierExpression, tc *typechecker.TypeChecker) {
	cg.quantifierCounter++
	id := cg.quantifierCounter
	result := fmt.Sprintf("_oak_q%d", id)
	initial := "oak_Bool_True"
	if !expr.Universal {
		initial = "oak_Bool_False"
	}
	outerNoSequence := cg.noSequence
	// The generated loop body provides a statement position for temporaries.
	cg.noSequence = false
	defer func() { cg.noSequence = outerNoSequence }()

	var out strings.Builder
	out.WriteString(fmt.Sprintf("({ Bool %s = %s; ", result, initial))
	closers := 0
	for i, binder := range expr.Binders {
		defer cg.bindMatchContainer(binder.Name.Value, binder.Type)()
		cType := cg.parseTypeExpression(binder.Type)
		name := cg.cVariable(binder.Name.Value)
		counter := fmt.Sprintf("_oak_q%d_%d", id, i)
		if lo, hi, isRange := quantifierRange(binder.Type); isRange {
			out.WriteString(fmt.Sprintf("for (int64_t %s = %d; %s <= %d && %s == %s; %s++) { %s %s = (%s)%s; ",
				counter, lo, counter, hi, result, initial, counter, cType, name, cType, counter))
			closers++
			continue
		}
		typeName := ""
		if ident, isIdent := binder.Type.(*ast.Identifier); isIdent {
			typeName = ident.Value
		}
		adt := cg.adtTypes[typeName]
		if adt == nil {
			out.WriteString(fmt.Sprintf("/* quantifier over %s: not a finite domain */ ", typeName))
			continue
		}
		// A finite sum contributes one value per constructor. Its tag is
		// sufficient even for an explicit unit argument. The usual tags
		// are the declaration indices. Noncontiguous tag representations
		// use a static lookup in declaration order.
		tag := "(u32)" + counter
		if len(adt.TagValues) > 0 && len(adt.Variants) > 0 {
			domain := fmt.Sprintf("_oak_q%d_d%d", id, i)
			fmt.Fprintf(&out, "static const u32 %s[] = { ", domain)
			for j, variant := range adt.Variants {
				if j > 0 {
					out.WriteString(", ")
				}
				fmt.Fprintf(&out, "%s_tag_%s", cType, variant.Name.Value)
			}
			out.WriteString(" }; ")
			tag = domain + "[" + counter + "]"
		}
		fmt.Fprintf(&out, "for (int64_t %s = 0; %s < %d && %s == %s; %s++) { %s %s = { .tag = %s }; ",
			counter, counter, len(adt.Variants), result, initial, counter, cType, name, tag)
		closers++
	}
	cg.output.WriteString(out.String())
	cg.breakBarrier++
	cg.assignTo(result, expr.Body, tc)
	cg.breakBarrier--
	for ; closers > 0; closers-- {
		cg.output.WriteString("} ")
	}
	cg.output.WriteString(fmt.Sprintf("%s; })", result))
}

// quantifierRange is the counted domain of a scalar binder type.
func quantifierRange(typ ast.Expression) (lo, hi int64, ok bool) {
	ident, isIdent := typ.(*ast.Identifier)
	if !isIdent {
		return 0, 0, false
	}
	switch ident.Value {
	case "Bool":
		return 0, 1, true
	case "u8", "byte":
		return 0, 255, true
	case "i8":
		return -128, 127, true
	case "u16":
		return 0, 65535, true
	case "i16":
		return -32768, 32767, true
	}
	return 0, 0, false
}
