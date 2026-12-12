package compiler

import (
	"fmt"
	"reflect"
	"sort"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/opt"
	"github.com/SCKelemen/oak/typechecker"
)

// Compiler-facing aliases keep the report near SemanticModel while the
// planning vocabulary and fail-closed candidate search live in opt/.
type OptimizationRule = string
type OptimizationDecision = opt.Remark
type OptimizationReport = opt.Report

const (
	// OptimizationInlineLeaf beta-reduces a syntactically safe private leaf
	// helper so caller facts reach the helper's indexed accesses.
	OptimizationInlineLeaf OptimizationRule = "source.inline.leaf.v1"
	// OptimizationCanonicalBool removes redundant built-in Bool operators
	// after generic specialization without deleting non-literal operands.
	OptimizationCanonicalBool OptimizationRule = "source.canonical.bool.v1"
	// OptimizationCanonicalInteger removes fixed-width zero/one identity
	// operators after specialization without deleting non-literal operands.
	OptimizationCanonicalInteger OptimizationRule = "source.canonical.integer.v1"
)

// optimizeBeforeSpecialization runs cheap source transforms before generic
// elaboration. The resulting tree is subsequently typechecked like any other
// program, and the typed boundaries of the calls it inlined (the seams) are
// then held to the declared types (inlineSeamFailures).
func optimizeBeforeSpecialization(program *ast.Program, protocols []*ast.ProtocolDeclaration, allows func(*ast.InvocationExpression, string) bool, moved *movedNames) (OptimizationReport, []inlineSeam) {
	decisions, seams := inlineHelpers(program, protocols, allows, moved)
	return optimizationReport(decisions), seams
}

// optimizeAfterSpecialization runs transforms that benefit from concrete
// generic bodies and checked operand facts. The caller re-typechecks every
// changed program before a backend may consume it, and holds the rewritten
// declarations it is told of to the types the first check gave them
// (rewrittenProgram.hold). unheld runs the passes without the rule of what
// a rewrite may leave, as they ran before there was one: a test's.
//
// skip names declarations that must stay exactly as the first check read
// them: rewriting one would only make the caller re-typecheck the program it
// already accepted (the unchanged flat library, PERF-5).
func optimizeAfterSpecialization(program *ast.Program, tc *typechecker.TypeChecker, unheld bool, skip func(ast.Statement) bool) (OptimizationReport, *rewrittenProgram) {
	rewritten := &rewrittenProgram{unheld: unheld}
	decisions := booleanIdentities.run(program, tc, rewritten, skip)
	decisions = append(decisions, integerIdentities.run(program, tc, rewritten, skip)...)
	return optimizationReport(decisions), rewritten
}

// canonicalRounds bounds reconsideration after a child rewrite exposes a
// new parent rewrite. Every identity removes at least one operator, so the
// bound affects optimization completeness only, never termination or
// semantics.
const canonicalRounds = 8

// canonicalPass is one pass of identities over the specialized program:
// which expressions it matches is the pass's own, and what it may leave in
// their place is not.
type canonicalPass struct {
	transform OptimizationRule
	// identity returns the operand that an identity keeps and the name of
	// the rule, or nil for an expression that is no identity of the pass.
	identity func(tc *typechecker.TypeChecker, expression ast.Expression) (operand ast.Expression, rule string)
	// subject and facts are what a remark says was rewritten and why it
	// was allowed.
	subject string
	facts   []string
}

type canonicalSummary struct {
	count int
	rules map[string]int
}

// run rewrites every identity of the pass in program whose operand may
// stand where the operator stood, and notes each declaration it changed in
// rewritten. A template declared in a body is rewritten in its
// specializations, as one of the package is: a rewrite of the declaration
// was counted for the function around it.
func (pass canonicalPass) run(program *ast.Program, tc *typechecker.TypeChecker, rewritten *rewrittenProgram, skip func(ast.Statement) bool) []OptimizationDecision {
	if program == nil || tc == nil {
		return nil
	}
	summary := map[string]*canonicalSummary{}
	var statement ast.Statement
	function, changed := "", 0
	visitor := &syntaxVisitor{lowered: true, expr: func(slot reflect.Value) {
		expression, ok := slot.Interface().(ast.Expression)
		if !ok || expression == nil {
			return
		}
		operand, rule := pass.identity(tc, expression)
		if operand == nil || operand == expression {
			return
		}
		// The one rule of every rewrite that runs after the check
		// (compiler/rewritten_types.go).
		if !rewritten.unheld && !keepsItsType(tc, expression, operand) {
			return
		}
		slot.Set(reflect.ValueOf(operand))
		changed++
		rewritten.note(statement, function, pass.transform, rule)
		entry := summary[function]
		if entry == nil {
			entry = &canonicalSummary{rules: map[string]int{}}
			summary[function] = entry
		}
		entry.count++
		entry.rules[rule]++
	}}
	for _, statement = range program.Statements {
		if skip != nil && skip(statement) {
			continue
		}
		function = "<package>"
		if declared, ok := statement.(*ast.FunctionStatement); ok && declared.Name != nil {
			function = declared.Name.Value
		}
		stmtVal := reflect.ValueOf(statement)
		for round := 0; round < canonicalRounds; round++ {
			before := changed
			visitor.walk(stmtVal, false)
			if changed == before {
				break
			}
		}
	}
	names := make([]string, 0, len(summary))
	for name := range summary {
		names = append(names, name)
	}
	sort.Strings(names)
	out := make([]OptimizationDecision, 0, len(names))
	for _, name := range names {
		entry := summary[name]
		rules := make([]string, 0, len(entry.rules))
		for rule, count := range entry.rules {
			rules = append(rules, fmt.Sprintf("%s=%d", rule, count))
		}
		sort.Strings(rules)
		out = append(out, OptimizationDecision{
			Kind:      opt.Passed,
			Transform: pass.transform,
			Function:  name,
			Message:   fmt.Sprintf("canonicalized %d %s: %s; post-specialization program re-typechecked", entry.count, pass.subject, strings.Join(rules, ", ")),
			Facts:     append([]string(nil), pass.facts...),
		})
	}
	return out
}

// addPostSpecializationValidationTypes supplies the independent checker with
// concrete declarations that the specializing checker recorded but did not
// append to the emitted AST. Compiler normalization may expose their mangled
// names (notably in closure captures). The declarations exist only in the
// validation clone and come solely from the first checker's instantiation set.
func addPostSpecializationValidationTypes(program *ast.Program, tc *typechecker.TypeChecker) {
	if program == nil || tc == nil {
		return
	}
	templates := map[string]*ast.ADTType{}
	existing := map[string]bool{}
	for _, statement := range program.Statements {
		declaration, isADT := statement.(*ast.ADTType)
		if !isADT || declaration.Name == nil {
			continue
		}
		existing[declaration.Name.Value] = true
		if len(declaration.TypeParams) > 0 {
			templates[declaration.Name.Value] = declaration
		}
	}
	for _, declaration := range specializedInstantiationDeclarations(tc, templates) {
		if declaration.Name == nil || existing[declaration.Name.Value] {
			continue
		}
		existing[declaration.Name.Value] = true
		program.Statements = append(program.Statements, declaration)
	}
}

// specializedInstantiationDeclarations is the single construction path for
// concrete generic ADTs needed by native lowering and by the independent
// post-specialization validation clone. Its input is restricted to
// instantiations recorded by the specializing typechecker.
func specializedInstantiationDeclarations(tc *typechecker.TypeChecker, templates map[string]*ast.ADTType) []*ast.ADTType {
	if tc == nil {
		return nil
	}
	var declarations []*ast.ADTType
	for _, instantiation := range tc.ADTInstantiations() {
		template, declared := templates[instantiation.ADT]
		if !declared || len(template.TypeParams) != len(instantiation.Args) {
			continue
		}
		bindings := make(map[string]ast.Expression, len(instantiation.Args))
		for i, parameter := range template.TypeParams {
			if parameter != nil && parameter.Name != nil {
				bindings[parameter.Name.Value] = argumentExpressionOf(instantiation.Args[i])
			}
		}
		specialized := &ast.ADTType{
			BaseNode:  template.BaseNode,
			Token:     template.Token,
			EndToken:  template.EndToken,
			Name:      &ast.Identifier{Token: template.Name.Token, Value: instantiation.MangledName()},
			TagValues: template.TagValues,
		}
		valid := true
		for _, variant := range template.Variants {
			// The payload takes the instance's arguments in the order the
			// variant's result names the parameters, which the checker
			// reads off the declaration: a construction and an arm are
			// typed that way, so the declaration every stage is handed
			// states that payload (docs/spec/90-backend.md section 5c).
			// With `Swap: A => Rel[B, A]`, Rel_u8_i64 holds an i64 for
			// Swap. It held the u8 the declaration's order gives, and a
			// compiled lane stored 300 in it as 44.
			payloadBindings := bindings
			if variant != nil && variant.Name != nil {
				if moved, isMoved := tc.MovedPayloadArguments(instantiation, variant.Name.Value); isMoved {
					payloadBindings = make(map[string]ast.Expression, len(moved))
					for i, parameter := range template.TypeParams {
						if parameter != nil && parameter.Name != nil {
							payloadBindings[parameter.Name.Value] = argumentExpressionOf(moved[i])
						}
					}
				}
			}
			payload, ok := typechecker.SubstituteTypeAST(variant.Payload, payloadBindings)
			if !ok {
				valid = false
				break
			}
			literal := variant.Literal
			if record, isRecord := variant.Literal.(*ast.RecordLiteral); isRecord {
				substituted := &ast.RecordLiteral{
					BaseNode: record.BaseNode,
					Token:    record.Token,
					EndToken: record.EndToken,
					Fields:   map[string]ast.Expression{},
					Layout:   record.Layout,
					TypeName: record.TypeName,
				}
				for _, field := range record.FieldOrder {
					fieldType, ok := typechecker.SubstituteTypeAST(field.Value, bindings)
					if !ok {
						valid = false
						break
					}
					substituted.Fields[field.Name] = fieldType
					substituted.FieldOrder = append(substituted.FieldOrder, ast.RecordField{Token: field.Token, Name: field.Name, Value: fieldType, Align: field.Align})
				}
				if !valid {
					break
				}
				literal = substituted
			}
			// The instance has no parameters, so a variant has no result
			// to state: what the template's result says of this instance
			// is whether the instance has the variant at all, and the
			// checker that recorded the instance decided that
			// (ast.ADTVariant.Excluded, docs/spec/90-backend.md section
			// 5c). The template's result was copied here as it was
			// written, `Flag: Bool => Expr[Bool]` inside `Expr_i64`, and
			// the checker that validates a rewritten program refused the
			// declaration for it (OAK-T0301).
			specialized.Variants = append(specialized.Variants, &ast.ADTVariant{
				Token:    variant.Token,
				Name:     variant.Name,
				Payload:  payload,
				Literal:  literal,
				Excluded: variant.Name != nil && tc.VariantExcluded(specialized.Name.Value, variant.Name.Value),
			})
		}
		if valid {
			declarations = append(declarations, specialized)
		}
	}
	return declarations
}

func optimizationReport(decisions []OptimizationDecision) OptimizationReport {
	remarks := append([]OptimizationDecision(nil), decisions...)
	for i := range remarks {
		// A function declared under a builtin's name is reported under the
		// name the program gave it (compiler/builtin_shadow.go).
		remarks[i].Function = ast.SourceSpelling(remarks[i].Function)
		remarks[i].Message = ast.SourceSpelling(remarks[i].Message)
		if len(remarks[i].Facts) != 0 {
			facts := make([]string, len(remarks[i].Facts))
			for j, fact := range remarks[i].Facts {
				facts[j] = ast.SourceSpelling(fact)
			}
			remarks[i].Facts = facts
		}
	}
	return OptimizationReport{Remarks: remarks}
}

func mergeOptimizationReports(reports ...OptimizationReport) OptimizationReport {
	var merged OptimizationReport
	for _, report := range reports {
		merged.Remarks = append(merged.Remarks, report.Remarks...)
	}
	return merged
}

// Optimizations checks the executable-oriented program and returns the
// transformations it applied. Native rules are included when NativeBodies is
// enabled on the compilation. The returned report cannot alter compilation.
func (comp Compilation) Optimizations() Stage[OptimizationReport] {
	comp.options.InlineHelpers = true
	return comp.Check().Map(func(model *SemanticModel) OptimizationReport {
		return optimizationReport(model.Optimizations.Remarks)
	})
}
