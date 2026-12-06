package codegen

// Layout agreement (docs/spec/40-records.md section 6b). Oak answers
// `size_of`, `align_of` and `offset_of` from its own layout model
// (compiler/layout_queries.go), and decides every `static_assert` with those
// answers before this backend runs (compiler/static_assert.go). The C
// compiler has a layout model too, and the emitted C still reads it:
// a layout builtin lowers to `sizeof`, `_Alignof` or `offsetof` over the
// emitted type (emitLayoutBuiltin). The two must not drift apart, so every
// number the model gave is asserted against the C compiler here: one
// typedef per distinct query, whose array size is negative when the C
// compiler computes a different number. The name of the typedef says what
// failed, because that name is all a C99 compiler prints (a
// `_Static_assert` message can be lost, see emitUnsupportedRecordLayout).
//
// A failure here is never a false claim: the claim was decided against
// Oak's number. It means the layout model and the C compiler disagree
// about a type, which is a defect of one of the two models for the target.

import (
	"fmt"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/typechecker"
)

// emitLayoutAgreement emits the agreement assertions, at file scope, once
// every type they name is defined.
func (cg *CodeGenerator) emitLayoutAgreement(tc *typechecker.TypeChecker) {
	if tc == nil {
		return
	}
	answered := tc.AnsweredLayoutQueries()
	if len(answered) == 0 {
		return
	}
	cg.write("/* layout agreement: Oak answers size_of, align_of and offset_of, and decides\n" +
		"   static_assert, from its own layout model (docs/spec/40-records.md section 6b).\n" +
		"   Each line holds the C compiler to one of those numbers: a negative array size\n" +
		"   here means Oak's layout model and the C compiler disagree about the type. */\n")
	used := map[string]int{}
	for _, entry := range answered {
		name := layoutAgreementName(entry.Query)
		used[name]++
		if count := used[name]; count > 1 {
			name = fmt.Sprintf("%s_%d", name, count)
		}
		// The left side is the builtin's own lowering, so the assertion
		// checks exactly what the emitted program computes.
		callee := &ast.Identifier{Token: entry.Token, Value: entry.Query.Kind}
		call := &ast.InvocationExpression{Token: entry.Token, Function: callee, CheckedBinding: ast.CallIntrinsic}
		if entry.Query.Field != "" {
			call.Arguments = []ast.Expression{&ast.Identifier{Token: entry.Token, Value: entry.Query.Field}}
		}
		cg.write(fmt.Sprintf("typedef char %s[ (", name))
		cg.emitLayoutBuiltin(callee, call, tc)
		cg.output.WriteString(fmt.Sprintf(" == %du) ? 1 : -1 ];\n", entry.Query.Value))
	}
	cg.write("\n")
}

// layoutAgreementName names one assertion after the disagreement it
// reports: `oak_layout_models_disagree_size_of_Ring`,
// `oak_layout_models_disagree_offset_of_Ring__tail`.
func layoutAgreementName(query typechecker.LayoutQuery) string {
	var name strings.Builder
	name.WriteString("oak_layout_models_disagree_")
	name.WriteString(query.Kind)
	name.WriteString("_")
	// The type is named as the program wrote it (ast.SourceSpelling): a
	// type the root declares under a name the language means stands in
	// the checker under an internal spelling.
	writeIdentifierText(&name, ast.SourceSpelling(query.TypeName))
	if query.Field != "" {
		// Two underscores never occur in a user's identifier
		// (docs/spec/83-modules.md), so the type and the field stay apart.
		name.WriteString("__")
		writeIdentifierText(&name, query.Field)
	}
	return name.String()
}

// writeIdentifierText appends text with every character of ASCII a C
// identifier cannot hold replaced by an underscore, and every character
// outside ASCII spelled as in any other name (cSpelling).
func writeIdentifierText(out *strings.Builder, text string) {
	text = cSpelling(text)
	for i := 0; i < len(text); i++ {
		c := text[i]
		if c == '_' || (c >= '0' && c <= '9') || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') {
			out.WriteByte(c)
			continue
		}
		out.WriteByte('_')
	}
}
