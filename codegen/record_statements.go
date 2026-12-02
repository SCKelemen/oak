package codegen

import (
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/typechecker"
)

// A record literal that names no type, standing as a statement.
//
// Braces in statement position that read as record syntax are a record
// (docs/spec/10-syntax.md section 4c), and an expression statement is
// evaluated and its value dropped (docs/spec/85-discipline.md section 6).
// The value of such a literal is an anonymous record, which no compiled
// lane lays out (docs/spec/90-backend.md section 5b); but a value that is
// dropped needs no layout. What the statement does is evaluate its fields,
// each completely and in the order written (docs/spec/10-syntax.md section
// 3d), and that is what is emitted: one statement for each field, so the
// order is the order of the C statements. The literal used to be written
// as an initializer list with nothing to initialize, `(void)( { .q = x } )`,
// which the C compiler refused for a program `oak vet` had accepted.

// emitUntypedRecordStatement emits a record literal that names no type and
// stands as a statement as the statements of its fields, and reports
// whether expr was one.
func (cg *CodeGenerator) emitUntypedRecordStatement(expr ast.Expression, tc *typechecker.TypeChecker) bool {
	record, isRecord := expr.(*ast.RecordLiteral)
	if !isRecord || record.TypeName != nil || record.CheckedTypeName != "" || record.Extension != nil || record.Layout != nil {
		return false
	}
	record.FieldValues(func(_ string, value ast.Expression) bool {
		cg.emitStatementExpression(value, tc)
		return true
	})
	return true
}
