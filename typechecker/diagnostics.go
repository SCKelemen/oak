package typechecker

import (
	"fmt"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/lsp"
)

const (
	CodeConstraintRequirementMissing = "OAK-T0101"
	CodeConstraintRequirementInvalid = "OAK-T0102"
	CodeConstraintInferenceFailed    = "OAK-T0103"
	CodeConstraintUnsatisfied        = "OAK-T0104"

	CodeMatchNonExhaustive = "OAK-T0201"
	CodeMatchRedundantArm  = "OAK-T0202"
	CodeMatchImpossibleArm = "OAK-T0203"

	CodeGADTResultInvalid  = "OAK-T0301"
	CodeGADTResultMismatch = "OAK-T0302"

	// CodeAssertOperands rejects assert_eq/assert_ne operands that are not
	// two values of one fixed-width integer, float, or Bool type
	// (docs/spec/85-discipline.md section 5).
	CodeAssertOperands = "OAK-T0605"

	// CodeGuardWrap reports unsigned `+`, `-` or `*` computed inside an
	// ordering comparison (`off + len <= cap`): the sum wraps before the
	// guard sees it (docs/spec/20-types.md §11.1a). Information severity —
	// listed by `oak vet`, never a rejection.
	CodeGuardWrap = "OAK-T0701"
)

// The core type errors (docs/spec/15-diagnostics.md section 2, "Core type
// codes"). Each identifies one semantic condition wherever it arises; the
// message says where.
const (
	// Types.
	CodeRecursiveValueType = "OAK-T0902" // a type that stores itself by value has no finite size (docs/spec/40-records.md section 13a)

	// Names and declarations.
	CodeUndefinedName = "OAK-T1001" // a name with no binding in scope
	CodeUnknownType   = "OAK-T1002" // a type position names no type
	CodeRedeclared    = "OAK-T1003" // a binding repeats a name in scope (no shadowing)
	CodeTypeArguments = "OAK-T1004" // a type applied to arguments its declaration does not take
	// CodeUndeterminedTypeParameter reports an inferred type that names a
	// generic sum type without its arguments (`x := Option.None`). It is a
	// restriction of the compiled lanes (docs/spec/90-backend.md section
	// 5b): the interpreter evaluates the value.
	CodeUndeterminedTypeParameter = "OAK-T1005" // a type parameter of an inferred type is not determined
	// CodeConstParameterNotTaken reports a const parameter on a sum type:
	// where it is declared for the compiled lanes, and where an application
	// gives it an argument for every command (docs/spec/20-types.md section
	// 11.0).
	CodeConstParameterNotTaken = "OAK-T1006" // a const parameter on a declaration that does not take one
	// CodeFunctionNotAssignable reports an assignment to a name a function
	// declaration binds. The compiled lanes emit such a name as a C function
	// designator, which no assignment can store into
	// (docs/spec/90-backend.md section 5b).
	CodeFunctionNotAssignable = "OAK-T1009" // a declared function name is not assignable

	// Values against types.
	CodeTypeMismatch     = "OAK-T1101" // a value's type is not the one its position requires
	CodeConditionNotBool = "OAK-T1102" // a condition is not Bool (no truthiness)
	CodeOperandTypes     = "OAK-T1103" // an operator's operands are outside its domain
	CodeNotIndexable     = "OAK-T1104" // a value is indexed, sliced or has a field named, and its type has neither elements nor fields
	CodeConversion       = "OAK-T1105" // a conversion between numeric types that its form does not perform
	CodeStoreIntoValue   = "OAK-T1106" // a store whose place is a value with no name and no span on its path, for the compiled lanes
	CodeCheckedResult    = "OAK-T1107" // a checked form whose Result lacks Ok or Err, or whose Overflow lacks its variant (docs/spec/20-types.md section 11.1)

	// Calls.
	CodeArgumentCount = "OAK-T1201" // a call passes the wrong number of arguments
	CodeNotCallable   = "OAK-T1202" // a call's callee is not a function

	// Records.
	CodeUnknownField = "OAK-T1301" // a field access or literal names a field the record lacks
	CodeMissingField = "OAK-T1302" // a record literal omits a required field

	// Algebraic data types.
	CodeUnknownVariant = "OAK-T1401" // a variant the ADT does not declare
	CodeVariantPayload = "OAK-T1402" // a payload given to a bare variant, or missing from one that needs it

	// Constants and literals.
	CodeLiteralRange    = "OAK-T1501" // a literal outside its type's range
	CodeArrayLength     = "OAK-T1502" // an array literal's element count differs from its type's length
	CodeShiftCountRange = "OAK-T1503" // a constant shift count at or beyond the operand's width

	// Statements.
	CodeBreakOutsideLoop = "OAK-T1601" // a break outside a loop body (docs/spec/85-discipline.md section 3a)

	// CodeLawNotEstablished reports a law-dependent reduction whose declared
	// law has not been established for the exact operator semantics
	// (docs/spec/10-syntax.md section 14a). It is a warning in an ordinary
	// build, which keeps the exact named order, and the strict and verified
	// profiles reject it.
	CodeLawNotEstablished = "OAK-T1602"
)

// addCodedError is addError with a stable code: the message, its "[type
// error]" prefix included, is unchanged, and the code identifies the
// condition for tools, tests and documentation.
func (tc *TypeChecker) addCodedError(node ast.Node, code, format string, args ...interface{}) {
	message := fmt.Sprintf("[type error] "+format, tc.distinctSpellings(args)...)
	var d *diagnostic.Diagnostic
	if node = tc.placeOf(node); node != nil {
		d = diagnostic.NewDiagnosticFromNodeWithCode(node, "typechecker", code, message)
	} else {
		d = diagnostic.NewDiagnosticWithCode(lsp.Range{}, "typechecker", code, message)
	}
	tc.explainRecordFlow(d, args)
	tc.diagnostics.AddDiagnostic(d)
}

func (tc *TypeChecker) addTypeDiagnostic(node ast.Node, code, title string) *diagnostic.Diagnostic {
	var d *diagnostic.Diagnostic
	if node = tc.placeOf(node); node != nil {
		d = diagnostic.NewDiagnosticFromNodeWithCode(node, "typechecker", code, title)
	} else {
		d = diagnostic.NewDiagnosticWithCode(lsp.Range{}, "typechecker", code, title)
	}
	tc.diagnostics.AddDiagnostic(d)
	return d
}

// addTypeInformation records a finding that neither profile rejects: it is
// listed by `oak vet` beside the recorded assumptions and stays out of the
// build gate (docs/spec/85-discipline.md §6a).
func (tc *TypeChecker) addTypeInformation(node ast.Node, code, title string) *diagnostic.Diagnostic {
	d := tc.addTypeWarning(node, code, title)
	d.Severity = diagnostic.SeverityInformation
	return d
}

func (tc *TypeChecker) addTypeWarning(node ast.Node, code, title string) *diagnostic.Diagnostic {
	var d *diagnostic.Diagnostic
	if node = tc.placeOf(node); node != nil {
		d = diagnostic.NewDiagnosticFromNodeWithCode(node, "typechecker", code, title)
	} else {
		d = diagnostic.NewDiagnosticWithCode(lsp.Range{}, "typechecker", code, title)
	}
	d.Severity = diagnostic.SeverityWarning
	tc.diagnostics.AddDiagnostic(d)
	return d
}
