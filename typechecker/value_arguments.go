package typechecker

// Value arguments (docs/spec/20-types.md section 11.0). A value parameter
// is declared with an integer kind, `N: u8`, and an argument for it is an
// integer constant within that kind, wherever the argument is given.
//
// A call of a generic function asked the kind (checkConstArguments), and a
// generic refinement asked it by itself (refinementApplication). Nothing
// else did. A generic type did not: `Buf[N: u8]` applied as `Buf[300]`
// was a type whose size is 300, in every position a type is written in.
// The name of a generic function as a value did not, so a function over
// `Buf[N]` with `N: u8` read 300 through it, on every lane. And the
// question a call asked was put to the low 64 bits of the literal, read
// as signed: 18446744073709551615 was -1, which a signed kind takes and
// `u64` refuses, and the instance was named with a minus sign, at which
// the C compiler stopped.
//
// holdValueArgument is the one judgment and the one report, and every
// site that gives a value parameter its argument asks it:
//
//   - a call, written or inferred (resolveGenericInvocation, through
//     checkConstArguments);
//   - the name of a generic function as a value
//     (checkGenericFunctionValue);
//   - a call of a constrained generic function
//     (specializeConstrainedCall);
//   - a type application, in every position a type is written in
//     (checkTypeApplication);
//   - the application of a generic refinement (refinementApplication),
//     which reports under its own code (OAK-T0602, section 12.1) and
//     takes the judgment.
//
// The import of a generic package gives a value parameter its argument as
// well (docs/spec/83-modules.md section 6.7), in the module pass, outside
// the checker. Where the checker is handed that argument it asks this
// judgment too. TestEveryValueArgumentIsHeld reads the checker's source
// and holds the list closed, and that hand-over to the judgment.
//
// The argument is the number the program wrote (ConstIntType), and the
// kind's bounds are the target's for `int`, `uint`, `ptr` and `uptr`
// (section 11). An argument is a literal, so no argument is negative:
// the values of a signed kind below zero cannot be given, which is not
// settled (section 11.0).

import (
	"math"
	"strconv"

	"github.com/SCKelemen/oak/ast"
)

// valueArgumentRefusal is what a value argument outside its kind is told:
// the owner of the parameter, the number the program wrote, the kind and
// the parameter's name.
const valueArgumentRefusal = "%s: literal %s does not fit in type %s (const parameter %s)"

// valueArgumentOf is the constant an integer literal writes where an
// argument stands: the number, whichever half of the 64-bit range it is
// in. The resolver makes every constant of a literal here.
func valueArgumentOf(literal *ast.IntegerLiteral) *ConstIntType {
	return &ConstIntType{Value: literal.Value, Wide: literal.Wide}
}

// ValueArgumentAtom is the atom an integer literal has in the name of the
// instance it is an argument of: the number in decimal, however the
// program wrote it, and unsigned for a literal of 2^63 and above. It is
// the spelling the checker names an instance with (typeAtom) and writes
// back into one (spellArgument), and every stage that names an instance
// from the syntax of an application asks here, so that the name it asks
// for is the name of the instance the checker made: the checker's own
// lookups (ADTApplicationName, RefinementApplicationName), the C backend
// (codegen/mono.go), the derives (compiler/derive.go) and the API
// snapshot (compiler/api_snapshot.go). A stage that spells the atom from
// the literal's signed value names another instance for such a literal,
// `Tag_-1`, which nothing declares.
func ValueArgumentAtom(literal *ast.IntegerLiteral) string {
	return valueArgumentOf(literal).String()
}

// ArgumentAtomSyntax spells the atom of an instantiation argument back as
// the type syntax it stands for: an array, a view, a span or a function
// type (structural_atoms.go), an integer constant, or the name of a type.
// The backends substitute it for the parameter in a template's fields and
// payloads (codegen/mono.go, codegen/lean/adt.go,
// compiler/native_bodies.go). Each read the digits of a constant into a
// signed 64-bit value of its own; a constant of 2^63 and above is a
// literal that says so (ast.IntegerLiteral.Wide).
func ArgumentAtomSyntax(atom string) ast.Expression {
	if structural, ok := StructuralAtomSyntax(atom); ok {
		return structural
	}
	numeric := atom != ""
	for i := 0; i < len(atom); i++ {
		if atom[i] < '0' || atom[i] > '9' {
			numeric = false
			break
		}
	}
	if numeric {
		if magnitude, err := strconv.ParseUint(atom, 10, 64); err == nil {
			return &ast.IntegerLiteral{Value: int64(magnitude), Wide: magnitude > math.MaxInt64}
		}
	}
	return &ast.Identifier{Value: atom}
}

// valueArgumentFits reports whether the constant is within the kind of a
// value parameter (docs/spec/20-types.md section 11.0), over the whole
// range of the kind: a constant of 2^63 and above is within the unsigned
// kinds of 64 bits and no other.
func (tc *TypeChecker) valueArgumentFits(argument *ConstIntType, kind string) bool {
	if argument.Wide {
		return tc.machineSizedName(kind) == "u64"
	}
	return tc.literalFitsInType(argument.Value, kind)
}

// holdValueArgument holds the argument given for the value parameter
// param to the parameter's kind, and reports an argument outside it at
// the node where it is given (OAK-T1501). owner is the name of what
// declares the parameter as the report prints it: a generic function's or
// a generic type's name, a generic package's import path.
func (tc *TypeChecker) holdValueArgument(at ast.Node, owner string, param *ast.TypeParameter, argument *ConstIntType) bool {
	kind := constParameterKind(param)
	if tc.valueArgumentFits(argument, kind) {
		return true
	}
	tc.addCodedError(at, CodeLiteralRange, valueArgumentRefusal, owner, argument.String(), kind, param.Name.Value)
	return false
}
