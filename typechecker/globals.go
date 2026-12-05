package typechecker

// Static globals (docs/spec/60-effects-allocation.md section 10a,
// MISRA/Power-of-Ten style): a top-level binding is static storage, and its
// initializer must be a compile-time constant — literals, arithmetic over
// literals, primitive casts of constants, the named conversions and float
// constructors applied to constants (folded by the compiler, ml finding
// F19), record/array literals of constants, or nothing (zero
// initialization). Runtime initialization is written explicitly in main,
// never hidden in global constructors.

import (
	"fmt"
	"reflect"
	"slices"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/token"
)

// CodeGlobalInitializerNotConstant rejects top-level initializers the C
// backend cannot place in static storage as constant expressions.
const CodeGlobalInitializerNotConstant = "OAK-T0501"

// CodeMeasuredConstant rejects a malformed measured constant
// (docs/spec/60-effects-allocation.md section 10b): a range that is not
// an integer type's, a pinned value outside it, or an assignment to it.
const CodeMeasuredConstant = "OAK-T0502"

// integerRanges are the value ranges of the fixed-width integer types a
// measured constant may have.
var integerRanges = map[string][2]int64{
	"u8": {0, 255}, "u16": {0, 65535}, "u32": {0, 4294967295}, "u64": {0, 9223372036854775807},
	"i8": {-128, 127}, "i16": {-32768, 32767}, "i32": {-2147483648, 2147483647}, "i64": {-9223372036854775808, 9223372036854775807},
}

// MeasuredConstant is one measured constant as declared: its Oak name, its
// integer type, the inclusive range, and the pinned value the program
// runs with when none is supplied.
type MeasuredConstant struct {
	Name   string
	Type   string
	Lo, Hi int64
	Pinned int64
}

// MeasuredConstants lists the program's measured constants in declaration
// order — the knobs a load-time value may turn, for vet and the extraction.
func (tc *TypeChecker) MeasuredConstants() []MeasuredConstant {
	return append([]MeasuredConstant(nil), tc.measured...)
}

// IsMeasured reports whether name is a measured constant.
func (tc *TypeChecker) IsMeasured(name string) bool {
	for _, m := range tc.measured {
		if m.Name == name {
			return true
		}
	}
	return false
}

// pinnedInteger reads a measured constant's initializer: an integer
// literal, optionally negated or wrapped in its own type's constructor.
func pinnedInteger(expr ast.Expression, typ string) (int64, bool) {
	switch e := expr.(type) {
	case *ast.IntegerLiteral:
		return e.Value, true
	case *ast.PrefixExpression:
		if e.Operator == "-" {
			if v, ok := pinnedInteger(e.Right, typ); ok {
				return -v, true
			}
		}
	case *ast.InvocationExpression:
		if ident, isIdent := e.Function.(*ast.Identifier); isIdent && ident.Value == typ && len(e.Arguments) == 1 {
			return pinnedInteger(e.Arguments[0], typ)
		}
	}
	return 0, false
}

// checkMeasured validates a measured constant (docs/spec/60-effects-allocation.md
// section 10b): an integer type, a range inside the type's, a pinned
// initializer inside the range. A valid one is recorded; it is never a
// constant later initializers fold, since its value is the load's.
func (tc *TypeChecker) checkMeasured(decl *ast.VariableDeclaration) {
	if decl == nil || decl.Measured == nil || decl.Name == nil {
		return
	}
	typeName, isIdent := decl.Type.(*ast.Identifier)
	bounds, integer := integerRanges[""]
	if isIdent {
		bounds, integer = integerRanges[typeName.Value]
	}
	if !isIdent || !integer {
		tc.addTypeDiagnostic(decl, CodeMeasuredConstant, fmt.Sprintf("measured constant %s needs a fixed-width integer type", decl.Name.Value))
		return
	}
	lo, hi := decl.Measured.Lo, decl.Measured.Hi
	if lo > hi || lo < bounds[0] || hi > bounds[1] {
		tc.addTypeDiagnostic(decl, CodeMeasuredConstant, fmt.Sprintf("measured constant %s: the range %d..%d is not a range of %s", decl.Name.Value, lo, hi, typeName.Value))
		return
	}
	if decl.Value == nil {
		tc.addTypeDiagnostic(decl, CodeMeasuredConstant, fmt.Sprintf("measured constant %s needs a pinned value, its initializer", decl.Name.Value))
		return
	}
	pinned, ok := pinnedInteger(decl.Value, typeName.Value)
	if !ok {
		tc.addTypeDiagnostic(decl, CodeMeasuredConstant, fmt.Sprintf("measured constant %s: the pinned value is an integer literal", decl.Name.Value))
		return
	}
	if pinned < lo || pinned > hi {
		tc.addTypeDiagnostic(decl, CodeMeasuredConstant, fmt.Sprintf("measured constant %s: the pinned value %d is outside %d..%d", decl.Name.Value, pinned, lo, hi))
		return
	}
	tc.measured = append(tc.measured, MeasuredConstant{Name: decl.Name.Value, Type: typeName.Value, Lo: lo, Hi: hi, Pinned: pinned})
}

// checkGlobalInitializer enforces the constant rule for one top-level
// declaration.
func (tc *TypeChecker) checkGlobalInitializer(decl *ast.VariableDeclaration) {
	if decl == nil || decl.Value == nil {
		return // zero initialization is always constant
	}
	if _, isTargetConstant := TargetConstantCall(decl.Value); isTargetConstant {
		// A target constant is a C constant expression on the target — the
		// header's definition — so static storage holds it; its value is
		// unknown to Oak, so it is not a constant later initializers may
		// read (a C `static const` is not a constant expression either).
		return
	}
	if decl.Measured != nil {
		// A measured constant's initializer is its pinned value, a literal;
		// the value the program runs with is the load's, so it is not a
		// constant later initializers may fold (checkMeasured).
		return
	}
	if tc.IsConstantInitializer(decl.Value) {
		// A constant global may be read by the constant initializers that
		// follow it (a derived constant such as TOTAL = ROWS * COLS).
		if decl.Name != nil {
			if tc.constantGlobals == nil {
				tc.constantGlobals = map[string]bool{}
			}
			tc.constantGlobals[decl.Name.Value] = true
		}
		return
	}
	// A warning: script-style programs may still interpret top-level
	// runtime initializers, the strict profile rejects them, and the C
	// backend fails closed on them (never a hidden global constructor).
	// The compiled lanes run no initializer before `main`, so for a
	// compilation that lowers for the code generator the binding is a
	// refusal, which the compilation asks for once every other gate has
	// passed (NonConstantInitializers): the reason is read here, where the
	// judgment is made, while the checker still knows which bindings are
	// declared further down.
	name := ""
	if decl.Name != nil {
		name = decl.Name.Value
	}
	tc.recordNonConstantInitializer(decl, tc.notConstantBecause(decl.Value, name))
}

// recordNonConstantInitializer records a top-level binding whose
// initializer is no compile-time constant: the warning every check
// reports, and the refusal a compilation held to the code generator asks
// for (NonConstantInitializers), with the part of the initializer that is
// no constant.
func (tc *TypeChecker) recordNonConstantInitializer(decl *ast.VariableDeclaration, because string) {
	tc.nonConstantInitializers = append(tc.nonConstantInitializers, nonConstantInitializer{declaration: decl, because: because})
	d := tc.addTypeWarning(decl, CodeGlobalInitializerNotConstant,
		"global initializer is not a compile-time constant")
	d.AddNote("static storage is initialized before any code runs: literals, arithmetic over literals, primitive casts of constants, and record/array literals of constants are admitted; the C backend rejects anything else")
	d.AddHelp("initialize at the top of main for runtime values — explicit boot-time initialization, never a hidden global constructor")
}

// checkCheckedInitializer finishes the constant rule for one top-level
// declaration once the declaration itself is checked. The judgment before
// the check reads the initializer's syntax (isConstantExpression), which
// is what the code generator reads too, in the tree it is handed. Two
// things that tree shows and the syntax of the checked one does not:
//
//   - An operator the program binds to a function is a call of that
//     function (docs/spec/10-syntax.md section 14), and the rewrite that
//     follows the check writes the call. `c: Vec = p + q` with
//     `operator(+) add` reads as arithmetic over constants and is
//     `add(p, q)`, which runs when the program does: `oak vet` accepted
//     the binding, with no warning, and every build refused it
//     (OAK-T0501). The checker knows which infix expressions it bound once
//     it has checked the declaration, so the binding is taken out of the
//     constants here, before the declarations after it are judged, and
//     recorded like any other initializer that is no constant.
//   - A binding without a written type is declared by the lowering with
//     the annotation that spells its checked type
//     (LoweredDeclarationAnnotation), and a type without a spelling leaves
//     it with none: `k := 42` is an `int`, the type of an integer literal
//     that no context gives a width (docs/spec/25-type-inference.md
//     section 3a), and the C backend, which has no width for it, refuses a
//     global without a type (docs/spec/90-backend.md section 6a). The
//     checked type is read when the refusals are asked for
//     (StaticBindingsWithoutAType), as the lowering reads it.
func (tc *TypeChecker) checkCheckedInitializer(decl *ast.VariableDeclaration) {
	if decl == nil || decl.Name == nil || decl.Value == nil || !tc.constantGlobals[decl.Name.Value] {
		return
	}
	if symbol, callee, bound := tc.boundOperatorIn(decl.Value); bound {
		delete(tc.constantGlobals, decl.Name.Value)
		tc.recordNonConstantInitializer(decl, fmt.Sprintf("the initializer applies %s, which the program binds to the function %s, and a call runs when the program does (docs/spec/10-syntax.md section 14)", symbol, callee))
		return
	}
	if decl.Type == nil {
		tc.untypedStaticBindings = append(tc.untypedStaticBindings, decl)
	}
}

// boundOperatorIn returns the first operator of a constant initializer
// that the checker bound to a function of the program, with the function,
// in the order the judgment of a constant reads the initializer.
func (tc *TypeChecker) boundOperatorIn(expr ast.Expression) (symbol, callee string, bound bool) {
	first := func(parts ...ast.Expression) (string, string, bool) {
		for _, part := range parts {
			if symbol, callee, bound := tc.boundOperatorIn(part); bound {
				return symbol, callee, true
			}
		}
		return "", "", false
	}
	switch e := expr.(type) {
	case *ast.PrefixExpression:
		return tc.boundOperatorIn(e.Right)
	case *ast.InfixExpression:
		if callee, isBound := tc.OperatorCallee(e.Token); isBound {
			return e.Operator, callee, true
		}
		return first(e.Left, e.Right)
	case *ast.InvocationExpression:
		return first(e.Arguments...)
	case *ast.RecordLiteral:
		for _, field := range e.FieldOrder {
			if symbol, callee, bound := tc.boundOperatorIn(field.Value); bound {
				return symbol, callee, true
			}
		}
	case *ast.ArrayLiteral:
		return first(e.Elements...)
	}
	return "", "", false
}

// StaticBindingsWithoutAType returns the refusal of each top-level binding
// that has a constant initializer and no type a compiled lane can declare
// its storage with, for a compilation held to what the code generator
// lowers (docs/spec/90-backend.md sections 5b and 6a). The judgment is the
// lowering's (LoweredDeclarationAnnotation): a binding it leaves without
// an annotation is one the C backend refuses, as it did after `oak vet`
// had accepted the program. A check that generates no code does not ask,
// and a session and `oak prove` run the program as they did.
func (tc *TypeChecker) StaticBindingsWithoutAType() []*diagnostic.Diagnostic {
	var refusals []*diagnostic.Diagnostic
	for _, decl := range tc.untypedStaticBindings {
		if decl.Type != nil || tc.LoweredDeclarationAnnotation(decl) != nil {
			continue
		}
		d := diagnostic.NewDiagnosticFromNodeWithCode(decl, "typechecker", CodeGlobalInitializerNotConstant,
			fmt.Sprintf("global %s needs a type annotation for static storage", decl.Name.Value))
		if checked, isPrimitive := tc.env.CheckedDeclarationType(decl).(*PrimitiveType); isPrimitive && checked.Name == "int" {
			d.AddNote(fmt.Sprintf("the type of %s is int, the type of an integer literal that no context gives a width, and the compiled lanes have no width for it (docs/spec/90-backend.md section 6a); a command that generates no code runs the program with it", decl.Name.Value))
		} else {
			d.AddNote(fmt.Sprintf("the type %s is inferred to have has no spelling a declaration is lowered with (docs/spec/90-backend.md section 6a); a command that generates no code runs the program with it", decl.Name.Value))
		}
		d.AddHelp(fmt.Sprintf("write the type on the binding: `%s: i32 = ...` (i32 stands for the type you mean)", decl.Name.Value))
		refusals = append(refusals, d)
	}
	return refusals
}

// sumBindingGivenInAFunction ends the reason of a variant that
// initializes a top-level binding. A binding whose type has no zero value
// is not told it (NonConstantInitializers).
const sumBindingGivenInAFunction = ": a binding of a sum type is given its value in a function"

// nonConstantInitializer is a top-level binding whose initializer is no
// compile-time constant, with the part of the initializer that is none.
type nonConstantInitializer struct {
	declaration *ast.VariableDeclaration
	because     string
}

// NonConstantInitializers returns the refusal of each top-level binding
// whose initializer is no compile-time constant, for a compilation held to
// what the code generator lowers (docs/spec/60-effects-allocation.md
// section 10a, docs/spec/90-backend.md section 5b).
//
// The compiled lanes run no initializer before `main`: the code generator
// has nothing to emit for such a binding, and refused it when it came to
// the declaration, after `oak vet` had accepted the program with the
// warning. Each refusal is one diagnostic at the binding, in the file
// that declares it, which names the binding and says which part of the
// initializer is no constant. A check that generates no code does not ask:
// the binding is the recorded assumption the warning states, and a session
// and `oak prove` run the initializer when they load the program.
func (tc *TypeChecker) NonConstantInitializers() []*diagnostic.Diagnostic {
	var refusals []*diagnostic.Diagnostic
	for _, initializer := range tc.nonConstantInitializers {
		decl := initializer.declaration
		name := ""
		if decl.Name != nil {
			name = decl.Name.Value
		}
		d := diagnostic.NewDiagnosticFromNodeWithCode(decl, "typechecker", CodeGlobalInitializerNotConstant,
			fmt.Sprintf("global %s has an initializer that is not a compile-time constant", name))
		// A binding whose type has no zero value is not given its value
		// in a function either: without its initializer it is refused
		// (OAK-T0303). It is told what is left to write, and not sent
		// there (adviseStaticInstance).
		because := initializer.because
		withoutZero := tc.staticInstanceWithoutZero(decl)
		if withoutZero != nil {
			because = strings.TrimSuffix(because, sumBindingGivenInAFunction)
		}
		if because != "" {
			d.AddNote(because)
		}
		d.AddNote("static storage is initialized before any code runs: literals, arithmetic over literals, primitive casts and conversions of constants, a read of a constant binding declared earlier, and record/array literals of these are admitted. The compiled lanes run no initializer at load; a command that generates no code runs this one when it loads the program (docs/spec/60-effects-allocation.md section 10a)")
		if withoutZero != nil {
			tc.adviseStaticInstance(d, decl, withoutZero)
		} else {
			d.AddHelp("initialize at the top of main for runtime values — explicit boot-time initialization, never a hidden global constructor")
		}
		refusals = append(refusals, d)
	}
	return refusals
}

// notConstantBecause says which part of a top-level initializer keeps it
// from being a compile-time constant, in the order the judgment reads it
// (isConstantExpression), or "" where it has no words for the part. The
// three parts a program most often meets have a reason that is not the
// form's: a binding that is declared further down, which every other use
// may read (docs/spec/83-modules.md section 2), a measured constant, and a
// variant of a sum type, which reads like a literal.
func (tc *TypeChecker) notConstantBecause(expr ast.Expression, binding string) string {
	switch e := expr.(type) {
	case *ast.Identifier:
		switch {
		case tc.constantGlobals[e.Value]:
			return ""
		case e.Value == binding:
			return fmt.Sprintf("the initializer reads %s, the binding it initializes", e.Value)
		case tc.predeclaredGlobals[e.Value]:
			return fmt.Sprintf("the initializer reads %s, which is declared after it: a constant initializer reads the constant bindings declared before it, in the order of the file", e.Value)
		case tc.IsMeasured(e.Value):
			return fmt.Sprintf("the initializer reads the measured constant %s, whose value is the load's and not a constant (docs/spec/60-effects-allocation.md section 10b)", e.Value)
		}
		return fmt.Sprintf("the initializer reads %s, which is not a constant binding declared before it", e.Value)
	case *ast.PrefixExpression:
		return tc.notConstantBecause(e.Right, binding)
	case *ast.InfixExpression:
		if why := tc.notConstantBecause(e.Left, binding); why != "" || !tc.IsConstantInitializer(e.Left) {
			return why
		}
		return tc.notConstantBecause(e.Right, binding)
	case *ast.InvocationExpression:
		callee, named := e.Function.(*ast.Identifier)
		if !named {
			return "the initializer makes a call, which runs when the program does"
		}
		if len(e.Arguments) == 1 {
			switch writtenCalleeOf(e, callee, tc.namesRefinement) {
			case "u8", "u16", "u32", "u64", "u128", "i8", "i16", "i32", "i64", "byte", "rune":
				return tc.notConstantBecause(e.Arguments[0], binding)
			}
			if isFoldedConversion(e, tc.namesRefinement) {
				return tc.notConstantBecause(e.Arguments[0], binding)
			}
		}
		return fmt.Sprintf("the initializer calls %s, and a call runs when the program does", callee.Value)
	case *ast.RecordLiteral:
		for _, field := range e.FieldOrder {
			if !tc.IsConstantInitializer(field.Value) {
				return tc.notConstantBecause(field.Value, binding)
			}
		}
	case *ast.ArrayLiteral:
		for _, element := range e.Elements {
			if !tc.IsConstantInitializer(element) {
				return tc.notConstantBecause(element, binding)
			}
		}
	case *ast.VariantExpression:
		return "the initializer is a variant of a sum type, which is not one of the constant forms" + sumBindingGivenInAFunction
	}
	return ""
}

// mutatedGlobalBindings names every root a statement assigns, index-assigns,
// or takes the address of. It is intentionally computed before bodies are
// checked: an exact global used in a bounds proof must stay exact even when a
// writer is declared later in the file. This is the typechecker's copy of the
// backend's conservative mutability boundary (codegen.MutatedGlobals); keeping
// the scan here avoids making checked facts depend on backend analysis.
func mutatedGlobalBindings(program *ast.Program) map[string]bool {
	// Only top-level variables can contribute exact global bounds facts.
	if program == nil || !slices.ContainsFunc(program.Statements, func(stmt ast.Statement) bool {
		_, global := stmt.(*ast.VariableDeclaration)
		return global
	}) {
		return nil
	}
	mutated := map[string]bool{}
	root := func(expr ast.Expression) (string, bool) {
		for {
			switch e := expr.(type) {
			case *ast.Identifier:
				return e.Value, true
			case *ast.IndexExpression:
				expr = e.Left
			default:
				return "", false
			}
		}
	}
	var walk func(reflect.Value)
	walk = func(value reflect.Value) {
		switch value.Kind() {
		case reflect.Interface, reflect.Pointer:
			if value.IsNil() {
				return
			}
			switch node := value.Interface().(type) {
			case *ast.AssignmentStatement:
				if node.Name != nil {
					mutated[node.Name.Value] = true
				}
			case *ast.IndexAssignmentStatement:
				if name, ok := root(node.Target); ok {
					mutated[name] = true
				}
			case *ast.PrefixExpression:
				if node.Operator == "&" {
					if name, ok := root(node.Right); ok {
						mutated[name] = true
					}
				}
			}
			walk(value.Elem())
		case reflect.Struct:
			if value.Type() == reflect.TypeOf(token.Token{}) {
				return
			}
			for i := 0; i < value.NumField(); i++ {
				field := value.Field(i)
				if field.CanInterface() {
					walk(field)
				}
			}
		case reflect.Slice, reflect.Array:
			for i := 0; i < value.Len(); i++ {
				walk(value.Index(i))
			}
		case reflect.Map:
			for it := value.MapRange(); it.Next(); {
				walk(it.Value())
			}
		}
	}
	walk(reflect.ValueOf(program))
	return mutated
}

// recordExtentIntegerGlobal retains only the exact constants safe to use in
// bounds proofs. The deliberately narrow value grammar is enough for array
// geometry constants such as `entries: u32 = u32(2048)`; derived or otherwise
// unsupported constants merely miss an optimization. Type checking has
// already succeeded when this is called.
func (tc *TypeChecker) recordExtentIntegerGlobal(decl *ast.VariableDeclaration) {
	if decl == nil || decl.Name == nil || decl.Type == nil || decl.Value == nil ||
		decl.Section != "" || decl.Measured != nil || tc.mutatedGlobals[decl.Name.Value] ||
		!tc.constantGlobals[decl.Name.Value] {
		return
	}
	typeName, isIdent := decl.Type.(*ast.Identifier)
	if !isIdent {
		return
	}
	fixed := tc.FixedWidthName(typeName.Value)
	if fixed == "" || fixed[0] != 'u' {
		return
	}
	value, exact := tc.extentConstant(decl.Value)
	if !exact || value < 0 {
		return
	}
	if tc.extentIntegerGlobals == nil {
		tc.extentIntegerGlobals = map[string]int64{}
	}
	tc.extentIntegerGlobals[decl.Name.Value] = value
}

// IsConstantInitializer is the shared constant-initializer judgment:
// exactly the forms the backend writes into static storage, a literal as
// the program wrote it and everything else as the value the backend's
// evaluation gives it (codegen/global_folds.go); the backend consults the
// same function it warns with (one authority). A read of an earlier
// constant global is constant too, and is folded with it.
func (tc *TypeChecker) IsConstantInitializer(expr ast.Expression) bool {
	return isConstantExpression(expr, tc.constantGlobals, "", tc.namesRefinement)
}

// IsConstantInitializer without a checker admits the literal forms only.
func IsConstantInitializer(expr ast.Expression) bool {
	return IsConstantInitializerIn(expr, nil)
}

// IsConstantInitializerIn is the judgment relative to the set of constant
// globals declared earlier: the backend, which emits globals in declaration
// order, passes the set it has emitted so far.
func IsConstantInitializerIn(expr ast.Expression, constants map[string]bool) bool {
	return isConstantExpression(expr, constants, "", nil)
}

// IsConstantPredicate recognizes the same constant fragment with the
// constructor's argument bound as value.
func (tc *TypeChecker) IsConstantPredicate(expr ast.Expression) bool {
	return isConstantExpression(expr, tc.constantGlobals, "value", tc.namesRefinement)
}

// isConstantExpression is the shared constant-initializer judgment: exactly
// the forms the backend writes into static storage as a literal or as the
// value it evaluates them to. refinement is the checker's word on which
// names are refinements, nil where the judgment is made without a checker
// (writtenCalleeOf).
func isConstantExpression(expr ast.Expression, constants map[string]bool, parameter string, refinement func(name string) bool) bool {
	isConstantExpression := func(e ast.Expression) bool { return isConstantExpression(e, constants, parameter, refinement) }
	switch e := expr.(type) {
	case *ast.IntegerLiteral, *ast.FloatLiteral, *ast.StringLiteral, *ast.Boolean, *ast.FieldAccessorExpression:
		return true
	case *ast.Identifier:
		return e.Value == parameter || constants[e.Value]
	case *ast.PrefixExpression:
		return isConstantExpression(e.Right)
	case *ast.InfixExpression:
		return isConstantExpression(e.Left) && isConstantExpression(e.Right)
	case *ast.InvocationExpression:
		// Primitive casts of constants, the named conversions and the
		// float constructors over constants (IsFoldedConversion) are
		// evaluated by the backend; every other call is runtime.
		ident, isIdent := e.Function.(*ast.Identifier)
		if !isIdent || len(e.Arguments) != 1 {
			return false
		}
		switch writtenCalleeOf(e, ident, refinement) {
		case "u8", "u16", "u32", "u64", "u128", "i8", "i16", "i32", "i64", "byte", "rune":
			return isConstantExpression(e.Arguments[0])
		}
		if isFoldedConversion(e, refinement) {
			return isConstantExpression(e.Arguments[0])
		}
		return false
	case *ast.RecordLiteral:
		for _, field := range e.FieldOrder {
			if !isConstantExpression(field.Value) {
				return false
			}
		}
		return true
	case *ast.ArrayLiteral:
		for _, element := range e.Elements {
			if !isConstantExpression(element) {
				return false
			}
		}
		return true
	}
	return false
}

// IsFoldedConversion reports whether a call is a conversion that may stand
// in a constant initializer: a `{target}_{op}_{source}` row other than
// `checked` (whose result is an ADT value), or the `f32(x)` and `f64(x)`
// constructors (docs/spec/20-types.md section 11.3.4). The backend
// evaluates every scalar of a constant initializer with the interpreter,
// the first witness of every conversion's bit-exact semantics, and emits
// the resulting literal; one the program wrote as a literal, or as a
// constructor of a fixed-width integer type over a literal, is written as
// it stands (codegen/global_folds.go).
func IsFoldedConversion(call *ast.InvocationExpression) bool {
	return isFoldedConversion(call, nil)
}

// isFoldedConversion is IsFoldedConversion with the checker's word on
// which names are refinements, nil where none is at hand
// (writtenCalleeOf).
func isFoldedConversion(call *ast.InvocationExpression, refinement func(name string) bool) bool {
	ident, isIdent := call.Function.(*ast.Identifier)
	if !isIdent || len(call.Arguments) != 1 {
		return false
	}
	name := writtenCalleeOf(call, ident, refinement)
	if IsFloatName(name) {
		return true
	}
	_, op, _, ok := ConversionParts(name)
	return ok && op != "checked"
}

// FoldedConstantType names the type a folded constant initializer has: the
// conversion's target, the constructor's float type, or the arithmetic type
// the checker recorded for an operator over folded operands.
func (tc *TypeChecker) FoldedConstantType(expr ast.Expression) (string, bool) {
	switch e := expr.(type) {
	case *ast.Identifier:
		// A read of an earlier constant global has that global's type.
		if tc.globalEnv != nil {
			if scheme, ok := tc.globalEnv.Get(e.Value); ok && scheme != nil {
				if prim, isPrim := scheme.Type.(*PrimitiveType); isPrim {
					return prim.Name, true
				}
			}
		}
		return "", false
	case *ast.InvocationExpression:
		ident, isIdent := e.Function.(*ast.Identifier)
		if !isIdent {
			return "", false
		}
		if e.CheckedBinding == ast.CallRefinement {
			base, _, ok := tc.Refinement(ident.Value)
			return normalizePrimitiveName(base), ok
		}
		if IsFloatName(ident.Value) {
			return ident.Value, true
		}
		if _, isPrim := conversionPrimitives[ident.Value]; isPrim && len(e.Arguments) == 1 {
			return ident.Value, true
		}
		target, _, _, ok := ConversionParts(ident.Value)
		return target, ok
	case *ast.InfixExpression:
		if name, ok := tc.ArithmeticType(e.Token); ok {
			return name, true
		}
		if name, ok := tc.FoldedConstantType(e.Left); ok {
			return name, true
		}
		return tc.FoldedConstantType(e.Right)
	case *ast.PrefixExpression:
		if name, ok := tc.ArithmeticType(e.Token); ok {
			return name, true
		}
		return tc.FoldedConstantType(e.Right)
	}
	return "", false
}

// ForeignBorrowCallee reports whether an expression is the callee of an
// inbound buffer borrow, `c.borrow[T]` or `c.borrow_mut[T]`, so the
// lowering keeps its shape instead of treating the index as element access.
func ForeignBorrowCallee(fn ast.Expression) bool {
	_, _, ok := foreignBorrowAccess(fn)
	return ok
}
