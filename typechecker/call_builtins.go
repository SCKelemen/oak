package typechecker

import (
	"fmt"
	"sort"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/lsp"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/semir"
)

// Builtins by the spelling of their callee (docs/spec/83-modules.md section
// 3.4). checkInvocationExpression types a call whose callee is one of these
// names by the builtin's own rule before it looks the name up, and so does
// every later stage; a function the root package declares under such a name
// is therefore renamed before checking (compiler/builtin_shadow.go), and the
// names of its package then mean the function.
//
// The float intrinsics (floatIntrinsics) are not here: they step aside for
// a binding of the program at each stage that knows them
// (checkFloatIntrinsic). Nor are the layout queries size_of, align_of and
// offset_of: they are named with a type argument, `size_of[T]()`, and a
// plain call of such a name was always a call of the program's function
// (resolveLayoutBuiltin).

// namedCallBuiltins are the builtins recognized by a fixed name.
var namedCallBuiltins = map[string]bool{
	"view": true, "span": true, "subslice": true, "view_as": true, "span_as": true,
	"len": true, "str_bytes": true, "str_from_utf8": true, "is_valid_utf8": true,
	"assert": true, "assert_eq": true, "assert_ne": true, "static_assert": true,
	"volatile_zero": true, "address_of": true, "test_launch": true,
	"lane": true, "barrier": true, "simd_shuffle_xor": true,
}

// NamedCallBuiltinNames lists the builtins recognized by a fixed name, in
// order.
func NamedCallBuiltinNames() []string {
	names := make([]string, 0, len(namedCallBuiltins))
	for name := range namedCallBuiltins {
		names = append(names, name)
	}
	sort.Strings(names)
	return names
}

// CallBuiltinName reports whether a call `name(...)` is typed as a builtin
// by the spelling of its callee: a builtin with a fixed name, an atomic
// operation (atomic_load_relaxed), a conversion (u8_trunc_u32) or a checked
// operation (u32_saturating_add).
func CallBuiltinName(name string) bool {
	if namedCallBuiltins[name] {
		return true
	}
	if _, atomic := semir.LookupAtomicBuiltin(name); atomic {
		return true
	}
	if _, _, _, arithmetic := ArithmeticParts(name); arithmetic {
		return true
	}
	return conversionName(name)
}

// LayoutQueryName reports the name of a layout query: size_of, align_of or
// offset_of. A query is written with a type argument and is not a plain
// call (CallBuiltinName), but the C backend takes a plain call of such a
// name for one unless the program declares a function with a body under it.
func LayoutQueryName(name string) bool { return layoutBuiltinNames[name] }

// writtenCallee is the name the program wrote where a callee stands. The
// root's own construction of a refinement it declares under a builtin's
// name carries the declaration's internal spelling (ast.GivenUpName,
// compiler/builtin_shadow.go). The judgments that read a call by its
// callee's name, from the syntax and before a binding is recorded, read it
// under the name the program wrote, as they did when the declaration stood
// under that name: whether an initializer is a constant, which the fold
// then evaluates as the checker bound it (codegen/global_folds.go);
// whether a layout's constant is one; and what an extent may read through.
func writtenCallee(name string) string {
	if written, givenUp := ast.GivenUp(name); givenUp {
		return written
	}
	return name
}

// writtenCalleeOf is writtenCallee for a call the tree holds, in every
// package (docs/spec/83-modules.md section 7; library request D103). A
// package that is not the root holds its declarations under internal
// names always (modules.Mangle), so its own construction of a refinement
// it declares under a builtin's name carries the internal name where the
// root's carries the spelling the root gave up. The same text in one file
// is read under the name the program wrote, and so it is read here: a
// global `stored := u8(257)` beside `u8: type = u16 where value < 300` was
// a constant in one file and a call in a package (OAK-T0501).
//
// Only the construction of a refinement is read so, and only where the
// program wrote the name by itself: in the package's own text, or in a
// file that imports the name. A member reached through its package
// (`p.u8(x)`) is not spelled like anything the language means; the callee
// the module pass writes for it has the internal name for its token
// (compiler/modules.go, elaborate), where a name the program wrote keeps
// its own.
//
// What is called is told by the checker. refinement reports a name of the
// flat program that is a refinement, where a checker is at hand. Where
// none is, the call is read by what the checker recorded on it
// (ast.CallRefinement), and before the checker has typed it the name of a
// builtin type that has a constructor is enough: a function may not take
// it in any package (OAK-T1003), and a top-level binding that holds a
// function is no constant on a compiled lane (OAK-T0501), so what is
// called under it is a refinement's construction. Under any other name a
// function of the package may stand, whose call runs the program.
func writtenCalleeOf(call *ast.InvocationExpression, callee *ast.Identifier, refinement func(name string) bool) string {
	written := writtenCallee(callee.Value)
	if written != callee.Value {
		return written
	}
	_, member, internal := modules.Demangle(callee.Value)
	if !internal || callee.Token.Literal != member {
		return written
	}
	if refinement != nil {
		if refinement(callee.Value) {
			return member
		}
		return written
	}
	if call != nil {
		switch call.CheckedBinding {
		case ast.CallRefinement:
			return member
		case ast.CallValue, ast.CallPackageBinding, ast.CallSelf:
			// A binding that holds a function, on a lane that generates
			// no code: the checker typed the call as the binding's.
			return written
		}
	}
	if ConstructorTypeName(member) {
		return member
	}
	return written
}

// namesRefinement reports a name of the flat program that is a refinement:
// what writtenCalleeOf asks where the checker makes the judgment.
func (tc *TypeChecker) namesRefinement(name string) bool {
	_, isRefinement := tc.refinements[name]
	return isRefinement
}

// ReinterpretingCastName reports the name of a cast that is written with
// its target type in a bracket: view_as[U](v) and span_as[U](s)
// (docs/spec/50-borrowing.md section 8d). The bracket holds a type, as a
// layout query's does, whatever the program declares under the name
// written there.
func ReinterpretingCastName(name string) bool { return name == "view_as" || name == "span_as" }

// conversionName reports the names checkNarrowingFunction takes for a
// conversion: <target>_<operation>_<source> over the scalar types.
func conversionName(name string) bool {
	target, operation, source, ok := splitNarrowingFunctionName(name)
	if !ok {
		return false
	}
	scalar := func(name string) bool {
		switch name {
		case "u8", "u16", "u32", "u64", "u128", "i8", "i16", "i32", "i64":
			return true
		}
		return IsFloatName(name) || IsStorageFloatName(name)
	}
	if !scalar(target) || !scalar(source) {
		return false
	}
	switch operation {
	case "trunc", "checked", "saturating", "bits", "round":
		return true
	}
	return false
}

// ConstructorTypeName reports whether a call `name(x)` is typed as the
// construction of a primitive type (checkPrimitiveConstructor,
// checkCastableConstructor). The name is a type in scope in every package,
// so a function may not take it: Oak has no shadowing (OAK-T1003).
func ConstructorTypeName(name string) bool {
	switch name {
	case "u8", "u16", "u32", "u64", "u128", "i8", "i16", "i32", "i64",
		"int", "uint", "ptr", "uptr", "byte", "rune", "f32", "f64",
		"f16", "bf16", "f8e4m3", "f8e5m2", "string":
		return true
	}
	return false
}

// WrittenBuiltinName reports whether a call `name(...)` that the compiler
// writes into generated text can be promised to the builtin of that name
// (ast.InvocationExpression.Written): the checker types such a call by the
// builtin's own rule before it looks the name up, so with the program's
// refinements out of the way nothing of the program stands before it. That
// is a builtin by the spelling of its callee (CallBuiltinName) and the
// construction of a primitive type (ConstructorTypeName).
//
// A floating-point intrinsic is not one: it steps aside for a binding of
// the program (checkFloatIntrinsic), and which of the two a call means is
// then the program's to say. Nor is a layout query, whose plain call was
// always a call of the program's function (resolveLayoutBuiltin). A
// generator that needs one of them needs a rule that this function does
// not give, and is refused here before it can rely on it in silence.
func WrittenBuiltinName(name string) bool {
	if FloatIntrinsicName(name) || LayoutQueryName(name) {
		return false
	}
	return CallBuiltinName(name) || ConstructorTypeName(name)
}

// noteBuiltinNamedCallee adds, to the diagnostic just reported for a call,
// what the callee means when its package declares a function under a
// builtin's name: the call is of that function, and a reader who wrote the
// builtin's arguments is told so (docs/spec/83-modules.md section 3.4).
func (tc *TypeChecker) noteBuiltinNamedCallee(expr *ast.InvocationExpression) {
	callee, isIdentifier := expr.Function.(*ast.Identifier)
	if !isIdentifier {
		return
	}
	name, shadowed := ast.BuiltinShadowed(callee.Value)
	// The spelling is also that of a name of another package that is
	// spelled like a member of the root (compiler/modules.go, elaborate):
	// there is no builtin to tell the reader of.
	if !shadowed || !(CallBuiltinName(name) || LayoutQueryName(name)) {
		return
	}
	reported := tc.Diagnostics()
	if len(reported) == 0 {
		return
	}
	reported[len(reported)-1].AddHelp(fmt.Sprintf("this package declares %s, so %s(...) calls that declaration; the builtin %s is not reachable in a package that declares the name", name, name, name))
}

// BuiltinWithoutLowering reports a builtin the checker types by its name
// that the compiled lanes have no lowering for, and says what they lack
// (docs/spec/90-backend.md section 5b). The interpreter runs the first
// four, so `oak prove` decides theorems that use them and a session
// evaluates them; a build that reached one stopped in the C compiler, or,
// where a binding of the body had the name, called the binding.
//
//   - `int`, `uint`, `ptr` and `uptr`: the constructors of the four types
//     whose width is the target's. A binding of such a type is declared at
//     the target's width, and what the names lower to is not settled
//     (docs/notes/v1-roadmap-2026-11.md section 6, Q4), so the C backend
//     has no conversion of their name.
//   - `string`: the constructor the checker types for an argument that is
//     a string already. No lane runs it.
//
// It is the one list of them. The checker refuses a call of one for a
// compilation held to what the code generator lowers
// (refuseBuiltinWithoutLowering). The C backend has no case for one, and
// writes for a builtin's call it has no case for a name of its own that
// stops the C compiler (OAK_UNSUPPORTED_BUILTIN_CALL, codegen/codegen.go):
// a test over every name the checker types holds that no program `oak vet`
// accepts reaches it (compiler.TestACallMeansWhatTheCheckerBoundIt), so
// that neither list can fall behind the other.
func BuiltinWithoutLowering(name string) (lacks string, without bool) {
	switch name {
	case "int", "uint", "ptr", "uptr":
		return "a conversion to " + name + ": a binding of the type is declared at the target's width, and what the name lowers to is not settled", true
	case "string":
		return "the constructor of a string: it is the identity of a value that is a string already, and no lane lowers it", true
	}
	return "", false
}

// refuseBuiltinWithoutLowering refuses, for the compiled lanes, a call the
// checker has just typed as the builtin of its name where those lanes
// have no lowering for the builtin (BuiltinWithoutLowering;
// docs/spec/90-backend.md section 5b).
//
// The call has a meaning: the checker types it, and a command that
// generates no code runs it. The C backend had no case for it and wrote
// the callee's name as it stood, which C then looked up in the scope the
// backend had written: with no declaration of the name the C compiler
// stopped on a program `oak vet` had accepted, and under a local that
// holds a function and is named `uint` the build called the local, where
// the checker, the interpreter and both provers had read the conversion.
// `oak prove` decided a theorem about that program which the built
// program contradicts. Which of the two the call means there is not
// settled either (docs/spec/83-modules.md section 3.4), so the compiled
// lanes run neither: `oak vet` and every build say so at the call, in
// the same words.
//
// before is the number of diagnostics there were when the call began to
// be typed: a call that has an error of its own is told that, and not
// this as well. The checker types a call more than once, the argument of
// a constructor again against the constructed type, an initializer again
// for the binding, a body again for each specialization of a template,
// and a rule that has reported its error does not report it again: so
// the call is remembered by where it stands, and is refused once.
func (tc *TypeChecker) refuseBuiltinWithoutLowering(name string, call *ast.InvocationExpression, before int) {
	if !tc.CompiledLaneChecks() {
		return
	}
	lacks, without := BuiltinWithoutLowering(name)
	if !without {
		return
	}
	// At the name: the diagnostic says what the name is here.
	var at ast.Node = call
	if !absent(call.Function) {
		at = call.Function
	}
	d := diagnostic.NewDiagnosticFromNodeWithCode(at, "typechecker", CodeConversion,
		fmt.Sprintf("[type error] %s(...) is the builtin constructor here, and the compiled lanes have no lowering for it", name))
	place := callPlace{d.Package, d.File, d.Range}
	if tc.hasErrorsSince(before) {
		if tc.valueTypes.ruledOut == nil {
			tc.valueTypes.ruledOut = make(map[callPlace]bool)
		}
		tc.valueTypes.ruledOut[place] = true
		return
	}
	if tc.valueTypes.ruledOut[place] {
		return
	}
	for _, earlier := range tc.Diagnostics() {
		if earlier.Code == d.Code && earlier.Range == d.Range && earlier.Title == d.Title &&
			earlier.Package == d.Package && earlier.File == d.File {
			return
		}
	}
	d.AddNote("the compiled lanes lack " + lacks + "; a command that generates no code evaluates the call (docs/spec/90-backend.md section 5b)")
	switch name {
	case "string":
		d.AddHelp("write the string itself: the constructor of a string returns its argument")
	default:
		// Both forms are ones every lane builds; a value of a stated
		// width does not flow into a binding of the machine-sized type,
		// so the help does not say to annotate one with it.
		fixed := tc.FixedWidthName(name)
		d.AddHelp("a literal takes the type from an annotation, `n: " + name + " = 5`; a value of a stated width, " + fixed + " on this target, is constructed on every lane by " + fixed + "(...)")
	}
	tc.noteCompiledLaneRefusal(d)
	tc.diagnostics.AddDiagnostic(d)
}

// callPlace is where a call stands in the program: the file of its
// package and the extent of its callee.
type callPlace struct {
	pkg, file string
	extent    lsp.Range
}
