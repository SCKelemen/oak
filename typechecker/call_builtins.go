package typechecker

import (
	"fmt"
	"sort"

	"github.com/SCKelemen/oak/ast"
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
