// Package asmtest holds what the tests of the native lane share and no
// build of the compiler may use.
//
// The lane's readers take a call for a library call only by the checker's
// mark (ast.CallLibrary, ast.InvocationExpression.LibraryMember). A test
// that hands the lane a tree the checker never typed stands in for the
// checker, and says so by calling MarkLibraryCalls. The function reads a
// call by its spelling, which is the reading the mark exists to replace:
// asmtest_imports_test.go fails if a file of the module that is not a test
// imports this package.
package asmtest

import (
	"reflect"

	"github.com/SCKelemen/oak/ast"
)

// libraries are the compiler-known libraries (docs/spec/92-ffi.md sections
// 2 and 3, docs/spec/93-simd.md).
var libraries = map[string]bool{"c": true, "arm64": true, "simd": true}

// MarkLibraryCalls marks every call under root whose callee is spelled as a
// member of a compiler-known library (`arm64.rev32(x)`, `simd.add_u8x16(a,
// b)`, `c.Int(n)`, `c.borrow[u8](p, n)`) as a call of the library, as the
// checker marks it where no binding of the program carries the library's
// name. The caller answers for that condition: a test whose source binds
// `c`, `arm64` or `simd` must check the source instead. It returns the
// number of calls it marked.
func MarkLibraryCalls(root any) int {
	marked := 0
	seen := map[uintptr]bool{}
	var walk func(v reflect.Value)
	walk = func(v reflect.Value) {
		switch v.Kind() {
		case reflect.Interface:
			if !v.IsNil() {
				walk(v.Elem())
			}
		case reflect.Pointer:
			if v.IsNil() || seen[v.Pointer()] {
				return
			}
			seen[v.Pointer()] = true
			if call, isCall := v.Interface().(*ast.InvocationExpression); isCall && spelledAsLibraryCall(call) && call.CheckedBinding != ast.CallLibrary {
				call.CheckedBinding = ast.CallLibrary
				marked++
			}
			walk(v.Elem())
		case reflect.Struct:
			for i := 0; i < v.NumField(); i++ {
				if v.Type().Field(i).IsExported() {
					walk(v.Field(i))
				}
			}
		case reflect.Slice, reflect.Array:
			for i := 0; i < v.Len(); i++ {
				walk(v.Index(i))
			}
		case reflect.Map:
			for _, key := range v.MapKeys() {
				walk(v.MapIndex(key))
			}
		}
	}
	walk(reflect.ValueOf(root))
	return marked
}

// spelledAsLibraryCall reads the callee's spelling alone, with a bracket
// after the member or without.
func spelledAsLibraryCall(call *ast.InvocationExpression) bool {
	callee := call.Function
	if index, isIndex := callee.(*ast.IndexExpression); isIndex && !index.Dot {
		callee = index.Left
	}
	access, isAccess := callee.(*ast.IndexExpression)
	if !isAccess || !access.Dot {
		return false
	}
	base, isName := access.Left.(*ast.Identifier)
	_, isMember := access.Index.(*ast.Identifier)
	return isName && isMember && libraries[base.Value]
}
