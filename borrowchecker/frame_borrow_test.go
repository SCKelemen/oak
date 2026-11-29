package borrowchecker

import (
	"reflect"
	"testing"

	"github.com/SCKelemen/oak/ast"
)

// The checker records on a call whether an argument borrows the calling
// function's own frame (docs/spec/85-discipline.md §2): the fact a backend
// needs before it gives a tail call that frame. Each case calls `next` once
// from `step`.

// frameBorrowOf checks the program and returns what was recorded on its one
// call of `next`.
func frameBorrowOf(t *testing.T, input string) ast.FrameBorrow {
	t.Helper()
	bc, program, tc := setupBorrowCheckerForTest(input)
	if program == nil {
		t.Fatalf("failed to parse:\n%s", input)
	}
	if errors := tc.Errors(); len(errors) != 0 {
		t.Fatalf("type errors in:\n%s\n%v", input, errors)
	}
	bc.CheckProgram(program, tc.Env())
	if errors := bc.Errors(); len(errors) != 0 {
		t.Fatalf("borrow errors in:\n%s\n%v", input, errors)
	}
	var found []*ast.InvocationExpression
	var walk func(reflect.Value)
	walk = func(v reflect.Value) {
		switch v.Kind() {
		case reflect.Interface:
			if !v.IsNil() {
				walk(v.Elem())
			}
		case reflect.Pointer:
			if v.IsNil() {
				return
			}
			if call, ok := v.Interface().(*ast.InvocationExpression); ok {
				if callee, named := call.Function.(*ast.Identifier); named && callee.Value == "next" {
					found = append(found, call)
				}
			}
			walk(v.Elem())
		case reflect.Struct:
			for i := 0; i < v.NumField(); i++ {
				if v.Type().Field(i).IsExported() {
					walk(v.Field(i))
				}
			}
		case reflect.Slice:
			for i := 0; i < v.Len(); i++ {
				walk(v.Index(i))
			}
		}
	}
	walk(reflect.ValueOf(program))
	if len(found) != 1 {
		t.Fatalf("want one call of next, found %d in:\n%s", len(found), input)
	}
	return found[0].FrameBorrow
}

func TestArgumentBorrowingTheFrameIsRecorded(t *testing.T) {
	for name, input := range map[string]string{
		"view of a local": `fn next(v: []u32, n: u32) -> u32 { n }
fn step(n: u32) -> u32 { buf: [4]u32
next(view(&buf), n) }`,
		"span of a local": `fn next(s: [*]u32, n: u32) -> u32 { n }
fn step(n: u32) -> u32 { buf: [4]u32
next(span(&buf), n) }`,
		"slice of a local": `fn next(v: []u32, n: u32) -> u32 { n }
fn step(n: u32) -> u32 { buf: [4]u32
next(buf[0:2], n) }`,
		"local view of a local": `fn next(v: []u32, n: u32) -> u32 { n }
fn step(n: u32) -> u32 { buf: [4]u32
w: []u32 = view(&buf)
next(w, n) }`,
		"subslice of a local view of a local": `fn next(v: []u32, n: u32) -> u32 { n }
fn step(n: u32) -> u32 { buf: [4]u32
w: []u32 = view(&buf)
next(subslice(w, 1, 2), n) }`,
		"view of a parameter passed by value": `fn next(v: []u32, n: u32) -> u32 { n }
fn step(a: [4]u32, n: u32) -> u32 { next(view(&a), n) }`,
		"array literal where a view is wanted": `fn next(v: []u32, n: u32) -> u32 { n }
fn step(n: u32) -> u32 { next([1, 2, 3], n) }`,
		"local view over a literal": `fn next(v: []u32, n: u32) -> u32 { n }
fn step(n: u32) -> u32 { w: []u32 = [1, 2, 3]
next(w, n) }`,
		"either of two sources, one a local": `fn next(v: []u32, n: u32) -> u32 { n }
fn step(v: []u32, n: u32) -> u32 { buf: [4]u32
w: []u32 = view(&buf)
next(n == 0 ? v | w, n) }`,
	} {
		t.Run(name, func(t *testing.T) {
			if got := frameBorrowOf(t, input); got != ast.FrameBorrowLocal {
				t.Fatalf("recorded %d, want FrameBorrowLocal", got)
			}
		})
	}
}

func TestArgumentBorrowingOutsideTheFrameIsRecorded(t *testing.T) {
	for name, input := range map[string]string{
		"scalars": `fn next(a: u32, n: u32) -> u32 { n }
fn step(n: u32) -> u32 { k: u32 = n + 1
next(k, n) }`,
		"view parameter passed along": `fn next(v: []u32, n: u32) -> u32 { n }
fn step(v: []u32, n: u32) -> u32 { next(v, n) }`,
		"span parameter passed along": `fn next(s: [*]u32, n: u32) -> u32 { n }
fn step(s: [*]u32, n: u32) -> u32 { next(s, n) }`,
		"subslice of a view parameter": `fn next(v: []u32, n: u32) -> u32 { n }
fn step(v: []u32, n: u32) -> u32 { next(subslice(v, 1, 2), n) }`,
		"local bound from a view parameter": `fn next(v: []u32, n: u32) -> u32 { n }
fn step(v: []u32, n: u32) -> u32 { rest: []u32 = subslice(v, 1, 2)
next(rest, n) }`,
		"slice of a view parameter": `fn next(v: []u32, n: u32) -> u32 { n }
fn step(v: []u32, n: u32) -> u32 { next(v[1:3], n) }`,
		"view of a top-level array": `table: [4]u32
fn next(v: []u32, n: u32) -> u32 { n }
fn step(n: u32) -> u32 { next(view(&table), n) }`,
		"array passed by value": `fn next(a: [4]u32, n: u32) -> u32 { n }
fn step(n: u32) -> u32 { buf: [4]u32
next(buf, n) }`,
		"a local used only for a scalar": `fn sum(v: []u32) -> u32 { v[0] }
fn next(a: u32, n: u32) -> u32 { n }
fn step(n: u32) -> u32 { buf: [4]u32
next(sum(view(&buf)), n) }`,
	} {
		t.Run(name, func(t *testing.T) {
			if got := frameBorrowOf(t, input); got != ast.FrameBorrowNone {
				t.Fatalf("recorded %d, want FrameBorrowNone", got)
			}
		})
	}
}
