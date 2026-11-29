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

// A named span lends its window for reading with `view(s)`
// (docs/spec/50-borrowing.md §2). The reader borrows what the span borrows,
// so it is traced to the span's owner wherever it is written: in the
// argument, behind a local, and behind the binder of a pattern that matched
// it. A span of this frame's storage is the frame; a span parameter, or a
// span of a top-level array, outlives it.
func TestSpanReborrowIsTracedToTheSpansOwner(t *testing.T) {
	const next = "fn next(v: []u32, n: u32) -> u32 { n }\n"
	for name, reborrow := range map[string]struct {
		input string
		want  ast.FrameBorrow
	}{
		"span of a local, in the argument": {next + `fn step(n: u32) -> u32 { buf: [4]u32
s: [*]u32 = span(&buf)
next(view(s), n) }`, ast.FrameBorrowLocal},
		"span of a local, bound to a local": {next + `fn step(n: u32) -> u32 { buf: [4]u32
s: [*]u32 = span(&buf)
r: []u32 = view(s)
next(r, n) }`, ast.FrameBorrowLocal},
		"span of a local, bound by a pattern": {next + `fn step(n: u32) -> u32 { buf: [4]u32
s: [*]u32 = span(&buf)
view(s) ? | m => next(m, n) }`, ast.FrameBorrowLocal},
		"child of a span of a local": {next + `fn step(n: u32) -> u32 { buf: [4]u32
s: [*]u32 = span(&buf)
lo: [*]u32 = subslice(s, 0, 2)
next(view(lo), n) }`, ast.FrameBorrowLocal},
		"span of a parameter passed by value": {next + `fn step(a: [4]u32, n: u32) -> u32 { s: [*]u32 = span(&a)
view(s) ? | m => next(m, n) }`, ast.FrameBorrowLocal},
		"span parameter, in the argument": {next + `fn step(s: [*]u32, n: u32) -> u32 { next(view(s), n) }`, ast.FrameBorrowNone},
		"span parameter, bound to a local": {next + `fn step(s: [*]u32, n: u32) -> u32 { r: []u32 = view(s)
next(r, n) }`, ast.FrameBorrowNone},
		"span parameter, bound by a pattern": {next + `fn step(s: [*]u32, n: u32) -> u32 { view(s) ? | m => next(m, n) }`, ast.FrameBorrowNone},
		"child of a span parameter": {next + `fn step(s: [*]u32, n: u32) -> u32 { lo: [*]u32 = subslice(s, 0, 2)
view(lo) ? | m => next(m, n) }`, ast.FrameBorrowNone},
		"span of a top-level array": {"table: [4]u32\n" + next + `fn step(n: u32) -> u32 { s: [*]u32 = span(&table)
view(s) ? | m => next(m, n) }`, ast.FrameBorrowNone},
	} {
		t.Run(name, func(t *testing.T) {
			if got := frameBorrowOf(t, reborrow.input); got != reborrow.want {
				t.Fatalf("recorded %d, want %d", got, reborrow.want)
			}
		})
	}
}

// A byte view projected from a string with `str_bytes` may be written in the
// argument (docs/spec/70-strings.md §13). It borrows what the string does:
// the caller's storage for a string parameter, static text for a literal,
// and the frame for a string made over a local.
func TestStringBytesAreTracedToTheStringsOwner(t *testing.T) {
	const next = "fn next(v: []u8, n: u32) -> u32 { n }\n"
	for name, projection := range map[string]struct {
		input string
		want  ast.FrameBorrow
	}{
		"string parameter": {next + `fn step(name: string, n: u32) -> u32 { next(str_bytes(name), n) }`, ast.FrameBorrowNone},
		"literal":          {next + `fn step(n: u32) -> u32 { next(str_bytes("abc"), n) }`, ast.FrameBorrowNone},
		"local string over a literal": {next + `fn step(n: u32) -> u32 { s: string = "abc"
next(str_bytes(s), n) }`, ast.FrameBorrowNone},
		"local string over a local": {next + `fn step(n: u32) -> u32 { buf: [4]u8
w: []u8 = view(&buf)
s: string = str_from_utf8(w)
next(str_bytes(s), n) }`, ast.FrameBorrowLocal},
	} {
		t.Run(name, func(t *testing.T) {
			if got := frameBorrowOf(t, projection.input); got != projection.want {
				t.Fatalf("recorded %d, want %d", got, projection.want)
			}
		})
	}
}

// An owner is let through only when it is known to outlive the frame: the
// caller's storage behind a parameter, literal text, and a top-level owner
// that no binding of the function hides. Every other name, and any synthetic
// name the rule does not know, is the frame's, so the call is kept.
func TestOnlyKnownOwnersOutliveTheFrame(t *testing.T) {
	bc := New()
	bc.globalOwners = map[string]bool{"table": true}
	for owner, outlives := range map[string]bool{
		"$parameter:s":        true,
		"$parameter:c.data":   true,
		"$literal:name":       true,
		"$literal-match:name": true,
		"$literal-call:name":  true,
		"table":               true,
		"buf":                 false,
		"$storage:w":          false,
		"$foreign:p":          false,
		"$scrutinee:3":        false,
		"$backing:2:":         false,
		"$argument:0:0x1":     false,
		"$unknown:x":          false,
		"":                    false,
	} {
		if got := bc.outlivesFrame(owner); got != outlives {
			t.Errorf("outlivesFrame(%q) = %v, want %v", owner, got, outlives)
		}
		if got := bc.anyInFrame(map[string]bool{"$parameter:s": true, owner: true}); got == outlives {
			t.Errorf("anyInFrame with %q = %v, want %v", owner, got, !outlives)
		}
	}
	bc.pushLocalBinding("table")
	if bc.outlivesFrame("table") {
		t.Error("a binding of the function hides the top-level owner of its name")
	}
}
