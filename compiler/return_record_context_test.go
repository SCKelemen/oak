package compiler

import (
	"path/filepath"
	"strings"
	"testing"
)

func TestReturnRecordFieldContext(t *testing.T) {
	const source = `
Pair: type = struct { right: i32, left: i32 }
Generic[T]: type = struct { right: T, left: T }
named: (stop: Bool): i32 {
  p := Pair {left: 1 + 2, right: stop ? { return 7 } | 39}
  p.left + p.right
}
bare: (stop: Bool): i32 {
  p: Pair = {left: 1 + 2, right: stop ? { return 7 } | 39}
  p.left + p.right
}
assigned: (stop: Bool): i32 {
  p: Pair = {left: 0, right: 0}
  p = {left: 1 + 2, right: stop ? { return 7 } | 39}
  p.left + p.right
}
generic: (stop: Bool): i32 {
  p: Generic[i32] = Generic {left: 1 + 2, right: stop ? { return 7 } | 39}
  p.left + p.right
}
tail: (stop: Bool): Pair {
  {left: 1 + 2, right: stop ? { return Pair {left: 5, right: 2} } | 39}
}
explicit: (stop: Bool): Pair {
  return {left: 1 + 2, right: stop ? { return Pair {left: 5, right: 2} } | 39}
}
sum: (p: Pair): i32 = p.left + p.right
callArgument: (stop: Bool): i32 = sum({left: 1 + 2, right: stop ? { return 7 } | 39})
main: (): i32 {
  assert(callArgument(true) == 7 && callArgument(false) == 42)
  assert(named(true) == 7 && named(false) == 42)
  assert(bare(true) == 7 && bare(false) == 42)
  assert(assigned(true) == 7 && assigned(false) == 42)
  assert(generic(true) == 7 && generic(false) == 42)
  assert(tail(true).left == 5 && tail(false).left == 3)
  assert(explicit(true).right == 2 && explicit(false).right == 39)
  42
}`
	if got := interpretChecked(t, source); got != 42 {
		t.Fatalf("interpreter returned %d", got)
	}
	if got := buildAndReturn(t, "return_record_context", source); got != 42 {
		t.Fatalf("compiled program returned %d", got)
	}
}

func TestReturnImportedRecordFieldContext(t *testing.T) {
	root := writeModule(t, map[string]string{
		"oak.mod": helloManifest,
		"shapes/pair.oak": `package shapes
pub Pair: type = struct { left: i32, right: i32 }`,
		"app/main.oak": `package app
s := import("example.com/hello/shapes")
main: (): i32 {
  p: s.Pair = {left: 1 + 2, right: false ? { return 7 } | 39}
  p.left + p.right
}`,
	})
	code, abnormal := buildPackageAndRun(t, New().WithPackageDir(filepath.Join(root, "app")))
	if abnormal || code != 42 {
		t.Fatalf("package returned %d, abnormal=%t", code, abnormal)
	}
}

func TestReturnRecordFieldRejectsOutOfRange(t *testing.T) {
	const source = `Pair: type = struct { left: u8, right: u8 }
main: (): i32 {
  p := Pair {left: 1 + 300, right: false ? { return 7 } | 39}
  i32(p.left)
}`
	_, err := New().WithSource("record_range.oak", source).Check().Get()
	if err == nil || !strings.Contains(err.Error(), "does not fit in type u8") {
		t.Fatalf("expected the field's u8 range check, got %v", err)
	}
}
