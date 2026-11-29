package typechecker

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

func checkSourceForRecursiveTests(t *testing.T, src string) []string {
	t.Helper()
	p := parser.New(layout.New(scanner.New(src)))
	prog := p.ParseProgram()
	if errs := p.Errors(); len(errs) != 0 {
		t.Fatalf("parse errors: %v", errs)
	}
	tc := New(object.NewEnvironment())
	tc.CheckProgram(prog)
	return tc.Errors()
}

func TestRecursiveValueTypesRejected(t *testing.T) {
	cases := []struct {
		name string
		src  string
	}{
		{
			name: "direct_recursive_struct",
			src:  "List: type = struct { head: u32, tail: List }\n",
		},
		{
			name: "mutual_recursive_structs",
			src:  "A: type = struct { b: B }\nB: type = struct { a: A }\n",
		},
		{
			name: "fixed_array_of_self",
			src:  "S: type = struct { kids: [2]S }\n",
		},
		{
			name: "recursive_sum_payload",
			src:  "Tree: type = | Leaf | Node: Tree\n",
		},
		{
			name: "generic_mediated_value_cycle",
			src:  "Option[T]: type = | Some: T | None\nChain: type = struct { next: Option[Chain], n: u8 }\n",
		},
		{
			name: "alias_cycle",
			src:  "A: type = B\nB: type = A\n",
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			errs := checkSourceForRecursiveTests(t, tc.src)
			joined := strings.Join(errs, "\n")
			if !strings.Contains(joined, "recursive value type") || !strings.Contains(joined, "infinite size") {
				t.Fatalf("expected recursive value type diagnostic for %s, got:\n%s", tc.name, joined)
			}
		})
	}
}

func TestFiniteIndirectAndPhantomSelfReferencesAdmitted(t *testing.T) {
	src := `
Overflow: type = Overflow
Idx[T]: type = struct { raw: u32 }
Option[T]: type = | Some: T | None
Node: type = struct { next: Idx[Node], val: u32 }
Nested: type = struct { inner: Option[Option[u32]] }
SliceNode: type = struct { children: []SliceNode }
SpanNode: type = struct { children: [*]SpanNode }
FnNode: type = struct { step: (FnNode) -> u32 }
`
	if errs := checkSourceForRecursiveTests(t, src); len(errs) != 0 {
		t.Fatalf("valid finite types must pass without errors, got:\n%s", strings.Join(errs, "\n"))
	}
}

func TestPolymorphicRecursionTerminatesWithDiagnostic(t *testing.T) {
	src := `
Wrap[T]: type = struct { inner: T }
grow[T]: (x: T, n: u32): u32 {
  w: Wrap[T] = Wrap { inner: x }
  n == u32(0) ? u32(0) | grow(w, n - u32(1))
}
main: (): i32 {
  _ = grow(u8(1), u32(3))
  0
}
`
	errs := checkSourceForRecursiveTests(t, src)
	joined := strings.Join(errs, "\n")
	if !strings.Contains(joined, "generic instantiation depth limit") {
		t.Fatalf("expected polymorphic recursion depth diagnostic, got:\n%s", joined)
	}
}
