package compiler

import (
	"strings"
	"testing"
)

// Typechecker F7: a recursive value type through a generic ADT used to overflow
// the Go stack inside specializeCapturingLiterals (compiler/closures.go) before
// type checking ran, and other infinite-size cycles passed `oak vet` only to
// fail in C. Both must now fail cleanly with an Oak diagnostic.
func TestRecursiveValueTypesFailClosedWithoutCrash(t *testing.T) {
	src := `
Option[T]: type = | Some: T | None
Chain: type = struct { next: Option[Chain], n: u8 }
main: (): i32 {
  c: Chain
  0
}
`
	_, err := New().WithSource("chain.oak", src).Check().Get()
	if err == nil {
		t.Fatal("expected recursive value type Chain to be rejected")
	}
	if !strings.Contains(err.Error(), "recursive value type") {
		t.Fatalf("unexpected error for recursive value type: %v", err)
	}
}

// Typechecker F6: polymorphic recursion must terminate promptly with a
// diagnostic rather than allocating unbounded specializations.
func TestPolymorphicRecursionFailsClosedPromptly(t *testing.T) {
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
	_, err := New().WithSource("poly_rec.oak", src).Check().Get()
	if err == nil {
		t.Fatal("expected polymorphic recursion to be rejected")
	}
	if !strings.Contains(err.Error(), "generic instantiation depth limit") {
		t.Fatalf("unexpected error for polymorphic recursion: %v", err)
	}
}
