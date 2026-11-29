package compiler

import (
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/typechecker"
)

func TestPackageCallableDeclarationsAreUnique(t *testing.T) {
	for _, tc := range []struct{ name, declarations string }{
		{"same signature", "weight: (v: u8): u8 = v\nweight: (v: u8): u8 = v + 1"},
		{"different signature", "weight: (v: u8): u8 = v\nweight: (): u8 = u8(3)"},
		{"generic and concrete", "weight[T]: (v: T): T = v\nweight: (v: u8): u8 = v"},
		{"value and function", "weight: u8 = 1\nweight: (): u8 = u8(3)"},
		{"function and value", "weight: (): u8 = u8(3)\nweight: u8 = 1"},
		{"receiver member", "Score: type = Low | High\nfn (s: Score) weight(): u8 = u8(2)\nfn (s: Score) weight(x: u8): u8 = x"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			comp := New().WithSource("namespace.oak", tc.declarations+"\nmain: (): i32 = 0")
			_, err := comp.Check().Get()
			expectCode(t, tc.name, err, typechecker.CodeRedeclared)
			_, err = comp.EmitC().Get()
			expectCode(t, tc.name+" emission", err, typechecker.CodeRedeclared)
		})
	}
}

func TestScalarFreeFunctionAndMethodNames(t *testing.T) {
	const states = "First: type = A | B\nSecond: type = C | D\n"
	declarations := []string{
		"score: (n: u8): u8 = n + 1",
		"fn (s: First) score(): u8 = u8(3)",
		"fn (s: Second) score(scale: u8, bonus: u8): u8 = scale + bonus",
	}
	const main = `
main: (): i32 {
  a: First = .A
  b: Second = .D
  total := score(u8(5)) + a.score() + b.score(u8(2), u8(4))
  i32(total)
}
`
	for i := range declarations {
		// Exercise a bare call before and after each method declaration.
		order := append([]string{}, declarations[i:]...)
		order = append(order, declarations[:i]...)
		source := states + strings.Join(order, "\n") + main
		t.Run(fmt.Sprintf("order %d", i), func(t *testing.T) {
			model, err := New().WithSource("namespace_order.oak", source).Check().Get()
			if err != nil {
				t.Fatal(err)
			}
			for key, arity := range map[string]int{"score": 1, "First::score": 0, "Second::score": 2} {
				scheme, ok := model.TypeChecker.Env().Get(key)
				if !ok {
					t.Fatalf("no declaration for %s", key)
				}
				fn, ok := scheme.Type.(*typechecker.FunctionType)
				if !ok || len(fn.Parameters) != arity {
					t.Fatalf("%s has scheme %v, want arity %d", key, scheme.Type, arity)
				}
			}
			if got := buildAndReturn(t, "callable_namespace", source); got != 15 {
				t.Fatalf("program returned %d, want 15", got)
			}
		})
	}
}

func TestCallableNamesAcrossPackages(t *testing.T) {
	const fromBoth = "package main\nimport(\"example.com/hello/a\")\nimport(\"example.com/hello/b\")\nmain: (): i32 = a.score() + b.score()\n"
	root := writeModule(t, map[string]string{
		"oak.mod":  helloManifest,
		"a/a.oak":  "package a\npub score: (): i32 = 7",
		"b/b.oak":  "package b\npub score: (): i32 = 9",
		"main.oak": fromBoth,
	})
	if got, abnormal := buildPackageAndRun(t, New().WithPackageDir(root)); abnormal || got != 16 {
		t.Fatalf("independent package declarations returned %d abnormal %v", got, abnormal)
	}
	duplicate := writeModule(t, map[string]string{
		"oak.mod":  helloManifest,
		"a/a.oak":  "package a\npub score: (): i32 = 7",
		"a/b.oak":  "package a\npub score: (): i32 = 9",
		"main.oak": "package main\nimport(\"example.com/hello/a\")\nmain: (): i32 = a.score()",
	})
	_, err := New().WithPackageDir(duplicate).Check().Get()
	if err == nil || !strings.Contains(err.Error(), "already declared") {
		t.Fatalf("got %v, want ambiguous source declaration rejected", err)
	}
}
