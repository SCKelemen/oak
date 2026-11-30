package prove

import (
	"os"
	"path/filepath"
	"slices"
	"testing"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// A theorem that evaluates a function returning an instance of a generic
// sum type. The checker resolves each constructor to an instantiation and
// names it by a symbol (`Option_u32`); the interpreter holds the
// declaration (`Option`), which the checker names beside the symbol
// (TypeChecker.VariantNames, docs/spec/30-adts-patterns.md section 1a).
// Handed the symbol alone the interpreter had no such type, and every
// theorem here was left open with `unknown ADT type: Option_u32`, as were
// five laws of the standard library under spec/oak (stdlib_sort,
// stdlib_varint, stdlib_encoding).
//
// The instances are the prelude's Option and Result, the latter over an
// error type the package declares, and a template of the package's own at
// two argument types, each matched in the theorem body. ParseError has a
// variant named like one of the prelude's CollectionError, so the
// constructors here are told apart by the checker's resolution and never
// by their names. The last theorem builds one instantiation three ways:
// the resolved shorthand, the qualified form, and the Result a checked
// conversion returns, which the interpreter constructs itself.
const genericInstanceLaws = `
import(std)

ParseError: type = Empty | TooLong

Pair[T]: type = Both: T | Neither

find: (x: u8): Option[u32] = x < u8(128) ? .Some(u32(x)) | .None

parse: (x: u8): Result[u32, ParseError] = x == u8(0) ? .Err(.Empty) | .Ok(u32(x))

narrow: (x: u8): Pair[u8] = x == u8(0) ? .Neither | .Both(x)

wide: (x: u8): Pair[u32] = x == u8(0) ? .Neither | .Both(u32(x))

half: (x: u8): Result[u32, ParseError] {
  value: u32 = try parse(x)
  .Ok(value / u32(2))
}

qualified: (x: u8): Option[u32] = Option.Some(u32(x))

converted: (x: u8): Result[u8, Overflow] = u8_checked_u32(u32(x))

literal: (x: u8): Result[u8, Overflow] = .Ok(x)

option_matches: theorem (x: u8) {
  find(x) ? | .Some(at) => at == u32(x) && x < u8(128) | .None => x >= u8(128)
}

result_matches: theorem (x: u8) {
  parse(x) ? | .Ok(value) => value == u32(x) && x != u8(0) | .Err(reason) => reason == .Empty && x == u8(0)
}

pair_matches: theorem (x: u8) {
  small: Bool = narrow(x) ? | .Both(value) => value == x | .Neither => x == u8(0)
  large: Bool = wide(x) ? | .Both(value) => value == u32(x) | .Neither => x == u8(0)
  small && large
}

try_matches: theorem (x: u8) {
  half(x) ? | .Ok(value) => value == u32(x) / u32(2) && x != u8(0) | .Err(reason) => x == u8(0)
}

built_alike: theorem (x: u8) {
  a: Bool = qualified(x) ? | .Some(at) => at == u32(x) | .None => false
  b: Bool = converted(x) ? | .Ok(value) => value == x | .Err(reason) => false
  c: Bool = literal(x) ? | .Ok(value) => value == x | .Err(reason) => false
  a && b && c
}

main: (): i32 = 0
`

// Instantiations whose symbols cannot be read back as text
// (docs/spec/20-types.md section 11.2). Label[A, B] and Label_A[B] share the
// spelling `Label_A_B`, so one of them has an allocated symbol. The package
// declares a Wrap_u8 of its own, so Wrap[u8] has an allocated symbol too
// (TestProveGenericVariantDeclaration has that shape by itself), and
// Wrap[Wrap[u8]] nests that symbol in its own.
const sharedSpellingLaws = `
A: type = First | Last
B: type = Early | Late

Label[P, Q]: type = Small: u8 | None
Label_A[T]: type = Large: u16 | Missing

Wrap[T]: type = Item: T | Empty
Wrap_u8: type = Local | Other

one: (x: u8): Label[A, B] = x == u8(0) ? .None | .Small(x)
two: (x: u8): Label_A[B] = x == u8(0) ? .Missing | .Large(u16(x))

sum: (x: u8): Wrap[u8] = x == u8(0) ? .Empty | .Item(x)

inner: (x: u8): Wrap[Wrap[u8]] = x == u8(0) ? .Empty | .Item(sum(x))

shared_spelling: theorem (x: u8) {
  a: Bool = one(x) ? | .Small(n) => n == x | .None => x == u8(0)
  b: Bool = two(x) ? | .Large(n) => n == u16(x) | .Missing => x == u8(0)
  a && b
}

nested_instance: theorem (x: u8) {
  inner(x) ? | .Item(w) => (w ? | .Item(n) => n == x | .Empty => false) | .Empty => x == u8(0)
}

main: (): i32 = 0
`

// Instances that cross a package boundary, as the standard-library laws
// under spec/oak have them: sort_search returns the prelude's Option[u32]
// from inside the sort package, and varint_encode a Result over the varint
// package's own error type, whose name in the checker's symbol is the
// package-qualified one.
const importedInstanceLaws = `package main
import("sort")
import("varint")

search_finds: theorem (a: u8) {
  items: [2]u8 = [2]u8{ a, a }
  found: Option[u32] = sort.sort_search[u8](view(&items), a)
  found ? | .Some(at) => items[at] == a | .None => false
}

encode_fits: theorem (x: u8) {
  buf: [10]u8
  written: Result[u32, varint.VarintError] = varint.varint_encode(span(&buf), u32(0), u64(x))
  written ? | .Ok(count) => count == varint.varint_size(u64(x)) | .Err(reason) => false
}

encode_refuses: theorem (x: u8) {
  buf: [1]u8
  written: Result[u32, varint.VarintError] = varint.varint_encode(span(&buf), u32(1), u64(x))
  written ? | .Ok(count) => false | .Err(reason) => true
}

main: (): i32 = 0
`

// allDecided requires every row of the model to be decided, and each named
// theorem to be decided on its whole domain of 256 cases.
func allDecided(t *testing.T, model *compiler.SemanticModel, names ...string) {
	t.Helper()
	results, err := Theorems(model, 0)
	if err != nil {
		t.Fatalf("prove: %v", err)
	}
	rows := map[string]Result{}
	for _, r := range results {
		rows[r.Name] = r
	}
	for _, name := range names {
		r, found := rows[name]
		if !found {
			t.Errorf("%s: no row", name)
		} else if r.Status != Decided || r.Detail != "all 256 cases" {
			t.Errorf("%s: %s (%s), want decided on all 256 cases", name, r.Status, r.Detail)
		}
		delete(rows, name)
	}
	for _, r := range results {
		if _, other := rows[r.Name]; other && r.Status != Decided {
			t.Errorf("%s: %s (%s), want decided", r.Name, r.Status, r.Detail)
		}
	}
}

// valuesOf evaluates calls in the prover's environment for the model and
// compares what each value prints as: pairs of a call and its text.
func valuesOf(t *testing.T, model *compiler.SemanticModel, want ...[2]string) {
	t.Helper()
	env, err := proofEnvironment(model)
	if err != nil {
		t.Fatal(err)
	}
	for _, pair := range want {
		got := "no value"
		if value := evaluator.Eval(parser.New(layout.New(scanner.New(pair[0]))).ParseProgram(), env); value != nil {
			got = value.Inspect()
		}
		if got != pair[1] {
			t.Errorf("%s = %s, want %s", pair[0], got, pair[1])
		}
	}
}

func TestGenericSumInstancesAreDecided(t *testing.T) {
	model := check(t, genericInstanceLaws)
	allDecided(t, model, "option_matches", "result_matches", "pair_matches", "try_matches", "built_alike")
	// Each value is one of its declaration's, whichever instantiation the
	// checker resolved its constructor to and however it was built.
	valuesOf(t, model,
		[2]string{"find(u8(7))", "Option.Some(7)"},
		[2]string{"qualified(u8(7))", "Option.Some(7)"},
		[2]string{"find(u8(200))", "Option.None"},
		[2]string{"parse(u8(0))", "Result.Err(ParseError.Empty)"},
		[2]string{"parse(u8(9))", "Result.Ok(9)"},
		[2]string{"half(u8(9))", "Result.Ok(4)"},
		[2]string{"converted(u8(9))", "Result.Ok(9)"},
		[2]string{"literal(u8(9))", "Result.Ok(9)"},
		[2]string{"narrow(u8(3))", "Pair.Both(3)"},
		[2]string{"wide(u8(3))", "Pair.Both(3)"},
	)
}

func TestInstantiationsThatShareASpellingAreDecided(t *testing.T) {
	model := check(t, sharedSpellingLaws)
	allDecided(t, model, "shared_spelling", "nested_instance")
	valuesOf(t, model,
		[2]string{"one(u8(4))", "Label.Small(4)"},
		[2]string{"two(u8(6))", "Label_A.Large(6)"},
		[2]string{"inner(u8(5))", "Wrap.Item(Wrap.Item(5))"},
	)
	// The fixture is what it says: the two tuples that share a spelling
	// have a symbol each, and Wrap[u8] did not take the name the package
	// declared.
	symbol := func(template string, arguments ...string) string {
		for _, inst := range model.TypeChecker.ADTInstantiations() {
			if inst.ADT == template && slices.Equal(inst.Args, arguments) {
				return inst.MangledName()
			}
		}
		t.Errorf("the checker recorded no instantiation of %s at %v", template, arguments)
		return ""
	}
	if first, second := symbol("Label", "A", "B"), symbol("Label_A", "B"); first == second {
		t.Errorf("Label[A, B] and Label_A[B] share the symbol %q", first)
	}
	if wrapped := symbol("Wrap", "u8"); wrapped == "Wrap_u8" {
		t.Errorf("Wrap[u8] took the name of the declared type Wrap_u8")
	}
}

func TestImportedGenericInstancesAreDecided(t *testing.T) {
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "main.oak"), []byte(importedInstanceLaws), 0o644); err != nil {
		t.Fatal(err)
	}
	model, err := compiler.New().WithSyntaxRewrite(Obligations).WithPackageDir(dir).Check().Get()
	if err != nil {
		t.Fatalf("check failed: %v", err)
	}
	// Each body calls a function with a loop (sort_search, varint_encode),
	// so the bit level is tried first (loopHeavy), and it takes the
	// instances (compiler.ProofSpecializations). The interpreter's
	// enumeration, the rung this fixture is for, decides each theorem on
	// its whole domain as well.
	allDecided(t, model)
	for _, name := range []string{"search_finds", "encode_fits", "encode_refuses"} {
		if r, ran := GoEnumeration(model, name, 0); !ran || r.Status != Decided || r.Detail != "all 256 cases" {
			t.Errorf("%s: enumerated %s (%s), want decided on all 256 cases", name, r.Status, r.Detail)
		}
	}
}
