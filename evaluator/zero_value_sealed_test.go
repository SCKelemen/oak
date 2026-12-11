package evaluator_test

import (
	"os"
	"path/filepath"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/token"
)

// A sealed import gives the importing package a fresh type for each type
// member of its signature, `h.Key` (docs/spec/83-modules.md section 6.3).
// The type has no declaration: a compiled lane writes it as another name
// of the record or the sum it seals, so storage of it declared without a
// value is that type's zeroed storage. The interpreter makes a zero value
// from a declaration and was told none. Both provers left a theorem about
// such storage open, with the sentence of storage declared above its type,
// where the built program gives its value and the same program through an
// import without a signature is decided. The interpreter now asks the
// checker which type the fresh type seals
// (docs/spec/125-verification.md section 4.4).

// sealedRecord seals a record. The function `marked` hands the importing
// package a value that is not the zero, so that a read of zero is a read.
const sealedRecord = `module fnv {
  pub Key: type = struct { v: u64, n: u8 }
  pub hash: (k: Key): u64 = k.v + u64(k.n)
  pub marked: (): Key = Key { v: 3, n: 4 }
}

module user {
  h: { Key: type, hash: (Key) -> u64, marked: () -> Key } = import("main/fnv")
  held: h.Key
  row: [2]h.Key
  pub of_global: (): u32 = u32(u8_trunc_u64(h.hash(held)))
  pub of_element: (): u32 = u32(u8_trunc_u64(h.hash(row[1])))
  pub of_local: (): u32 {
    x: h.Key
    u32(u8_trunc_u64(h.hash(x)))
  }
  pub of_written: (): u32 {
    x: h.Key = h.marked()
    u32(u8_trunc_u64(h.hash(x)))
  }
}

of_global: (): u32 = user.of_global()
of_element: (): u32 = user.of_element()
of_local: (): u32 = user.of_local()
of_written: (): u32 = user.of_written()
main: (): i32 = 0
`

// sealedSum seals a sum, whose zero is its first variant.
const sealedSum = `module tags {
  pub Tag: type =
    | Empty
    | Full: u64
  pub rank: (t: Tag): u64 = t ? | .Empty => u64(0) | .Full(v) => v + u64(1)
  pub marked: (): Tag = .Full(u64(6))
}

module user {
  h: { Tag: type, rank: (Tag) -> u64, marked: () -> Tag } = import("main/tags")
  held: h.Tag
  row: [2]h.Tag
  pub of_global: (): u32 = u32(u8_trunc_u64(h.rank(held)))
  pub of_element: (): u32 = u32(u8_trunc_u64(h.rank(row[1])))
  pub of_local: (): u32 {
    x: h.Tag
    u32(u8_trunc_u64(h.rank(x)))
  }
  pub of_written: (): u32 {
    x: h.Tag = h.marked()
    u32(u8_trunc_u64(h.rank(x)))
  }
}

of_global: (): u32 = user.of_global()
of_element: (): u32 = user.of_element()
of_local: (): u32 = user.of_local()
of_written: (): u32 = user.of_written()
main: (): i32 = 0
`

// sealedStorageModel checks source as `oak prove` and a session check a
// file given by itself: the front end without the restrictions of the
// compiled lanes, through the package loader, since the nested modules of
// the file are packages (docs/spec/83-modules.md section 3).
func sealedStorageModel(t *testing.T, source string) *compiler.SemanticModel {
	t.Helper()
	path := filepath.Join(t.TempDir(), "main.oak")
	if err := os.WriteFile(path, []byte(source), 0o644); err != nil {
		t.Fatal(err)
	}
	model, err := compiler.New().WithFile(path, source).Check().Get()
	if err != nil {
		t.Fatalf("check: %v\n%s", err, source)
	}
	return model
}

// sealedStorageLoad evaluates the checked program: whole, as a session
// does, or its statements one at a time in the file's order, as the
// provers' load does, after binding the types first when asked.
func sealedStorageLoad(t *testing.T, source string, whole, bind bool) *object.Environment {
	t.Helper()
	model := sealedStorageModel(t, source)
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	if whole {
		if failed, isErr := evaluator.Eval(model.Tree.Root, env).(*object.Error); isErr {
			t.Fatalf("load: %s\n%s", failed.Message, source)
		}
		return env
	}
	if bind {
		evaluator.BindTypes(model.Tree.Root, env)
	}
	for _, statement := range model.Tree.Root.Statements {
		if failed, isErr := evaluator.Eval(statement, env).(*object.Error); isErr {
			t.Fatalf("load: %s", failed.Message)
		}
	}
	return env
}

// Storage of a sealed import's type declared without a value reads as the
// zero of the type the import seals: as a global, as an element and as a
// local, where the sealed type is a record and where it is a sum, in a
// program evaluated whole and in a load in the file's order. The package's
// own function is handed the value through the sealed boundary, which the
// interpreter crosses as an identity, and gives what it gives for its own
// zero; a value the package made gives 7.
func TestStorageOfASealedImportsTypeIsTheZeroOfTheTypeItSeals(t *testing.T) {
	for _, program := range []struct{ name, source string }{
		{"a sealed record", sealedRecord},
		{"a sealed sum", sealedSum},
	} {
		for _, road := range []struct {
			name        string
			whole, bind bool
		}{
			{"evaluated whole", true, false},
			{"in the file's order", false, false},
			{"with the types bound first", false, true},
		} {
			t.Run(program.name+", "+road.name, func(t *testing.T) {
				env := sealedStorageLoad(t, program.source, road.whole, road.bind)
				for call, want := range map[string]int64{"of_global": 0, "of_element": 0, "of_local": 0, "of_written": 7} {
					got := zeroStorageCall(env, call)
					if number, isInt := got.(*object.Integer); !isInt || number.Value != want {
						t.Errorf("%s() is %v, want %d", call, got.Inspect(), want)
					}
				}
			})
		}
	}
}

// The checker of a program with a sealed import says which type the fresh
// type seals, and for no other name. This is the answer the interpreter
// asks for: the one fresh type of the program, by the names the elaborated
// program has.
func TestTheCheckerSaysWhichTypeASealedImportSeals(t *testing.T) {
	model := sealedStorageModel(t, sealedRecord)
	if model.Tree.Modules == nil || len(model.Tree.Modules.Abstract) != 1 {
		t.Fatalf("the program has one sealed type member, and the loader recorded %v", model.Tree.Modules)
	}
	for fresh, underlying := range model.Tree.Modules.Abstract {
		if got, sealed := model.TypeChecker.SealedTypeUnderlying(fresh); !sealed || got != underlying {
			t.Errorf("%s seals %q (%v), want %s", fresh, got, sealed, underlying)
		}
		if got, sealed := model.TypeChecker.SealedTypeUnderlying(underlying); sealed {
			t.Errorf("the sealed type %s is itself said to seal %q", underlying, got)
		}
	}
	if got, sealed := model.TypeChecker.SealedTypeUnderlying("u64"); sealed {
		t.Errorf("u64 is said to seal %q", got)
	}
}

// sealingChecker answers what object.Environment.SetCheckedTypes requires,
// and which type a fresh type seals.
type sealingChecker struct{ sealed map[string]string }

func (sealingChecker) ArithmeticType(token.Token) (string, bool) { return "", false }

func (sealingChecker) VariantResolution(*ast.VariantExpression) (string, bool) { return "", false }

func (c sealingChecker) SealedTypeUnderlying(fresh string) (string, bool) {
	underlying, sealed := c.sealed[fresh]
	return underlying, sealed
}

// The maker of a zero value asks, and makes up nothing. The program below
// declares storage at a name no declaration has. With no checker to ask,
// and with a checker that does not know the name, the storage has no
// value: the global is a name that holds the error and the local stops
// the evaluation, as for any type the environment has not been told. With
// a checker that says the name seals the record, both hold the record's
// zero. And where the type it seals has not been declared, the error
// names that type.
func TestTheZeroOfASealedTypeIsMadeFromTheCheckersAnswer(t *testing.T) {
	const source = `package main
Key: type = struct { v: u64, n: u8 }
held: Fresh
local: (): u32 {
  x: Fresh
  u32(x.n) + u32(u8_trunc_u64(x.v))
}
reads: (): u32 = u32(held.n) + u32(u8_trunc_u64(held.v))
`
	load := func(t *testing.T, checker *sealingChecker) *object.Environment {
		t.Helper()
		p := parser.New(scanner.New(source))
		program := p.ParseProgram()
		if errs := p.Errors(); len(errs) != 0 {
			t.Fatalf("parser errors: %v\n%s", errs, source)
		}
		env := object.NewEnvironment()
		if checker != nil {
			env.SetCheckedTypes(*checker)
		}
		if failed, isErr := evaluator.Eval(program, env).(*object.Error); isErr {
			t.Fatalf("load: %s\n%s", failed.Message, source)
		}
		return env
	}
	for _, c := range []struct {
		name    string
		checker *sealingChecker
		// missing is the type the error names, and empty where the
		// storage has its zero value.
		missing string
	}{
		{"no checker", nil, "Fresh"},
		{"a checker that does not know the name", &sealingChecker{sealed: map[string]string{"Other": "Key"}}, "Fresh"},
		{"a checker that says it seals the record", &sealingChecker{sealed: map[string]string{"Fresh": "Key"}}, ""},
		{"a checker that says it seals a type that is not declared", &sealingChecker{sealed: map[string]string{"Fresh": "Lost"}}, "Lost"},
	} {
		t.Run(c.name, func(t *testing.T) {
			env := load(t, c.checker)
			for _, call := range []string{"local", "reads"} {
				got := zeroStorageCall(env, call)
				if c.missing == "" {
					if number, isInt := got.(*object.Integer); !isInt || number.Value != 0 {
						t.Errorf("%s() is %v, want 0", call, got.Inspect())
					}
					continue
				}
				want := aboveItsType("Fresh", c.missing)
				if failed, isErr := got.(*object.Error); !isErr || failed.Message != want {
					t.Errorf("%s() is %v, want the error:\n%s", call, got.Inspect(), want)
				}
			}
			if c.missing != "" {
				return
			}
			if got, want := zeroStorageShape(zeroStorageRead(env, "held")), "record{n: *object.Integer(0), v: *object.Integer(0)}"; got != want {
				t.Errorf("the global reads as %s, want %s", got, want)
			}
		})
	}
}
