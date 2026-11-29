package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
)

const concurrentProgram = `flag: [1]Atomic[u32]
data: [1]u32

done: (): Bool = atomic_load_acquire(flag[0]) == u32(1)

Handoff: concurrent {
  setup { data[0] = u32(0) }
  thread {
    data[0] = u32(42)
    atomic_store_release(flag[0], u32(1))
  }
  thread {
    seen: u32 = atomic_load_acquire(flag[0])
    seen == u32(1) ? { assert(data[0] == u32(42)) }
  }
  check { done() }
}

main: (): i32 = 0
`

func TestConcurrentDeclarationParses(t *testing.T) {
	tree, err := New().WithSource("handoff_test.oak", concurrentProgram).Parse().Get()
	if err != nil {
		t.Fatal(err)
	}
	var decl *ast.ConcurrentDeclaration
	for _, stmt := range tree.Root.Statements {
		if d, ok := stmt.(*ast.ConcurrentDeclaration); ok {
			decl = d
		}
	}
	if decl == nil || decl.Name.Value != "Handoff" || decl.Setup == nil || len(decl.Threads) != 2 || decl.Check == nil {
		t.Fatalf("parsed %#v", decl)
	}
	if !strings.Contains(decl.String(), "Handoff: concurrent {") {
		t.Fatalf("String() = %s", decl.String())
	}
}

// Each block becomes a function the checker checks like any other: the
// threads as (): (), the check as (): Bool.
func TestConcurrentDeclarationLowersToFunctions(t *testing.T) {
	model, err := New().WithSource("handoff_test.oak", concurrentProgram).SemanticModel().Get()
	if err != nil {
		t.Fatal(err)
	}
	setup, threads, check := ConcurrentFunctions("Handoff", 2)
	want := append([]string{setup, check}, threads...)
	declared := map[string]*ast.FunctionStatement{}
	for _, stmt := range model.Tree.Root.Statements {
		if fn, ok := stmt.(*ast.FunctionStatement); ok && fn.Name != nil {
			declared[fn.Name.Value] = fn
		}
		if _, left := stmt.(*ast.ConcurrentDeclaration); left {
			t.Fatal("a concurrent declaration reached the checked program")
		}
	}
	for _, name := range want {
		if declared[name] == nil {
			t.Fatalf("no function %s among %v", name, keys(declared))
		}
	}
	if ret := declared[check].ReturnType; ret == nil || ret.String() != "Bool" {
		t.Fatalf("the check returns %v, want Bool", ret)
	}
}

func keys(m map[string]*ast.FunctionStatement) []string {
	var out []string
	for k := range m {
		out = append(out, k)
	}
	return out
}

func TestConcurrentDeclarationShape(t *testing.T) {
	for name, tc := range map[string]struct{ src, want string }{
		"one thread":     {"T: concurrent { thread { } }\nmain: (): i32 = 0\n", "at least two threads"},
		"two setups":     {"T: concurrent { setup { } setup { } thread { } thread { } }\nmain: (): i32 = 0\n", "at most one setup clause"},
		"two checks":     {"T: concurrent { thread { } thread { } check { true } check { true } }\nmain: (): i32 = 0\n", "at most one check clause"},
		"unknown clause": {"T: concurrent { thread { } thread { } finally { } }\nmain: (): i32 = 0\n", "clauses are `setup"},
	} {
		t.Run(name, func(t *testing.T) {
			_, err := New().WithSource("shape_test.oak", tc.src).Parse().Get()
			if err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("got %v, want an error containing %q", err, tc.want)
			}
		})
	}
}

// A thread body is checked as its own function: a type error in it is
// reported like one in any function.
func TestConcurrentThreadBodiesAreChecked(t *testing.T) {
	src := strings.Replace(concurrentProgram, "data[0] = u32(42)", "data[0] = true", 1)
	if _, err := New().WithSource("handoff_test.oak", src).SemanticModel().Get(); err == nil {
		t.Fatal("a thread body that stores a Bool into a u32 array checked")
	}
}
