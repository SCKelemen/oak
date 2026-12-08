package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/typechecker"
)

// The consumer of a declared law (docs/spec/10-syntax.md section 14a; the
// ml pilot's F3 and RFC 0004): inside `order bounded { }` a reduce.reduce
// over a combine declaring laws { associative } is lowered to reduce.chain
// — the left fold from the first element, no stack of partials — by
// Oak.Reduce.tree_eq_chainFold. An explicit reduce.tree keeps its name,
// law or no law: the grouping named is the grouping computed.
const lawfulTreeProgram = `package main

r := import("reduce")

Sum: type = struct { v: u32 }

operator(+) add: (a: Sum, b: Sum): Sum laws { associative } = Sum { v: a.v + b.v }

main: (): i32 = {
  xs: [5]Sum = [Sum { v: 1 }, Sum { v: 2 }, Sum { v: 3 }, Sum { v: 4 }, Sum { v: 5 }]
  empty: [0]Sum = []
  t: Sum = r.tree(view(&xs), Sum { v: 0 }, add)
  e: Sum = r.tree(view(&empty), Sum { v: 7 }, add)
  b: Sum = Sum { v: 0 }
  order bounded {
    b = r.reduce(view(&xs), Sum { v: 0 }, add)
  }
  t.v == 15 && e.v == 7 && b.v == 15 ? 42 | 1
}
`

func TestE2ETreeKeepsItsNameBoundedRegroups(t *testing.T) {
	root := writeModule(t, map[string]string{"oak.mod": helloManifest, "main.oak": lawfulTreeProgram})
	code, abnormal := buildPackageAndRun(t, New().WithPackageDir(root))
	if abnormal || code != 42 {
		t.Fatalf("exit=(%d,%v)", code, abnormal)
	}
	emitted, err := New().WithPackageDir(root).EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(emitted, "oak_reduce__tree_Sum(") || !strings.Contains(emitted, "oak_reduce__chain_Sum(") {
		t.Fatalf("an explicit tree stays a tree; the bounded reduce lowers to chain:\n%s", emitted)
	}
	model, err := New().WithPackageDir(root).SemanticModel().Get()
	if err != nil {
		t.Fatal(err)
	}
	lowerings := model.TypeChecker.LawLowerings()
	if len(lowerings) != 1 || lowerings[0].Function != "add" || lowerings[0].From != "reduce__reduce" || lowerings[0].To != "reduce__chain" {
		t.Fatalf("lowerings = %+v", lowerings)
	}

	// Without the law, the bounded block is refused, and the trees stand.
	unlawful := strings.Replace(lawfulTreeProgram, " laws { associative }", "", 1)
	root = writeModule(t, map[string]string{"oak.mod": helloManifest, "main.oak": unlawful})
	if _, err := New().WithPackageDir(root).EmitC().Get(); err == nil || !strings.Contains(err.Error(), "regroups only a combine declaring laws { associative }") {
		t.Fatalf("bounded without the law must be refused: %v", err)
	}
}

// A float law is a permission, not a fact `oak prove` can decide, so an
// `order bounded` block may not consume it: the reduction keeps the exact
// tree named (docs/spec/10-syntax.md section 14a). Declaring floating-point
// addition associative therefore no longer regroups 2^24 + 1 + 1 + 1 into
// the chain's 2^24; the tree's 2^24 + 2 stands, and the build records the
// unproved law.
func TestE2EUnprovedLawKeepsTheExactTree(t *testing.T) {
	program := `package main

r := import("reduce")

fadd: (a: f32, b: f32): f32 laws { associative } = a + b
plus: (a: f32, b: f32): f32 = a + b

main: (): i32 = {
  fs: [4]f32 = [16777216.0, 1.0, 1.0, 1.0]
  zero: f32 = 0.0
  regrouped: f32 = 0.0
  order bounded {
    regrouped = r.reduce(view(&fs), zero, fadd)
  }
  named: f32 = r.tree(view(&fs), zero, fadd)
  plain: f32 = r.tree(view(&fs), zero, plus)
  regrouped == 16777218.0 && named == 16777218.0 && plain == 16777218.0 ? 42 | 1
}
`
	root := writeModule(t, map[string]string{"oak.mod": helloManifest, "main.oak": program})
	code, abnormal := buildPackageAndRun(t, New().WithPackageDir(root))
	if abnormal || code != 42 {
		t.Fatalf("exit=(%d,%v)", code, abnormal)
	}
}

// F4: a fixed-width subtraction is not associative. `oak prove` refutes the
// declared law, and the compiler must not let it regroup: the ordinary
// build keeps the exact tree and records the refusal; strict and verified
// profiles fail closed. A valid law is decided and still licenses the
// intended rewrite (docs/spec/10-syntax.md section 14a).
const refutedLawProgram = `package main

r := import("reduce")

minus: (a: u32, b: u32): u32 laws { associative, commutative, identity(u32(0)) } = a - b
exact: (xs: []u32): u32 = r.tree(xs, u32(0), minus)
regrouped: (xs: []u32): u32 = {
  out: u32 = 0
  order bounded {
    out = r.reduce(xs, u32(0), minus)
  }
  out
}
main: (): i32 = {
  xs: [4]u32 = [4]u32{ 100, 10, 5, 1 }
  exact(view(&xs)) == regrouped(view(&xs)) ? 0 | 9
}
`

func TestE2ERefutedLawDoesNotRegroup(t *testing.T) {
	root := writeModule(t, map[string]string{"oak.mod": helloManifest, "main.oak": refutedLawProgram})
	code, abnormal := buildPackageAndRun(t, New().WithPackageDir(root))
	if abnormal || code != 0 {
		t.Fatalf("the exact tree must be kept: exit=(%d,%v)", code, abnormal)
	}
	model, err := New().WithPackageDir(root).SemanticModel().Get()
	if err != nil {
		t.Fatal(err)
	}
	lowerings := model.TypeChecker.LawLowerings()
	if len(lowerings) != 1 || lowerings[0].To != "reduce__tree" {
		t.Fatalf("a refuted law must leave the exact tree: %+v", lowerings)
	}
	found := false
	for _, d := range model.Diagnostics {
		if d != nil && d.Code == typechecker.CodeLawNotEstablished {
			found = true
			if !strings.Contains(d.Message, "refuted") {
				t.Fatalf("diagnostic does not say the law is refuted: %s", d.Message)
			}
		}
	}
	if !found {
		t.Fatal("the ordinary build did not record the law refusal")
	}
	if _, err := New().WithPackageDir(root).WithProfile("strict").EmitC().Get(); err == nil ||
		!strings.Contains(err.Error(), "refuted") {
		t.Fatalf("the strict profile must fail closed on a refuted law: %v", err)
	}
	if _, err := New().WithPackageDir(root).WithVerifiedProfile().EmitC().Get(); err == nil ||
		!strings.Contains(err.Error(), "refuted") {
		t.Fatalf("the verified profile must fail closed on a refuted law: %v", err)
	}
}

const provedLawProgram = `package main

r := import("reduce")

plus: (a: u32, b: u32): u32 laws { associative } = a + b
exact: (xs: []u32): u32 = r.tree(xs, u32(0), plus)
regrouped: (xs: []u32): u32 = {
  out: u32 = 0
  order bounded {
    out = r.reduce(xs, u32(0), plus)
  }
  out
}
main: (): i32 = {
  xs: [4]u32 = [4]u32{ 100, 10, 5, 1 }
  exact(view(&xs)) == regrouped(view(&xs)) ? 0 | 9
}
`

func TestE2EProvedLawEnablesTheRewrite(t *testing.T) {
	root := writeModule(t, map[string]string{"oak.mod": helloManifest, "main.oak": provedLawProgram})
	code, abnormal := buildPackageAndRun(t, New().WithPackageDir(root))
	if abnormal || code != 0 {
		t.Fatalf("exit=(%d,%v)", code, abnormal)
	}
	emitted, err := New().WithPackageDir(root).EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(emitted, "oak_reduce__chain_u32(") {
		t.Fatalf("a proved law must enable the bounded chain:\n%s", emitted)
	}
}

// An unproved law (a float law, which has no decidable equality) is not
// consumed in an ordinary build and fails closed under strict/verified.
func TestE2EUnprovedLawProfiles(t *testing.T) {
	program := strings.Replace(provedLawProgram, "plus: (a: u32, b: u32): u32", "plus: (a: f32, b: f32): f32", 1)
	program = strings.Replace(program, "xs: [4]u32 = [4]u32{ 100, 10, 5, 1 }", "xs: [4]f32 = [4]f32{ f32(1.0), f32(2.0), f32(3.0), f32(4.0) }", 1)
	program = strings.Replace(program, "r.tree(xs, u32(0), plus)", "r.tree(xs, f32(0.0), plus)", 1)
	program = strings.Replace(program, "out: u32 = 0", "out: f32 = 0.0", 1)
	program = strings.Replace(program, "r.reduce(xs, u32(0), plus)", "r.reduce(xs, f32(0.0), plus)", 1)
	program = strings.Replace(program, "exact: (xs: []u32): u32", "exact: (xs: []f32): f32", 1)
	program = strings.Replace(program, "regrouped: (xs: []u32): u32", "regrouped: (xs: []f32): f32", 1)
	root := writeModule(t, map[string]string{"oak.mod": helloManifest, "main.oak": program})
	if _, err := New().WithPackageDir(root).EmitC().Get(); err != nil {
		t.Fatalf("ordinary build must conservatively keep the tree: %v", err)
	}
	model, err := New().WithPackageDir(root).SemanticModel().Get()
	if err != nil {
		t.Fatal(err)
	}
	lowerings := model.TypeChecker.LawLowerings()
	if len(lowerings) != 1 || lowerings[0].To != "reduce__tree" {
		t.Fatalf("an unproved law must leave the exact tree: %+v", lowerings)
	}
	if _, err := New().WithPackageDir(root).WithProfile("strict").EmitC().Get(); err == nil ||
		!strings.Contains(err.Error(), "not established") {
		t.Fatalf("the strict profile must fail closed on an unproved law: %v", err)
	}
	if _, err := New().WithPackageDir(root).WithVerifiedProfile().EmitC().Get(); err == nil ||
		!strings.Contains(err.Error(), "not established") {
		t.Fatalf("the verified profile must fail closed on an unproved law: %v", err)
	}
}
