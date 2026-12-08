package compiler

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
)

// A protocol and its theorems are found in the elaborated program
// (library request D105).
//
// ProtocolNamed finds the declaration a reader names as the source does,
// and InvariantTheorems the theorems over its state and data, wherever
// they stand. The program below declares a protocol `Gate` in the root
// and another in the module `m` nested in it, a protocol `Lamp` in a
// package the root imports under an alias, and a protocol `Dial` in a
// package whose step carries a refinement of a third, which keeps the
// names of the whole build. The root states an invariant over each, and
// the module one over its own.
func TestAProtocolAndItsTheoremsAreFoundInTheProgram(t *testing.T) {
	dir := t.TempDir()
	for name, text := range map[string]string{
		"oak.mod": "module example.com/held\noak 0.1.0\n",
		"main.oak": strings.Join([]string{
			"package main",
			"",
			`x := import("example.com/held/p")`,
			`dial := import("example.com/held/d")`,
			"module m {",
			"  pub Gate: protocol = {",
			"    data { n: u8 }",
			"    init { n: u8(0) }",
			"    initial Run",
			"    up: Run -> Run when data.n < u8(3) then { data.n = data.n + u8(1) }",
			"  }",
			"  inner: invariant (s: GateState, d: GateData) { d.n <= u8(3) }",
			"  pub answer: (): i32 = 42",
			"}",
			"Gate: protocol = {",
			"  initial Idle",
			"  go: Idle -> Idle",
			"}",
			"rests: invariant (s: GateState) { s == .Idle }",
			"outer: invariant (s: m.GateState, d: m.GateData) { d.n <= u8(4) }",
			"lit: invariant (s: x.LampState) { s == .Off || s == .On }",
			"turned: invariant (s: DialState, d: DialData) { d.n <= u8(3) }",
			"plain: theorem (d: m.GateData) { d.n <= u8(255) }",
			"main: (): i32 = (m.answer() + x.answer() + dial.answer()) / 3",
			"",
		}, "\n"),
		"p/p.oak": "package p\n\npub Lamp: protocol = {\n  initial Off\n  press: Off -> On\n  press: On -> Off\n}\npub answer: (): i32 = 42\n",
		"a/a.oak": "package a\n\npub Level: type = u8 where value < 4\n",
		"d/d.oak": "package d\n\n{ Level } := import(\"example.com/held/a\")\npub Dial: protocol = {\n  data { n: u8 }\n  init { n: u8(0) }\n  initial Low\n  turn(l: Level): Low -> Low when data.n < u8(3) then { data.n = data.n + u8(1) }\n}\npub answer: (): i32 = 42\n",
	} {
		path := filepath.Join(dir, filepath.FromSlash(name))
		if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	model, err := New().WithPackageDir(dir).Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	tree := model.Tree
	theorems := func(decl *ast.ProtocolDeclaration) string {
		var names []string
		for _, theorem := range InvariantTheorems(tree.Root, decl) {
			names = append(names, theorem.Name.Value)
		}
		return strings.Join(names, " ")
	}
	for _, row := range []struct {
		name, protocol, pkg, theorems string
	}{
		{"Gate", "Gate", "example.com/held", "rests"},
		{"m.Gate", "Gate", "example.com/held/m", "example_dcom_sheld_sm__inner outer"},
		{"example.com/held/m.Gate", "Gate", "example.com/held/m", "example_dcom_sheld_sm__inner outer"},
		{"x.Lamp", "Lamp", "example.com/held/p", "lit"},
		{"example.com/held/p.Lamp", "Lamp", "example.com/held/p", "lit"},
		// A protocol that keeps the names of the whole build is its
		// package's all the same.
		{"dial.Dial", "Dial", "example.com/held/d", "turned"},
	} {
		decl := ProtocolNamed(tree, row.name)
		if decl == nil {
			t.Errorf("%s: not found", row.name)
			continue
		}
		if got := ProtocolName(decl); got != row.protocol || protocolDeclaredIn(tree, decl) != row.pkg {
			t.Errorf("%s: found %s of %s, want %s of %s", row.name, got, protocolDeclaredIn(tree, decl), row.protocol, row.pkg)
		}
		if got := theorems(decl); got != row.theorems {
			t.Errorf("%s: its theorems are %q, want %q", row.name, got, row.theorems)
		}
	}
	// A name the root does not bind names nothing: the package's own name
	// beside an alias, a package the root does not import by that name, a
	// protocol the package does not declare, the root's name for its own
	// in a package.
	for _, name := range []string{"p.Lamp", "d.Dial", "a.Level", "m.Lamp", "x.Gate", "Lamp", "Dial", "example.com/held/q.Gate", "m.x.Lamp"} {
		if decl := ProtocolNamed(tree, name); decl != nil {
			t.Errorf("%s: found %s of %s, want none", name, ProtocolName(decl), protocolDeclaredIn(tree, decl))
		}
	}
	// A theorem the compiler generated for a protocol is none of its
	// invariants, whatever its shape.
	gate := ProtocolNamed(tree, "m.Gate")
	found := InvariantTheorems(tree.Root, gate)
	if len(found) != 2 {
		t.Fatalf("m.Gate has %d theorems", len(found))
	}
	found[1].ProtocolProof = &ast.ProtocolProofOrigin{Invariant: "outer"}
	if got := theorems(gate); got != "example_dcom_sheld_sm__inner" {
		t.Errorf("with a generated theorem among them, the theorems of m.Gate are %q", got)
	}
}
