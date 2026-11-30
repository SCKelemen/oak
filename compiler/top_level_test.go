package compiler

import (
	"errors"
	"fmt"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
)

// A source file holds its package clause, its imports and declarations
// (docs/spec/83-modules.md section 2). The review's program called a
// function at the top level of a file: `oak vet` passed it and `oak run`
// printed nothing, because no backend emits a statement that stands outside
// every function (v1 review, syntax-frontend F6). The statement is a syntax
// error where it stands, on every route source takes to the parser and at
// every stage.

// topLevelRejection returns the diagnostics of err when err is a rejection
// of the syntax phase that consists of top-level statements, and nil
// otherwise.
func topLevelRejection(err error) []*diagnostic.Diagnostic {
	var rejected *DiagnosticError
	if !errors.As(err, &rejected) || rejected.Phase != syntaxPhase {
		return nil
	}
	for _, d := range rejected.Diagnostics {
		if d.Code != parser.CodeTopLevelStatement || d.Category != diagnostic.CategoryParser || d.Validate() != nil {
			return nil
		}
	}
	return rejected.Diagnostics
}

func TestTopLevelStatementIsRejectedOnEveryRoute(t *testing.T) {
	type place struct {
		line, column int
		form         string
	}
	for _, tc := range []struct {
		name, text string
		wants      []place
	}{
		{"the review's call", "import(\"host\")\nhost.host_write_all(host.host_stdout(), text_literal(\"top\\n\"))\nmain: (): i32 = 0\n", []place{{2, 1, "a call"}}},
		{"the review's expressions", "1 + 2\n\"hello\"\nmain: (): i32 = 0\n", []place{{1, 1, "an expression"}, {2, 1, "an expression"}}},
		{"assignment", "counter: i32 = 0\ncounter = 1\nmain: (): i32 = counter\n", []place{{2, 1, "an assignment"}}},
		{"index assignment", "cells: [4]u8\ncells[0] = u8(1)\nmain: (): i32 = 0\n", []place{{2, 1, "an assignment"}}},
		{"loop", "i: i32 = 0\nwhile i < 3 {\n  i = i + 1\n}\nmain: (): i32 = i\n", []place{{2, 1, "a loop"}}},
		{"block", "main: (): i32 = 0\n{\n  y: i32 = 1\n}\n", []place{{2, 1, "a block"}}},
		{"unsafe block", "buf: [16]u8\nunsafe {\n  a: [*]u8 = span(&buf)\n  b: [*]u8 = span(&buf)\n}\nmain: (): i32 = 0\n", []place{{2, 1, "an unsafe block"}}},
		{"discard", "f: (): i32 = 1\n_ = f()\nmain: (): i32 = 0\n", []place{{2, 1, "a discard"}}},
		{"runtime assertion", "main: (): i32 = 0\nassert(main() == 0)\n", []place{{2, 1, "a call"}}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			for _, route := range syntaxRoutes(t, tc.text) {
				for stage, err := range map[string]error{
					"Parse": route.comp.Parse().Err(),
					"Check": route.comp.Check().Err(),
					"EmitC": route.comp.EmitC().Err(),
				} {
					where := route.name + "/" + stage
					diagnostics := topLevelRejection(err)
					if len(diagnostics) != len(tc.wants) {
						t.Errorf("%s: want %d %s of the syntax phase, got %v", where, len(tc.wants), parser.CodeTopLevelStatement, err)
						continue
					}
					for i, want := range tc.wants {
						d := diagnostics[i]
						if d.File != route.file || d.Range.Start.Line+1 != want.line || d.Range.Start.Character+1 != want.column {
							t.Errorf("%s: diagnostic %d is at %s:%d:%d, want %s:%d:%d", where, i, d.File, d.Range.Start.Line+1, d.Range.Start.Character+1, route.file, want.line, want.column)
						}
						if !strings.HasPrefix(d.Message, want.form+" cannot stand at the top level of a file") {
							t.Errorf("%s: diagnostic %d does not name %s: %s", where, i, want.form, d.Message)
						}
						if rendered := fmt.Sprintf("error[%s]: %s:%d:%d: ", parser.CodeTopLevelStatement, route.file, want.line, want.column); !strings.Contains(err.Error(), rendered) {
							t.Errorf("%s: want a line that begins %q, got:\n%v", where, rendered, err)
						}
					}
				}
			}
		})
	}
}

// What a file may hold compiles as before: declarations, and a
// `static_assert` claim, which is decided and never run
// (docs/spec/40-records.md section 6b).
func TestTopLevelDeclarationsStillCompile(t *testing.T) {
	const text = "Pair: type = struct { low: u16, high: u16 }\nstatic_assert(size_of[Pair]() == u32(4))\nlimit: i32 = 3\ntotal := i32(4)\nmain: (): i32 = limit + total\n"
	for _, route := range syntaxRoutes(t, text) {
		if _, err := route.comp.EmitC().Get(); err != nil {
			t.Errorf("%s: %v", route.name, err)
		}
	}
	const refuted = "static_assert(size_of[u32]() == u32(8))\nmain: (): i32 = 0\n"
	for _, route := range syntaxRoutes(t, refuted) {
		if err := route.comp.Check().Err(); err == nil || !strings.Contains(err.Error(), CodeStaticAssert) || topLevelRejection(err) != nil {
			t.Errorf("%s: want the claim decided (%s), got %v", route.name, CodeStaticAssert, err)
		}
	}
}

// A package build names the file that holds the statement, in whichever
// package it is, and stays in the syntax phase.
func TestTopLevelStatementInAnImportedPackage(t *testing.T) {
	root := writeModule(t, map[string]string{
		"oak.mod":            helloManifest,
		"main.oak":           "package main\n\nimport(\"example.com/hello/geometry\")\n\nmain: (): i32 = geometry.one()\n",
		"geometry/shape.oak": "package geometry\n\npub one: (): i32 = 1\n\none()\n",
	})
	err := New().WithPackageDir(root).Check().Err()
	diagnostics := topLevelRejection(err)
	if len(diagnostics) != 1 {
		t.Fatalf("want one %s of the syntax phase, got %v", parser.CodeTopLevelStatement, err)
	}
	if d, file := diagnostics[0], filepath.Join(root, "geometry", "shape.oak"); d.File != file || d.Range.Start.Line+1 != 5 || d.Range.Start.Character+1 != 1 {
		t.Errorf("want %s:5:1, got %s:%d:%d", file, d.File, d.Range.Start.Line+1, d.Range.Start.Character+1)
	}
}

// A REPL session is the one program whose top-level statements run
// (docs/spec/83-modules.md section 10). Its compilation asks for them with
// WithTopLevelStatements, and the evaluator runs the session's source in
// order. Without the request the same source is a file. The packages a
// session imports are files either way.
func TestSessionSourcesMayHoldStatements(t *testing.T) {
	const session = "import(\"example.com/hello/geometry\")\n\ncounter: i32 = 0\n\ncounter = geometry.one() + 41\n\nwhile counter < 50 {\n  counter = counter + 1\n}\n"
	source := map[string]string{"repl.oak": session}
	root := writeModule(t, map[string]string{
		"oak.mod":            helloManifest,
		"geometry/shape.oak": "package geometry\n\npub one: (): i32 = 1\n",
	})

	diagnostics := topLevelRejection(New().WithSessionSources(root, source).Check().Err())
	if len(diagnostics) != 2 || diagnostics[0].Range.Start.Line+1 != 5 || diagnostics[1].Range.Start.Line+1 != 7 {
		t.Fatalf("as a file: want %s on lines 5 and 7, got %v", parser.CodeTopLevelStatement, diagnostics)
	}

	model, err := New().WithSessionSources(root, source).WithTopLevelStatements().SemanticModel().Get()
	if err != nil {
		t.Fatalf("as a session: %v", err)
	}
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	if failed, isError := evaluator.Eval(model.Tree.Root, env).(*object.Error); isError {
		t.Fatalf("as a session: %s", failed.Message)
	}
	if value, bound := env.Get("counter"); !bound || value.Inspect() != "50" {
		t.Errorf("as a session: counter = %v, want 50: the statements did not run", value)
	}

	imported := writeModule(t, map[string]string{
		"oak.mod":            helloManifest,
		"geometry/shape.oak": "package geometry\n\npub one: (): i32 = 1\n\none()\n",
	})
	err = New().WithSessionSources(imported, source).WithTopLevelStatements().Check().Err()
	diagnostics = topLevelRejection(err)
	if len(diagnostics) != 1 || diagnostics[0].File != filepath.Join(imported, "geometry", "shape.oak") || diagnostics[0].Range.Start.Line+1 != 5 {
		t.Errorf("a package the session imports: want %s at geometry/shape.oak:5, got %v", parser.CodeTopLevelStatement, err)
	}
}

// An expression parsed on its own is not a file: the compiler's generated
// text-literal views are parsed this way (compiler/text_literals.go).
func TestSingleSourceMayBeAnExpression(t *testing.T) {
	const text = "view(&owner)"
	if diagnostics := topLevelRejection(New().WithSource("expression.oak", text).Parse().Err()); len(diagnostics) != 1 {
		t.Errorf("as a file: want one %s", parser.CodeTopLevelStatement)
	}
	tree, err := New().WithSource("expression.oak", text).WithTopLevelStatements().Parse().Get()
	if err != nil {
		t.Fatal(err)
	}
	if len(tree.Root.Statements) != 1 {
		t.Fatalf("want one statement, got %d", len(tree.Root.Statements))
	}
	if _, isExpression := tree.Root.Statements[0].(*ast.ExpressionStatement); !isExpression {
		t.Errorf("want an expression statement, got %T", tree.Root.Statements[0])
	}
}

// `main: () { }` reads as a function and is a variable of type () followed
// by a block. The block is the statement, and the help spells the function.
func TestBlockAfterAVariableSpellsTheFunction(t *testing.T) {
	generated, err := executable("main: () { }\n").EmitC().Get()
	if generated != "" {
		t.Fatalf("the C backend ran:\n%s", generated)
	}
	diagnostics := topLevelRejection(err)
	if len(diagnostics) != 1 {
		t.Fatalf("want one %s of the syntax phase, got %v", parser.CodeTopLevelStatement, err)
	}
	d := diagnostics[0]
	if d.File != "probe.oak" || d.Range.Start.Line+1 != 1 || d.Range.Start.Character+1 != 10 {
		t.Errorf("want probe.oak:1:10, got %s:%d:%d", d.File, d.Range.Start.Line+1, d.Range.Start.Character+1)
	}
	if text := d.PlainText(); !strings.Contains(text, "= help: main: () before it declares a variable") || !strings.Contains(text, "main: (): () { ... }") {
		t.Errorf("the help does not spell the function:\n%s", text)
	}
}
