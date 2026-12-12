package nativegen

import (
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/optir"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/typechecker"
)

// An OptIR-selected body has no elision instrumentation, so it must not
// claim bounds-elision coverage. When the verified profile requires that
// coverage, selection falls back to the ordinary instrumented native
// lowering instead of waiving it.
func TestOptIRBoundsElisionAccounting(t *testing.T) {
	p := parser.New(layout.New(scanner.New("f: (): u32 = 1")))
	program := p.ParseProgram()
	if errs := p.Errors(); len(errs) != 0 {
		t.Fatal(errs)
	}
	tc := typechecker.New(object.NewEnvironment())
	tc.CheckProgram(program)
	if errs := tc.Errors(); len(errs) != 0 {
		t.Fatal(errs)
	}
	fn := program.Statements[0].(*ast.FunctionStatement)
	functions := map[string]*ast.FunctionStatement{"f": fn}
	cfg := optir.CFG{Name: "f", Entry: 0, Results: []optir.Type{"u32"}, Blocks: []optir.Block{{
		ID:         0,
		Operations: []optir.Operation{{Code: optir.OpConstInt, Results: []optir.Value{{ID: 1, Type: "u32"}}, Attributes: []optir.Attribute{{Name: optir.AttributeValue, Value: "1"}}}},
		Terminator: optir.Terminator{Kind: optir.TerminatorReturn, Values: []optir.ValueID{1}},
	}}}
	for _, arch := range []string{asm.ArchArm64, asm.ArchRV64} {
		t.Run(arch, func(t *testing.T) {
			lane := Lane{Arch: arch, OptIR: &cfg, OptIRChanges: 1, UseOptIR: true}
			fingerprint, err := lane.optIRFingerprint()
			if err != nil {
				t.Fatal(err)
			}
			lane.OptIRFingerprint = fingerprint

			selected, err := CompileFor(lane, fn, functions, nil, nil, nil, tc)
			if err != nil {
				t.Fatal(err)
			}
			if OptIRLowered(selected) == 0 {
				t.Fatal("test did not exercise the OptIR selector")
			}
			if selected.BoundsElisionsAccounted {
				t.Fatal("OptIR-selected body received an unaccounted-elision waiver")
			}

			lane.RequireBoundsElisionAccounting = true
			fallback, err := CompileFor(lane, fn, functions, nil, nil, nil, tc)
			if err != nil {
				t.Fatal(err)
			}
			if OptIRLowered(fallback) != 0 {
				t.Fatal("accounting-required selection kept the OptIR body")
			}
			if !fallback.BoundsElisionsAccounted {
				t.Fatal("fallback to instrumented native lowering did not account for elisions")
			}
		})
	}
}
