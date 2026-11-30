package compiler

// Values the compiled lanes do not represent yet
// (docs/spec/90-backend.md §5b, docs/spec/20-types.md §3.2).
//
// The type checker's value-type judgment has two parts
// (typechecker/value_types.go). The first is the language: `any`, `never`
// outside a result, a meet in an annotation and an interface are not value
// types for any command. The second is a restriction of the compiled
// lanes: an anonymous record value, an extensible record as the type of a
// binding, a composed record as a value, a zero-sized value, and a record
// value at a position of another declared record have a meaning that the
// interpreter runs, and the C backend does not represent them.
//
// The second part follows the compilation the way the match shapes of
// compiler/match_lowering.go do. It is on for a compilation that lowers for
// the code generator (Compilation.Lower: emitted C, a native object, an
// executable) and for one that asks to be held to it (WithCodegenChecks,
// which `oak vet` does), and off for one that only checks: `oak prove` and
// the REPL evaluate these values. The core/wasm32 lane checks without it
// as well and has its own admission (compiler/wasm.go). The compilation
// hands that choice to every checker it makes; no checker reads it from
// anywhere else.

import (
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/typechecker"
)

// valueTypesPhase is the phase of a rejection that consists of the compiled
// lanes' restrictions on value types alone: the program is Oak, and no
// compiled lane represents one of its values.
const valueTypesPhase = "values"

// holdToCompiledLanes tells a checker whether this compilation is held to
// what the code generator lowers.
func (comp Compilation) holdToCompiledLanes(tc *typechecker.TypeChecker) {
	tc.SetCompiledLaneChecks(comp.codegenChecks)
}

// gateTypes gates what one type check reported.
//
// A program the language refuses fails the "typecheck" phase, on every
// command, and the list carries everything the checker said in the order
// it said it, the compiled lanes' restrictions among it: one run names
// every cause. A program that is Oak and that only the compiled lanes
// refuse fails the "values" phase, which only a compilation held to the
// code generator can reach. The phase depends on the program and on that
// one choice and on nothing else, so `oak vet`, `oak build`, its --emit-c
// and --native forms and `oak run` print the same lines for one program.
func (comp Compilation) gateTypes(tc *typechecker.TypeChecker, diagnostics []*diagnostic.Diagnostic, info *ModuleInfo) error {
	restricted := false
	for _, d := range diagnostics {
		if d == nil {
			continue
		}
		if tc != nil && tc.CompiledLaneRefusal(d) {
			restricted = true
			continue
		}
		if comp.rejects(d, info) {
			return comp.gate("typecheck", diagnostics, info)
		}
	}
	if restricted {
		return comp.gate(valueTypesPhase, diagnostics, info)
	}
	return comp.gate("typecheck", diagnostics, info)
}

// rejects reports whether gate stops the compilation for d: an error, or a
// warning the strict profile of its package does not admit
// (docs/spec/85-discipline.md section 1).
func (comp Compilation) rejects(d *diagnostic.Diagnostic, info *ModuleInfo) bool {
	switch d.Severity {
	case diagnostic.SeverityError:
		return true
	case diagnostic.SeverityWarning:
		return comp.profileFor(d.Package, info) == "strict" && !comp.admitted(d, info)
	}
	return false
}
