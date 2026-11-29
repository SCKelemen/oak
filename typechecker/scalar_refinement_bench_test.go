package typechecker

import (
	"testing"

	"github.com/SCKelemen/oak/ast"
)

// Reuse checked scalar expressions and the same lexical facts so that the
// timer isolates the proof decision from parsing and compiler startup.
func BenchmarkScalarRefinementBound(b *testing.B) {
	for _, tc := range []struct{ name, predicate, expression string }{
		{"mask", "true", "x & u32(7)"},
		{"one product", "x < u32(3)", "x*u32(2)+u32(1)"},
		{"two products", "x < u32(3) && y < u32(2)", "x*u32(2)+y*u32(2)+u32(1)"},
	} {
		b.Run(tc.name, func(b *testing.B) {
			source := "Small: type = u32 where value < u32(8)\nf: (x: u32, y: u32): Small = " + tc.predicate + " ? Small(" + tc.expression + ") | Small(u32(0))"
			checker := setupTypeChecker(source)
			var expression ast.Expression
			var live []extentFact
			checker.indexDecisionHook = func(facts []extentFact, e ast.Expression, name string, arr *ArrayType, proven bool) {
				if name == "" && arr.Length == 8 {
					expression = e
					live = append([]extentFact(nil), facts...)
				}
			}
			checker.CheckProgram(parseProgram(source))
			if errs := checker.Errors(); len(errs) > 0 {
				b.Fatal(errs)
			}
			checker.indexDecisionHook = nil
			checker.extentFacts = live
			if expression == nil || !checker.provenBelow(expression, 8) {
				b.Fatal("setup did not prove the scalar expression")
			}
			b.ReportAllocs()
			for b.Loop() {
				if !checker.provenBelow(expression, 8) {
					b.Fatal("lost known bound")
				}
			}
		})
	}
}

var scalarPredicateResult bool

func BenchmarkScalarPredicateConstant(b *testing.B) {
	for _, tc := range []struct{ name, predicate string }{
		{"simple", "value < u8(8)"},
		{"widen", "u16(value) + u16(255) > u16(255)"},
		{"two widths", "u16(value + u8(254)) * u16(257) == u16(65535)"},
	} {
		b.Run(tc.name, func(b *testing.B) {
			source := "R: type = u8 where " + tc.predicate + "\nf: (): R = R(u8(1))"
			checker := setupTypeChecker(source)
			checker.CheckProgram(parseProgram(source))
			if errs := checker.Errors(); len(errs) > 0 {
				b.Fatal(errs)
			}
			info := checker.refinements["R"]
			literal := &ast.IntegerLiteral{Value: 1}
			b.ReportAllocs()
			for b.Loop() {
				scalarPredicateResult = checker.dischargePredicate(info.predicate, literal, info.base, info.base.Name)
			}
		})
	}
}

func BenchmarkScalarDisjunction(b *testing.B) {
	for _, tc := range []struct{ name, left string }{
		{"partial denominator", "u8(12) / value < u8(2)"},
		{"total left", "(value + u8(254)) * value == u8(0)"},
		{"known left", "value >= u8(0)"},
	} {
		b.Run(tc.name, func(b *testing.B) {
			source := "R: type = u8 where " + tc.left + " || value >= u8(0)\nf: (x: u8): R = R(x)"
			checker := setupTypeChecker(source)
			checker.CheckProgram(parseProgram(source))
			if errs := checker.Errors(); len(errs) != 0 {
				b.Fatal(errs)
			}
			info := checker.refinements["R"]
			arg := &ast.Identifier{Value: "x"}
			b.ReportAllocs()
			for b.Loop() {
				scalarPredicateResult = checker.dischargePredicate(info.predicate, arg, info.base, info.base.Name)
			}
		})
	}
}
