package main

import (
	"fmt"
	"math"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/prove"
)

func TestOakSolverIEEEComparisonWords(t *testing.T) {
	type sample struct {
		width uint32
		bits  []uint64
	}
	samples := []sample{
		{32, []uint64{0, 0x80000000, 1, 0x80000001, 0x3f800000, 0xbf800000, 0x7f7fffff, 0x7f800000, 0xff800000, 0x7f800001, 0xffc00011}},
		{64, []uint64{0, 0x8000000000000000, 1, 0x8000000000000001, 0x3ff0000000000000, 0xbff0000000000000, 0x7fefffffffffffff, 0x7ff0000000000000, 0xfff0000000000000, 0x7ff0000000000001, 0xfff8000000000011}},
	}
	for _, s := range samples {
		t.Run(fmt.Sprintf("f%d", s.width), func(t *testing.T) {
			var jobs []oakTheorem
			var expected []bool
			for _, x := range s.bits {
				for _, y := range s.bits {
					a, b := math.Float64frombits(x), math.Float64frombits(y)
					if s.width == 32 {
						a, b = float64(math.Float32frombits(uint32(x))), float64(math.Float32frombits(uint32(y)))
					}
					for operator, want := range []bool{a == b, a != b, a < b, a <= b, a > b, a >= b} {
						words := []uint32{
							3, 0, 1, 64, 0, 0, 0, 0,
							1, 0, s.width, 0, 0, 0, uint32(x), uint32(x >> 32),
							1, 0, s.width, 0, 0, 0, uint32(y), uint32(y >> 32),
							3, 48 + uint32(operator), 1, 0, 1, 0, 0, 0,
							2,
						}
						name := fmt.Sprintf("%x/op%d/%x", x, operator, y)
						jobs = append(jobs, oakTheorem{Name: name, Problems: []asm.Problem{{Words: words, Terms: 3}}})
						expected = append(expected, want)
					}
				}
			}
			verdicts, err := runOakSolver(jobs, nil, 0, 64)
			if err != nil || len(verdicts) != len(jobs) {
				t.Fatalf("%d verdicts for %d comparisons: %v", len(verdicts), len(jobs), err)
			}
			for i, v := range verdicts {
				want := 1
				if expected[i] {
					want = 0
				}
				if int(v.Status) != want {
					t.Fatalf("%s: status %d, want %d", jobs[i].Name, v.Status, want)
				}
			}
		})
	}
}

// A symbolic comparison and its converse must agree for every bit pattern,
// including NaNs. Check the emitted clauses with an independent LRAT checker.
func TestOakSolverIEEEComparisonConverse(t *testing.T) {
	const (
		param   = 0
		compare = 3
		equal   = 48
	)
	for _, width := range []uint32{32, 64} {
		for op, converse := range []uint32{0, 1, 4, 5, 2, 3} {
			t.Run(fmt.Sprintf("f%d/op%d", width, op), func(t *testing.T) {
				words := []uint32{5, 2, 1, asm.NodeBudget, 0, 0, 0, 0}
				for leaf := uint32(0); leaf < 2; leaf++ {
					words = append(words, width)
					for bit := uint32(0); bit < 64; bit++ {
						words = append(words, 2*bit+leaf)
					}
				}
				words = append(words,
					param, 0, width, 0, 0, 0, 0, 0,
					param, 0, width, 1, 0, 0, 0, 0,
					compare, equal+uint32(op), 1, 0, 1, 0, 0, 0,
					compare, equal+converse, 1, 1, 0, 0, 0, 0,
					compare, 0, 1, 2, 3, 0, 0, 0,
					4,
				)
				p := asm.Problem{Words: words, Terms: 5, Leaves: 2}
				verdicts, err := runOakSolver([]oakTheorem{{Name: "converse", Problems: []asm.Problem{p}}}, nil, 0, asm.NodeBudget)
				if err != nil || len(verdicts) != 1 || verdicts[0].Status != 0 {
					t.Fatalf("BDD verdicts %v: %v", verdicts, err)
				}
				run, err := runOakClauses(p)
				if err != nil {
					t.Fatal(err)
				}
				if run.Constant == 1 {
					return // structurally identical gates
				}
				if !run.Outcome.Unsatisfiable {
					t.Fatalf("clause engine returned constant=%d, unsat=%t", run.Constant, run.Outcome.Unsatisfiable)
				}
				if _, err := prove.CheckLRATWordsAgainst(run.Formula, run.Record); err != nil {
					t.Fatalf("independent LRAT check: %v", err)
				}
			})
		}
	}
}
