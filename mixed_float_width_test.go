package main

import (
	"fmt"
	"math"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// An f32 beside an f64 widens, implicitly and exactly (docs/spec/20-types.md
// section 11.3.4), in the Oak solver as in Go: the four arithmetic operators
// and the six comparisons, in both orders, over operands whose widened and
// misread values differ. The serializer written in Oak read the f32's bits
// as an f64 (prove/solver/syntax.oak), so --solver self decided false
// theorems and refuted true ones (0.0 - 1.0 was 0x800000003f800000).
func TestOakSolverWidensAnF32BesideAnF64(t *testing.T) {
	const wide = 2.5              // an f64
	const narrowBits = 0x3f800000 // the f32 1.0
	narrow := float64(math.Float32frombits(narrowBits))
	f64 := fmt.Sprintf("f64_bits_u64(u64(0x%x))", math.Float64bits(wide))
	f32 := fmt.Sprintf("f32_bits_u32(u32(0x%x))", uint32(narrowBits))
	var source strings.Builder
	var trueNames, falseNames []string
	arith := map[string]func(a, b float64) float64{
		"add": func(a, b float64) float64 { return a + b },
		"sub": func(a, b float64) float64 { return a - b },
		"mul": func(a, b float64) float64 { return a * b },
		"div": func(a, b float64) float64 { return a / b },
	}
	symbol := map[string]string{"add": "+", "sub": "-", "mul": "*", "div": "/", "eq": "==", "ne": "!=", "lt": "<", "le": "<=", "gt": ">", "ge": ">="}
	for _, op := range []string{"add", "sub", "mul", "div"} {
		for _, order := range []string{"wide_first", "narrow_first"} {
			l, r, lv, rv := f64, f32, wide, narrow
			if order == "narrow_first" {
				l, r, lv, rv = f32, f64, narrow, wide
			}
			bits := math.Float64bits(arith[op](lv, rv))
			fmt.Fprintf(&source, "%s_%s_true: theorem () { u64_bits_f64(%s %s %s) == u64(0x%x) }\n", op, order, l, symbol[op], r, bits)
			fmt.Fprintf(&source, "%s_%s_false: theorem () { u64_bits_f64(%s %s %s) == u64(0x%x) }\n", op, order, l, symbol[op], r, bits^1)
			trueNames = append(trueNames, op+"_"+order+"_true")
			falseNames = append(falseNames, op+"_"+order+"_false")
		}
	}
	compare := map[string]func(a, b float64) bool{
		"eq": func(a, b float64) bool { return a == b }, "ne": func(a, b float64) bool { return a != b },
		"lt": func(a, b float64) bool { return a < b }, "le": func(a, b float64) bool { return a <= b },
		"gt": func(a, b float64) bool { return a > b }, "ge": func(a, b float64) bool { return a >= b },
	}
	for _, op := range []string{"eq", "ne", "lt", "le", "gt", "ge"} {
		for _, order := range []string{"wide_first", "narrow_first"} {
			l, r, lv, rv := f64, f32, wide, narrow
			if order == "narrow_first" {
				l, r, lv, rv = f32, f64, narrow, wide
			}
			holds := compare[op](lv, rv)
			claim := fmt.Sprintf("(%s %s %s)", l, symbol[op], r)
			yes, no := claim, "!"+claim
			if !holds {
				yes, no = no, yes
			}
			fmt.Fprintf(&source, "%s_%s_true: theorem () { %s }\n", op, order, yes)
			fmt.Fprintf(&source, "%s_%s_false: theorem () { %s }\n", op, order, no)
			trueNames = append(trueNames, op+"_"+order+"_true")
			falseNames = append(falseNames, op+"_"+order+"_false")
		}
	}
	source.WriteString("\nmain: (): i32 = 0\n")
	file := filepath.Join(t.TempDir(), "mixed.oak")
	if err := os.WriteFile(file, []byte(source.String()), 0o644); err != nil {
		t.Fatal(err)
	}
	for _, mode := range [][]string{{"--solver", "self", "--cross", "none"}, {"--solver", "go"}, nil} {
		_, text := oak(t, append(append([]string{"prove"}, mode...), file)...)
		rows := map[string]string{}
		for _, line := range strings.Split(text, "\n") {
			if fields := strings.Fields(line); len(fields) >= 2 && strings.HasSuffix(fields[1], ":") && fields[0] != "oak" {
				rows[strings.TrimSuffix(fields[1], ":")] = fields[0]
			}
		}
		for _, name := range trueNames {
			if rows[name] != "decided" {
				t.Fatalf("%v: want %s decided in:\n%s", mode, name, text)
			}
		}
		for _, name := range falseNames {
			if rows[name] != "refuted" {
				t.Fatalf("%v: want %s refuted in:\n%s", mode, name, text)
			}
		}
	}
}
