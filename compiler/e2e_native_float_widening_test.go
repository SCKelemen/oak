package compiler

import (
	"fmt"
	"math"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
)

// An operator over one f32 and one f64 operand is computed at f64 with the
// f32 widened exactly (docs/spec/20-types.md section 11.3.4). The native
// lane read the f32's bits at 64 bits, and its verifier's Oak side made the
// same mistake, so `--verified` built a wrong program and called it proven.
// Every operator, in both operand orders, is run on the native lane against
// values computed here in Go, and the operator's body must be proven.
func TestE2ENativeMixedWidthFloatOperators(t *testing.T) {
	// Native lowering and its execution need an AArch64 host: the x86-64 CI
	// shards have no native lane, so no native verdict is produced there.
	requireArm64Host(t)
	narrow := []float32{0, 1, -2.5, 0.1, float32(math.Inf(1)), 3.4028235e38}
	wide := []float64{0, 1, -2.5, 0.1, 1e300, math.Inf(-1)}
	arithmetic := map[string]func(a, b float64) float64{
		"+": func(a, b float64) float64 { return a + b },
		"-": func(a, b float64) float64 { return a - b },
		"*": func(a, b float64) float64 { return a * b },
		"/": func(a, b float64) float64 { return a / b },
	}
	comparison := map[string]func(a, b float64) bool{
		"==": func(a, b float64) bool { return a == b },
		"!=": func(a, b float64) bool { return a != b },
		"<":  func(a, b float64) bool { return a < b },
		"<=": func(a, b float64) bool { return a <= b },
		">":  func(a, b float64) bool { return a > b },
		">=": func(a, b float64) bool { return a >= b },
	}
	f32 := func(v float32) string { return fmt.Sprintf("f32_bits_u32(u32(0x%x))", math.Float32bits(v)) }
	f64 := func(v float64) string { return fmt.Sprintf("f64_bits_u64(u64(0x%x))", math.Float64bits(v)) }
	for _, narrowLeft := range []bool{false, true} {
		for _, op := range []string{"+", "-", "*", "/", "==", "!=", "<", "<=", ">", ">="} {
			params, order := "(a: f64, b: f32)", "f64 "+op+" f32"
			if narrowLeft {
				params, order = "(a: f32, b: f64)", "f32 "+op+" f64"
			}
			t.Run(order, func(t *testing.T) {
				var checks []string
				for _, n := range narrow {
					for _, w := range wide {
						left, right, args := w, float64(n), f64(w)+", "+f32(n)
						if narrowLeft {
							left, right, args = float64(n), w, f32(n)+", "+f64(w)
						}
						if compute, isArithmetic := arithmetic[op]; isArithmetic {
							want := compute(left, right)
							if math.IsNaN(want) {
								// Which NaN is the implementation's choice.
								checks = append(checks, fmt.Sprintf("(is_nan(f(%s)) ? 0 | 1)", args))
								continue
							}
							checks = append(checks, fmt.Sprintf("(u64_bits_f64(f(%s)) == u64(0x%x) ? 0 | 1)", args, math.Float64bits(want)))
							continue
						}
						want := 1
						if comparison[op](left, right) {
							want = 0
						}
						checks = append(checks, fmt.Sprintf("(f(%s) ? %d | %d)", args, want, 1-want))
					}
				}
				result := "f64"
				if _, isComparison := comparison[op]; isComparison {
					result = "Bool"
				}
				source := fmt.Sprintf("f: %s: %s = a %s b\n\nmain: (): i32 {\n  %s\n}\n", params, result, op, strings.Join(checks, " +\n  "))
				model, joined, _ := nativeModelWithTarget(t, "mixed.oak", source, nil)
				if verdict, present := model.NativeVerdicts["f"]; !present || verdict.Kind != asm.VerdictProven {
					t.Fatalf("f must be natively lowered and proven, got %v (present %v):\n%s", verdict.Kind, present, joined)
				}
				if failures, abnormal := runNativeLane(t, "mixed", source); abnormal || failures != 0 {
					t.Errorf("%d of %d rows computed the wrong value on the native lane (abnormal exit: %v)\n%s", failures, len(checks), abnormal, source)
				}
			})
		}
	}
}
