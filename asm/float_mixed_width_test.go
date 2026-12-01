package asm

import (
	"fmt"
	"testing"
)

// An operator over one f32 and one f64 operand computes at f64, the f32
// widened exactly first (docs/spec/20-types.md section 11.3.4). The Oak
// side of a proof takes each operand at its own width and widens the
// narrower one itself, so machine code that reads the f32's bits at 64
// bits is refused. Before this the Oak side lowered both operands at the
// left operand's width, the native lowering did the same, and
// `a - b` over (f64, f32) was proven while computing on the f32's raw bits.
func TestVerifyMixedWidthFloatOperators(t *testing.T) {
	conditions := map[string]string{"==": "eq", "!=": "ne", "<": "mi", "<=": "ls", ">": "gt", ">=": "ge"}
	for _, f32Left := range []bool{false, true} {
		decl, binds, widen := "(a: f64, b: f32)", "  bind d0 = a\n  bind s1 = b\n", "  fcvt d1, s1\n"
		if f32Left {
			decl, binds, widen = "(a: f32, b: f64)", "  bind s0 = a\n  bind d1 = b\n", "  fcvt d0, s0\n"
		}
		for _, op := range []string{"+", "-", "*", "/", "==", "!=", "<", "<=", ">", ">="} {
			result, compute := "f64", ""
			switch op {
			case "+", "-", "*", "/":
				compute = fmt.Sprintf("  %s d0, d0, d1\n  ret", map[string]string{"+": "fadd", "-": "fsub", "*": "fmul", "/": "fdiv"}[op])
			default:
				result, compute = "Bool", fmt.Sprintf("  fcmp d0, d1\n  cset w0, %s\n  ret", conditions[op])
			}
			signature := fmt.Sprintf("f: %s -> %s", decl, result)
			name := fmt.Sprintf("%s %s", decl, op)
			t.Run(name, func(t *testing.T) {
				if v := verifyCase(t, signature, "a "+op+" b", binds+widen+compute); v.Kind != VerdictProven {
					t.Errorf("with the f32 widened: want proven, got %s: %s", v.Kind, v.Message)
				}
				if v := verifyCase(t, signature, "a "+op+" b", binds+compute); v.Kind == VerdictProven {
					t.Errorf("with the f32's bits read at 64 bits: must not be proven, got %s: %s", v.Kind, v.Message)
				}
			})
		}
	}
}

// A nested operation is at its wider operand's width, whichever side it is
// on, and an intrinsic's operands widen to its widest argument.
func TestVerifyMixedWidthFloatNesting(t *testing.T) {
	signature := "f: (a: f32, b: f32, c: f64) -> f64"
	binds := "  bind s0 = a\n  bind s1 = b\n  bind d2 = c\n"
	if v := verifyCase(t, signature, "c + a * b", binds+"  fmul s0, s0, s1\n  fcvt d0, s0\n  fadd d0, d2, d0\n  ret"); v.Kind != VerdictProven {
		t.Errorf("c + a * b, the f32 product widened: want proven, got %s: %s", v.Kind, v.Message)
	}
	if v := verifyCase(t, signature, "c + a * b", binds+"  fcvt d0, s0\n  fcvt d1, s1\n  fmul d0, d0, d1\n  fadd d0, d2, d0\n  ret"); v.Kind == VerdictProven {
		t.Errorf("c + a * b with the product computed at f64: must not be proven, got %s: %s", v.Kind, v.Message)
	}
	if v := verifyCase(t, signature, "(c + a) * b", binds+"  fcvt d0, s0\n  fadd d0, d2, d0\n  fcvt d1, s1\n  fmul d0, d0, d1\n  ret"); v.Kind != VerdictProven {
		t.Errorf("(c + a) * b: want proven, got %s: %s", v.Kind, v.Message)
	}
	pair := "g: (a: f32, b: f64) -> f64"
	pairBinds := "  bind s0 = a\n  bind d1 = b\n"
	if v := verifyCase(t, pair, "max(a, b)", pairBinds+"  fcvt d0, s0\n  fmax d0, d0, d1\n  ret"); v.Kind != VerdictProven {
		t.Errorf("max(a, b), the f32 widened: want proven, got %s: %s", v.Kind, v.Message)
	}
	if v := verifyCase(t, pair, "max(a, b)", pairBinds+"  fmax d0, d0, d1\n  ret"); v.Kind == VerdictProven {
		t.Errorf("max(a, b) with the f32's bits read at 64 bits: must not be proven, got %s: %s", v.Kind, v.Message)
	}
}

// The RV64 lane: fcvt.d.s is the widening.
func TestRV64VerifyMixedWidthFloatOperators(t *testing.T) {
	signature := "f: (a: f64, b: f32) -> f64"
	binds := "  bind fa0 = a\n  bind fa1 = b\n"
	if v := rv64Verify(t, signature, "a - b", binds+"  fcvt.d.s fa1, fa1\n  fsub.d fa0, fa0, fa1\n  ret"); v.Kind != VerdictProven {
		t.Errorf("a - b, the f32 widened: want proven, got %s: %s", v.Kind, v.Message)
	}
	if v := rv64Verify(t, signature, "a - b", binds+"  fsub.d fa0, fa0, fa1\n  ret"); v.Kind == VerdictProven {
		t.Errorf("a - b with the f32 unwidened: must not be proven, got %s: %s", v.Kind, v.Message)
	}
}
