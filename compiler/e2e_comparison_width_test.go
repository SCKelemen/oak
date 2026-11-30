package compiler

import (
	"strings"
	"testing"
)

// A comparison between a binding inferred from an integer literal (an
// `int`) and a narrower fixed-width operand is made on the values, as the
// interpreter and `oak prove` make it (docs/spec/20-types.md section 11.1):
// 128 is above an i8 of 1, -129 is below an i8 of -1, and 40000 is neither
// equal to nor below an i16.
//
// The checker records the narrower type for such a comparison. The C
// backend converted each operand to the recorded type so that the C
// compiler had no narrow-against-constant comparison to report
// (codegen.emitComparisonOperand), and for these operands the conversion
// cut the value: `((i8)( x )) > b` is -128 > 1. The program returned 127
// where every lane before that change, and the interpreter, return 42.
const comparisonWidthProgram = `
main: (): i32 {
  r: i32 = 0
  x := 128
  b: i8 = 1
  x > b ? { r = r + 1 }
  z := -129
  e: i8 = -1
  z < e ? { r = r + 2 }
  y := 40000
  c: i16 = 1
  y > c ? { r = r + 4 }
  d: i16 = -25536
  y == d ? { r = r + 100 }
  y != d ? { r = r + 8 }
  w := 5
  g: i64 = 3
  w > g ? { r = r + 16 }
  n: u8 = 200
  n < u16(300) ? { r = r + 11 }
  r
}
`

func TestE2EComparisonKeepsAWiderOperand(t *testing.T) {
	if got := interpretChecked(t, comparisonWidthProgram); got != 42 {
		t.Fatalf("interpreted: main returned %d, want 42", got)
	}
	for _, opt := range []string{"-O0", "-O2"} {
		_, code, abnormal := buildAndRunOutput(t, "comparison_width", comparisonWidthProgram, opt)
		if abnormal || code != 42 {
			t.Errorf("C backend %s: exit = %d, abnormal = %v, want 42", opt, code, abnormal)
		}
	}
}

// The conversion is written where it widens and nowhere else: the i64 and
// u16 comparisons keep theirs, which is what keeps the C compiler quiet
// about a constant a narrow operand cannot hold, and no operand is cut to
// a narrower type.
func TestComparisonOperandIsConvertedOnlyWhereItWidens(t *testing.T) {
	code, err := New().WithSource("comparison_width.oak", comparisonWidthProgram).EmitC().Get()
	if err != nil {
		t.Fatalf("EmitC = %v", err)
	}
	for _, want := range []string{"((i64)( w )) > g", "((u16)( n )) < ((u16)( 300 ))"} {
		if !strings.Contains(code, want) {
			t.Errorf("emitted C lacks %q", want)
		}
	}
	for _, cut := range []string{"((i8)( x ))", "((i8)( z ))", "((i16)( y ))"} {
		if strings.Contains(code, cut) {
			t.Errorf("emitted C narrows an operand: %q", cut)
		}
	}
}
