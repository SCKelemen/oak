package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
)

// A W-register result zero-extends even when the Oak caller expects u64.
// A full u64 mask and the sign extension of a signed byte retain high ones.
func TestNativeAllOnesWidth(t *testing.T) {
	requireArm64Host(t)
	const src = `
pub low: (x: u64): u64 = x ^ u64(4294967295)
pub full: (x: u64): u64 = x ^ u64(18446744073709551615)
pub sign: (x: i8): i8 = x == i8(0) ? i8(-1) | x
main: (): i32 {
  high: u64 = u64(1) << u64(63)
  low(high) == u64(9223372041149743103) && full(high) == u64(9223372036854775807) &&
    sign(i8(0)) == i8(-1) ? 42 | 1
}
`
	t.Setenv("OAK_NATIVE_ONLY", "low,full,sign")
	var diagnostics []string
	comp := New().WithSource("ones.oak", src).WithNativeAsm().WithNativeBodies().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
		if d.Source == "native" {
			diagnostics = append(diagnostics, d.Message)
		}
	})
	_, code, abnormal := buildAndRunFrom(t, "all_ones_width", comp)
	if code != 42 || abnormal {
		t.Fatalf("all-ones check: exit %d abnormal=%v", code, abnormal)
	}
	report := strings.Join(diagnostics, "\n")
	for _, name := range []string{"low", "full", "sign"} {
		if !strings.Contains(report, "asm unit "+name+": proven equal to its Oak body") {
			t.Fatalf("no native proof for %s: %v", name, diagnostics)
		}
	}
}
