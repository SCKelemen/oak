package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/typechecker"
)

// OAK-S0401 was text at the head of a message whose diagnostic carried the
// type fallback OAK-T0000, so nothing that matches on a code could find it.
// It is the diagnostic's code, and the message no longer spells a code
// (docs/spec/93-simd.md section 4 item 7; 15-diagnostics.md section 2.2).
func TestScalableLocalityIsTheDiagnosticsCode(t *testing.T) {
	for name, source := range map[string]string{
		"parameter": "f: (a: simd.Active): u32 { simd.count(a) }\nmain: (): i32 { 0 }\n",
		"result":    "f: (n: u32): simd.Active { simd.active_u8(n) }\nmain: (): i32 { 0 }\n",
		"global":    "g: simd.Active = simd.active_u8(u32(4))\nmain: (): i32 { 0 }\n",
		"record":    "R: type = struct { a: simd.ScalableU8 }\nmain: (): i32 { 0 }\n",
		"array":     "main: (): i32 {\n  xs: [2]simd.ScalableU8\n  0\n}\n",
	} {
		t.Run(name, func(t *testing.T) {
			found := false
			for _, d := range refusal(t, name, New().WithSource(name+".oak", source)) {
				if strings.Contains(d.Message, "OAK-") {
					t.Errorf("the message spells a code: %s", d.PlainText())
				}
				if strings.Contains(d.Message, "block-local") {
					found = true
					if d.Code != typechecker.CodeScalableLocality {
						t.Errorf("want %s, got %s: %s", typechecker.CodeScalableLocality, d.Code, d.PlainText())
					}
				}
			}
			if !found {
				t.Errorf("the locality rule was not reported")
			}
		})
	}
}
