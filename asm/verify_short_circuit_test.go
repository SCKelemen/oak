package asm

import (
	"strings"
	"testing"
)

func TestVerifyShortCircuitRejectsUnconditionalRightEffect(t *testing.T) {
	const decl = "pick: (b: Bool) -> u32"
	for _, op := range []string{"&&", "||"} {
		t.Run(op, func(t *testing.T) {
			body := "{\n x: u32 = 7\n used: Bool = b " + op + " ((true ? { x = 42; u32(7) } | u32(0)) == u32(7))\n x\n}"
			wrong := verifyCase(t, decl, body, " bind w0 = b\n mov w0, #42\n ret")
			if wrong.Kind != VerdictMismatch || !strings.Contains(wrong.Message, "b=") {
				t.Fatalf("unconditional RHS effect: %s: %s", wrong.Kind, wrong.Message)
			}
		})
	}
}
