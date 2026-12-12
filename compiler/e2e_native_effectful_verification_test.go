package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/target"
)

// docs/spec/94-assembler.md §5 permits the native lane to emit a body it
// cannot verify, and §9's verified profile refuses that same body. An
// effectful call is the case at hand: say stays with the C backend because
// it calls write, and main is native but trusted because the verifier
// declines the call summary of a callee whose body has an expression
// statement for its effect.
const effectfulNativeVerificationSource = `write: (fd: c.Int32, data: c.Ptr, n: c.Size): () effects { Host.Write } = c.extern("write")
say: (): () effects { Host.Write } {
  line: [1]u8 = [u8(10)]
  bytes: []u8 = view(&line)
  write(c.Int32(1), c.span_of(bytes))
}
main: (): i32 effects { Host.Write } {
  say()
  0
}
`

func TestE2ENativeEffectfulCallerTrustedAndVerifiedProfileRefuses(t *testing.T) {
	model, msgs, comp := nativeModelWithTarget(t, "effectful_native.oak", effectfulNativeVerificationSource, &target.Target{OS: target.OSLinux, Arch: target.ArchArm64})

	verdict, lowered := model.NativeVerdicts["main"]
	if !lowered {
		t.Fatalf("main was not lowered natively: %s", model.NativeFallbacks["main"])
	}
	if verdict.Kind != asm.VerdictTrusted {
		t.Fatalf("main verdict = %s, want trusted: %s", verdict.Kind, verdict.Message)
	}
	if !strings.Contains(verdict.Message, "a call to say") || !strings.Contains(verdict.Message, "a call to write") {
		t.Fatalf("main verdict lost the effectful call reason: %s", verdict.Message)
	}
	if reason := model.NativeFallbacks["say"]; !strings.Contains(reason, "a call to write") {
		t.Fatalf("say fallback = %q, want the call to write", reason)
	}
	if _, lowered := model.NativeVerdicts["say"]; lowered {
		t.Fatal("say was lowered natively; the repro must leave it to the C backend")
	}
	if !strings.Contains(msgs, "asm unit main: not verified") || !strings.Contains(msgs, "trusted per docs/spec/94-assembler.md §5") {
		t.Fatalf("the ordinary native build did not report the trusted verdict:\n%s", msgs)
	}

	_, err := comp.WithVerifiedProfile().EmitC().Get()
	if err == nil {
		t.Fatal("the verified profile accepted an effectful caller and its C callee")
	}
	for _, want := range []string{
		"verified profile:",
		"main",
		"say",
		"trusted",
		"left to the C backend: a call to write",
	} {
		if !strings.Contains(err.Error(), want) {
			t.Errorf("verified-profile refusal lacks %q:\n%s", want, err)
		}
	}
}
