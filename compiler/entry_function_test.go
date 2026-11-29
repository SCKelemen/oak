package compiler

import (
	"runtime"
	"strings"
	"testing"
)

func TestSelectedProcessEntry(t *testing.T) {
	const src = `main: (): i32 = 42
unused: (): i32 = 40
entry: (): i32 = 17
needs_arg: (x: i32): i32 = x
wrong_type: (): u64 = 17
`
	comp := New().WithSource("entry.oak", src)
	for _, name := range []string{"absent", "needs_arg", "wrong_type"} {
		if _, err := comp.WithEntryFunction(name).EmitC().Get(); err == nil || !strings.Contains(err.Error(), "must name a top-level function of type (): i32") {
			t.Errorf("invalid entry %s: %v", name, err)
		}
	}
	chosen := comp.WithEntryFunction("entry")
	if _, err := chosen.EmitWasm().Get(); err == nil || !strings.Contains(err.Error(), "no process entry") {
		t.Errorf("core module entry diagnostic: %v", err)
	}
	if code, err := chosen.WithEntryFunction("").EmitC().Get(); err != nil || !strings.Contains(code, "return (int)oak_main();") {
		t.Errorf("reset to default process entry: %v", err)
	}
	withoutMain := New().WithSource("library.oak", "entry: (): i32 = 17").WithEntryFunction("entry")
	if _, err := withoutMain.WithTarget(darwinArm64).WithVerifiedProfile().EmitExecutable().Get(); err != nil {
		t.Errorf("selected native entry in a program without main: %v", err)
	}
	code, err := chosen.EmitC().Get()
	if err != nil || !strings.Contains(code, "return (int)oak_entry();") || !strings.Contains(code, "oak_main(") {
		t.Fatalf("selected C process entry or original Oak main missing: %v", err)
	}
	// Reachability selects a different function even when the program contains
	// main. Its call graph roots determine which functions enter the native image.
	model, err := chosen.WithTarget(darwinArm64).WithNativeBodies().WithEntryReachable().Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	if !model.NativeUnreachable["main"] || !model.NativeUnreachable["unused"] || model.NativeUnreachable["entry"] {
		t.Fatalf("unreachable functions for selected entry: %v", model.NativeUnreachable)
	}
	if runtime.GOOS == "darwin" && runtime.GOARCH == "arm64" {
		image, err := chosen.WithTarget(darwinArm64).WithVerifiedProfile().EmitExecutable().Get()
		if err != nil {
			t.Fatal(err)
		}
		if got, abnormal := runOakMachO(t, "selected-entry", image); got != 17 || abnormal {
			t.Fatalf("selected native entry returned %d, abnormal=%v", got, abnormal)
		}
	}
}
