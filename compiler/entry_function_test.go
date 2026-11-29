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

func TestSelectedDriverChecksTheSelectedSignature(t *testing.T) {
	for _, test := range []struct {
		name, program, driver string
		appendDriver          bool
	}{
		{"explicit entry with parameterized main", "main: (n: i32): i32 = n", "driver: (): i32 = main(42)", false},
		{"generated entry with record-valued main", "Point: type = struct { x: i32 }\nmain: (): Point = Point { x: 42 }", "driver: (): i32 = main().x", true},
	} {
		t.Run(test.name, func(t *testing.T) {
			comp := New().WithSource("program.oak", test.program+"\n"+test.driver).WithEntryFunction("driver")
			if test.appendDriver {
				comp = New().WithSource("program.oak", test.program).WithSyntaxRewrite(func(tree *SyntaxTree) error {
					driver, err := New().WithSource("driver.oak", test.driver).Parse().Get()
					if err != nil {
						return err
					}
					tree.AppendEntry("driver", driver.Root)
					return nil
				})
			}
			t.Run("system", func(t *testing.T) {
				if got, abnormal := buildPackageAndRun(t, comp.WithEntryReachable()); got != 42 || abnormal {
					t.Fatalf("system-linked driver returned %d, abnormal=%v", got, abnormal)
				}
			})
			t.Run("oak", func(t *testing.T) {
				image, err := comp.WithTarget(darwinArm64).WithVerifiedProfile().EmitExecutable().Get()
				if err != nil {
					t.Fatal(err)
				}
				if runtime.GOOS == "darwin" && runtime.GOARCH == "arm64" {
					if got, abnormal := runOakMachO(t, "driver", image); got != 42 || abnormal {
						t.Fatalf("Oak-linked driver returned %d, abnormal=%v", got, abnormal)
					}
				}
			})
		})
	}
	// Bool is a valid default entry result on either linker; an explicitly
	// selected main must still satisfy the driver's portable i32 contract.
	comp := New().WithSource("original.oak", "main: (): Bool = true").WithEntryFunction("main")
	for _, err := range []error{comp.WithEntryReachable().EmitC().Err(), comp.WithTarget(darwinArm64).EmitExecutable().Err()} {
		if err == nil || !strings.Contains(err.Error(), "must name a top-level function of type (): i32") {
			t.Errorf("selected main returning Bool: %v", err)
		}
	}
}
