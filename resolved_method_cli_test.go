//go:build darwin || linux

package main

import (
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"syscall"
	"testing"
)

// The checker leaves a sum type's method call in its dotted shape
// (typechecker checkDotCall, ResolvedMethod), and a binding of a
// compiler-known library's name shadows the library (docs/spec/92-ffi.md
// section 2). Every Go reader of `arm64.<member>` and `simd.<member>` read
// such a call by the library's spelling alone:
//   - the instruction functions of one and two operands and the simd members
//     in the verifier and the Go serializer (asm instructionFunction,
//     binaryInstructionFunction, simdMember);
//   - the system effects (asm systemEffectMember);
//   - the native backend (nativegen libraryMember, simdCallee).
//
// A method on a binding named arm64 or simd was proven, refuted or realized
// as the instruction its name spells. The solver modes agreed on the
// instruction's verdicts, and `oak build --native` ended otherwise than
// the program: 1 for 42, 42 for a trap, an illegal instruction for a trap.
// The verifier proved the realization of rev32. A method the checker
// resolved is the program's now (asm libraryCall): the native lane ends as
// the C lane does, the solver gives no instruction's verdict, and the
// verified profile refuses the build.
func TestResolvedMethodIsNotALibraryCall(t *testing.T) {
	const reversed = "((x & u32(255)) << u32(24)) | ((x & u32(65280)) << u32(8)) | ((x >> u32(8)) & u32(65280)) | (x >> u32(24))"
	for _, test := range []struct {
		name, src string
		// traps: the program ends in the method's trap, not with 42.
		traps bool
	}{
		{"one-operand instruction", `Arm: type = | Big | Little

fn (a: Arm) rev32(x: u32) -> u32 { x + u32(1) }

f: (x: u32): u32 {
  arm64: Arm = Arm.Big
  arm64.rev32(x)
}

holds: theorem (x: u32) { f(x) == x + u32(1) }
fails: theorem (x: u32) { f(x) == ` + reversed + ` }

main: (): i32 = f(u32(41)) == u32(42) ? 42 | 1
`, false},
		{"two-operand instruction", `Arm: type = | Big | Little

fn (a: Arm) rorv32(x: u32, n: u32) -> u32 { x + n }

f: (x: u32, n: u32): u32 {
  arm64: Arm = Arm.Big
  arm64.rorv32(x, n)
}

holds: theorem (x: u32, n: u32) { f(x, n) == x + n }
fails: theorem (x: u32) { f(x, u32(8)) == (x >> u32(8)) | (x << u32(24)) }

main: (): i32 = f(u32(40), u32(2)) == u32(42) ? 42 | 1
`, false},
		{"simd member", `Arm: type = | Big | Little

fn (a: Arm) popcount_u32(x: u32) -> u32 { x + u32(1) }

f: (x: u32): u32 {
  simd: Arm = Arm.Big
  simd.popcount_u32(x)
}

holds: theorem (x: u32) { f(x) == x + u32(1) }
fails: theorem (x: u32) { x != u32(255) || f(x) == u32(8) }

main: (): i32 = f(u32(41)) == u32(42) ? 42 | 1
`, false},
		{"barrier", `Arm: type = | Big | Little

fn (a: Arm) dmb_ish() -> () { assert(false) }

f: (x: u32): u32 {
  arm64: Arm = Arm.Big
  arm64.dmb_ish()
  x + u32(1)
}

main: (): i32 = f(u32(41)) == u32(42) ? 42 | 1
`, true},
		{"system register", `Arm: type = | Big | Little

fn (a: Arm) write_elr_el1(v: u64) -> () { assert(v != u64(41)) }

f: (x: u32): u32 {
  arm64: Arm = Arm.Big
  arm64.write_elr_el1(u64(x))
  x + u32(1)
}

main: (): i32 = f(u32(41)) == u32(42) ? 42 | 1
`, true},
	} {
		t.Run(test.name, func(t *testing.T) {
			dir := t.TempDir()
			path := filepath.Join(dir, "method.oak")
			if err := os.WriteFile(path, []byte(test.src), 0o644); err != nil {
				t.Fatal(err)
			}
			cLane := filepath.Join(dir, "c")
			if code, out := oak(t, "build", "-o", cLane, path); code != 0 {
				t.Fatalf("oak build: exit %d:\n%s", code, out)
			}
			want := processStatus(t, cLane)
			if (want == "exit 42") == test.traps {
				t.Fatalf("the C lane ends with %s; the program's own method gives %s", want, map[bool]string{false: "42", true: "its trap"}[test.traps])
			}
			if !test.traps {
				for _, mode := range [][]string{{"--solver", "self", "--cross", "none"}, {"--cross", "none"}, nil, {"--solver", "go"}, {"--solver", "sat", "--cross", "none"}} {
					_, text := oak(t, append(append([]string{"prove"}, mode...), path)...)
					if strings.Contains(text, "refuted   holds:") || strings.Contains(text, "decided   fails:") {
						t.Errorf("%v: the instruction's verdicts:\n%s", mode, text)
					}
				}
			}
			if runtime.GOARCH != "arm64" {
				return
			}
			native := filepath.Join(dir, "native")
			code, out := oak(t, "build", "--native", "--verify-fresh", "-o", native, path)
			if code != 0 {
				t.Fatalf("oak build --native: exit %d:\n%s", code, out)
			}
			if got := processStatus(t, native); got != want {
				t.Errorf("the native lane ends with %s, the C lane with %s:\n%s", got, want, out)
			}
			if strings.Contains(out, "realized as arm64.") || strings.Contains(out, "realized as simd.") {
				t.Errorf("oak build --native realized the method as the library's:\n%s", out)
			}
			if code, out := oak(t, "build", "--verified", "--verify-fresh", "-o", filepath.Join(dir, "verified"), path); code == 0 {
				t.Errorf("oak build --verified accepted a body left to C:\n%s", out)
			}
		})
	}
}

// processStatus runs a built program: "exit N", or the signal that ended it.
func processStatus(t *testing.T, path string) string {
	t.Helper()
	err := exec.Command(path).Run()
	if err == nil {
		return "exit 0"
	}
	var exitErr *exec.ExitError
	if !errors.As(err, &exitErr) {
		t.Fatalf("%s: %v", path, err)
	}
	if status, ok := exitErr.Sys().(syscall.WaitStatus); ok && status.Signaled() {
		return "signal " + status.Signal().String()
	}
	return fmt.Sprintf("exit %d", exitErr.ExitCode())
}
