package compiler

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/target"
	"github.com/SCKelemen/oak/toolchain"
)

// Stack probes on Linux targets (docs/spec/90-backend.md section 2c;
// review: redteam-memory-safety MS-16, c-backend CB-20). A local array is a
// C array in the function's frame, and a C compiler allocates a frame by
// one subtraction from the stack pointer. A frame larger than the guard
// page below a Linux stack then put the stack pointer beyond the guard, and
// the function wrote to whatever was mapped there: the build asked no
// compiler for probes. Every driver for a Linux target now passes
// -fstack-clash-protection (toolchain.StackProbeFlags), under which the
// frame is allocated a page at a time and each page is touched, so the
// first one that is not stack is the guard.
//
// The test reads the assembly: no Linux program is run here, and a run
// would show little, since what lies below a guard page is usually
// unmapped and the unprobed frame faults there too.

// stackProbeProgram is the review's shape: frame holds a local array of the
// given size and hands a span of it to a function that writes and reads it.
// frame is public, so the object keeps it for a caller that passes a seed
// the compiler does not know, and no optimization level folds the array
// away.
const stackProbeProgram = `fill: (s: [*]u8, seed: u32): u32 {
  k: u32 = 0
  t: u32 = 0
  x: u32 = seed
  while k < u32(4) {
    x = x * u32(1103515245) + u32(12345)
    s[x %% u32(4096)] = 7
    t = t + u32(s[(x + u32(1)) %% u32(4096)])
    k = k + u32(1)
  }
  t
}
pub frame: (seed: u32): u32 {
  big: [%d]u8
  fill(span(&big), seed)
}
main: (): i32 {
  n: u32 = frame(u32(12345))
  i32_bits_u32(n & u32(63))
}
`

// The three forms a frame's allocation takes in the assembly clang writes:
// a step of the stack pointer, and the probe that follows a step of one
// page. A step by a register is of a size the line does not show; it is a
// probed page when the next instruction touches the word at the stack
// pointer, and the whole frame otherwise.
var stackSteps = map[string]struct {
	step, probe *regexp.Regexp
}{
	target.ArchAmd64:   {regexp.MustCompile(`^subq \$(\d+), %rsp$`), regexp.MustCompile(`^(movq|orq) \$0, \(%rsp\)$`)},
	target.ArchArm64:   {regexp.MustCompile(`^sub sp, sp, #(\w+)(, lsl #12)?$`), regexp.MustCompile(`^(str|ldr) xzr, \[sp\]$`)},
	target.ArchRiscv64: {regexp.MustCompile(`^sub sp, sp, \w+$`), regexp.MustCompile(`^sd zero, 0\(sp\)$`)},
}

// stackAllocation reads the assembly of one unit and reports how its frames
// are allocated: the number of page steps that are followed by a probe, and
// the steps that move the stack pointer by more than a page, or by an
// amount the line does not show, without one.
func stackAllocation(arch, assembly string) (probed int, unprobed []string) {
	forms := stackSteps[arch]
	var instructions []string
	for _, line := range strings.Split(assembly, "\n") {
		line = " " + strings.Join(strings.Fields(line), " ")
		for _, comment := range []string{" # ", " // "} {
			if at := strings.Index(line, comment); at >= 0 {
				line = line[:at]
			}
		}
		line = strings.TrimSpace(line)
		if line == "" || strings.HasPrefix(line, ".") || strings.HasPrefix(line, "#") || strings.HasPrefix(line, "//") || strings.HasSuffix(line, ":") {
			continue // a directive, a comment or a label
		}
		instructions = append(instructions, line)
	}
	for i, line := range instructions {
		match := forms.step.FindStringSubmatch(line)
		if match == nil {
			continue
		}
		bytes := int64(-1) // a step by a register
		if len(match) > 1 {
			size, err := strconv.ParseInt(match[1], 0, 64)
			if err != nil {
				unprobed = append(unprobed, line)
				continue
			}
			bytes = size
			if len(match) > 2 && match[2] != "" {
				bytes <<= 12
			}
		}
		// The probe is the next instruction, or the one after a compare
		// that the scheduler put between the two.
		touched := false
		for _, next := range instructions[i+1 : min(i+3, len(instructions))] {
			touched = touched || forms.probe.MatchString(next)
		}
		switch {
		case touched && (bytes == 4096 || bytes < 0):
			probed++
		case bytes > 4096 || bytes < 0:
			unprobed = append(unprobed, line)
		}
	}
	return probed, unprobed
}

// A frame of 64 KiB and one of 1 MiB are allocated a page at a time, with a
// probe of every page, for the three Linux targets at every optimization
// level `oak build` passes. The compiler is zig whatever else the host has,
// so the assembly is one compiler's on every host; the arguments are the
// ones the resolved driver, the dialect and the level give a build. Without
// the flag in the driver's arguments each frame is one step with no probe,
// and the test fails. The 4 KiB frame of the review is not read: it is the
// residue of less than a page that the scheme leaves to the next store.
func TestCrossStackProbesLinuxTargets(t *testing.T) {
	zig, err := exec.LookPath("zig")
	if err != nil {
		t.Skip("zig is not on PATH; the cross-targets job has it")
	}
	onlyZig := func(name string) (string, error) {
		if name == "zig" {
			return zig, nil
		}
		return "", exec.ErrNotFound
	}
	noEnvironment := func(string) string { return "" }
	for _, tgt := range []target.Target{
		{OS: target.OSLinux, Arch: target.ArchRiscv64},
		{OS: target.OSLinux, Arch: target.ArchArm64},
		{OS: target.OSLinux, Arch: target.ArchAmd64},
	} {
		t.Run(tgt.String(), func(t *testing.T) {
			drv, err := toolchain.Resolve(tgt, toolchain.Options{}, onlyZig, noEnvironment)
			if err != nil || drv.Kind != "zig" {
				t.Fatalf("zig for %s: %+v %v", tgt, drv, err)
			}
			dir := t.TempDir()
			for _, size := range []int{65536, 1048576} {
				code, err := New().WithSource("frame.oak", fmt.Sprintf(stackProbeProgram, size)).WithTarget(tgt).EmitC().Get()
				if err != nil {
					t.Fatal(err)
				}
				cPath := filepath.Join(dir, fmt.Sprintf("frame%d.c", size))
				if err := os.WriteFile(cPath, []byte(code), 0o644); err != nil {
					t.Fatal(err)
				}
				for _, level := range []string{"-O0", "-O1", "-O2", "-O3"} {
					asmPath := filepath.Join(dir, fmt.Sprintf("frame%d%s.s", size, level))
					args := append(append([]string{}, drv.Args...), toolchain.SemanticFlags()...)
					args = append(args, level, "-S", "-o", asmPath, cPath)
					out, err := exec.Command(drv.Path, args...).CombinedOutput()
					if err != nil {
						t.Fatalf("%s %s: %v\n%s", drv.Command(), level, err, out)
					}
					if strings.Contains(string(out), "argument unused during compilation: '-fstack-clash-protection'") {
						t.Fatalf("this zig does not implement stack probes for %s (clang does from LLVM 20 for RISC-V): %s", tgt, out)
					}
					assembly, err := os.ReadFile(asmPath)
					if err != nil {
						t.Fatal(err)
					}
					probed, unprobed := stackAllocation(tgt.Arch, string(assembly))
					if probed == 0 || len(unprobed) != 0 {
						t.Errorf("%s %s, a frame of %d bytes: %d probed page steps, unprobed steps %q; the frame must be allocated a page at a time and every page touched\n%s", drv.Command(), level, size, probed, unprobed, strings.Join(args, " "))
					}
				}
			}
		})
	}
}

// What stackAllocation tells apart, on the prologues the three compilers
// were measured to write for a 64 KiB frame with the flag and without it.
func TestStackAllocationReadsPrologues(t *testing.T) {
	for _, c := range []struct {
		arch, name, assembly string
		probed, unprobed     int
	}{
		{target.ArchAmd64, "probed", "main:\n\tpushq\t%rbp\n\tmovq\t%rsp, %r11\n\tsubq\t$65536, %r11\n.LBB1_1:\n\tsubq\t$4096, %rsp\n\tmovq\t$0, (%rsp)\n\tcmpq\t%r11, %rsp\n\tjne\t.LBB1_1\n\tsubq\t$48, %rsp\n", 1, 0},
		{target.ArchAmd64, "gcc", "main:\n\tleaq\t-65536(%rsp), %r11\n.LPSRL0:\n\tsubq\t$4096, %rsp\n\torq\t$0, (%rsp)\n\tcmpq\t%r11, %rsp\n\tjne\t.LPSRL0\n", 1, 0},
		{target.ArchAmd64, "unprobed", "main:\n\tpushq\t%rbp\n\tsubq\t$65536, %rsp                  # imm = 0x10000\n\tleaq\t-65536(%rbp), %rdi\n", 0, 1},
		{target.ArchAmd64, "one page", "main:\n\tsubq\t$4096, %rsp\n\tleaq\t-4096(%rbp), %rdi\n", 0, 0},
		{target.ArchArm64, "probed", "main:\n\tsub\tx9, sp, #16, lsl #12\n.LBB1_1:\n\tsub\tsp, sp, #1, lsl #12\n\tcmp\tsp, x9\n\tstr\txzr, [sp]\n\tb.ne\t.LBB1_1\n\tsub\tsp, sp, #48\n", 1, 0},
		{target.ArchArm64, "probed by a load", "main:\n\tsub\tsp, sp, #1, lsl #12\n\tldr\txzr, [sp]\n", 1, 0},
		{target.ArchArm64, "unprobed", "main:\n\tmov\tx29, sp\n\tsub\tsp, sp, #16, lsl #12            // =65536\n\tmov\tx0, sp\n", 0, 1},
		{target.ArchRiscv64, "probed", "main:\n\taddi\tsp, sp, -496\n\tlui\ta0, 15\n\tsub\tt1, sp, a0\n\tlui\tt2, 1\n.LBB1_1:\n\tsub\tsp, sp, t2\n\tsd\tzero, 0(sp)\n\tbne\tsp, t1, .LBB1_1\n\taddi\tsp, sp, -2048\n", 1, 0},
		{target.ArchRiscv64, "unprobed", "main:\n\taddi\tsp, sp, -496\n\tlui\ta0, 16\n\taddi\ta0, a0, -464\n\tsub\tsp, sp, a0\n\tlui\ta0, 16\n", 0, 1},
	} {
		probed, unprobed := stackAllocation(c.arch, c.assembly)
		if probed != c.probed || len(unprobed) != c.unprobed {
			t.Errorf("%s, %s: %d probed page steps and unprobed steps %q, want %d and %d", c.arch, c.name, probed, unprobed, c.probed, c.unprobed)
		}
	}
}
