package codegen

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// The dispatch probe and the C library (docs/spec/93-simd.md section 6.1;
// review: targets-rv64-cross F2). The emitted C is compiled under -std=c99
// with no feature-test macro (toolchain.SemanticFlags), where the
// <unistd.h> of glibc and of musl declares no `syscall`. The linux/riscv64
// probe called it, so every program with a dispatched function stopped in
// the C compiler for that target: "call to undeclared function 'syscall'".
// The probe now declares what it calls under Oak's own identifier, bound to
// the symbol by an assembler label, as an extern binding is declared
// (docs/spec/92-ffi.md section 2.3) and as the host boundary declares
// write. It includes no header for the call and depends on no macro.
func TestDispatchProbeDeclaresWhatItCalls(t *testing.T) {
	generated := generateSourceC(t, aarch64DispatchSource)
	start := strings.Index(generated, "#elif defined(__riscv) && defined(__linux__)")
	if start < 0 {
		t.Fatalf("no linux/riscv64 probe in the generated C:\n%s", generated)
	}
	probe := generated[start:]
	probe = probe[:strings.Index(probe, "#else")]
	for _, want := range []string{
		`extern long oak_host_libc_syscall(long number, ...) __asm__("syscall");`,
		"if (oak_host_libc_syscall(258, &pair, (size_t)1, (size_t)0, (void *)0, 0u) == 0 && (pair.value & 4u)) { f |= OAK_CPU_RVV; }",
	} {
		if !strings.Contains(probe, want) {
			t.Errorf("the linux/riscv64 probe lacks %q:\n%s", want, probe)
		}
	}
	// Nothing of the probe is left to a header: no include, and no call
	// under the C library's own name.
	for _, forbidden := range []string{"#include", " syscall(", "\tsyscall("} {
		if strings.Contains(probe, forbidden) {
			t.Errorf("the linux/riscv64 probe holds %q:\n%s", forbidden, probe)
		}
	}
	// And nothing to a feature-test macro, which would change what every
	// other header of the unit declares.
	for _, macro := range []string{"_GNU_SOURCE", "_DEFAULT_SOURCE", "_BSD_SOURCE", "_POSIX_C_SOURCE"} {
		if strings.Contains(generated, "#define "+macro) {
			t.Errorf("a program that only dispatches defines %s", macro)
		}
	}
	// The other hosted probes: Darwin's declares its function itself, and
	// <sys/auxv.h> declares getauxval whatever the macros.
	for _, want := range []string{
		"extern int sysctlbyname(const char *name, void *oldp, size_t *oldlenp, void *newp, size_t newlen);",
		"#include <sys/auxv.h>",
		"unsigned long hwcap = getauxval(16), hwcap2 = getauxval(26);",
	} {
		if !strings.Contains(generated, want) {
			t.Errorf("the generated C lacks %q", want)
		}
	}
}

// The probe compiles for every Linux target against the headers of both C
// libraries, under the dialect the drivers pass: zig carries musl's headers
// and glibc's. Compiled, not linked or run: the cross suite of package
// compiler links the program and runs it under an emulator
// (TestCrossDispatchProbeLinuxRISCV64).
func TestDispatchProbeCompilesForLinuxTargets(t *testing.T) {
	zig, err := exec.LookPath("zig")
	if err != nil {
		t.Skip("zig is not on PATH")
	}
	generated := generateSourceC(t, aarch64DispatchSource)
	dir := t.TempDir()
	source := filepath.Join(dir, "dispatch.c")
	if err := os.WriteFile(source, []byte(generated), 0o600); err != nil {
		t.Fatal(err)
	}
	for _, triple := range []string{
		"riscv64-linux-musl", "riscv64-linux-gnu",
		"aarch64-linux-musl", "aarch64-linux-gnu",
		"x86_64-linux-musl", "x86_64-linux-gnu",
	} {
		t.Run(triple, func(t *testing.T) {
			out, err := exec.Command(zig, "cc", "--target="+triple, "-std=c99", "-ffp-contract=off", "-O1",
				"-Werror=implicit-function-declaration", "-Wno-parentheses-equality",
				"-c", source, "-o", filepath.Join(dir, triple+".o")).CombinedOutput()
			if err != nil {
				t.Fatalf("zig cc --target=%s: %v\n%s", triple, err, out)
			}
		})
	}
}
