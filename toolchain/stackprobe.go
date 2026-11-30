package toolchain

import "github.com/SCKelemen/oak/target"

// Stack probes (docs/spec/90-backend.md §2c; review: redteam-memory-safety
// MS-16, c-backend CB-20). A C compiler allocates a frame by moving the
// stack pointer once. When the frame is larger than the guard the operating
// system keeps below the stack, the new stack pointer can lie beyond the
// guard, in whatever is mapped there, and the function then writes to
// memory that is not its stack without a fault: undefined behavior reached
// from a safe Oak program that declares a large local array. A compiler
// asked for stack probes allocates such a frame a page at a time and
// touches each page, so the first page that is not stack is the guard and
// the program ends in a fault there.
//
// What each compiler does was read from the assembly of the C Oak emits for
// a function with a 4 KiB, a 64 KiB and a 1 MiB local array, at -O0 to -O3
// (section 2c has the table; nothing was run for a Linux target):
//
//   - `zig cc` 0.16 (clang 21.1) and LLVM clang 23.1 for linux/arm64,
//     linux/amd64 and linux/riscv64: one subtraction of the whole frame and
//     no probe without -fstack-clash-protection; with it a loop that moves
//     the stack pointer by 4096 and touches the word there. clang's driver
//     implements the flag for a Linux target on x86-64 from release 11, on
//     AArch64 from 18 and on RISC-V from 20 (zig 0.15); one that does not
//     says `argument unused during compilation` and probes nothing.
//   - GNU gcc 16.2 for RISC-V: the same loop under the flag, whatever the
//     operating system. gcc for AArch64 assumes a guard of 64 KiB and
//     leaves a frame of up to 63 KiB unprobed unless
//     --param=stack-clash-protection-guard-size=12 names a guard of 4 KiB
//     (gcc 14's aarch64.cc; no AArch64 gcc was at hand to build with).
//   - Darwin: Apple clang, the host's cc, calls ___chkstk_darwin before
//     every frame of a page or more without being asked. zig cc and LLVM
//     clang for a Darwin target emit no probe, and no flag they take adds
//     one.
//   - Freestanding targets and WASI: zig cc and clang say `argument
//     unused`. A freestanding stack is its user's startup's, with no guard
//     the specification knows of.
//
// So the flag is passed for Linux targets and for no other: where clang
// does not implement it, it prints a warning for every build, and an Oak
// build passes no line of the C compiler through.

// StackProbeFlags returns the flags that make a C compiler probe a frame as
// it allocates it, for the targets that have them: Linux. They are the ones
// any gcc or clang takes. Resolve adds them to every driver it returns, the
// user's OAK_CC included, after OAK_CFLAGS; a caller that compiles for the
// host without Resolve (the test harness, whose compiler is --cc) adds
// them itself.
func StackProbeFlags(t target.Target) []string {
	if t.OS == target.OSLinux {
		return []string{"-fstack-clash-protection"}
	}
	return nil
}

// stackProbeFlags are StackProbeFlags and what one kind of driver needs
// beside them to probe every page. A GNU compiler for AArch64 is told that
// the guard is one 4 KiB page: its default there is 64 KiB, which is more
// than the 8 KiB a musl thread has. Only the driver that is known to be gcc
// is told: clang answers the parameter with `argument unused`, and what the
// host's cc and OAK_CC are is not known.
func stackProbeFlags(kind string, t target.Target) []string {
	flags := StackProbeFlags(t)
	if len(flags) != 0 && kind == "gnu" && t.Arch == target.ArchArm64 {
		flags = append(flags, "--param=stack-clash-protection-guard-size=12")
	}
	return flags
}
