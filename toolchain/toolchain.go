// Package toolchain chooses the C compiler that realizes an Oak build for a
// target (docs/spec/115-tooling.md §1, docs/spec/90-backend.md §2a). Oak
// emits C and drives a compiler; for a build to work from every host, the
// driver is resolved from what the host has, in a fixed order, and the
// result is an argv — an executable path and arguments — that exec runs
// directly, never through a shell.
package toolchain

import (
	"fmt"
	"os"
	"os/exec"
	"strings"

	"github.com/SCKelemen/oak/target"
)

// Driver is a resolved C compiler invocation for one target.
type Driver struct {
	// Kind names how the driver was found: "explicit" (OAK_CC), "host"
	// (cc for the host target), "zig" (zig cc), "clang" (a cross clang),
	// "gnu" (a target-prefixed gcc).
	Kind string
	// Path is the executable (resolved through the lookup), Args the
	// arguments that select the target, before the compilation's own.
	Path string
	Args []string
	// Static adds -static: Linux targets other than the host.
	Static bool
	// Object marks a freestanding build: compile to a relocatable object.
	Object bool
}

// Command spells the driver for diagnostics and cache keys.
func (d Driver) Command() string {
	return strings.Join(append([]string{d.Path}, d.Args...), " ")
}

// Lookup finds executables on the host: exec.LookPath in the tooling, a
// table in tests.
type Lookup func(name string) (string, error)

// Options are the build's attributes beyond the target.
type Options struct {
	// CPU names the processor (`--cpu`, OAKCPU) as zig cc spells one, or a
	// RISC-V ISA string; each driver is given its own spelling of it
	// (processorFlags). "" takes the target's default (target.DefaultCPU).
	CPU string
}

// Resolve chooses the driver for t. The order, first match wins:
//
//  1. OAK_CC — an explicit compiler executable, taken as already targeting
//     t; OAK_CFLAGS adds arguments (split on whitespace). The user's word.
//  2. cc on PATH when t is the host.
//  3. zig on PATH: `zig cc --target=<triple>` — one binary that targets
//     everything and carries musl, so a Linux cross build is static and
//     hermetic.
//  4. clang on PATH: `clang --target=<triple>`, with `--sysroot=$OAK_SYSROOT`
//     for a hosted target (a hosted cross build without a sysroot cannot
//     link, so clang is skipped without one); freestanding needs none.
//  5. A GNU cross compiler by the target's prefixes (`riscv64-linux-gnu-gcc`,
//     `riscv64-elf-gcc`).
//
// Freestanding targets always add -ffreestanding -nostdlib, drop unwind
// tables (no runtime to read them), and compile to a relocatable object.
// Linux targets add -fstack-clash-protection for every driver, OAK_CC
// included, and the 4 KiB guard size for a GNU AArch64 compiler
// (stackProbeFlags). WASI targets link with -Wl,--strip-debug.
// A processor (opts.CPU, else OAKCPU, else the target's default) is spelled
// for the driver that was found (processorFlags), so every driver builds
// the same instruction set and float ABI; one that cannot be told the
// processor is an error that names a driver that can. An explicit OAK_CC is
// given nothing: its target is the user's word, OAK_CFLAGS included.
func Resolve(t target.Target, opts Options, look Lookup, getenv func(string) string) (Driver, error) {
	description, err := t.Describe()
	if err != nil {
		return Driver{}, err
	}
	if description.Backend != target.BackendC {
		return Driver{}, fmt.Errorf("%s uses Oak's %s emitter, not a C toolchain", t, description.Backend)
	}
	if look == nil {
		look = exec.LookPath
	}
	if getenv == nil {
		getenv = os.Getenv
	}
	cpu := opts.CPU
	if cpu == "" {
		cpu = getenv("OAKCPU")
	}
	if cpu == "" {
		cpu = t.DefaultCPU()
	}
	finish := func(d Driver) (Driver, error) {
		if d.Kind != "explicit" {
			flags, err := processorFlags(d.Kind, t, cpu)
			if err != nil {
				return Driver{}, err
			}
			d.Args = append(d.Args, flags...)
		}
		if t.Freestanding() {
			d.Object = true
			d.Args = append(d.Args, "-ffreestanding", "-nostdlib", "-fno-unwind-tables", "-fno-asynchronous-unwind-tables", "-DOAK_FREESTANDING")
			if t.Arch == target.ArchRiscv64 || t.Arch == target.ArchRiscv32 {
				// A freestanding object links at the user's address (RAM at
				// 0x80000000 on the virt machines): the medium-any code model
				// addresses relative to pc, medlow cannot reach past 2 GiB.
				d.Args = append(d.Args, "-mcmodel=medany")
			}
		} else if t.StaticLink() && !t.IsHost() {
			d.Static = true
		}
		// A frame is probed as it is allocated where the target has a guard
		// page below the stack and its compilers implement the probe
		// (stackprobe.go). This follows OAK_CFLAGS, as the dialect does, so
		// an argument there does not take it from a build.
		d.Args = append(d.Args, stackProbeFlags(d.Kind, t)...)
		if t.WASI() && d.Kind != "explicit" {
			// wasi-libc's objects carry DWARF: about 900 KB of a 1.5 MB
			// module that is 22 KB without it. OAK_CC with OAK_CFLAGS keeps
			// debug information when it is wanted.
			d.Args = append(d.Args, "-Wl,--strip-debug")
		}
		return d, nil
	}
	if cc := getenv("OAK_CC"); cc != "" {
		path, err := look(cc)
		if err != nil {
			return Driver{}, fmt.Errorf("OAK_CC=%s: %v", cc, err)
		}
		return finish(Driver{Kind: "explicit", Path: path, Args: strings.Fields(getenv("OAK_CFLAGS"))})
	}
	if t.IsHost() {
		if path, err := look("cc"); err == nil {
			return finish(Driver{Kind: "host", Path: path})
		}
	}
	if path, err := look("zig"); err == nil {
		return finish(Driver{Kind: "zig", Path: path, Args: []string{"cc", "--target=" + t.ZigTriple()}})
	}
	if path, err := look("clang"); err == nil {
		args := []string{"--target=" + t.LLVMTriple()}
		if sysroot := getenv("OAK_SYSROOT"); sysroot != "" {
			args = append(args, "--sysroot="+sysroot)
		}
		if t.Freestanding() || getenv("OAK_SYSROOT") != "" || t.IsHost() {
			return finish(Driver{Kind: "clang", Path: path, Args: args})
		}
	}
	for _, prefix := range t.GNUPrefixes() {
		if path, err := look(prefix + "gcc"); err == nil {
			return finish(Driver{Kind: "gnu", Path: path})
		}
	}
	if t.IsHost() {
		return Driver{}, fmt.Errorf("no C compiler (cc, zig, clang) on PATH; use --emit-c to write C instead, or set OAK_CC")
	}
	return Driver{}, fmt.Errorf("no C compiler on this host can target %s: install zig (one compiler for every target), a clang with OAK_SYSROOT pointing at a %s sysroot, or a GNU cross compiler (%s); or set OAK_CC to one that already targets it", t, t, strings.Join(prefixedNames(t), ", "))
}

// AcceptsLockedAtomics reports whether the C build will define
// OAK_ATOMIC_ACCEPT_LOCKED, the audited opt-out from lock-free admission
// (docs/spec/65-machine-memory.md §6): the define is in OAK_CFLAGS, which
// reaches the compiler only when OAK_CC names it. A nil getenv reads the
// process environment.
func AcceptsLockedAtomics(getenv func(string) string) bool {
	if getenv == nil {
		getenv = os.Getenv
	}
	if getenv("OAK_CC") == "" {
		return false
	}
	for _, flag := range strings.Fields(getenv("OAK_CFLAGS")) {
		if flag == "-DOAK_ATOMIC_ACCEPT_LOCKED" || strings.HasPrefix(flag, "-DOAK_ATOMIC_ACCEPT_LOCKED=") {
			return true
		}
	}
	return false
}

// processorFlags spells the build's processor for one driver
// (docs/spec/90-backend.md §2a; review: targets-rv64-cross F3). A processor
// is written as zig cc spells it, a name and `+feature` suffixes
// (`cortex_m4`, `generic_rv64+m+v`), or, for RISC-V, as an ISA string
// (`rv64gcv`). zig takes its own spelling as written. clang and a GNU
// compiler spell the same processor otherwise, and what a spelling would
// leave to a driver's defaults is stated, so the object has one instruction
// set and one float ABI whichever driver PATH holds:
//
//   - Cortex-M: the name with hyphens, and the soft-float ABI without FPU
//     instructions, which is what zig's `thumb-freestanding-eabi` selects.
//     clang's default for `-none-eabi` is softfp, which uses the FPU a
//     Cortex-M4 leaves disabled at reset. A GNU compiler is also told
//     Thumb: its default is the Arm instruction set, which no Cortex-M has.
//   - RISC-V: `-march` and `-mabi` from the extensions the selector names
//     (riscvProcessorFlags).
//   - AArch64: the name with hyphens (`cortex-a53`). x86-64: `-march`, the
//     only spelling clang takes there.
//
// The host's own cc takes the same spelling as clang and a GNU compiler,
// which share it. A driver that cannot be told the processor is refused
// with an error that names one that can; nothing is left to a default that
// differs between drivers.
func processorFlags(kind string, t target.Target, cpu string) ([]string, error) {
	if cpu == "" {
		return nil, nil
	}
	if t.Arch == target.ArchRiscv64 || t.Arch == target.ArchRiscv32 {
		return riscvProcessorFlags(kind, t, cpu)
	}
	if kind == "zig" {
		return []string{"-mcpu=" + cpu}, nil
	}
	hyphenated := strings.ReplaceAll(cpu, "_", "-")
	switch t.Arch {
	case target.ArchArm:
		flags := []string{"-mcpu=" + hyphenated}
		if kind == "gnu" {
			flags = append(flags, "-mthumb")
		}
		return append(flags, "-mfloat-abi=soft"), nil
	case target.ArchArm64:
		return []string{"-mcpu=" + hyphenated}, nil
	case target.ArchAmd64:
		if strings.Contains(cpu, "+") {
			return nil, fmt.Errorf("the processor %s: %s has no spelling for feature suffixes on %s, where each is a flag of its own: build with zig, which takes the processor as written, or name a processor without them", cpu, driverNoun(kind), t)
		}
		return []string{"-march=" + hyphenated}, nil
	}
	return []string{"-mcpu=" + cpu}, nil
}

// riscvLetters are the single-letter extensions Oak reads from a RISC-V
// processor selector (target.CPUFeatures), in the canonical order of an
// ISA string.
const riscvLetters = "mafdcv"

// riscvProcessor is a RISC-V processor selector, read.
type riscvProcessor struct {
	// named is a core by name (`sifive_u74`): its extensions are the
	// driver's to know, not Oak's.
	named bool
	// has are the extensions of riscvLetters the selector names.
	has map[byte]bool
	// other are the extensions it names that Oak does not read, as zig
	// spells a feature (`zba`, `b`), in the order written.
	other []string
	// zig is the processor as zig cc's -mcpu takes it.
	zig string
}

// readRISCVProcessor reads a selector for t: `generic_rv64` with feature
// suffixes, an ISA string (`rv64imac`, `rv64gcv`, `rv64gc_zba`; `g` stands
// for imafd, as target.CPUFeatures reads it), or a core's name.
func readRISCVProcessor(t target.Target, cpu string) (riscvProcessor, error) {
	xlen, otherXlen := "64", "32"
	if t.Arch == target.ArchRiscv32 {
		xlen, otherXlen = "32", "64"
	}
	lower := strings.ToLower(strings.TrimSpace(cpu))
	p := riscvProcessor{has: map[byte]bool{}, zig: cpu}
	note := func(extension string) {
		if len(extension) == 1 && strings.Contains(riscvLetters, extension) {
			p.has[extension[0]] = true
		} else if extension != "" {
			p.other = append(p.other, extension)
		}
	}
	base, suffixes, _ := strings.Cut(lower, "+")
	isa := strings.HasPrefix(base, "rv"+xlen)
	switch {
	case base == "generic_rv"+otherXlen || strings.HasPrefix(base, "rv"+otherXlen):
		return p, fmt.Errorf("the processor %s is RV%s, and %s is RV%s", cpu, otherXlen, t, xlen)
	case base == "generic_rv"+xlen:
	case isa:
		if strings.Contains(lower, "-") {
			return p, fmt.Errorf("the processor %s: an ISA string names the extensions a processor has; one that removes a feature is written as zig spells it, generic_rv%s and its suffixes", cpu, xlen)
		}
		letters, rest, _ := strings.Cut(base[4:], "_")
		for i := 0; i < len(letters); i++ {
			switch letter := letters[i]; letter {
			case 'i':
			case 'g':
				for _, implied := range []byte("mafd") {
					p.has[implied] = true
				}
			default:
				note(string(letter))
			}
		}
		if rest != "" {
			for _, extension := range strings.Split(rest, "_") {
				note(extension)
			}
		}
	default:
		p.named = true
		return p, nil
	}
	if suffixes != "" {
		for _, feature := range strings.Split(suffixes, "+") {
			note(feature)
		}
	}
	if isa {
		// zig cc has no ISA strings: the same extensions on its generic
		// processor, the ones Oak reads first, then the rest as written.
		p.zig = "generic_rv" + xlen
		for i := 0; i < len(riscvLetters); i++ {
			if p.has[riscvLetters[i]] {
				p.zig += "+" + riscvLetters[i:i+1]
			}
		}
		for _, extension := range p.other {
			p.zig += "+" + extension
		}
	}
	return p, nil
}

// riscvProcessorFlags spells a RISC-V processor for a driver. zig takes its
// own spelling: `generic_rv64+m+v` as written, an ISA string as the generic
// processor with the string's extensions. clang and a GNU compiler take
// `-march` and `-mabi`, and the ABI is the one zig derives from the same
// extensions, so the three agree: lp64d (ilp32d) with the D extension or
// with V, which implies it; lp64f with F alone; lp64 with neither. Left to
// itself a GNU compiler uses the ABI it was configured with, whatever the
// processor.
//
// Two selectors have no such spelling. An extension Oak does not read
// (`+zba`) may itself imply F or D, so Oak cannot state the ABI: zig builds
// it, clang and a GNU compiler are refused. A core named without its
// extensions (`sifive_u74`) is in LLVM's processor table, which zig and
// clang share, and a GNU compiler has its own: clang is given the name, a
// GNU compiler is refused.
func riscvProcessorFlags(kind string, t target.Target, cpu string) ([]string, error) {
	p, err := readRISCVProcessor(t, cpu)
	if err != nil {
		return nil, err
	}
	if kind == "zig" {
		return []string{"-mcpu=" + p.zig}, nil
	}
	xlen, abi := "64", "lp64"
	if t.Arch == target.ArchRiscv32 {
		xlen, abi = "32", "ilp32"
	}
	if p.named {
		if kind == "gnu" {
			return nil, fmt.Errorf("the processor %s is named without its extensions, which Oak does not know, and a GNU compiler has to be told the float ABI they imply: build with zig or clang, which share one processor table, or spell the instruction set (--cpu rv%sgc)", cpu, xlen)
		}
		if strings.Contains(cpu, "+") {
			return nil, fmt.Errorf("the processor %s: %s takes a named processor without feature suffixes: build with zig, which takes the processor as written, or spell the instruction set (--cpu rv%sgc)", cpu, driverNoun(kind), xlen)
		}
		return []string{"-mcpu=" + strings.ReplaceAll(strings.TrimSpace(cpu), "_", "-")}, nil
	}
	if len(p.other) != 0 || strings.Contains(cpu, "-") {
		what := "removes a feature"
		if len(p.other) != 0 {
			what = "names " + strings.Join(p.other, ", ") + ", which Oak does not read"
		}
		return nil, fmt.Errorf("the processor %s %s, so the float ABI it implies is not Oak's to state for %s: build with zig, which takes the processor as written, or name only the extensions m, a, f, d, c and v", cpu, what, driverNoun(kind))
	}
	march := "rv" + xlen + "i"
	for i := 0; i < len(riscvLetters); i++ {
		if p.has[riscvLetters[i]] {
			march += riscvLetters[i : i+1]
		}
	}
	switch {
	case p.has['d'] || p.has['v']:
		abi += "d"
	case p.has['f']:
		abi += "f"
	}
	return []string{"-march=" + march, "-mabi=" + abi}, nil
}

// driverNoun names a driver kind in an error.
func driverNoun(kind string) string {
	switch kind {
	case "clang":
		return "clang"
	case "gnu":
		return "a GNU compiler"
	}
	return "the host's cc"
}

func prefixedNames(t target.Target) []string {
	var names []string
	for _, prefix := range t.GNUPrefixes() {
		names = append(names, prefix+"gcc")
	}
	if len(names) == 0 {
		names = []string{"none for " + t.OS}
	}
	return names
}

// Emulator runs a cross-built executable on the host (docs/spec/90-backend.md
// §2a): an argv prefix — the emulator and its arguments — to which the
// binary and the program's own arguments are appended.
type Emulator struct {
	Kind string // "explicit" (OAK_EMULATOR), "qemu", "wasmtime"
	Path string
	Args []string
}

// Command spells the emulator for diagnostics.
func (e Emulator) Command() string {
	return strings.Join(append([]string{e.Path}, e.Args...), " ")
}

// ResolveEmulator chooses how `oak run --target` executes a binary for t.
// The host target needs none (a nil emulator, no error). A foreign Linux
// target runs through `OAK_EMULATOR` (an executable, its arguments from
// `OAK_EMULATOR_ARGS` split on whitespace), else QEMU's user-mode
// emulator by architecture (`qemu-riscv64`, `qemu-aarch64`, `qemu-x86_64`,
// or the `-static` spellings distributions install) — a static musl binary
// needs no sysroot. A WASI module runs through Wasmtime with the working
// directory preopened (`wasmtime run --dir=.`). A foreign Darwin or
// freestanding target cannot be run from the tooling and is refused.
func ResolveEmulator(t target.Target, look Lookup, getenv func(string) string) (*Emulator, error) {
	if look == nil {
		look = exec.LookPath
	}
	if getenv == nil {
		getenv = os.Getenv
	}
	if t.IsHost() {
		return nil, nil
	}
	if name := getenv("OAK_EMULATOR"); name != "" {
		path, err := look(name)
		if err != nil {
			return nil, fmt.Errorf("OAK_EMULATOR=%s: %v", name, err)
		}
		return &Emulator{Kind: "explicit", Path: path, Args: strings.Fields(getenv("OAK_EMULATOR_ARGS"))}, nil
	}
	if t.WASI() {
		if path, err := look("wasmtime"); err == nil {
			return &Emulator{Kind: "wasmtime", Path: path, Args: []string{"run", "--dir=."}}, nil
		}
		return nil, fmt.Errorf("cannot run a %s module on this %s host: no WASI runtime on PATH (install Wasmtime, https://wasmtime.dev, or set OAK_EMULATOR)", t, target.Host())
	}
	if t.OS != target.OSLinux {
		if t.Freestanding() {
			return nil, fmt.Errorf("a %s build is a relocatable object for your own startup and machine; run it under your own emulator harness (compiler/e2e_mcu_test.go is the shape)", t)
		}
		return nil, fmt.Errorf("cannot run a %s program on this %s host: no user-mode emulator exists for it (set OAK_EMULATOR to one)", t, target.Host())
	}
	for _, name := range qemuUserNames(t) {
		if path, err := look(name); err == nil {
			return &Emulator{Kind: "qemu", Path: path}, nil
		}
	}
	return nil, fmt.Errorf("cannot run a %s program on this %s host: no user-mode emulator on PATH (install QEMU's user-mode emulators — %s — or set OAK_EMULATOR)", t, target.Host(), strings.Join(qemuUserNames(t), ", "))
}

// qemuUserNames are QEMU's user-mode emulator names for a Linux target.
func qemuUserNames(t target.Target) []string {
	arch := map[string]string{target.ArchArm64: "aarch64", target.ArchAmd64: "x86_64", target.ArchRiscv64: "riscv64"}[t.Arch]
	if arch == "" {
		return nil
	}
	return []string{"qemu-" + arch, "qemu-" + arch + "-static"}
}
