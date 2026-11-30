package toolchain

import (
	"errors"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/target"
)

func TestTargetDescriptionRejectsUnsupportedExplicitToolchain(t *testing.T) {
	_, err := Resolve(target.Target{OS: "unknown", Arch: "unknown"}, Options{},
		func(string) (string, error) { t.Fatal("unsupported target reached tool lookup"); return "", nil },
		func(string) string { return "/tools/cc" })
	if err == nil {
		t.Fatal("explicit C compiler bypassed target description")
	}
}

func lookupOf(names ...string) Lookup {
	return func(name string) (string, error) {
		for _, n := range names {
			if n == name {
				return "/tools/" + name, nil
			}
		}
		return "", errors.New("not found")
	}
}

func envOf(pairs map[string]string) func(string) string {
	return func(k string) string { return pairs[k] }
}

func TestResolveOrder(t *testing.T) {
	if _, err := Resolve(target.Target{OS: target.OSCore, Arch: target.ArchWasm32}, Options{}, lookupOf("zig", "cc"), envOf(nil)); err == nil {
		t.Fatal("Wasm selected a C toolchain")
	}
	rv := target.Target{OS: target.OSLinux, Arch: target.ArchRiscv64}
	none := envOf(nil)
	// Explicit OAK_CC wins over everything and is taken as targeting rv. A
	// Linux target's driver asks for stack probes, this one after
	// OAK_CFLAGS (stackprobe.go).
	d, err := Resolve(rv, Options{}, lookupOf("mycc", "zig", "cc"), envOf(map[string]string{"OAK_CC": "mycc", "OAK_CFLAGS": "-march=rv64gc -mabi=lp64d"}))
	if err != nil || d.Kind != "explicit" || d.Path != "/tools/mycc" || strings.Join(d.Args, " ") != "-march=rv64gc -mabi=lp64d -fstack-clash-protection" || !d.Static {
		t.Fatalf("explicit: %+v %v", d, err)
	}
	if _, err := Resolve(rv, Options{}, lookupOf(), envOf(map[string]string{"OAK_CC": "missing"})); err == nil {
		t.Fatal("a missing OAK_CC must fail, not fall through")
	}
	// zig before clang before gnu.
	d, err = Resolve(rv, Options{}, lookupOf("cc", "zig", "clang", "riscv64-linux-gnu-gcc"), none)
	if err != nil || d.Kind != "zig" || strings.Join(d.Args, " ") != "cc --target=riscv64-linux-musl -fstack-clash-protection" || !d.Static || d.Object {
		t.Fatalf("zig: %+v %v", d, err)
	}
	// clang for a hosted cross target needs a sysroot.
	if d, err = Resolve(rv, Options{}, lookupOf("cc", "clang", "riscv64-linux-gnu-gcc"), none); err != nil || d.Kind != "gnu" || d.Path != "/tools/riscv64-linux-gnu-gcc" {
		t.Fatalf("clang without sysroot must yield to gnu: %+v %v", d, err)
	}
	d, err = Resolve(rv, Options{}, lookupOf("cc", "clang"), envOf(map[string]string{"OAK_SYSROOT": "/sysroots/rv"}))
	if err != nil || d.Kind != "clang" || strings.Join(d.Args, " ") != "--target=riscv64-unknown-linux-musl --sysroot=/sysroots/rv -fstack-clash-protection" {
		t.Fatalf("clang with sysroot: %+v %v", d, err)
	}
	// Nothing: a definite refusal naming what to install.
	if _, err := Resolve(rv, Options{}, lookupOf("cc"), none); err == nil || !strings.Contains(err.Error(), "zig") || !strings.Contains(err.Error(), "riscv64-linux-gnu-gcc") {
		t.Fatalf("refusal: %v", err)
	}
	// The host target takes cc first, never static.
	host := target.Host()
	if host.Supported() {
		d, err = Resolve(host, Options{}, lookupOf("cc", "zig"), none)
		if err != nil || d.Kind != "host" || d.Static {
			t.Fatalf("host: %+v %v", d, err)
		}
	}
	// Freestanding: an object, no libc, clang needs no sysroot.
	bare := target.Target{OS: target.OSFreestanding, Arch: target.ArchRiscv64}
	d, err = Resolve(bare, Options{}, lookupOf("cc", "clang"), none)
	if err != nil || d.Kind != "clang" || !d.Object || d.Static || !strings.Contains(strings.Join(d.Args, " "), "-march=rv64im -mabi=lp64 -ffreestanding -nostdlib -fno-unwind-tables -fno-asynchronous-unwind-tables -DOAK_FREESTANDING -mcmodel=medany") {
		t.Fatalf("freestanding clang rv64: %+v %v", d, err)
	}
	d, err = Resolve(bare, Options{}, lookupOf("riscv64-elf-gcc"), none)
	if err != nil || d.Kind != "gnu" || !strings.Contains(strings.Join(d.Args, " "), "-march=rv64im -mabi=lp64") || strings.Contains(strings.Join(d.Args, " "), "-mcpu") {
		t.Fatalf("freestanding gnu rv64 must emit -march=rv64im -mabi=lp64: %+v %v", d, err)
	}
	// ISA string `--cpu rv64gcv` translates to zig's generic_rv64+... form and
	// to -march/-mabi on clang and GNU.
	if d, err = Resolve(bare, Options{CPU: "rv64gcv"}, lookupOf("zig"), none); err != nil || !strings.Contains(strings.Join(d.Args, " "), "-mcpu=generic_rv64+m+a+f+d+c+v") {
		t.Fatalf("zig rv64gcv translation: %+v %v", d, err)
	}
	if d, err = Resolve(bare, Options{CPU: "rv64gcv"}, lookupOf("clang"), none); err != nil || !strings.Contains(strings.Join(d.Args, " "), "-march=rv64imafdcv -mabi=lp64d") {
		t.Fatalf("clang rv64gcv: %+v %v", d, err)
	}
	// Microcontrollers: the Cortex-M default, an explicit processor, the
	// environment, and clang/GNU hyphenated spellings.
	mcu := target.Target{OS: target.OSFreestanding, Arch: target.ArchArm}
	d, err = Resolve(mcu, Options{}, lookupOf("zig"), none)
	if err != nil || strings.Join(d.Args, " ") != "cc --target=thumb-freestanding-eabi -mcpu=cortex_m4 -ffreestanding -nostdlib -fno-unwind-tables -fno-asynchronous-unwind-tables -DOAK_FREESTANDING" || !d.Object {
		t.Fatalf("cortex-m default: %+v %v", d, err)
	}
	if d, err = Resolve(mcu, Options{}, lookupOf("clang"), none); err != nil || d.Kind != "clang" || !strings.Contains(strings.Join(d.Args, " "), "-mcpu=cortex-m4") {
		t.Fatalf("clang arm spelling must use hyphen: %+v %v", d, err)
	}
	if d, _ = Resolve(mcu, Options{CPU: "cortex_m0"}, lookupOf("zig"), none); !strings.Contains(strings.Join(d.Args, " "), "-mcpu=cortex_m0") {
		t.Fatalf("explicit cpu: %+v", d)
	}
	if d, _ = Resolve(mcu, Options{}, lookupOf("zig"), envOf(map[string]string{"OAKCPU": "cortex_m33"})); !strings.Contains(strings.Join(d.Args, " "), "-mcpu=cortex_m33") {
		t.Fatalf("OAKCPU: %+v", d)
	}
	if d, _ = Resolve(mcu, Options{CPU: "cortex_m7"}, lookupOf("arm-none-eabi-gcc"), none); d.Kind != "gnu" || !strings.Contains(strings.Join(d.Args, " "), "-mcpu=cortex-m7") {
		t.Fatalf("gnu arm spelling: %+v", d)
	}
	rv32 := target.Target{OS: target.OSFreestanding, Arch: target.ArchRiscv32}
	if d, _ = Resolve(rv32, Options{}, lookupOf("zig"), none); !strings.Contains(strings.Join(d.Args, " "), "--target=riscv32-freestanding-none -mcpu=generic_rv32+m") {
		t.Fatalf("rv32 zig: %+v", d)
	}
	if d, err = Resolve(rv32, Options{}, lookupOf("riscv64-elf-gcc"), none); err != nil || d.Kind != "gnu" || !strings.Contains(strings.Join(d.Args, " "), "-march=rv32im -mabi=ilp32") {
		t.Fatalf("rv32 multilib gnu: %+v %v", d, err)
	}
	// An explicit OAK_CC is never second-guessed with a processor flag.
	if d, _ = Resolve(mcu, Options{CPU: "cortex_m0"}, lookupOf("mycc"), envOf(map[string]string{"OAK_CC": "mycc"})); strings.Contains(strings.Join(d.Args, " "), "-mcpu") {
		t.Fatalf("explicit compiler got a cpu flag: %+v", d)
	}
}

func TestResolveEmulator(t *testing.T) {
	rv := target.Target{OS: target.OSLinux, Arch: target.ArchRiscv64}
	none := envOf(nil)
	if e, err := ResolveEmulator(target.Host(), lookupOf(), none); e != nil || err != nil {
		t.Fatalf("the host needs no emulator: %+v %v", e, err)
	}
	e, err := ResolveEmulator(rv, lookupOf("qemu-riscv64-static", "qemu-riscv64"), none)
	if err != nil || e.Kind != "qemu" || e.Path != "/tools/qemu-riscv64" {
		t.Fatalf("qemu: %+v %v", e, err)
	}
	if e, err = ResolveEmulator(rv, lookupOf("qemu-riscv64-static"), none); err != nil || e.Path != "/tools/qemu-riscv64-static" {
		t.Fatalf("qemu static spelling: %+v %v", e, err)
	}
	e, err = ResolveEmulator(rv, lookupOf("myemu"), envOf(map[string]string{"OAK_EMULATOR": "myemu", "OAK_EMULATOR_ARGS": "-cpu rv64 -L /sysroot"}))
	if err != nil || e.Kind != "explicit" || strings.Join(e.Args, " ") != "-cpu rv64 -L /sysroot" {
		t.Fatalf("explicit: %+v %v", e, err)
	}
	if _, err := ResolveEmulator(rv, lookupOf(), envOf(map[string]string{"OAK_EMULATOR": "missing"})); err == nil {
		t.Fatal("a missing OAK_EMULATOR must fail, not fall through")
	}
	if _, err := ResolveEmulator(rv, lookupOf("cc"), none); err == nil || !strings.Contains(err.Error(), "qemu-riscv64") {
		t.Fatalf("refusal names the emulators: %v", err)
	}
	if target.Host().OS != target.OSDarwin {
		if _, err := ResolveEmulator(target.Target{OS: target.OSDarwin, Arch: target.ArchArm64}, lookupOf("qemu-aarch64"), none); err == nil {
			t.Fatal("a foreign Darwin target has no user-mode emulator")
		}
	}
	if _, err := ResolveEmulator(target.Target{OS: target.OSFreestanding, Arch: target.ArchArm}, lookupOf("qemu-arm"), none); err == nil || !strings.Contains(err.Error(), "relocatable object") {
		t.Fatalf("freestanding refusal: %v", err)
	}
}

// A WASI module compiles through zig's bundled wasi-libc, or through clang
// with a wasi-libc sysroot, and runs through Wasmtime unless OAK_EMULATOR
// names another runtime.
func TestWASIToolchain(t *testing.T) {
	wasi := target.Target{OS: target.OSWasip1, Arch: target.ArchWasm32}
	none := envOf(nil)
	d, err := Resolve(wasi, Options{}, lookupOf("cc", "zig", "clang"), none)
	if err != nil || d.Kind != "zig" || strings.Join(d.Args, " ") != "cc --target=wasm32-wasi -Wl,--strip-debug" || d.Static || d.Object {
		t.Fatalf("zig driver: %+v, %v", d, err)
	}
	if _, err := Resolve(wasi, Options{}, lookupOf("cc", "clang"), none); err == nil {
		t.Fatal("clang without a wasi-libc sysroot cannot link a WASI module")
	}
	d, err = Resolve(wasi, Options{}, lookupOf("clang"), envOf(map[string]string{"OAK_SYSROOT": "/opt/wasi-sysroot"}))
	if err != nil || d.Kind != "clang" || strings.Join(d.Args, " ") != "--target=wasm32-wasip1 --sysroot=/opt/wasi-sysroot -Wl,--strip-debug" {
		t.Fatalf("clang driver: %+v, %v", d, err)
	}
	e, err := ResolveEmulator(wasi, lookupOf("wasmtime", "qemu-aarch64"), none)
	if err != nil || e.Kind != "wasmtime" || e.Path != "/tools/wasmtime" || strings.Join(e.Args, " ") != "run --dir=." {
		t.Fatalf("wasmtime: %+v, %v", e, err)
	}
	if _, err := ResolveEmulator(wasi, lookupOf("qemu-aarch64"), none); err == nil || !strings.Contains(err.Error(), "Wasmtime") {
		t.Fatalf("missing runtime: %v", err)
	}
	e, err = ResolveEmulator(wasi, lookupOf("node"), envOf(map[string]string{"OAK_EMULATOR": "node", "OAK_EMULATOR_ARGS": "run-wasi.mjs"}))
	if err != nil || e.Kind != "explicit" || strings.Join(e.Args, " ") != "run-wasi.mjs" {
		t.Fatalf("OAK_EMULATOR: %+v, %v", e, err)
	}
}

// The lock-free admission opt-out is a define in OAK_CFLAGS, which reaches
// a compiler only when OAK_CC names it (docs/spec/65-machine-memory.md §6).
func TestResolveAcceptsLockedAtomics(t *testing.T) {
	for _, c := range []struct {
		env  map[string]string
		want bool
	}{
		{nil, false},
		{map[string]string{"OAK_CFLAGS": "-DOAK_ATOMIC_ACCEPT_LOCKED"}, false},
		{map[string]string{"OAK_CC": "riscv64-elf-gcc"}, false},
		{map[string]string{"OAK_CC": "riscv64-elf-gcc", "OAK_CFLAGS": "-O2 -DOAK_ATOMIC_ACCEPT_LOCKED"}, true},
		{map[string]string{"OAK_CC": "riscv64-elf-gcc", "OAK_CFLAGS": "-DOAK_ATOMIC_ACCEPT_LOCKED=1"}, true},
		{map[string]string{"OAK_CC": "riscv64-elf-gcc", "OAK_CFLAGS": "-DOAK_ATOMIC_ACCEPT_LOCKED_NOT"}, false},
	} {
		if got := AcceptsLockedAtomics(envOf(c.env)); got != c.want {
			t.Errorf("%v: %v, want %v", c.env, got, c.want)
		}
	}
}
