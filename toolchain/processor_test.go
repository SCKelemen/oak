package toolchain

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/target"
)

// The processor is spelled for the driver that was found, so that zig,
// clang and a GNU compiler build one instruction set and one float ABI for
// a target (docs/spec/90-backend.md section 2a; review: targets-rv64-cross
// F3). The drivers here are stand-ins, a lookup table: the argument lists
// are what is tested. TestCrossDriversBuildOneTarget builds with the
// drivers the host has.

// processorArguments are the arguments of a resolved driver that spell the
// processor.
func processorArguments(d Driver) string {
	var spelled []string
	for _, arg := range d.Args {
		for _, prefix := range []string{"-mcpu=", "-march=", "-mabi=", "-mthumb", "-mfloat-abi="} {
			if strings.HasPrefix(arg, prefix) {
				spelled = append(spelled, arg)
			}
		}
	}
	return strings.Join(spelled, " ")
}

func TestProcessorSpelledForEachDriver(t *testing.T) {
	rv64 := target.Target{OS: target.OSFreestanding, Arch: target.ArchRiscv64}
	rv32 := target.Target{OS: target.OSFreestanding, Arch: target.ArchRiscv32}
	mcu := target.Target{OS: target.OSFreestanding, Arch: target.ArchArm}
	arm64 := target.Target{OS: target.OSFreestanding, Arch: target.ArchArm64}
	amd64 := target.Target{OS: target.OSFreestanding, Arch: target.ArchAmd64}
	linux := target.Target{OS: target.OSLinux, Arch: target.ArchRiscv64}
	// A spelling that begins with "!" is a refusal whose message holds the
	// rest.
	cases := []struct {
		tgt             target.Target
		cpu             string
		zig, clang, gnu string
	}{
		// The freestanding defaults: soft float with the integer multiply.
		{rv64, "", "-mcpu=generic_rv64+m", "-march=rv64im -mabi=lp64", "-march=rv64im -mabi=lp64"},
		{rv32, "", "-mcpu=generic_rv32+m", "-march=rv32im -mabi=ilp32", "-march=rv32im -mabi=ilp32"},
		// The float ABI follows the extensions as zig's does. V implies D,
		// and D implies F: the tip gave clang and a GNU compiler lp64 for a
		// processor zig builds as lp64d.
		{rv64, "generic_rv64+m+v", "-mcpu=generic_rv64+m+v", "-march=rv64imv -mabi=lp64d", "-march=rv64imv -mabi=lp64d"},
		{rv64, "generic_rv64+m+d", "-mcpu=generic_rv64+m+d", "-march=rv64imd -mabi=lp64d", "-march=rv64imd -mabi=lp64d"},
		{rv64, "generic_rv64+m+f", "-mcpu=generic_rv64+m+f", "-march=rv64imf -mabi=lp64f", "-march=rv64imf -mabi=lp64f"},
		{rv64, "generic_rv64+m+a+c", "-mcpu=generic_rv64+m+a+c", "-march=rv64imac -mabi=lp64", "-march=rv64imac -mabi=lp64"},
		{rv64, "generic_rv64+c+a+m", "-mcpu=generic_rv64+c+a+m", "-march=rv64imac -mabi=lp64", "-march=rv64imac -mabi=lp64"},
		{rv64, "generic_rv64", "-mcpu=generic_rv64", "-march=rv64i -mabi=lp64", "-march=rv64i -mabi=lp64"},
		{rv32, "generic_rv32+m+a+f+d+c", "-mcpu=generic_rv32+m+a+f+d+c", "-march=rv32imafdc -mabi=ilp32d", "-march=rv32imafdc -mabi=ilp32d"},
		// An ISA string: zig cc has none, so it is given its generic
		// processor with the string's extensions.
		{rv64, "rv64gc", "-mcpu=generic_rv64+m+a+f+d+c", "-march=rv64imafdc -mabi=lp64d", "-march=rv64imafdc -mabi=lp64d"},
		{rv64, "rv64gcv", "-mcpu=generic_rv64+m+a+f+d+c+v", "-march=rv64imafdcv -mabi=lp64d", "-march=rv64imafdcv -mabi=lp64d"},
		{rv64, "RV64GCV", "-mcpu=generic_rv64+m+a+f+d+c+v", "-march=rv64imafdcv -mabi=lp64d", "-march=rv64imafdcv -mabi=lp64d"},
		{rv64, "rv64imac", "-mcpu=generic_rv64+m+a+c", "-march=rv64imac -mabi=lp64", "-march=rv64imac -mabi=lp64"},
		{rv64, "rv64gc+v", "-mcpu=generic_rv64+m+a+f+d+c+v", "-march=rv64imafdcv -mabi=lp64d", "-march=rv64imafdcv -mabi=lp64d"},
		{rv64, "rv64imv", "-mcpu=generic_rv64+m+v", "-march=rv64imv -mabi=lp64d", "-march=rv64imv -mabi=lp64d"},
		{rv32, "rv32imafc", "-mcpu=generic_rv32+m+a+f+c", "-march=rv32imafc -mabi=ilp32f", "-march=rv32imafc -mabi=ilp32f"},
		// An extension Oak does not read may imply F or D: zig builds it,
		// and no ABI is stated for the others.
		{rv64, "generic_rv64+m+zba", "-mcpu=generic_rv64+m+zba", "!names zba, which Oak does not read", "!build with zig"},
		{rv64, "rv64gc_zba_zbb", "-mcpu=generic_rv64+m+a+f+d+c+zba+zbb", "!names zba, zbb, which Oak does not read", "!for a GNU compiler"},
		{rv64, "generic_rv64+m-a", "-mcpu=generic_rv64+m-a", "!which Oak does not read", "!build with zig"},
		// A core named without its extensions: LLVM's table for zig and
		// clang, nothing a GNU compiler can be told.
		{rv64, "sifive_u74", "-mcpu=sifive_u74", "-mcpu=sifive-u74", "!a GNU compiler has to be told the float ABI"},
		{rv64, "sifive_u74+v", "-mcpu=sifive_u74+v", "!clang takes a named processor without feature suffixes", "!build with zig or clang"},
		// A processor of the other register width is no driver's to build.
		{rv64, "generic_rv32+m", "!is RV32, and freestanding/riscv64 is RV64", "!is RV32", "!is RV32"},
		{rv32, "rv64gc", "!is RV64, and freestanding/riscv32 is RV32", "!is RV64", "!is RV64"},
		{rv64, "rv64gc-c", "!one that removes a feature is written as zig spells it", "!as zig spells it", "!as zig spells it"},
		// Cortex-M: the soft-float ABI without FPU instructions that zig's
		// triple selects, and Thumb for a GNU compiler.
		{mcu, "", "-mcpu=cortex_m4", "-mcpu=cortex-m4 -mfloat-abi=soft", "-mcpu=cortex-m4 -mthumb -mfloat-abi=soft"},
		{mcu, "cortex_m0", "-mcpu=cortex_m0", "-mcpu=cortex-m0 -mfloat-abi=soft", "-mcpu=cortex-m0 -mthumb -mfloat-abi=soft"},
		{mcu, "cortex_m33", "-mcpu=cortex_m33", "-mcpu=cortex-m33 -mfloat-abi=soft", "-mcpu=cortex-m33 -mthumb -mfloat-abi=soft"},
		// AArch64 and x86-64 have one ABI each; the name is spelled.
		{arm64, "", "", "", ""},
		{arm64, "generic+sve", "-mcpu=generic+sve", "-mcpu=generic+sve", "-mcpu=generic+sve"},
		{arm64, "cortex_a53", "-mcpu=cortex_a53", "-mcpu=cortex-a53", "-mcpu=cortex-a53"},
		{amd64, "x86_64_v3", "-mcpu=x86_64_v3", "-march=x86-64-v3", "-march=x86-64-v3"},
		{amd64, "x86_64_v3+avx512f", "-mcpu=x86_64_v3+avx512f", "!clang has no spelling for feature suffixes on freestanding/amd64", "!a GNU compiler has no spelling"},
		// A hosted target without a processor is each driver's baseline,
		// which is rv64gc and lp64d for linux/riscv64; with one, the same
		// spellings.
		{linux, "", "", "", ""},
		{linux, "rv64gcv", "-mcpu=generic_rv64+m+a+f+d+c+v", "-march=rv64imafdcv -mabi=lp64d", "-march=rv64imafdcv -mabi=lp64d"},
	}
	for _, c := range cases {
		name := c.cpu
		if name == "" {
			name = "default"
		}
		t.Run(c.tgt.String()+"/"+name, func(t *testing.T) {
			env := envOf(nil)
			if !c.tgt.Freestanding() {
				env = envOf(map[string]string{"OAK_SYSROOT": "/sysroots/target"})
			}
			for _, driver := range []struct{ kind, executable, want string }{
				{"zig", "zig", c.zig},
				{"clang", "clang", c.clang},
				{"gnu", c.tgt.GNUPrefixes()[0] + "gcc", c.gnu},
			} {
				d, err := Resolve(c.tgt, Options{CPU: c.cpu}, lookupOf(driver.executable), env)
				if refusal, refused := strings.CutPrefix(driver.want, "!"); refused {
					if err == nil || !strings.Contains(err.Error(), refusal) {
						t.Errorf("%s: want a refusal holding %q, got %q, %v", driver.kind, refusal, processorArguments(d), err)
					} else if !strings.Contains(err.Error(), c.cpu) {
						t.Errorf("%s: the refusal does not name the processor: %v", driver.kind, err)
					}
					continue
				}
				if err != nil || d.Kind != driver.kind {
					t.Errorf("%s: %+v, %v", driver.kind, d, err)
					continue
				}
				if got := processorArguments(d); got != driver.want {
					t.Errorf("%s spells the processor %q, want %q", driver.kind, got, driver.want)
				}
			}
		})
	}
}

// The host's cc is clang or a GNU compiler, and takes the spelling the two
// share. An explicit OAK_CC is given nothing: its target is the user's
// word.
func TestProcessorForTheHostAndAnExplicitDriver(t *testing.T) {
	host := target.Host()
	if !host.Supported() {
		t.Skip("the host is not a supported target")
	}
	cpu, want := "cortex_a53", "-mcpu=cortex-a53"
	switch host.Arch {
	case target.ArchAmd64:
		cpu, want = "x86_64_v3", "-march=x86-64-v3"
	case target.ArchRiscv64:
		cpu, want = "rv64gcv", "-march=rv64imafdcv -mabi=lp64d"
	}
	d, err := Resolve(host, Options{CPU: cpu}, lookupOf("cc"), envOf(nil))
	if err != nil || d.Kind != "host" || processorArguments(d) != want {
		t.Fatalf("host cc: %q, want %q (%+v, %v)", processorArguments(d), want, d, err)
	}
	// A processor the stand-ins above refuse reaches an explicit driver
	// untouched and unspelled.
	rv64 := target.Target{OS: target.OSFreestanding, Arch: target.ArchRiscv64}
	d, err = Resolve(rv64, Options{CPU: "sifive_u74"}, lookupOf("riscv64-elf-gcc"), envOf(map[string]string{"OAK_CC": "riscv64-elf-gcc", "OAK_CFLAGS": "-mcpu=sifive-u74 -mabi=lp64d"}))
	if err != nil || d.Kind != "explicit" || strings.Join(d.Args[:2], " ") != "-mcpu=sifive-u74 -mabi=lp64d" || processorArguments(d) != "-mcpu=sifive-u74 -mabi=lp64d" {
		t.Fatalf("explicit driver: %+v, %v", d, err)
	}
}
