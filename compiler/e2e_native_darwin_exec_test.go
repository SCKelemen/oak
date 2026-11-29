package compiler

import (
	"bytes"
	"context"
	"debug/macho"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/target"
)

// Executables linked by the Oak assembler on darwin/arm64
// (docs/spec/94-assembler.md §9): `oak build --link oak` and `--verified`
// write a Mach-O executable whose only code is the natively lowered,
// checked, encoded functions — no C compiled, no system linker — which the
// kernel loads, dyld enters at main, and libSystem's exit ends with main's
// result. The oracle is the system-linked native build (the same bodies in
// the companion object, linked by the C driver), and, for the syntax
// corpus, the exit code its file name records.

var darwinArm64 = target.Target{OS: target.OSDarwin, Arch: target.ArchArm64}

func requireDarwinArm64Host(t *testing.T) {
	t.Helper()
	if runtime.GOOS != "darwin" || runtime.GOARCH != "arm64" {
		t.Skipf("Oak-linked Mach-O executables run on darwin/arm64 hosts, not %s/%s", runtime.GOOS, runtime.GOARCH)
	}
}

// runOakMachO runs an Oak-linked executable after codesign has verified its
// signature and dyld's validator has found the file well formed (each
// where present), and returns its exit status, or abnormal when a signal
// ended it.
func runOakMachO(t *testing.T, name string, image []byte) (int, bool) {
	t.Helper()
	path := filepath.Join(t.TempDir(), name)
	if err := os.WriteFile(path, image, 0o755); err != nil {
		t.Fatal(err)
	}
	if codesign, err := exec.LookPath("codesign"); err == nil {
		if out, err := exec.Command(codesign, "--verify", "--strict", path).CombinedOutput(); err != nil {
			t.Fatalf("codesign --verify --strict %s: %v\n%s", name, err, out)
		}
	}
	if dyldInfo, err := exec.LookPath("dyld_info"); err == nil {
		if out, err := exec.Command(dyldInfo, "-validate_only", path).CombinedOutput(); err != nil || strings.TrimSpace(string(out)) != path+" [arm64]:" {
			t.Fatalf("dyld_info -validate_only %s: %v\n%s", name, err, out)
		}
	}
	ctx, cancel := context.WithTimeout(context.Background(), runDeadline)
	defer cancel()
	err := exec.CommandContext(ctx, path).Run()
	if ctx.Err() == context.DeadlineExceeded {
		t.Fatalf("%s did not finish within %s (killed)", name, runDeadline)
	}
	if err == nil {
		return 0, false
	}
	if exitErr, ok := err.(*exec.ExitError); ok {
		if exitErr.ExitCode() >= 0 {
			return exitErr.ExitCode(), false
		}
		return -1, true
	}
	t.Fatalf("%s: %v", name, err)
	return 0, false
}

// The syntax-corpus programs and golden sources that link natively today:
// a program missing here was refused, or (literals, protocol, try) takes
// minutes in the native search on every lane. A listed file that is gone
// fails the test, so the list cannot rot silently.
var darwinExecSyntax = []string{
	"adts/pipeless.exit42.oak", "adts/qualified_dot.exit42.oak",
	"arrays/contextual_literal.exit42.oak", "blocks/bare.exit42.oak",
	"control/break.exit42.oak", "control/defer.exit42.oak", "control/return.exit42.oak",
	"declarations/inferred.exit42.oak",
	"declarations/semicolon_block.exit42.oak", "declarations/tag.exit42.oak", "declarations/typed.exit42.oak",
	"expressions/address_of.exit42.oak", "expressions/field_accessor_pipeline.exit42.oak",
	"expressions/operators.exit42.oak", "expressions/pipeline.exit42.oak",
	"functions/colonless.exit42.oak", "functions/declaration_arrow.exit42.oak",
	"functions/declaration_colon.exit42.oak", "functions/effect_clauses.exit42.oak",
	"functions/fn_form.exit42.oak", "functions/generic_declaration.exit42.oak", "functions/layout_body.exit42.oak",
	"kernels/declaration.exit42.oak",
	"literals/binary.exit42.oak", "literals/decimal.exit42.oak", "literals/float.exit42.oak",
	"literals/hex.exit42.oak", "literals/radix_separator.exit42.oak", "literals/radix.exit42.oak",
	"literals/unicode_radix.exit242.oak",
	"matching/braced_fat_arrow.exit42.oak", "matching/pattern_fat_arrow.exit42.oak",
	"matching/positional_inline.exit42.oak",
	"modules/pub.exit42.oak", "operators/custom.exit42.oak", "records/struct.exit42.oak",
}

var darwinExecGolden = []string{
	"adt_match", "arm64_intrinsics", "assertions", "block_body_function",
	"factorial", "floats", "records", "simple", "span_write",
}

func TestE2ENativeDarwinExecutable(t *testing.T) {
	requireDarwinArm64Host(t)
	skipInShort(t)
	type program struct {
		name, source string
		want         int // -1: the system-linked build alone decides
	}
	var programs []program
	for _, p := range nativeExecCorpus {
		programs = append(programs, program{"corpus/" + p.name, p.source, p.want})
	}
	programs = append(programs, program{"corpus/tables", nativeTablesProgram, 0})
	for _, rel := range darwinExecSyntax {
		source, err := os.ReadFile(filepath.Join("testdata", "syntax", filepath.FromSlash(rel)))
		if err != nil {
			t.Fatal(err)
		}
		want, err := strconv.Atoi(syntaxExitCase.FindStringSubmatch(rel)[1])
		if err != nil {
			t.Fatal(err)
		}
		programs = append(programs, program{"syntax/" + rel, string(source), want})
	}
	for _, name := range darwinExecGolden {
		source, err := os.ReadFile(filepath.Join("..", "golden", name+"_0_source.oak"))
		if err != nil {
			t.Fatal(err)
		}
		programs = append(programs, program{"golden/" + name, string(source), -1})
	}
	for _, p := range programs {
		t.Run(p.name, func(t *testing.T) {
			base := strings.NewReplacer("/", "_", ".", "_").Replace(p.name)
			image, err := New().WithSource(base+".oak", p.source).WithTarget(darwinArm64).EmitExecutable().Get()
			if err != nil {
				t.Fatalf("link: %v", err)
			}
			file, err := macho.NewFile(bytes.NewReader(image))
			if err != nil || file.Type != macho.TypeExec || file.Cpu != macho.CpuArm64 {
				t.Fatalf("not an arm64 Mach-O executable: %v", err)
			}
			file.Close()
			code, abnormal := runOakMachO(t, base, image)
			_, nativeCode, nativeAbnormal := buildAndRunFrom(t, base+"_native", New().WithSource(base+".oak", p.source).WithNativeBodies().WithNativeAsm())
			if code != nativeCode || abnormal != nativeAbnormal {
				t.Fatalf("the Oak-linked executable exited (%d, abnormal=%v), the system-linked native build (%d, abnormal=%v)", code, abnormal, nativeCode, nativeAbnormal)
			}
			if p.want >= 0 && (abnormal || code != p.want) {
				t.Fatalf("exit (%d, abnormal=%v), want %d", code, abnormal, p.want)
			}
		})
	}
}

// Measured constants need the load-time hook. Exercise both link profiles
// on the syntax corpus fixture, changing the environment after the build.
func TestE2ENativeDarwinExecutableMeasuredConstants(t *testing.T) {
	const name = "measured.exit40.oak"
	source, err := os.ReadFile(filepath.Join("testdata", "syntax", "declarations", name))
	if err != nil {
		t.Fatal(err)
	}
	t.Setenv("OAK_MEASURED_TILE", "")
	t.Setenv("OAK_MEASURED_DEPTH", "")
	comp := New().WithSource(name, string(source)).WithTarget(darwinArm64)
	t.Run("Oak linker", func(t *testing.T) {
		if _, err := comp.EmitExecutable().Get(); err == nil || !strings.Contains(err.Error(), "the global TILE needs the C backend") {
			t.Fatalf("expected the measured global TILE to require C startup, got %v", err)
		}
	})
	t.Run("system linker", func(t *testing.T) {
		requireDarwinArm64Host(t)
		skipInShort(t)
		binary := buildE2EBinary(t, "measured", comp.WithNativeBodies().WithNativeAsm())
		for _, tc := range []struct {
			name, tile, depth string
			exit              int
			abnormal          bool
		}{
			{"pinned", "", "", 40, false},
			{"override", "2", "3", 84, false},
			{"outside range", "9", "3", -1, true},
		} {
			t.Run(tc.name, func(t *testing.T) {
				t.Setenv("OAK_MEASURED_TILE", tc.tile)
				t.Setenv("OAK_MEASURED_DEPTH", tc.depth)
				_, exit, abnormal := runE2EBinary(t, binary)
				if exit != tc.exit || abnormal != tc.abnormal {
					t.Fatalf("exit (%d, abnormal=%v), want (%d, abnormal=%v)", exit, abnormal, tc.exit, tc.abnormal)
				}
			})
		}
	})
}

// The verified profile adds refusals, never bytes: a proven program links
// to the same image as the plain native link, and runs.
func TestE2EVerifiedProfileDarwinExecutable(t *testing.T) {
	verified, err := New().WithSource("verified.oak", verifiedProfileProgram).WithTarget(darwinArm64).WithVerifiedProfile().EmitExecutable().Get()
	if err != nil {
		t.Fatalf("verified link: %v", err)
	}
	plain, err := New().WithSource("verified.oak", verifiedProfileProgram).WithTarget(darwinArm64).EmitExecutable().Get()
	if err != nil {
		t.Fatalf("plain link: %v", err)
	}
	if !bytes.Equal(verified, plain) {
		t.Fatal("the verified profile changed the image's bytes")
	}
	requireDarwinArm64Host(t)
	if code, abnormal := runOakMachO(t, "verified", verified); abnormal || code != 0 {
		t.Fatalf("exit (%d, abnormal=%v), want 0", code, abnormal)
	}
}

// What cannot link natively on darwin/arm64 still refuses, naming why;
// the target check needs no darwin host.
func TestE2ENativeDarwinExecutableRefusals(t *testing.T) {
	for _, tc := range []struct {
		name, source string
		verified     bool
		tgt          target.Target
		want         []string
	}{
		{"C body", "main: (): i32 {\n  text: string = \"oak\"\n  assert(len(text) == u32(3))\n  42\n}\n", false, darwinArm64,
			[]string{"link: main stayed with the C backend"}},
		{"extern binding", "put: (ch: c.Int): c.Int = c.extern(\"putchar\")\n\nmain: (): i32 {\n  i32(put(c.Int(65))) - 65\n}\n", false, darwinArm64,
			[]string{"link: put is an extern binding to putchar"}},
		{"global", "counter: i32 = 0\n\nbump: () -> i32 {\n  counter = counter + 1\n  counter\n}\n\nmain: (): i32 {\n  bump() - 1\n}\n", false, darwinArm64,
			[]string{"link: the global counter needs the C backend"}},
		{"no main", "helper: (x: i32): i32 = x + 1\n", false, darwinArm64,
			[]string{"error[OAK-C0201]: refused.oak:1:1: ", "refused.oak declares none"}},
		{"verified: trusted body", verifiedProfileHeldProgram, true, darwinArm64,
			[]string{"verified profile: 1 bodies are not proven", "trusted: every path traps (1): held"}},
		{"verified: C body", "main: (): i32 {\n  text: string = \"oak\"\n  assert(len(text) == u32(3))\n  42\n}\n", true, darwinArm64,
			[]string{"left to the C backend: ", "main"}},
		{"darwin/amd64", "main: (): i32 = 0\n", false, target.Target{OS: target.OSDarwin, Arch: target.ArchAmd64},
			[]string{"link: no native executable format for darwin/amd64"}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			comp := New().WithSource("refused.oak", tc.source).WithTarget(tc.tgt)
			if tc.verified {
				comp = comp.WithVerifiedProfile()
			}
			image, err := comp.EmitExecutable().Get()
			if err == nil {
				t.Fatalf("linked %d bytes", len(image))
			}
			for _, want := range tc.want {
				if !strings.Contains(err.Error(), want) {
					t.Errorf("refusal lacks %q:\n%v", want, err)
				}
			}
		})
	}
}
