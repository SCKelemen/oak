package main

import (
	"bytes"
	"debug/macho"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

// archiveFixture compiles one C function into <root>/native/libhello.a for
// a manifest `link native/libhello.a` line (docs/spec/83-modules.md section
// 4.6). Skips when the host has no C toolchain.
func archiveFixture(t *testing.T, root, csrc string) {
	t.Helper()
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler on PATH")
	}
	ar, err := exec.LookPath("ar")
	if err != nil {
		t.Skip("no archiver on PATH")
	}
	dir := filepath.Join(root, "native")
	if err := os.MkdirAll(dir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "hello.c"), []byte(csrc), 0o644); err != nil {
		t.Fatal(err)
	}
	if out, err := exec.Command(cc, "-std=c99", "-c", "-o", filepath.Join(dir, "hello.o"), filepath.Join(dir, "hello.c")).CombinedOutput(); err != nil {
		t.Fatalf("cc -c: %v\n%s", err, out)
	}
	if out, err := exec.Command(ar, "rcs", filepath.Join(dir, "libhello.a"), filepath.Join(dir, "hello.o")).CombinedOutput(); err != nil {
		t.Fatalf("ar: %v\n%s", err, out)
	}
}

// `oak build` and `oak run` link the manifest's native inputs into the
// executable, and a rebuilt archive is not served from the build cache.
func TestBuildAndRunLinkManifestInputs(t *testing.T) {
	app := writeTree(t, map[string]string{
		"oak.mod": "module example.com/linked\nlink native/libhello.a\n",
		"main.oak": `package main

hello: (x: c.Int): c.Int = c.extern("oak_cli_hello")

main: (): i32 {
  answer: c.Int = hello(c.Int(40))
  i32(answer)
}
`,
	})
	archiveFixture(t, app, "int oak_cli_hello(int x) { return x + 2; }\n")
	bin := filepath.Join(t.TempDir(), "linked")
	if code, out := runCLI(t, buildPackage, []string{"-o", bin, app}); code != 0 || !strings.Contains(out, "Built") {
		t.Fatalf("build: %d\n%s", code, out)
	}
	if code := exitCode(t, exec.Command(bin).Run()); code != 42 {
		t.Fatalf("built executable exit = %d, want 42", code)
	}
	if code, out := runCLI(t, runPackage, []string{app}); code != 42 {
		t.Fatalf("run: %d\n%s", code, out)
	}
	// The archive's bytes are part of the cache identity: a changed library
	// yields a different executable, not the cached one.
	archiveFixture(t, app, "int oak_cli_hello(int x) { return x + 3; }\n")
	if code, out := runCLI(t, runPackage, []string{app}); code != 43 {
		t.Fatalf("run after relinking: %d\n%s", code, out)
	}
	// A missing archive fails the build naming the directive, before any C
	// compiler runs.
	if err := os.Remove(filepath.Join(app, "native", "libhello.a")); err != nil {
		t.Fatal(err)
	}
	if code, out := runCLI(t, buildPackage, []string{"-o", bin, app}); code == 0 || !strings.Contains(out, "OAK-M0112") || !strings.Contains(out, "link native/libhello.a") {
		t.Fatalf("missing archive: %d\n%s", code, out)
	}
}

// `oak build -link oak` and `-verified` for darwin/arm64 write a Mach-O
// executable with the Oak assembler alone (docs/spec/94-assembler.md §9):
// no C compiler and no system linker run, so the build works on any host;
// an arm64 Mac runs it. `-link oak-image`, the freestanding ELF image,
// refuses the target.
func TestBuildLinkOakDarwinExecutable(t *testing.T) {
	app := writeTree(t, map[string]string{"demo.oak": `twice: (value: i32): i32 = value + value

main: (): i32 {
  answer: i32 = twice(21)
  answer == 42 ? 0 | 1
}
`})
	source := filepath.Join(app, "demo.oak")
	dir := t.TempDir()
	linked, verified := filepath.Join(dir, "demo"), filepath.Join(dir, "demo-verified")
	if code, out := runCLI(t, buildPackage, []string{"-link", "oak", "-target", "darwin/arm64", "-o", linked, source}); code != 0 || !strings.Contains(out, "linked by the Oak assembler") {
		t.Fatalf("-link oak: %d\n%s", code, out)
	}
	if code, out := runCLI(t, buildPackage, []string{"-verified", "-target", "darwin/arm64", "-o", verified, source}); code != 0 || !strings.Contains(out, "linked by the Oak assembler") {
		t.Fatalf("-verified: %d\n%s", code, out)
	}
	image, err := os.ReadFile(linked)
	if err != nil {
		t.Fatal(err)
	}
	file, err := macho.NewFile(bytes.NewReader(image))
	if err != nil || file.Type != macho.TypeExec || file.Cpu != macho.CpuArm64 {
		t.Fatalf("not an arm64 Mach-O executable: %v", err)
	}
	file.Close()
	if again, err := os.ReadFile(verified); err != nil || !bytes.Equal(again, image) {
		t.Fatalf("-verified and -link oak wrote different images (%v)", err)
	}
	if code, out := runCLI(t, buildPackage, []string{"-link", "oak-image", "-target", "darwin/arm64", "-o", filepath.Join(dir, "image"), source}); code != 2 || !strings.Contains(out, "use -link oak") {
		t.Fatalf("-link oak-image for darwin: %d\n%s", code, out)
	}
	if runtime.GOOS != "darwin" || runtime.GOARCH != "arm64" {
		t.Skipf("the executable runs on darwin/arm64, not %s/%s", runtime.GOOS, runtime.GOARCH)
	}
	if code := exitCode(t, exec.Command(linked).Run()); code != 0 {
		t.Fatalf("Oak-linked executable exit = %d, want 0", code)
	}
	if codesign, err := exec.LookPath("codesign"); err == nil {
		if out, err := exec.Command(codesign, "--verify", "--strict", linked).CombinedOutput(); err != nil {
			t.Fatalf("codesign --verify --strict: %v\n%s", err, out)
		}
	}
}

func exitCode(t *testing.T, err error) int {
	t.Helper()
	if err == nil {
		return 0
	}
	var exitErr *exec.ExitError
	if errors.As(err, &exitErr) {
		return exitErr.ExitCode()
	}
	t.Fatalf("run failed: %v", err)
	return 0
}
