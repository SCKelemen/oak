package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/target"
	"github.com/SCKelemen/oak/toolchain"
)

// `oak build`, `oak run` and `oak test` ask the C compiler for stack probes
// when they compile for a Linux target, and only then
// (docs/spec/90-backend.md section 2c; review: redteam-memory-safety MS-16,
// c-backend CB-20). No command asked before, and a frame larger than the
// guard page below a Linux stack was allocated without touching it. A
// stand-in compiler records the arguments of every compile and writes its
// -o file, which makes the three commands observable for a foreign target
// on any host: the build's compile of program.c, the run's, and the test
// harness's compile of test.c each carry the flag once. A build for the
// host carries it when the host is Linux; what the host's test harness
// passes is read by TestBuildAndTestShareTheCDialect, which runs the tests
// it builds.
func TestLinuxBuildsAskForStackProbes(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("the stand-in compiler and emulator are shell scripts")
	}
	if _, err := exec.LookPath("sh"); err != nil {
		t.Skip("no sh")
	}
	tools := t.TempDir()
	record := filepath.Join(tools, "argv")
	write := func(name, script string) string {
		path := filepath.Join(tools, name)
		if err := os.WriteFile(path, []byte(script), 0o755); err != nil {
			t.Fatal(err)
		}
		return path
	}
	standIn := write("cc", "#!/bin/sh\n{ for arg in \"$@\"; do printf '%s\\n' \"$arg\"; done; printf '\\n'; } >> \""+record+"\"\nout=\nwhile [ $# -gt 0 ]; do\n  if [ \"$1\" = --version ]; then echo 'stand-in 1.0'; fi\n  if [ \"$1\" = -o ]; then out=$2; shift; fi\n  shift\ndone\nif [ -n \"$out\" ]; then printf 'program\\n' > \"$out\"; fi\n")
	t.Setenv("OAK_CC", standIn) // the build's compiler, and `oak test --cc`'s variable
	t.Setenv("OAK_CFLAGS", "")
	t.Setenv("OAK_EMULATOR", write("emulator", "#!/bin/sh\nexit 0\n"))
	t.Setenv("OAK_EMULATOR_ARGS", "")
	t.Setenv("OAKCACHE", "off")
	foreign := "linux/riscv64"
	if target.Host().String() == foreign {
		foreign = "linux/amd64"
	}
	pkg := writeTree(t, map[string]string{
		"answer.oak":      "answer: (): i32 = 42\n\nmain: (): i32 = answer()\n",
		"answer_test.oak": "import(testing)\n\nTestAnswer: (): () { test_check(answer() == i32(42), u32(1)) }\n",
	})
	source := filepath.Join(pkg, "answer.oak")
	out := t.TempDir()
	if code, text := oak(t, "build", "--target", foreign, "--asm", "c", "-o", filepath.Join(out, "built"), source); code != 0 {
		t.Fatalf("oak build --target %s: exit %d\n%s", foreign, code, text)
	}
	if code, text := oak(t, "run", "--target", foreign, "--asm", "c", source); code != 0 {
		t.Fatalf("oak run --target %s: exit %d\n%s", foreign, code, text)
	}
	if code, text := oak(t, "build", "--asm", "c", "-o", filepath.Join(out, "host"), source); code != 0 {
		t.Fatalf("oak build for the host: exit %d\n%s", code, text)
	}
	// Without an emulator the tests of a foreign target are built, not run.
	t.Setenv("OAK_EMULATOR", filepath.Join(tools, "no-emulator"))
	if code, text := oak(t, "test", "--target", foreign, pkg); code != 0 {
		t.Fatalf("oak test --target %s: exit %d\n%s", foreign, code, text)
	}

	data, err := os.ReadFile(record)
	if err != nil {
		t.Fatal(err)
	}
	// The compiles in order: the foreign build, the foreign run, the host's
	// build, the foreign test harness. The stand-in also records the
	// runner's question for its version, which names no source.
	var compiles [][]string
	for _, invocation := range strings.Split(strings.TrimSuffix(string(data), "\n\n"), "\n\n") {
		args := strings.Split(invocation, "\n")
		for _, arg := range args {
			if name := filepath.Base(arg); name == "program.c" || name == "test.c" {
				compiles = append(compiles, args)
			}
		}
	}
	if len(compiles) != 4 {
		t.Fatalf("expected four compiles, recorded:\n%s", data)
	}
	probes := func(args []string) int {
		count := 0
		for _, arg := range args {
			if arg == "-fstack-clash-protection" {
				count++
			}
		}
		return count
	}
	host := len(toolchain.StackProbeFlags(target.Host()))
	for i, c := range []struct {
		what string
		want int
	}{
		{"oak build --target " + foreign, 1},
		{"oak run --target " + foreign, 1},
		{"oak build for the host, " + target.Host().String(), host},
		{"oak test --target " + foreign, 1},
	} {
		if got := probes(compiles[i]); got != c.want {
			t.Errorf("%s passed -fstack-clash-protection %d times, want %d: %s", c.what, got, c.want, strings.Join(compiles[i], " "))
		}
	}
}
