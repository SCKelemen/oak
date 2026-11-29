package main

import (
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/SCKelemen/oak/toolchain"
)

// `oak build` and `oak test` compile generated C in one dialect
// (docs/spec/90-backend.md section 2b), so a test exercises the program
// that ships. A stand-in compiler records the arguments of both compiles
// of one package and passes them on: every flag that selects a standard or
// a code-generation option (-std=, -f...) is the same in both and is the
// toolchain's one list. The package is
// the review's: settle never returns for 3, so its test times out, and the
// built program is still running when it is stopped. With `oak test` on
// -std=c11 the test passed while the built program never returned.
func TestBuildAndTestShareTheCDialect(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("the stand-in compiler is a shell script")
	}
	if _, err := exec.LookPath("sh"); err != nil {
		t.Skip("no sh")
	}
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler")
	}
	tools := t.TempDir()
	record := filepath.Join(tools, "argv")
	standIn := filepath.Join(tools, "cc")
	script := "#!/bin/sh\n{ for arg in \"$@\"; do printf '%s\\n' \"$arg\"; done; printf '\\n'; } >> \"" + record + "\"\nexec \"" + cc + "\" \"$@\"\n"
	if err := os.WriteFile(standIn, []byte(script), 0o755); err != nil {
		t.Fatal(err)
	}
	t.Setenv("OAK_CC", standIn) // the build's compiler, and `oak test --cc`'s variable
	t.Setenv("OAK_CFLAGS", "")
	t.Setenv("OAKCACHE", "off")
	pkg := writeTree(t, map[string]string{
		"settle.oak": `// Halve until 1. Bug: an odd value above 1 never changes, so the loop never ends.
settle: (x: u32): u32 {
  v: u32 = x
  while v != u32(1) {
    v = v % u32(2) == u32(0) ? v / u32(2) | v
  }
  u32(1)
}

main: (): i32 {
  settle(u32(3)) == u32(1) ? i32(0) | i32(1)
}
`,
		"settle_test.oak": `import(testing)

TestSettleOdd: (): () {
  test_check_eq_u32(settle(u32(3)), u32(1), u32(1))
}
`,
	})

	binary := filepath.Join(t.TempDir(), "settle")
	if code, out := oak(t, "build", "-o", binary, filepath.Join(pkg, "settle.oak")); code != 0 {
		t.Fatalf("oak build: exit %d\n%s", code, out)
	}
	program := exec.Command(binary)
	if err := program.Start(); err != nil {
		t.Fatal(err)
	}
	returned := make(chan error, 1)
	go func() { returned <- program.Wait() }()
	select {
	case err := <-returned:
		t.Fatalf("the built program returned (%v): settle(3) never does", err)
	case <-time.After(3 * time.Second):
		_ = program.Process.Kill()
		<-returned
	}

	// Five seconds: long enough that a test returning at once, the defect,
	// is not starved into the expected timeout on a loaded machine.
	code, out := oak(t, "test", "--timeout", "5s", pkg)
	if code != 1 || !strings.Contains(out, "FAIL") || !strings.Contains(out, "liveness: timeout") {
		t.Errorf("oak test must fail the test of a function that never returns with a timeout: exit %d\n%s", code, out)
	}

	data, err := os.ReadFile(record)
	if err != nil {
		t.Fatal(err)
	}
	// One compile per source name: program.c is the build's, test.c the
	// harness's (the stand-in also sees the identity and flag questions).
	compiles := map[string][]string{}
	for _, invocation := range strings.Split(strings.TrimSuffix(string(data), "\n\n"), "\n\n") {
		args := strings.Split(invocation, "\n")
		for _, arg := range args {
			if name := filepath.Base(arg); name == "program.c" || name == "test.c" {
				if compiles[name] != nil {
					t.Fatalf("%s was compiled twice", name)
				}
				compiles[name] = args
			}
		}
	}
	semantic := func(args []string) []string {
		var flags []string
		for _, arg := range args {
			if strings.HasPrefix(arg, "-std=") || strings.HasPrefix(arg, "-f") && arg != "-framework" {
				flags = append(flags, arg)
			}
		}
		return flags
	}
	build, test := compiles["program.c"], compiles["test.c"]
	if build == nil || test == nil {
		t.Fatalf("expected one compile of program.c and one of test.c, recorded:\n%s", data)
	}
	want := toolchain.SemanticFlags(context.Background(), standIn, nil, nil)
	if len(want) < 2 || !strings.HasPrefix(want[0], "-std=") {
		t.Fatalf("the dialect must name a standard first: %v", want)
	}
	if got := semantic(build); !slices.Equal(got, want) {
		t.Errorf("oak build compiled with %v, want the dialect %v", got, want)
	}
	if got := semantic(test); !slices.Equal(got, want) {
		t.Errorf("oak test compiled with %v, want the dialect %v", got, want)
	}
}
