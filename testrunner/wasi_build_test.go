package testrunner

import (
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/target"
	"github.com/SCKelemen/oak/toolchain"
)

// testing-infra F2: the native test harness must guard its POSIX fork/pipe
// resident server against __wasi__ as well as _WIN32 so `oak test --target
// wasip1/wasm32` compiles cleanly against wasi-libc.
func TestNativeHarnessGuardsPOSIXResidentServerOnWASI(t *testing.T) {
	if !strings.Contains(nativeServe, "!defined(_WIN32) && !defined(__wasi__)") {
		t.Fatalf("nativeServe must exclude __wasi__ from POSIX pipe/fork/dup2 resident server")
	}
}

func TestTargetWASITestHarnessBuildsCleanly(t *testing.T) {
	wasi := target.Target{OS: target.OSWasip1, Arch: target.ArchWasm32}
	if _, err := toolchain.Resolve(wasi, toolchain.Options{}, nil, nil); err != nil {
		t.Skipf("no WASI C toolchain on PATH: %v", err)
	}
	dir := fixture(t, map[string]string{
		"add.oak": "add: (a: u32, b: u32): u32 = a + b\nmain: (): i32 = 0\n",
		"add_test.oak": `import(testing)
TestAdd: (): () { test_check(add(u32(2), u32(3)) == u32(5), u32(1)) }
`,
	})
	unavailableEmulator := filepath.Join(t.TempDir(), "no-wasi-runtime")
	t.Setenv("OAK_EMULATOR", unavailableEmulator)
	code, results, errText := runCLI(t, "--target", wasi.String(), dir)
	if code != 0 {
		t.Fatalf("WASI test harness build failed (code=%d stderr=%s): %+v", code, errText, results)
	}
	if len(results) != 1 || results[0].Status != "built" || results[0].Name != "TestAdd" {
		t.Fatalf("results = %+v, want one TestAdd built", results)
	}
	if !strings.Contains(results[0].Output, "built for "+wasi.String()) {
		t.Fatalf("output = %q", results[0].Output)
	}
}
