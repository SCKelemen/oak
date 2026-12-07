package gpu

import (
	"context"
	"crypto/sha256"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"sync"
	"testing"
)

// The runner builds from the system C compiler and the Metal framework and
// finds a device; a source that does not compile is reported with the
// driver's message.
func TestRunnerProbeAndCheck(t *testing.T) {
	reason := Available()
	// The runner of this tree says its language version at every probe,
	// and a runner that says none is refused. Were it the tree's own that
	// said none, a skip here would be a skip on every system, and of every
	// test that launches a kernel with it: so it is a failure.
	if _, none := languageOf("a device\n"); reason == none {
		t.Fatalf("the runner of this tree is refused for what it does not say: %s", reason)
	}
	if reason != "" {
		t.Skip(reason)
	}
	name, err := Device()
	if err != nil || name == "" {
		t.Fatalf("device: %q %v", name, err)
	}
	// The probe says the language version on standard error; its standard
	// output is the name and nothing else.
	if strings.ContainsAny(name, "\r\n") || strings.Contains(name, "language") {
		t.Fatalf("the device's name holds more than the name: %q", name)
	}
	// The tree's own runner says which language its framework compiles
	// at, and the runner is available only where that is enough.
	if language == "" || LanguageReason(language) != "" {
		t.Fatalf("the runner's probe said the language version %q", language)
	}
	ctx := context.Background()
	good := "#include <metal_stdlib>\nusing namespace metal;\nkernel void k(device float* y [[buffer(0)]], uint gid [[thread_position_in_grid]]) { y[gid] = 1.0f; }\n"
	if err := Check(ctx, good); err != nil {
		t.Fatalf("a valid kernel must compile on the device: %v", err)
	}
	bad := "#include <metal_stdlib>\nkernel void k(device float* y [[buffer(0)]]) { y[0] = undefined_symbol; }\n"
	if err := Check(ctx, bad); err == nil {
		t.Fatal("an invalid kernel must be reported")
	}
}

// The emitted kernels need a language version (metal.LanguageVersion), and
// a system whose framework compiles at an older one is refused by name,
// with no device asked.
func TestLanguageVersionIsHeldWithoutADevice(t *testing.T) {
	for _, reported := range []string{"2.2", "2.3", "2.10", "3.0", "4.0", "4.1", "10.0", " 4.0\n"} {
		if reason := LanguageReason(reported); reason != "" {
			t.Errorf("language version %q is refused: %s", reported, reason)
		}
	}
	for _, reported := range []string{"1.0", "1.2", "2.0", "2.1", "0.0", "", "4", "four.zero", "2.x"} {
		if reason := LanguageReason(reported); reason == "" {
			t.Errorf("language version %q is taken, and the emitted kernels need 2.2", reported)
		}
	}
	// The version is read from the probe's lines in either order. A probe
	// that says none is told apart from one that says a version no one
	// can read: each is refused, in its own words (languageOf).
	for output, want := range map[string]string{
		"A Device\noak_metal_run: language 4.0\n": "4.0",
		"oak_metal_run: language 2.1\nA Device\n": "2.1",
		"A Device\noak_metal_run: language \n":    "",
	} {
		if got, said := probedLanguage(output); !said || got != want {
			t.Errorf("the probe %q is read as language %q (said: %v), want %q", output, got, said, want)
		}
	}
	for _, output := range []string{"A Device\n", "language 4.0\n", ""} {
		if got, said := probedLanguage(output); said {
			t.Errorf("the probe %q is read as saying the language version %q", output, got)
		}
	}
	// The runner of this tree says its language version at every probe.
	if !strings.Contains(runnerSource, `"oak_metal_run: language %lu.%lu\n"`) {
		t.Error("the runner's source does not print its language version where it is probed")
	}
}

// standInRunner writes a program in the place of the Metal runner under
// the cache directory base, as a test of the commands does
// (outside_supervisor_cli_test.go): it answers a probe with a device's
// name and, on standard error, with the line says, where there is one,
// and every other question with nothing.
func standInRunner(t *testing.T, base, says string) string {
	t.Helper()
	dir, binary := place(base)
	if err := os.MkdirAll(dir, 0o755); err != nil {
		t.Fatal(err)
	}
	script := "#!/bin/sh\n# A program in the Metal runner's place, in a test (codegen/metal/gpu).\ncase \"$1\" in\n--probe)\n  echo \"stand-in device\"\n"
	if says != "" {
		script += "  echo \"" + says + "\" >&2\n"
	}
	script += "  ;;\nesac\nexit 0\n"
	if err := os.WriteFile(binary, []byte(script), 0o755); err != nil {
		t.Fatal(err)
	}
	return binary
}

// availableAfresh asks Available as a command does that has asked nothing
// yet, and leaves the package as unasked for the tests after it, which
// ask with their own home.
func availableAfresh(t *testing.T) string {
	t.Helper()
	forget := func() { once, runnerPath, unavailable, language = sync.Once{}, "", "", "" }
	forget()
	t.Cleanup(forget)
	return Available()
}

// A runner is held to what it says of its language at the probe. The
// directory of the runner is named by the runner's source, so the program
// in it is the runner this source builds, which says its version at every
// probe, or a program that something put in its place, and nothing says
// what such a program compiles: one that says no version is refused as
// one that says an old version is, and is not taken as it is.
//
// Each row is the lines of a probe, read with no runner and no device, and
// a program that says those lines in the runner's place under a home of
// its own, asked through Available as a command asks.
func TestARunnerIsHeldToTheLanguageItSays(t *testing.T) {
	rows := []struct {
		name string
		// says is the line on standard error, or nothing.
		says string
		// refused is a part of why the runner is refused, or nothing
		// where it is taken; version is what it is then taken to compile.
		refused, version string
	}{
		{name: "a runner that says no language version", refused: "says no language version"},
		{name: "a runner that says an old version", says: "oak_metal_run: language 2.1", refused: "compiles language version 2.1"},
		{name: "a runner that says a version nobody can read", says: "oak_metal_run: language four", refused: "does not say which language version"},
		{name: "a runner that says 99.0", says: "oak_metal_run: language 99.0", version: "99.0"},
	}
	held := func(t *testing.T, asked, version, reason, refused, want string) {
		t.Helper()
		switch {
		case refused == "" && (reason != "" || version != want):
			t.Errorf("%s: language %q, refused with %q; want it taken at %q", asked, version, reason, want)
		case refused != "" && (!strings.Contains(reason, refused) || version != ""):
			t.Errorf("%s: language %q, refused with %q; want it refused with a reason that holds %q", asked, version, reason, refused)
		}
	}
	for _, row := range rows {
		t.Run(row.name, func(t *testing.T) {
			probe := "stand-in device\n"
			if row.says != "" {
				probe += row.says + "\n"
			}
			version, reason := languageOf(probe)
			held(t, "the lines of the probe", version, reason, row.refused, row.version)

			if runtime.GOOS != "darwin" {
				t.Skip("a runner is looked for on macOS alone")
			}
			if _, err := exec.LookPath("cc"); err != nil {
				t.Skip("no C compiler on the path: no runner is looked for")
			}
			// The command's home is the row's own, and the program
			// stands where a command with that home looks for its
			// runner.
			t.Setenv("HOME", t.TempDir())
			base, err := os.UserCacheDir()
			if err != nil {
				t.Fatal(err)
			}
			standIn := standInRunner(t, base, row.says)
			reason = availableAfresh(t)
			held(t, "Available, with the program in the runner's place", language, reason, row.refused, row.version)
			runner, err := Runner()
			if row.refused != "" {
				if err == nil {
					t.Errorf("the runner is refused and Runner gives %s", runner)
				}
				return
			}
			if err != nil || runner != standIn {
				t.Fatalf("Runner gives %q, %v; want the program in the runner's place, %s", runner, err, standIn)
			}
			if name, err := Device(); err != nil || name != "stand-in device" {
				t.Errorf("Device gives %q, %v; want the name the program says", name, err)
			}
		})
	}
}

func TestRunnerDirPrivacyAndFallback(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("unix permissions test")
	}
	sum := sha256.Sum256([]byte("test-runner"))

	// When UserCacheDir fails, fallback must create a unique private 0700 temp dir,
	// never a deterministic shared /tmp/oak/metal-runner-... path.
	dir1, err := prepareRunnerDir(func() (string, error) { return "", errors.New("no cache dir") }, sum)
	if err != nil {
		t.Fatalf("fallback prepareRunnerDir: %v", err)
	}
	defer os.RemoveAll(dir1)
	dir2, err := prepareRunnerDir(func() (string, error) { return "", errors.New("no cache dir") }, sum)
	if err != nil {
		t.Fatalf("second fallback prepareRunnerDir: %v", err)
	}
	defer os.RemoveAll(dir2)
	if dir1 == dir2 {
		t.Fatalf("fallback runner dir must not be deterministic: %q", dir1)
	}
	if !strings.HasPrefix(filepath.Base(dir1), "oak-metal-") {
		t.Fatalf("unexpected fallback dir name: %q", dir1)
	}
	if info, err := os.Lstat(dir1); err != nil || info.Mode().Perm() != 0o700 {
		t.Fatalf("fallback dir mode = %v, %v; want 0700", info.Mode().Perm(), err)
	}

	// Untrusted (world-writable) directory must be rejected.
	shared := t.TempDir()
	oakDir := filepath.Join(shared, "oak")
	if err := os.Mkdir(oakDir, 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.Chmod(oakDir, 0o777); err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { _ = os.Chmod(oakDir, 0o700) })
	if _, err := prepareRunnerDir(func() (string, error) { return shared, nil }, sum); err == nil {
		t.Fatal("prepareRunnerDir must refuse world-writable oak cache dir")
	}

	// Untrusted (symlinked or group-writable) runner binary must be refused.
	privDir := t.TempDir()
	bin := filepath.Join(privDir, "oak_metal_run")
	if err := os.WriteFile(bin, []byte("#!/bin/sh\n"), 0o777); err != nil {
		t.Fatal(err)
	}
	if err := os.Chmod(bin, 0o777); err != nil {
		t.Fatal(err)
	}
	if _, err := ensureRunnerBinary(privDir, "/nonexistent/cc"); err == nil {
		t.Fatal("ensureRunnerBinary must refuse world-writable runner binary")
	}
}
