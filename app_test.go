package main

import (
	"bytes"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/internal/cliapp"
	"github.com/SCKelemen/oak/target"
	wasmprofile "github.com/SCKelemen/oak/wasm"
)

// The command tree passes clix's definition checks, but for one overlap
// that is deliberate: `oak test -v` is --verbose, as in go test, while
// before a command name -v is the global --version of clix's version
// extension.
func TestAppValidates(t *testing.T) {
	err := newApp().Validate()
	if err == nil {
		return
	}
	problems := []error{err}
	if joined, ok := err.(interface{ Unwrap() []error }); ok {
		problems = joined.Unwrap()
	}
	for _, problem := range problems {
		if !strings.Contains(problem.Error(), "oak test: flag --verbose: -v is also the short name of --version") {
			t.Error(problem)
		}
	}
}

// A group shows its help and exits 0, however it is asked for.
func TestModGroupHelp(t *testing.T) {
	subcommands := []string{"init", "download", "tidy", "edit", "vendor", "verify", "graph", "why", "api", "diff", "bump", "compat", "pack", "upgrade", "try"}
	for _, args := range [][]string{{"mod"}, {"help", "mod"}, {"mod", "--help"}, {"mod", "-h"}} {
		code, out := oak(t, args...)
		if code != 0 || !strings.Contains(out, "USAGE\n  oak mod") || !strings.Contains(out, "COMMANDS") {
			t.Fatalf("%v: %d\n%s", args, code, out)
		}
		for _, sub := range subcommands {
			if !strings.Contains(out, "\n  "+sub+" ") {
				t.Errorf("%v: help lacks %s:\n%s", args, sub, out)
			}
		}
	}
	if code, out := oak(t, "mod", "nonsense"); code != 2 || !strings.Contains(out, "unknown command: oak mod nonsense") {
		t.Fatalf("unknown subcommand: %d\n%s", code, out)
	}
}

// Exit statuses: 0 on success, 1 when the command fails, 2 for a usage
// error (clix.ExitCode), and a command's own verdict passed through.
func TestExitCodes(t *testing.T) {
	missing := filepath.Join(t.TempDir(), "missing")
	module := writeTree(t, map[string]string{"oak.mod": "module example.com/app\n", "main.oak": "package main\n\nmain: (): i32 = 0\n"})
	for _, c := range []struct {
		args []string
		code int
		want string
	}{
		{[]string{"env", "OAKBIN"}, 0, ""},
		{[]string{"help", "build"}, 0, "USAGE\n  oak build"},
		{[]string{"vet", module}, 0, "no recorded assumptions"},
		{[]string{"vet", missing}, 1, "oak vet:"},
		{[]string{"doc", module, "absent"}, 1, `no public declaration named "absent"`},
		{[]string{"mod", "graph", missing}, 1, "oak mod graph:"},
		{[]string{"bogus"}, 2, "oak bogus: unknown command"},
		{[]string{"build", "--bogus"}, 2, "unknown flag: --bogus"},
		{[]string{"build", "--opt", "9", module}, 2, "expected an optimization level"},
		{[]string{"build", "--asm", "x86", module}, 2, "takes native or c"},
		{[]string{"vet", "--profile", "lax", module}, 2, `unknown profile "lax"`},
		{[]string{"clean"}, 2, "one of --cache or --modcache is required"},
		{[]string{"mod", "init"}, 2, "missing required flags: --module-path"},
		{[]string{"mod", "init", "example.com/x", module, "extra"}, 2, "unexpected arguments: extra"},
		{[]string{"prove", "--solver", "bogus", module}, 2, "invalid --solver value"},
		{[]string{"help", "nope"}, 1, `unknown command "nope"`},
	} {
		code, out := oak(t, c.args...)
		if code != c.code || !strings.Contains(out, c.want) {
			t.Errorf("oak %s: exit %d, want %d with %q:\n%s", strings.Join(c.args, " "), code, c.code, c.want, out)
		}
	}
}

// Go-style single-dash long flags are retired: each is a usage error that
// names the two-dash spelling, including the ones clix alone would misread
// as a cluster of short flags (-verified, -header) or as -o with an
// attached value (-opt 2 would set --output to "pt").
func TestRetiredSingleDashFlags(t *testing.T) {
	dir := t.TempDir()
	file := filepath.Join(dir, "main.oak")
	if err := os.WriteFile(file, []byte("main: (): i32 = 42\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	for _, c := range []struct {
		args []string
		flag string
	}{
		{[]string{"build", "-target", "core/wasm32", file}, "--target"},
		{[]string{"build", "-target=core/wasm32", file}, "--target"},
		{[]string{"build", "-verified", file}, "--verified"},
		{[]string{"build", "-native", "-o", filepath.Join(dir, "x"), file}, "--native"},
		{[]string{"build", "-opt", "2", file}, "--opt"},
		{[]string{"build", "-opt-report", file}, "--opt-report"},
		{[]string{"build", "-header", filepath.Join(dir, "x.h"), file}, "--header"},
		{[]string{"build", "-link", "oak", file}, "--link"},
		{[]string{"run", "-target", "linux/riscv64", dir}, "--target"},
		{[]string{"test", "-run", "Fuzz", dir}, "--run"},
		{[]string{"prove", "-solver", "go", file}, "--solver"},
		{[]string{"protocol", "-tla", "P", file}, "--tla"},
		{[]string{"mod", "edit", "-require", "example.com/x@1.0.0", dir}, "--require"},
		{[]string{"list", "-json", dir}, "--json"},
		{[]string{"-help"}, "--help"},
	} {
		code, out := oak(t, c.args...)
		want := "(long flags take two dashes: " + c.flag + ")"
		if code != 2 || !strings.Contains(out, "unknown flag: -") || !strings.Contains(out, want) {
			t.Errorf("oak %s: exit %d, want 2 with %q:\n%s", strings.Join(c.args, " "), code, want, out)
		}
	}
	// What follows -- belongs to the program `oak run` starts, and a
	// one-letter flag is a short flag: neither is refused.
	if err := cliapp.RetiredFlag(newApp().Root, []string{"run", dir, "--", "-target", "-verified"}); err != nil {
		t.Errorf("program arguments refused: %v", err)
	}
	if err := cliapp.RetiredFlag(newApp().Root, []string{"build", "-o", filepath.Join(dir, "x"), "--output", "-target", file}); err != nil {
		t.Errorf("short flag or flag value refused: %v", err)
	}
}

// --target is selected flag first, then OAKOS/OAKARCH, then the host
// (target.FromEnv); --opt and --cpu read OAKOPT and OAKCPU only when the
// flag is absent.
func TestTargetEnvironmentPrecedence(t *testing.T) {
	dir := t.TempDir()
	file := filepath.Join(dir, "main.oak")
	if err := os.WriteFile(file, []byte("main: (): i32 = 42\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	host := target.Host().String()
	t.Setenv("OAKOS", "core")
	t.Setenv("OAKARCH", "wasm32")
	t.Setenv("OAKCPU", "")
	t.Setenv("OAKOPT", "")
	// The environment selects core/wasm32 when --target is absent.
	wasm := filepath.Join(dir, "env.wasm")
	if code, out := oak(t, "build", "-o", wasm, file); code != 0 || !strings.Contains(out, "Wasm "+wasmprofile.Profile) {
		t.Fatalf("OAKOS/OAKARCH build: %d\n%s", code, out)
	}
	if data, err := os.ReadFile(wasm); err != nil || !bytes.HasPrefix(data, []byte("\x00asm")) {
		t.Fatalf("OAKOS/OAKARCH must build Wasm: %v", err)
	}
	// So C output is refused, as for --target core/wasm32 ...
	if code, out := oak(t, "build", "--emit-c", "-o", filepath.Join(dir, "env.c"), file); code != 2 || !strings.Contains(out, "core/wasm32 scalar profile does not support") {
		t.Fatalf("--emit-c under OAKOS/OAKARCH: %d\n%s", code, out)
	}
	// ... while the flag wins over the environment.
	cfile := filepath.Join(dir, "flag.c")
	if code, out := oak(t, "build", "--target", host, "--emit-c", "-o", cfile, file); code != 0 || !strings.Contains(out, "Built") {
		t.Fatalf("--target over OAKOS/OAKARCH: %d\n%s", code, out)
	}
	if text, err := os.ReadFile(cfile); err != nil || !strings.Contains(string(text), "main") {
		t.Fatalf("--target %s must emit C: %v", host, err)
	}
	// OAKCPU fills --cpu, but only a --cpu on the command line is an
	// option the Wasm profile refuses.
	t.Setenv("OAKCPU", "cortex_m4")
	if code, out := oak(t, "build", "-o", wasm, file); code != 0 {
		t.Fatalf("OAKCPU must not refuse a Wasm build: %d\n%s", code, out)
	}
	if code, out := oak(t, "build", "--cpu", "cortex_m4", "-o", wasm, file); code != 2 || !strings.Contains(out, "does not support") {
		t.Fatalf("--cpu on a Wasm build: %d\n%s", code, out)
	}
	t.Setenv("OAKCPU", "")
	// An unsupported environment target is reported as coming from the
	// variables; a flag replaces it.
	t.Setenv("OAKOS", "plan9")
	if code, out := oak(t, "build", "--emit-c", "-o", cfile, file); code != 2 || !strings.Contains(out, "(from OAKOS/OAKARCH) is not supported") {
		t.Fatalf("unsupported OAKOS: %d\n%s", code, out)
	}
	if code, out := oak(t, "build", "--target", host, "--emit-c", "-o", cfile, file); code != 0 {
		t.Fatalf("--target over an unsupported OAKOS: %d\n%s", code, out)
	}
	t.Setenv("OAKOS", "")
	t.Setenv("OAKARCH", "")
	// OAKOPT is --opt's variable: a bad value is a usage error naming it,
	// and the flag on the command line means the variable is not read.
	t.Setenv("OAKOPT", "9")
	if code, out := oak(t, "build", "--emit-c", "-o", cfile, file); code != 2 || !strings.Contains(out, "from environment variable OAKOPT") {
		t.Fatalf("bad OAKOPT: %d\n%s", code, out)
	}
	if code, out := oak(t, "build", "--opt", "2", "--emit-c", "-o", cfile, file); code != 0 {
		t.Fatalf("--opt over OAKOPT: %d\n%s", code, out)
	}
}

// `oak run` hands the program every argument after the package, and those
// after -- verbatim, flags and --help included; the program's exit status
// is oak's. A foreign target makes the run observable on any host: an
// OAK_CC that only writes its -o file stands in for the cross compiler,
// and an OAK_EMULATOR that records its argument vector for the emulator.
func TestRunForwardsProgramArguments(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("the stand-in compiler and emulator are shell scripts")
	}
	if _, err := exec.LookPath("sh"); err != nil {
		t.Skip("no sh")
	}
	tools := t.TempDir()
	argv := filepath.Join(tools, "argv")
	write := func(name, script string) string {
		path := filepath.Join(tools, name)
		if err := os.WriteFile(path, []byte(script), 0o755); err != nil {
			t.Fatal(err)
		}
		return path
	}
	t.Setenv("OAK_CC", write("cc", "#!/bin/sh\nout=\nwhile [ $# -gt 0 ]; do\n  if [ \"$1\" = -o ]; then out=$2; shift; fi\n  shift\ndone\nprintf 'program\\n' > \"$out\"\n"))
	t.Setenv("OAK_CFLAGS", "")
	t.Setenv("OAK_EMULATOR", write("emulator", "#!/bin/sh\nfor arg in \"$@\"; do printf '%s\\n' \"$arg\"; done > \""+argv+"\"\nexit 7\n"))
	t.Setenv("OAK_EMULATOR_ARGS", "")
	t.Setenv("OAKCACHE", "off")
	foreign := "linux/riscv64"
	if target.Host().String() == foreign {
		foreign = "linux/amd64"
	}
	app := writeTree(t, map[string]string{"oak.mod": "module example.com/app\n", "main.oak": "package main\n\nmain: (): i32 = 42\n"})
	for _, c := range []struct {
		args []string
		want []string
	}{
		{[]string{app, "--", "alpha", "-beta", "--help", "--"}, []string{"alpha", "-beta", "--help", "--"}},
		{[]string{app, "plain", "words"}, []string{"plain", "words"}},
		{[]string{app}, nil},
	} {
		os.Remove(argv)
		args := append([]string{"run", "--target", foreign, "--asm", "c"}, c.args...)
		code, out := oak(t, args...)
		if code != 7 {
			t.Fatalf("oak %s: exit %d, want the program's 7:\n%s", strings.Join(args, " "), code, out)
		}
		data, err := os.ReadFile(argv)
		if err != nil {
			t.Fatal(err)
		}
		got := strings.Split(strings.TrimSuffix(string(data), "\n"), "\n")
		if len(got) == 0 || filepath.Base(got[0]) != "program" || strings.Join(got[1:], "|") != strings.Join(c.want, "|") {
			t.Fatalf("oak %s: the program saw %q, want its binary then %q", strings.Join(args, " "), got, c.want)
		}
	}
	// The package comes first: without one before --, the first program
	// argument would name the package, and a missing package says so.
	if code, out := oak(t, "run", "--target", foreign, "--", filepath.Join(app, "missing")); code != 2 || !strings.Contains(out, "the package comes first") {
		t.Fatalf("run without a package: %d\n%s", code, out)
	}
}

// `oak` alone starts the REPL (here on an empty standard input, so it
// greets and ends), and `oak file.oak` is the original single-file mode:
// C written beside the source.
func TestRootRunsREPLAndCompilesOneFile(t *testing.T) {
	for _, args := range [][]string{nil, {"repl"}} {
		if code, out := oak(t, args...); code != 0 || !strings.Contains(out, "welcome to Oak") {
			t.Fatalf("oak %s: %d\n%s", strings.Join(args, " "), code, out)
		}
	}
	file := filepath.Join(t.TempDir(), "one.oak")
	if err := os.WriteFile(file, []byte("main: (): i32 = 42\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if code, out := oak(t, file); code != 0 || !strings.Contains(out, "Compiled "+file) {
		t.Fatalf("oak file.oak: %d\n%s", code, out)
	}
	if text, err := os.ReadFile(strings.TrimSuffix(file, ".oak") + ".c"); err != nil || !strings.Contains(string(text), "main") {
		t.Fatalf("oak file.oak must write C beside the source: %v", err)
	}
	if code, out := oak(t, "--help"); code != 0 || !strings.Contains(out, "USAGE\n  oak <command> [flags] [arguments]") || !strings.Contains(out, "ADDITIONAL HELP TOPICS") {
		t.Fatalf("oak --help: %d\n%s", code, out)
	}
	if code, out := oak(t, "help", "exit-codes"); code != 0 || !strings.Contains(out, "oak run exits with the status of the program it ran") {
		t.Fatalf("oak help exit-codes: %d\n%s", code, out)
	}
	if code, out := oak(t, "help", "environment"); code != 0 || !strings.Contains(out, "OAKOS") || !strings.Contains(out, "OAK_CC") {
		t.Fatalf("oak help environment: %d\n%s", code, out)
	}
}
