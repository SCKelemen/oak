package main

import (
	"bytes"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/target"
	"github.com/SCKelemen/oak/toolchain"
)

// A name of the program that a header of the unit defines as an
// object-like macro is refused by the C stage of a build, as a diagnostic
// of the program: OAK-C0601, at the declaration of the name, with the
// macro's definition and the header that has it
// (docs/spec/90-backend.md, "C identifier mangling"; library request D73).
// Before it the C compiler spoke about program.c, or, where the macro is
// another plain identifier, did not speak at all: a local `sv_onstack` in
// a block of a function whose local is `sv_flags` built on macOS and read
// the outer local for the inner one.
//
// The tests run the commands as a user does. The macros of the first are
// the test's own, given to the C compiler as arguments, so it runs on any
// host whose `cc` is GCC or Clang; the second asks the host's own
// preprocessor which names its headers define.

// foldingCC is the host's C compiler when it is one the stop lines are
// written for (GCC or Clang), and skips the test otherwise.
func foldingCC(t *testing.T) string {
	t.Helper()
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler")
	}
	probe := filepath.Join(t.TempDir(), "probe.c")
	if err := os.WriteFile(probe, []byte("#if defined(__clang__) || defined(__GNUC__)\nint oak_folds;\n#endif\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	out, err := exec.CommandContext(t.Context(), cc, "-E", probe).Output()
	if err != nil || !bytes.Contains(out, []byte("oak_folds")) {
		t.Skip("the host's C compiler is neither GCC nor Clang: the stop lines are left out")
	}
	return cc
}

// twoNamesProgram has a local in a block of a function whose own local is
// spelled like what the test's macro makes of the inner one, and a field:
// with `zq_inner` defined as `zq_outer`, the unit built before the stop
// lines and the program gave 22 for 21.
const twoNamesProgram = `Pair: type = struct {
  zq_field: u32
  zq_rest: u32
}

main: (): i32 {
  zq_outer: u32 = 1
  r: u32 = 0
  {
    zq_inner: u32 = 2
    r = zq_outer + zq_inner * 10
  }
  p: Pair = Pair { zq_field: 0, zq_rest: 0 }
  i32_bits_u32(r + p.zq_field + p.zq_rest)
}
`

func TestBuildRefusesANameThatIsAMacroOfTheUnit(t *testing.T) {
	cc := foldingCC(t)
	t.Setenv("OAKCACHE", "off")
	dir := t.TempDir()
	path := filepath.Join(dir, "main.oak")
	if err := os.WriteFile(path, []byte(twoNamesProgram), 0o600); err != nil {
		t.Fatal(err)
	}
	binary := filepath.Join(dir, "program")

	// Without the macros the program is the twin: 21.
	t.Setenv("OAK_CC", cc)
	t.Setenv("OAK_CFLAGS", "")
	if code, out := oak(t, "build", "-o", binary, path); code != 0 {
		t.Fatalf("oak build without a macro: exit %d\n%s", code, out)
	}
	if got := exitCode(t, exec.CommandContext(t.Context(), binary).Run()); got != 21 {
		t.Fatalf("the program without a macro exits %d, want 21", got)
	}
	if err := os.Remove(binary); err != nil {
		t.Fatal(err)
	}

	t.Setenv("OAK_CFLAGS", "-Dzq_inner=zq_outer -Dzq_field=12")
	host := target.Host().String()
	want := "names failed:\n" +
		"error[OAK-C0601]: " + path + ":2:3: the field zq_field of Pair is a macro of a header of this unit: #define zq_field 12\n" +
		"  = note: the arguments of the C compiler for " + host + " define the macro\n" +
		"  = note: the C backend writes a value's name as the program spells it, and the C preprocessor replaces a macro's name wherever it stands; which names the headers define is a fact of the target\n" +
		"  = help: spell the name another way\n" +
		"error[OAK-C0601]: " + path + ":10:5: the local zq_inner of main is a macro of a header of this unit: #define zq_inner zq_outer\n" +
		"  = note: the arguments of the C compiler for " + host + " define the macro\n" +
		"  = note: the C backend writes a value's name as the program spells it, and the C preprocessor replaces a macro's name wherever it stands; which names the headers define is a fact of the target\n" +
		"  = help: spell the name another way\n"
	commands := [][]string{{"build", "-o", binary, path}, {"build", "--opt", "0", "-o", binary, path}, {"run", path}}
	for _, args := range commands {
		code, out := oak(t, args...)
		if code != 1 || out != want {
			t.Errorf("oak %s: exit %d, want 1, and it prints\n%s\nwant\n%s", strings.Join(args, " "), code, out, want)
		}
		if _, err := os.Stat(binary); err == nil {
			t.Errorf("oak %s wrote the program it refused", strings.Join(args, " "))
		}
	}

	// `oak vet` generates no C and asks no C compiler: which names a
	// header defines is a fact of the target, and the refusal is the C
	// stage's.
	if code, out := oak(t, "vet", path); code != 0 {
		t.Errorf("oak vet: exit %d\n%s", code, out)
	}
}

// A failure of the C compiler that is no stop line is the C compiler's to
// explain, as it was: its words reach the user as it wrote them, and the
// command says that the C compilation failed.
func TestBuildPassesOnWhatTheCCompilerSaysOfAnyOtherFailure(t *testing.T) {
	cc := foldingCC(t)
	t.Setenv("OAKCACHE", "off")
	t.Setenv("OAK_CC", cc)
	dir := t.TempDir()
	path := filepath.Join(dir, "main.oak")
	if err := os.WriteFile(path, []byte(twoNamesProgram), 0o600); err != nil {
		t.Fatal(err)
	}
	binary := filepath.Join(dir, "program")
	missing := filepath.Join(dir, "zq_missing.h")
	t.Setenv("OAK_CFLAGS", "-include "+missing)
	code, out := oak(t, "build", "-o", binary, path)
	if code != 1 {
		t.Fatalf("oak build with a header that does not exist: exit %d\n%s", code, out)
	}
	if !strings.Contains(out, "zq_missing.h") || !regexp.MustCompile(`(?m)^.*(?:error|fatal error): `).MatchString(out) {
		t.Errorf("the C compiler's words did not reach the user:\n%s", out)
	}
	if !strings.Contains(out, "oak build: C compilation for "+target.Host().String()+" failed (") {
		t.Errorf("the command does not say that the C compilation failed:\n%s", out)
	}
	if strings.Contains(out, "OAK-C0601") {
		t.Errorf("a failure that is no stop line was reported as a name of the program:\n%s", out)
	}
}

// runCCompiler holds the C compiler's words until it ends and then passes
// them on, for a compile that succeeds with a warning as for one that
// fails: only a stop line is reported in their place.
func TestTheCStagePassesOnTheWordsItHeld(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("the stand-in for the C compiler is a shell script")
	}
	shell, err := exec.LookPath("sh")
	if err != nil {
		t.Skip("no shell")
	}
	tgt := target.Host()
	drv := toolchain.Driver{Kind: "explicit", Path: shell}
	const unit = "int main(void) { return 0; }\n"
	for _, tt := range []struct {
		name, script, words, failure string
	}{
		{"a warning", "echo 'program.c:1:1: warning: something' >&2", "program.c:1:1: warning: something\n", ""},
		{"an error", "echo 'program.c:1:1: error: something else' >&2; exit 1", "program.c:1:1: error: something else\n", "C compilation for " + tgt.String() + " failed (" + shell + "): exit status 1"},
		{"nothing", "true", "", ""},
	} {
		var stderr bytes.Buffer
		words, err := runCCompiler(exec.Command(shell, "-c", tt.script), &stderr, tgt, drv, nil, "program.c", unit)
		if words != tt.words || stderr.String() != tt.words {
			t.Errorf("%s: the words are %q and standard error got %q, want %q for both", tt.name, words, stderr.String(), tt.words)
		}
		if got := fmt.Sprint(err); (tt.failure == "") != (err == nil) || (err != nil && got != tt.failure) {
			t.Errorf("%s: the error is %v, want %q", tt.name, err, tt.failure)
		}
	}
}

var objectLikeMacro = regexp.MustCompile(`^#define ([A-Za-z][A-Za-z0-9_]*) (.+)$`)

// The names are the host's own. The test asks the host's preprocessor for
// the object-like macros of a unit that holds <stdlib.h>, declares a
// local under one of them, and holds the build to the refusal: the name,
// the place, the definition the preprocessor gave. A host whose headers
// define no such name that a program can spell has nothing to refuse.
func TestBuildRefusesANameTheHostsHeadersDefine(t *testing.T) {
	cc := foldingCC(t)
	t.Setenv("OAKCACHE", "off")
	t.Setenv("OAK_CC", "")
	t.Setenv("OAK_CFLAGS", "")
	dir := t.TempDir()
	program := func(name string) string {
		return `package main

import("processnative")

zq_args: (): u64 effects { Host.Read } = processnative.processnative_args_size()

main: (): i32 {
  ` + name + `: u32 = 21
  i32_bits_u32(` + name + `)
}
`
	}
	write := func(name string) string {
		path := filepath.Join(dir, "main.oak")
		if err := os.WriteFile(path, []byte(program(name)), 0o600); err != nil {
			t.Fatal(err)
		}
		return path
	}
	unit := filepath.Join(dir, "unit.c")
	binary := filepath.Join(dir, "program")
	path := write("zq_twin")
	if code, out := oak(t, "build", "--emit-c", "-o", unit, path); code != 0 {
		t.Fatalf("oak build --emit-c: exit %d\n%s", code, out)
	}
	if code, out := oak(t, "build", "-o", binary, path); code != 0 {
		t.Fatalf("oak build of the twin: exit %d\n%s", code, out)
	}
	if got := exitCode(t, exec.CommandContext(t.Context(), binary).Run()); got != 21 {
		t.Fatalf("the twin exits %d, want 21", got)
	}
	listed, err := exec.CommandContext(t.Context(), cc, "-std=c99", "-dM", "-E", unit).Output()
	if err != nil {
		t.Skipf("the C compiler does not list the macros of a unit: %v", err)
	}
	definitions := map[string]string{}
	var names []string
	for _, line := range strings.Split(string(listed), "\n") {
		m := objectLikeMacro.FindStringSubmatch(line)
		if m == nil || strings.Contains(m[1], "__") || strings.HasPrefix(m[1], "OAK_") || strings.HasPrefix(m[1], "oak_") || m[2] == m[1] {
			continue
		}
		definitions[m[1]] = m[2]
		names = append(names, m[1])
	}
	sort.Strings(names)
	// The names the first table of D73 found on macOS come first, where
	// the host has them: one that is another plain identifier, one that
	// is a string.
	for _, known := range []string{"P_tmpdir", "sv_onstack"} {
		if _, has := definitions[known]; has {
			names = append([]string{known}, names...)
		}
	}
	refused := 0
	for _, name := range names {
		if refused == 3 {
			break
		}
		path := write(name)
		if code, _ := oak(t, "vet", path); code != 0 {
			continue // a name the front end does not take as a local
		}
		if code, out := oak(t, "build", "--emit-c", "-o", unit, path); code != 0 {
			t.Errorf("%s: oak vet accepts the program and oak build --emit-c does not:\n%s", name, out)
			continue
		}
		emitted, err := os.ReadFile(unit)
		if err != nil {
			t.Fatal(err)
		}
		if !bytes.Contains(emitted, []byte("\nOAK_NAME_IS_FREE("+name+");\n")) {
			continue // a name the emitter writes under a form of its own
		}
		if err := os.Remove(binary); err != nil && !os.IsNotExist(err) {
			t.Fatal(err)
		}
		code, out := oak(t, "build", "-o", binary, path)
		title := "error[OAK-C0601]: " + path + ":8:3: the local " + name + " of main is a macro of a header of this unit: #define " + name + " "
		at := strings.Index(out, title)
		if code != 1 || !strings.HasPrefix(out, "names failed:\n") || at < 0 {
			t.Errorf("%s (the host has `#define %s %s`): oak build exits %d and prints\n%s", name, name, definitions[name], code, out)
			continue
		}
		definition, _, _ := strings.Cut(out[at+len(title):], "\n")
		if strings.Join(strings.Fields(definition), " ") != strings.Join(strings.Fields(definitions[name]), " ") {
			t.Errorf("%s: the diagnostic gives the definition %q, and the preprocessor lists %q", name, definition, definitions[name])
		}
		if !regexp.MustCompile(`(?m)^  = note: the macro is defined at .+:\d+, which the generated C includes for ` + regexp.QuoteMeta(target.Host().String()) + `$`).MatchString(out) {
			t.Errorf("%s: the diagnostic does not say where the macro is defined:\n%s", name, out)
		}
		if said := cCompilerLine.FindAllString(out, -1); len(said) != 0 || strings.Contains(out, "C compilation for") {
			t.Errorf("%s: oak build passed C compiler output through:\n%s", name, out)
		}
		if _, err := os.Stat(binary); err == nil {
			t.Errorf("%s: oak build wrote the program it refused", name)
		}
		refused++
	}
	if refused == 0 {
		t.Skipf("none of the %d object-like macros of this host's unit is a name a program can write as a local", len(names))
	}
	t.Logf("%d of the host's macros refused as a local, of %d the preprocessor lists", refused, len(names))
}
