package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// `oak build` over a pattern (docs/spec/115-tooling.md section 1, "Package
// patterns"; review report cli-dx, finding 4): a package the pattern
// reaches is built when it declares main, and checked without being linked
// when it does not. TestBuildPatternChecksLibraryPackagesAndBuildsExecutables
// holds that for the C link; the tests here hold the rest of the rule.

// patternModule is a module of two library packages and one program.
func patternModule(t *testing.T) string {
	t.Helper()
	return writeTree(t, map[string]string{
		"oak.mod":           "module example.org/m\noak 0.1.0\n",
		"alpha/alpha.oak":   "package alpha\n\npub one: (): i32 = 1\n",
		"cmd/prog/main.oak": "package main\n\nimport(\"example.org/m/alpha\")\n\nmain: (): i32 = alpha.one() + 6\n",
		"zeta/zeta.oak":     "package zeta\n\npub three: (): i32 = 3\n",
	})
}

// A package without main is checked, not linked, under every link that
// makes an executable: the Oak assembler's lanes refused it with
// OAK-C0201, as the C link did before. The targets are named, so the
// assembler's lanes run on any host; none of them starts a C compiler.
func TestBuildPatternChecksLibrariesUnderEveryLink(t *testing.T) {
	for _, c := range []struct {
		name   string
		flags  []string
		output string
		built  string
	}{
		{"link oak", []string{"--link", "oak", "--target", "linux/arm64"}, "prog", "Built cmd/prog -> prog (linked by the Oak assembler)"},
		{"verified", []string{"--verified", "--target", "linux/arm64"}, "prog", "Built cmd/prog -> prog (linked by the Oak assembler)"},
		{"link oak-image", []string{"--link", "oak-image", "--target", "freestanding/arm64"}, "prog.elf", "Built cmd/prog -> prog.elf (linked by the Oak assembler)"},
	} {
		t.Run(c.name, func(t *testing.T) {
			t.Chdir(patternModule(t))
			code, out := oak(t, append(append([]string{"build"}, c.flags...), "./...")...)
			if code != 0 {
				t.Fatalf("exit %d, want 0\n%s", code, out)
			}
			for _, line := range []string{c.built, "Checked alpha (library)", "Checked zeta (library)"} {
				if !strings.Contains(out, line+"\n") {
					t.Errorf("no line %q in\n%s", line, out)
				}
			}
			if strings.Contains(out, "OAK-C0201") {
				t.Errorf("a package the pattern reached was held to having main:\n%s", out)
			}
			if _, err := os.Stat(c.output); err != nil {
				t.Errorf("the program was not written: %v", err)
			}
			for _, library := range []string{"alpha", "zeta"} {
				if _, err := os.Stat(library + ".o"); err == nil {
					t.Errorf("%s was written for a package that is only checked", library+".o")
				}
			}
		})
	}
	// A freestanding module is an object, which needs no entry: every
	// package gets one, the libraries too.
	t.Run("freestanding objects", func(t *testing.T) {
		t.Chdir(patternModule(t))
		code, out := oak(t, "build", "--link", "oak", "--target", "freestanding/arm64", "./...")
		if code != 0 || strings.Contains(out, "Checked") {
			t.Fatalf("exit %d, want every package built\n%s", code, out)
		}
		for _, object := range []string{"prog.o", "alpha.o", "zeta.o"} {
			if _, err := os.Stat(object); err != nil {
				t.Errorf("no object for a package of the pattern: %v", err)
			}
		}
	})
}

// Every package of a pattern is built or checked whatever became of the
// others, as `oak vet ./...` checks them all: the first one that fails
// does not hide the rest, and it decides the exit status.
func TestBuildPatternGoesOnPastAFailure(t *testing.T) {
	root := patternModule(t)
	if err := os.WriteFile(filepath.Join(root, "alpha", "alpha.oak"), []byte("package alpha\n\npub one: (): i32 = true\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	// The program imports the broken package, and fails with it; the other
	// library does not, and is checked.
	t.Chdir(root)
	code, out := oak(t, "build", "--link", "oak", "--target", "linux/arm64", "./...")
	if code != 1 {
		t.Fatalf("exit %d, want 1\n%s", code, out)
	}
	if got := strings.Count(out, "expected return type i32, got Bool"); got != 2 {
		t.Errorf("the type error is reported %d times, want once for the library and once for the program that imports it:\n%s", got, out)
	}
	if !strings.Contains(out, "Checked zeta (library)\n") {
		t.Errorf("the package after the failure was not checked:\n%s", out)
	}
	if strings.Contains(out, "Built") || strings.Contains(out, "Checked alpha") {
		t.Errorf("a package that fails was reported as built or checked:\n%s", out)
	}
	// `oak vet` says the same of the same packages.
	if code, vet := oak(t, "vet", "./..."); code != 1 || strings.Count(vet, "expected return type i32, got Bool") != 2 || !strings.Contains(vet, "zeta: no recorded assumptions") {
		t.Errorf("oak vet ./...: exit %d\n%s", code, vet)
	}
}

// A package that an argument names itself is a program, a pattern beside
// it or not: without main its build fails with OAK-C0201, and the pattern's
// other packages are built and checked all the same.
func TestBuildNamedLibraryIsAProgramBesideAPattern(t *testing.T) {
	t.Chdir(patternModule(t))
	code, out := oak(t, "build", "--link", "oak", "--target", "linux/arm64", "./alpha", "./...")
	if code != 1 || !strings.Contains(out, "error[OAK-C0201]") || !strings.Contains(out, "package example.org/m/alpha declares none") {
		t.Fatalf("exit %d, want OAK-C0201 for the package that was named\n%s", code, out)
	}
	if strings.Contains(out, "Checked alpha") || strings.Count(out, "OAK-C0201") != 1 {
		t.Errorf("the named package was also taken as one the pattern reached, or another was refused:\n%s", out)
	}
	for _, line := range []string{"Built cmd/prog -> prog (linked by the Oak assembler)", "Checked zeta (library)"} {
		if !strings.Contains(out, line+"\n") {
			t.Errorf("no line %q in\n%s", line, out)
		}
	}
	// A pattern that reaches libraries alone has nothing to link, and
	// starts no C compiler.
	t.Setenv("OAK_CC", filepath.Join(t.TempDir(), "no-such-compiler"))
	code, out = oak(t, "build", "./alpha/...", "./zeta/...")
	if code != 0 || out != "Checked alpha (library)\nChecked zeta (library)\n" {
		t.Errorf("a pattern of libraries: exit %d\n%s", code, out)
	}
}

// `oak run` and `oak install` take one program. A pattern is a usage
// error that says so; `oak run` used to report a missing file named
// `./...`, and `oak install` exited 1 with `"..." is not a package name`.
func TestRunAndInstallRefuseAPattern(t *testing.T) {
	t.Chdir(patternModule(t))
	t.Setenv("OAKBIN", filepath.Join(t.TempDir(), "bin"))
	for _, c := range []struct {
		command, pattern, message string
	}{
		{"run", "./...", "oak run: ./... is a package pattern, and oak run runs one program: name its package directory or its file\n"},
		{"run", "cmd/...", "oak run: cmd/... is a package pattern, and oak run runs one program: name its package directory or its file\n"},
		{"install", "./...", "oak install: ./... is a package pattern, and oak install installs one program: name its package directory\n"},
	} {
		if code, out := oak(t, c.command, c.pattern); code != 2 || out != c.message {
			t.Errorf("oak %s %s: exit %d, want 2 and %q\n%s", c.command, c.pattern, code, c.message, out)
		}
	}
	if entries, err := os.ReadDir(os.Getenv("OAKBIN")); err == nil && len(entries) != 0 {
		t.Errorf("oak install of a pattern installed %d files", len(entries))
	}
}
