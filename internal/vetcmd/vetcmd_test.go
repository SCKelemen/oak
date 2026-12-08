package vetcmd

import (
	"bytes"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// scopeFixture writes a module's files and returns its directory.
func scopeFixture(t *testing.T, files map[string]string) string {
	t.Helper()
	root := t.TempDir()
	for name, text := range files {
		path := filepath.Join(root, filepath.FromSlash(name))
		if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
			t.Fatal(err)
		}
		writeScopeFixtureFile(t, path, text)
	}
	return root
}

func writeScopeFixtureFile(t *testing.T, path, text string) {
	t.Helper()
	if err := os.WriteFile(path, []byte(text), 0o644); err != nil {
		t.Fatal(err)
	}
}

// scopeFixtureLoop is a loop the checker cannot bound: one recorded assumption
// (OAK-D0103) in whichever package declares it.
const scopeFixtureLoop = `
spin: (n: u32): u32 {
  i: u32 = 0
  while i < n {
    i = i + 1
    n = n - 1
  }
  i
}
`

const scopeFixtureStringsMain = `package main

import("strings")

main: (): i32 {
  x := strings.ascii_lower(u8(65))
  i32_bits_u32(u32(x))
}
`

// The default listing is the root module's: the root's own assumptions
// stay, the standard library's are counted in one line, and --deps lists
// them all.
func TestVetScopesToRootModuleByDefault(t *testing.T) {
	dir := scopeFixture(t, map[string]string{
		"oak.mod": "module example.com/app\n",
		"main.oak": "package main\n\nimport(\"strings\")\n" + scopeFixtureLoop + `
main: (): i32 {
  x := strings.ascii_lower(u8(65))
  i32_bits_u32(spin(u32(x)))
}
`,
	})

	var stdout, stderr bytes.Buffer
	if code := vet(&stdout, &stderr, "", []string{dir}); code != 0 {
		t.Fatalf("default vet: exit %d\n%s%s", code, stdout.String(), stderr.String())
	}
	text := stdout.String() + stderr.String()
	if !strings.Contains(text, "warning[OAK-D0103]") || !strings.Contains(text, "loop in spin") {
		t.Errorf("the root's own assumption is missing:\n%s", text)
	}
	if strings.Contains(text, "<stdlib>") || strings.Contains(text, "OAK-T0701") {
		t.Errorf("dependency findings leaked into the default listing:\n%s", text)
	}
	if !strings.Contains(text, "1 recorded assumption(s);") {
		t.Errorf("the root's count is not the root's:\n%s", text)
	}
	if !strings.Contains(text, "in dependencies; use --deps to list them") {
		t.Errorf("the dependency count is missing:\n%s", text)
	}

	stdout.Reset()
	stderr.Reset()
	if code := vetWithDeps(&stdout, &stderr, "", true, []string{dir}); code != 0 {
		t.Fatalf("vet --deps: exit %d\n%s%s", code, stdout.String(), stderr.String())
	}
	all := stdout.String() + stderr.String()
	if !strings.Contains(all, "<stdlib>") || !strings.Contains(all, "OAK-T0701") {
		t.Errorf("--deps does not list the dependency findings:\n%s", all)
	}
	if !strings.Contains(all, "warning[OAK-D0103]") || !strings.Contains(all, "loop in spin") {
		t.Errorf("--deps lost the root's finding:\n%s", all)
	}
}

// A clean root that imports a library still gets a useful line: the
// library's findings are not the user's, and --deps is where they live.
func TestVetCleanRootCountsDependencyFindings(t *testing.T) {
	dir := scopeFixture(t, map[string]string{
		"oak.mod":  "module example.com/app\n",
		"main.oak": scopeFixtureStringsMain,
	})
	var stdout, stderr bytes.Buffer
	if code := vet(&stdout, &stderr, "", []string{dir}); code != 0 {
		t.Fatalf("default vet: exit %d\n%s%s", code, stdout.String(), stderr.String())
	}
	text := stdout.String() + stderr.String()
	if strings.Contains(text, "warning[") {
		t.Errorf("a clean root prints the library's warnings:\n%s", text)
	}
	if !strings.Contains(text, "no recorded assumptions in the root module") {
		t.Errorf("a clean root does not say so:\n%s", text)
	}
	if !strings.Contains(text, "in dependencies; use --deps to list them") {
		t.Errorf("the dependency count is missing:\n%s", text)
	}
}

// A file given by itself is the root of its own compilation, so its
// assumptions stay even though it imports the standard library.
func TestVetStandaloneFileIsRoot(t *testing.T) {
	file := filepath.Join(t.TempDir(), "alone.oak")
	writeScopeFixtureFile(t, file, "package main\n\nimport(\"strings\")\n"+scopeFixtureLoop+`
main: (): i32 {
  x := strings.ascii_lower(u8(65))
  i32_bits_u32(spin(u32(x)))
}
`)
	var stdout, stderr bytes.Buffer
	if code := vet(&stdout, &stderr, "", []string{file}); code != 0 {
		t.Fatalf("vet file: exit %d\n%s%s", code, stdout.String(), stderr.String())
	}
	text := stdout.String() + stderr.String()
	if !strings.Contains(text, "warning[OAK-D0103]") || !strings.Contains(text, "loop in spin") {
		t.Errorf("the standalone file's own assumption is hidden:\n%s", text)
	}
	if strings.Contains(text, "<stdlib>") {
		t.Errorf("the standalone file's dependencies are listed:\n%s", text)
	}
}

// Unsafe/FFI admissions are root findings: hiding library noise must not
// hide the assumptions the user's own code makes.
func TestVetKeepsRootUnsafeAssumptions(t *testing.T) {
	dir := scopeFixture(t, map[string]string{
		"oak.mod": "module example.com/app\n",
		"main.oak": `package main

import("strings")

c_getenv: (name: c.String): c.Ptr = c.extern("getenv")

home_length: (): u32 {
  p: c.Ptr = c_getenv(c.String("HOME"))
  n: u32 = 0
  unsafe {
    value: []u8 = c.borrow_string(p)
    n = len(value)
  }
  n
}

main: (): i32 {
  x := strings.ascii_lower(u8(65))
  i32_bits_u32(home_length() + u32(x))
}
`,
	})
	var stdout, stderr bytes.Buffer
	if code := vet(&stdout, &stderr, "", []string{dir}); code != 0 {
		t.Fatalf("vet: exit %d\n%s%s", code, stdout.String(), stderr.String())
	}
	text := stdout.String() + stderr.String()
	if !strings.Contains(text, "OAK-B0110") || !strings.Contains(text, "foreign buffer contract") {
		t.Errorf("the root's unsafe/FFI assumption is hidden:\n%s", text)
	}
	if strings.Contains(text, "<stdlib>") {
		t.Errorf("dependency findings leaked into the default listing:\n%s", text)
	}
}

// Exit status is unchanged by the scope: root warnings reject under the
// strict profile, a dependency's own warning does not, and errors reject
// under either listing.
func TestVetScopeKeepsExitCodes(t *testing.T) {
	root := scopeFixture(t, map[string]string{
		"oak.mod":  "module example.com/app\n",
		"main.oak": "package main\n" + scopeFixtureLoop + "main: (): i32 = i32_bits_u32(spin(u32(3)))\n",
	})
	for _, deps := range []bool{false, true} {
		var stdout, stderr bytes.Buffer
		if code := vetWithDeps(&stdout, &stderr, "strict", deps, []string{root}); code != 1 {
			t.Errorf("strict root, deps=%v: exit %d, want 1\n%s%s", deps, code, stdout.String(), stderr.String())
		}
	}

	dependency := scopeFixture(t, map[string]string{
		"app/oak.mod":  "module example.com/app\noak 0.1.0\nrequire example.com/lib 1.0.0\nreplace example.com/lib => ../lib\n",
		"app/main.oak": "package main\nimport(\"example.com/lib\")\nmain: (): i32 = i32_bits_u32(lib.spin(u32(3)))\n",
		"lib/oak.mod":  "module example.com/lib\noak 0.1.0\n",
		"lib/lib.oak":  "package lib\npub " + scopeFixtureLoop,
	})
	for _, deps := range []bool{false, true} {
		var stdout, stderr bytes.Buffer
		if code := vetWithDeps(&stdout, &stderr, "strict", deps, []string{filepath.Join(dependency, "app")}); code != 0 {
			t.Errorf("strict root with a dependency warning, deps=%v: exit %d, want 0\n%s%s", deps, code, stdout.String(), stderr.String())
		}
	}

	broken := scopeFixture(t, map[string]string{
		"oak.mod":  "module example.com/app\n",
		"main.oak": "package main\nmain: (): i32 = 0\n",
	})
	for _, deps := range []bool{false, true} {
		var stdout, stderr bytes.Buffer
		if code := vetWithDeps(&stdout, &stderr, "", deps, []string{filepath.Join(broken, "missing")}); code != 1 {
			t.Errorf("missing target, deps=%v: exit %d, want 1", deps, code)
		}
	}
}
