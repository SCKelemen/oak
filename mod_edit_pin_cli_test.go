package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// `oak mod edit` never drops the pin of a requirement without saying so
// (docs/spec/115-tooling.md section 2; the pin is the archive URL and
// digest of docs/spec/83-modules.md section 4.4). Review report
// modules-packages, finding F5, part 4: `oak mod edit --require
// lib@0.1.1` rewrote a pinned line as `require example.org/lib 0.1.1` and
// printed `rewrote app/oak.mod`. The cases of each edit are in
// internal/modcmd/edit_test.go; this runs the three that matter through
// the command line, flags and exit status included.
func TestModEditNeverDropsAPinSilently(t *testing.T) {
	digest := "sha256:" + strings.Repeat("0", 63) + "7"
	pin := "https://example.invalid/lib-0.1.0.tar.gz " + digest
	manifest := "module example.org/app\noak 0.1.0\nrequire example.org/lib 0.1.0 " + pin + "\n"
	app := writeTree(t, map[string]string{"oak.mod": manifest, "main.oak": "package main\n\nmain: (): i32 = 0\n"})
	path := filepath.Join(app, "oak.mod")
	read := func() string {
		t.Helper()
		text, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		return string(text)
	}

	// The version the line states: the line stays as it is.
	if code, out := run(t, "edit", "--require", "example.org/lib@0.1.0", app); code != 0 || !strings.Contains(out, "rewrote "+path) || read() != manifest {
		t.Fatalf("the same version: exit %d\n%s\n%s", code, out, read())
	}

	// Another version: refused, nothing written, and the error names the
	// line, the line that states the new pin, and the flags that drop one.
	code, out := run(t, "edit", "--require", "example.org/lib@0.1.1", app)
	if code != 1 || read() != manifest {
		t.Fatalf("another version: exit %d, want 1 and the manifest as it was\n%s\n%s", code, out, read())
	}
	for _, want := range []string{
		"oak mod edit: " + path + ":3:1: require example.org/lib 0.1.0 ",
		"--require does not drop a pin",
		"require example.org/lib 0.1.1 <url> sha256:<64 hex digits>",
		"--droprequire example.org/lib --require example.org/lib@0.1.1",
	} {
		if !strings.Contains(out, want) {
			t.Errorf("the refusal lacks %q:\n%s", want, out)
		}
	}
	if strings.Contains(out, "rewrote") {
		t.Errorf("a refused edit says it rewrote the manifest:\n%s", out)
	}

	// The flags the refusal names: the requirement is dropped and stated
	// again without a pin, and the command says which pin went.
	code, out = run(t, "edit", "--droprequire", "example.org/lib", "--require", "example.org/lib@0.1.1", app)
	if want := "module example.org/app\noak 0.1.0\nrequire example.org/lib 0.1.1\n"; code != 0 || read() != want {
		t.Fatalf("drop and require: exit %d\n%s\n%s", code, out, read())
	}
	if want := "dropped require example.org/lib 0.1.0 with its pin: " + pin + "\n"; !strings.Contains(out, want) {
		t.Errorf("the dropped pin is not reported; want %q:\n%s", want, out)
	}
}
