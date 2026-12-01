package modcmd

import (
	"bytes"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// `oak mod edit` and the pin of a requirement: the archive URL and digest
// a `require` line may carry (docs/spec/83-modules.md section 4.4;
// docs/spec/115-tooling.md section 2, the row of `oak mod edit`). Review
// report modules-packages, finding F5, part 4, and row "T4 · MP-17" of
// docs/notes/v1-roadmap-2026-12/tools-modules.md: `--require lib@0.1.1`
// over a pinned line wrote `require example.org/lib 0.1.1` and printed
// `rewrote oak.mod`. The command is run in this process.

const (
	pinDigest    = "sha256:0000000000000000000000000000000000000000000000000000000000000007"
	pinURL       = "https://example.invalid/lib-0.1.0.tar.gz"
	pinnedLine   = "require example.org/lib 0.1.0 " + pinURL + " " + pinDigest
	manifestHead = "module example.org/app\noak 0.1.0\n"
)

// runEdit writes manifest as the oak.mod of a new directory and runs `oak
// mod edit` there with flags, given as the command line gives them: a flag
// and its value in turn. It returns the exit status, standard output,
// standard error, the manifest afterwards and its path.
func runEdit(t *testing.T, manifest string, flags ...string) (code int, stdout, stderr, after, path string) {
	t.Helper()
	dir := t.TempDir()
	path = filepath.Join(dir, "oak.mod")
	if err := os.WriteFile(path, []byte(manifest), 0o644); err != nil {
		t.Fatal(err)
	}
	var edits []edit
	for i := 0; i+1 < len(flags); i += 2 {
		value := &editValue{kind: strings.TrimPrefix(flags[i], "--"), edits: &edits}
		if err := value.Set(flags[i+1]); err != nil {
			t.Fatalf("%s %s: %v", flags[i], flags[i+1], err)
		}
	}
	var out, errs bytes.Buffer
	code = editManifest(&out, &errs, dir, edits)
	text, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	return code, out.String(), errs.String(), string(text), path
}

// At the version a pinned line states, `--require` leaves the line as it
// is: with its URL and digest, its comment and its spacing, and however
// the version is spelled on either side (`v0.1.0` is `0.1.0`).
func TestEditRequireKeepsAPinnedLineAtItsVersion(t *testing.T) {
	for _, c := range []struct {
		name, line, require string
	}{
		{"same spelling", pinnedLine, "example.org/lib@0.1.0"},
		{"v on the command line", pinnedLine, "example.org/lib@v0.1.0"},
		{"v in the manifest", "require example.org/lib v0.1.0 " + pinURL + " " + pinDigest, "example.org/lib@0.1.0"},
		{"a comment after the pin", pinnedLine + " // audited", "example.org/lib@0.1.0"},
		{"tabs and an indent", "\trequire\texample.org/lib\t0.1.0\t" + pinURL + "\t" + pinDigest, "example.org/lib@0.1.0"},
	} {
		t.Run(c.name, func(t *testing.T) {
			manifest := manifestHead + c.line + "\n"
			code, stdout, stderr, after, _ := runEdit(t, manifest, "--require", c.require)
			if code != 0 || stderr != "" || !strings.Contains(stdout, "rewrote ") {
				t.Fatalf("exit %d\nstdout: %s\nstderr: %s", code, stdout, stderr)
			}
			if after != manifest {
				t.Errorf("the pinned line must stay as it is:\n%s", after)
			}
		})
	}
}

// At another version the digest of a pinned line is of another archive, so
// `--require` can neither keep the pin nor write the new one. It refuses:
// nothing is written, and the error names the line of oak.mod, how to
// state the new pin, and how to say that no pin is meant.
func TestEditRequireRefusesAnotherVersionOfAPinnedLine(t *testing.T) {
	const two = "require example.org/two 2.0.0 https://example.invalid/two-2.0.0.tar.gz " + pinDigest
	for _, c := range []struct {
		name, manifest string
		flags          []string
		place          string
		path, version  string
	}{
		{"the review's case", manifestHead + pinnedLine + "\n",
			[]string{"--require", "example.org/lib@0.1.1"}, ":3:1: ", "example.org/lib", "0.1.1"},
		{"a comment after the pin", manifestHead + pinnedLine + " // audited\n",
			[]string{"--require", "example.org/lib@0.1.1"}, ":3:1: ", "example.org/lib", "0.1.1"},
		{"an indented line", manifestHead + "\t" + pinnedLine + "\n",
			[]string{"--require", "example.org/lib@0.1.1"}, ":3:2: ", "example.org/lib", "0.1.1"},
		{"the second of two pins", manifestHead + pinnedLine + "\n" + two + "\n",
			[]string{"--require", "example.org/two@2.0.1"}, ":4:1: ", "example.org/two", "2.0.1"},
		{"after the same version", manifestHead + pinnedLine + "\n",
			[]string{"--require", "example.org/lib@0.1.0", "--require", "example.org/lib@0.1.1"}, ":3:1: ", "example.org/lib", "0.1.1"},
		{"after an edit that would have been written", manifestHead + pinnedLine + "\n",
			[]string{"--module-version", "1.2.3", "--require", "example.org/lib@0.1.1"}, ":3:1: ", "example.org/lib", "0.1.1"},
		{"after a line above it was dropped", manifestHead + "require example.org/first 1.0.0\n" + pinnedLine + "\n",
			[]string{"--droprequire", "example.org/first", "--require", "example.org/lib@0.1.1"}, ":4:1: ", "example.org/lib", "0.1.1"},
		{"a pinned line whose version does not parse", manifestHead + "require example.org/lib 0.1 " + pinURL + " " + pinDigest + "\n",
			[]string{"--require", "example.org/lib@0.1.1"}, ":3:1: ", "example.org/lib", "0.1.1"},
	} {
		t.Run(c.name, func(t *testing.T) {
			code, stdout, stderr, after, path := runEdit(t, c.manifest, c.flags...)
			if code != 1 || stdout != "" {
				t.Fatalf("exit %d, want 1 and nothing on standard output\nstdout: %s\nstderr: %s", code, stdout, stderr)
			}
			if after != c.manifest {
				t.Errorf("a refused edit must write nothing:\n%s", after)
			}
			for _, want := range []string{
				"oak mod edit: " + path + c.place + "require " + c.path + " ",
				"; --require does not drop a pin\n",
				"\n    require " + c.path + " " + c.version + " <url> sha256:<64 hex digits>\n",
				"\n    --droprequire " + c.path + " --require " + c.path + "@" + c.version + "\n",
			} {
				if !strings.Contains(stderr, want) {
					t.Errorf("the refusal lacks %q:\n%s", want, stderr)
				}
			}
		})
	}
}

// The refusal, whole: the place as line and column, what the line carries,
// and the two things the edit can mean. With a `replace` of the path it
// says that `--droprequire` takes that too.
func TestEditRequireRefusalText(t *testing.T) {
	_, _, stderr, _, path := runEdit(t, manifestHead+pinnedLine+"\n", "--require", "example.org/lib@0.1.1")
	want := "oak mod edit: " + path + ":3:1: require example.org/lib 0.1.0 carries the location and digest of its archive, which cannot pin 0.1.1; --require does not drop a pin\n" +
		"  to pin 0.1.1, replace the line with the one `oak mod pack` printed for that version:\n" +
		"    require example.org/lib 0.1.1 <url> sha256:<64 hex digits>\n" +
		"  to require 0.1.1 without a pin, drop the requirement first:\n" +
		"    --droprequire example.org/lib --require example.org/lib@0.1.1\n"
	if stderr != want {
		t.Errorf("refusal:\n%s\nwant:\n%s", stderr, want)
	}
	manifest := manifestHead + pinnedLine + "\nreplace example.org/lib => ../lib\n"
	code, _, stderr, after, _ := runEdit(t, manifest, "--require", "example.org/lib@0.1.1")
	if code != 1 || after != manifest {
		t.Fatalf("exit %d\n%s", code, after)
	}
	if want := "drop the requirement first, which drops its replace too, and state that again with --replace:\n"; !strings.Contains(stderr, want) {
		t.Errorf("the refusal lacks %q:\n%s", want, stderr)
	}
}

// `--droprequire` is asked to remove the line, and the pin goes with it;
// the command says which pin that was. Dropping and requiring again is the
// way to say that no pin is meant.
func TestEditDropRequireReportsThePinItDrops(t *testing.T) {
	note := "dropped require example.org/lib 0.1.0 with its pin: " + pinURL + " " + pinDigest + "\n"
	for _, c := range []struct {
		name, manifest string
		flags          []string
		after          string
		noted          bool
	}{
		{"a pinned line", manifestHead + pinnedLine + "\n",
			[]string{"--droprequire", "example.org/lib"}, manifestHead, true},
		{"dropped and required again", manifestHead + pinnedLine + "\n",
			[]string{"--droprequire", "example.org/lib", "--require", "example.org/lib@0.1.1"}, manifestHead + "require example.org/lib 0.1.1\n", true},
		{"a line without a pin", manifestHead + "require example.org/lib 0.1.0\n",
			[]string{"--droprequire", "example.org/lib"}, manifestHead, false},
		{"another path", manifestHead + pinnedLine + "\nrequire example.org/two 2.0.0\n",
			[]string{"--droprequire", "example.org/two"}, manifestHead + pinnedLine + "\n", false},
	} {
		t.Run(c.name, func(t *testing.T) {
			code, stdout, stderr, after, _ := runEdit(t, c.manifest, c.flags...)
			if code != 0 || stderr != "" || after != c.after {
				t.Fatalf("exit %d\nstdout: %s\nstderr: %s\nmanifest:\n%s", code, stdout, stderr, after)
			}
			if strings.Contains(stdout, note) != c.noted {
				t.Errorf("standard output, with the pin reported = %v:\n%s", !c.noted, stdout)
			}
			if !strings.HasSuffix(stdout, "oak.mod\n") || !strings.Contains(stdout, "rewrote ") {
				t.Errorf("standard output must end with the file that was rewritten:\n%s", stdout)
			}
		})
	}
}

// The edits that do not name a pinned requirement leave its line as it
// is, and `--require` still sets the version of a line without a pin and
// appends a line for a path the manifest does not require.
func TestEditLeavesAPinnedLineToEveryOtherEdit(t *testing.T) {
	for _, c := range []struct {
		name, manifest string
		flags          []string
		after          string
	}{
		{"--replace", manifestHead + pinnedLine + "\n",
			[]string{"--replace", "example.org/lib=>../lib"}, manifestHead + pinnedLine + "\nreplace example.org/lib => ../lib\n"},
		{"--replace over a replace", manifestHead + pinnedLine + "\nreplace example.org/lib => ../old\n",
			[]string{"--replace", "example.org/lib=>../new"}, manifestHead + pinnedLine + "\nreplace example.org/lib => ../new\n"},
		{"--dropreplace", manifestHead + pinnedLine + "\nreplace example.org/lib => ../lib\n",
			[]string{"--dropreplace", "example.org/lib"}, manifestHead + pinnedLine + "\n"},
		{"--module-version", manifestHead + pinnedLine + "\n",
			[]string{"--module-version", "1.2.3"}, manifestHead + pinnedLine + "\nversion 1.2.3\n"},
		{"--profile", manifestHead + pinnedLine + "\n",
			[]string{"--profile", "strict"}, manifestHead + pinnedLine + "\nprofile strict\n"},
		{"--require of another path", manifestHead + pinnedLine + "\n",
			[]string{"--require", "example.org/other@1.0.0"}, manifestHead + pinnedLine + "\nrequire example.org/other 1.0.0\n"},
		{"--require of a path a comment names", manifestHead + "// " + pinnedLine + "\n",
			[]string{"--require", "example.org/lib@0.1.1"}, manifestHead + "// " + pinnedLine + "\nrequire example.org/lib 0.1.1\n"},
		{"--require over a line without a pin", manifestHead + "require example.org/lib 0.1.0\n",
			[]string{"--require", "example.org/lib@0.1.1"}, manifestHead + "require example.org/lib 0.1.1\n"},
	} {
		t.Run(c.name, func(t *testing.T) {
			code, stdout, stderr, after, _ := runEdit(t, c.manifest, c.flags...)
			if code != 0 || stderr != "" {
				t.Fatalf("exit %d\nstdout: %s\nstderr: %s", code, stdout, stderr)
			}
			if after != c.after {
				t.Errorf("manifest:\n%s\nwant:\n%s", after, c.after)
			}
		})
	}
}

// A `require` line that is neither `require path version` nor that with a
// URL and a digest is not one `--require` rewrites: an archive URL without
// its digest was dropped with the rest of the line. The line stays, and
// the parse of the result refuses the edit and names it.
func TestEditRequireLeavesAMalformedLineToTheParser(t *testing.T) {
	manifest := manifestHead + "require example.org/lib 0.1.0 " + pinURL + "\n"
	code, stdout, stderr, after, _ := runEdit(t, manifest, "--require", "example.org/lib@0.1.1")
	if code != 1 || stdout != "" || after != manifest {
		t.Fatalf("exit %d\nstdout: %s\nmanifest:\n%s", code, stdout, after)
	}
	if want := "the edited manifest does not parse: oak.mod:3: require directive takes a path and a version"; !strings.Contains(stderr, want) {
		t.Errorf("standard error lacks %q:\n%s", want, stderr)
	}
}
