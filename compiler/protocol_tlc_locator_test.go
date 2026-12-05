package compiler

import (
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"testing"
)

// testsOfTLC reads the test sources of this package and returns the tests
// that ask LocateTLC, and the tests that start TLC themselves
// (`"tlc2.TLC"` in their text). The test that reads them is left out.
func testsOfTLC(t *testing.T, self string) (asking, starting []string) {
	t.Helper()
	files, err := filepath.Glob("*_test.go")
	if err != nil || len(files) == 0 {
		t.Fatalf("the test sources of the package: %v, %v", files, err)
	}
	declared := regexp.MustCompile(`(?m)^func (Test[A-Za-z0-9_]*)\(t \*testing\.T\) \{`)
	for _, file := range files {
		text, err := os.ReadFile(file)
		if err != nil {
			t.Fatal(err)
		}
		// A function's text runs to the next declaration at the left margin.
		for _, function := range regexp.MustCompile(`(?m)^func `).Split(string(text), -1) {
			name := declared.FindStringSubmatch("func " + function)
			if name == nil || name[1] == self {
				continue
			}
			if strings.Contains(function, "LocateTLC()") {
				asking = append(asking, name[1])
			}
			if strings.Contains(function, `"tlc2.TLC"`) {
				starting = append(starting, name[1])
			}
		}
	}
	sort.Strings(asking)
	sort.Strings(starting)
	return asking, starting
}

// The tests that hand a generated module to TLC ask LocateTLC for the Java
// runtime and the jar, as `oak protocol --conform --tlc` does
// (docs/spec/112-protocols.md section 4a): each runs where the command
// would run TLC, and where it would not, each skips with the locator's own
// reason. Two of them looked for `java` on the path and for
// OAK_TLA2TOOLS_JAR themselves, so with a runtime named by OAK_JAVA and the
// jar in the locator's cache four tests ran and those two skipped, and with
// the jar named and a `java` on the path that does not run they failed.
//
// The test holds two things. No test of the package starts TLC without
// asking the locator. And the test binary, run again for the tests that ask
// it with OAK_JAVA naming a program that is not there, skips every one of
// them with what LocateTLC says of that program.
func TestTestsOfTLCSkipWithTheLocatorsReason(t *testing.T) {
	asking, starting := testsOfTLC(t, "TestTestsOfTLCSkipWithTheLocatorsReason")
	if len(asking) < 6 {
		t.Fatalf("%d tests of the package ask LocateTLC, and six did when this test was written: %v", len(asking), asking)
	}
	asks := map[string]bool{}
	for _, name := range asking {
		asks[name] = true
	}
	for _, name := range starting {
		if !asks[name] {
			t.Errorf("%s starts TLC and does not ask LocateTLC for the runtime and the jar", name)
		}
	}

	missing := filepath.Join(t.TempDir(), "no-java")
	t.Setenv("OAK_JAVA", missing)
	_, _, reason := LocateTLC()
	if !strings.Contains(reason, missing) {
		t.Fatalf("LocateTLC with OAK_JAVA=%s gives the reason %q, which does not name it", missing, reason)
	}
	executable, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	child := exec.Command(executable, "-test.run=^("+strings.Join(asking, "|")+")$", "-test.v", "-test.count=1")
	out, err := child.CombinedOutput()
	if err != nil {
		t.Fatalf("the tests of TLC without a runtime: %v\n%s", err, out)
	}
	for _, name := range asking {
		if !strings.Contains(string(out), "--- SKIP: "+name+" ") {
			t.Errorf("%s did not skip without a Java runtime:\n%s", name, out)
		}
	}
	if got := strings.Count(string(out), ": "+reason+"\n"); got != len(asking) {
		t.Errorf("%d of %d skips carry the locator's reason %q:\n%s", got, len(asking), reason, out)
	}
}
