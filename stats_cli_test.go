package main

import (
	"bytes"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/internal/stats"
)

// statsOfProcess runs the test binary as the oak command (TestMain) with
// OAK_STATS set to value, and returns its standard error and the counts of
// the line it printed, if it printed one. The counters are a process's, so
// the counts of one command are read from a process that ran only it.
func statsOfProcess(t *testing.T, value string, args ...string) (stderr string, counts stats.Counts, printed bool) {
	t.Helper()
	executable, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	scratch := t.TempDir()
	child := exec.Command(executable, args...)
	child.Env = append(os.Environ(), stats.Env+"="+value, "TMPDIR="+scratch, "TMP="+scratch, "TEMP="+scratch, "OAKCACHE=off")
	var out, errs bytes.Buffer
	child.Stdout, child.Stderr = &out, &errs
	if err := child.Run(); err != nil {
		t.Fatalf("oak %s: %v\n%s", strings.Join(args, " "), err, errs.String())
	}
	for _, line := range strings.Split(errs.String(), "\n") {
		if read, ok := stats.ParseLine(line); ok {
			if printed {
				t.Fatalf("oak %s printed two lines of counters:\n%s", strings.Join(args, " "), errs.String())
			}
			counts, printed = read, true
		}
	}
	return errs.String(), counts, printed
}

// OAK_STATS makes a command print the counts of its work on one line of
// standard error when it ends (docs/spec/115-tooling.md section 3.3), and
// only then.
func TestStatsLineOnRequest(t *testing.T) {
	dir := t.TempDir()
	source := filepath.Join(dir, "main.oak")
	if err := os.WriteFile(source, []byte("main: (): i32 = {\n  k: i32 = 40\n  k + 2\n}\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	c := filepath.Join(dir, "main.c")
	for _, off := range []string{"", "0"} {
		if stderr, _, printed := statsOfProcess(t, off, "build", "--emit-c", "-o", c, source); printed {
			t.Errorf("%s=%q: a line of counters was printed:\n%s", stats.Env, off, stderr)
		}
	}
	stderr, counts, printed := statsOfProcess(t, "1", "build", "--emit-c", "-o", c, source)
	if !printed {
		t.Fatalf("%s=1: no line of counters on standard error:\n%s", stats.Env, stderr)
	}
	if !strings.HasSuffix(stderr, "\n") || !strings.HasPrefix(stderr[strings.LastIndex(strings.TrimSuffix(stderr, "\n"), "\n")+1:], stats.LinePrefix) {
		t.Errorf("the line of counters is not the last line of standard error:\n%s", stderr)
	}
	emitted, err := os.ReadFile(c)
	if err != nil {
		t.Fatal(err)
	}
	// The command reads its one file twice today (once to see what kind of
	// program it is), which is why files may be 2.
	want := map[string]func(uint64) bool{
		"files":            func(n uint64) bool { return n == 1 || n == 2 },
		"tokens":           func(n uint64) bool { return n > 10 && n < 80 },
		"nodes":            func(n uint64) bool { return n > 4 && n < 60 },
		"library-packages": func(n uint64) bool { return n == 0 },
		"export-parses":    func(n uint64) bool { return n == 0 },
		"type-checks":      func(n uint64) bool { return n >= 1 && n <= 3 },
		"c-functions":      func(n uint64) bool { return n == 1 },
		"c-bytes":          func(n uint64) bool { return n == uint64(len(emitted)) },
		stats.AllocBytes:   func(n uint64) bool { return n > 0 },
		stats.Mallocs:      func(n uint64) bool { return n > 0 },
	}
	for name, holds := range want {
		value, counted := counts.Value(name)
		if !counted || !holds(value) {
			t.Errorf("%s=%d (counted: %v) for a program of one function, whose C is %d bytes: %s", name, value, counted, len(emitted), counts)
		}
	}
}

// A command that compiles nothing counts nothing: no source is parsed, no
// library package loaded and nothing checked before a command asks for it.
// What the process allocates before that is the runtime's to count and is
// not zero.
func TestStatsCountNothingAtStartUp(t *testing.T) {
	stderr, counts, printed := statsOfProcess(t, "1", "env")
	if !printed {
		t.Fatalf("oak env printed no line of counters:\n%s", stderr)
	}
	for _, count := range counts {
		if count.Name == stats.AllocBytes || count.Name == stats.Mallocs {
			continue
		}
		if count.Value != 0 {
			t.Errorf("%s=%d after a command that compiles nothing: %s", count.Name, count.Value, counts)
		}
	}
}
