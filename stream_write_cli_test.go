package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/stdlib"
)

// Run the published Oak boundary test against each compiled replacement.
// Require a failed test so a broken module or compiler error cannot kill a mutant.
func TestStreamWriteWindowMutations(t *testing.T) {
	fixture, err := os.ReadFile(filepath.Join("examples", "io", "streamcopy", "tests", "write_test.oak"))
	if err != nil {
		t.Fatal(err)
	}
	source := stdlib.Packages["stream"]
	for _, m := range []struct{ name, from, to string }{
		{"overwrite_prefix", "dst[at:len(dst)]", "dst[u32(0):len(dst) - at]"},
		{"lose_initial_cursor", "length[0] = at + n", "length[0] = n"},
		{"short_write_ready", "n == len(src) ? ready(n) | ended(n)", "n <= len(src) ? ready(n) | ended(n)"},
	} {
		t.Run(m.name, func(t *testing.T) {
			if strings.Count(source, m.from) != 1 {
				t.Fatalf("expected one mutation site %q", m.from)
			}
			dir := writeTree(t, map[string]string{
				"oak.mod":           "module example.com/writewindow\noak 0.1.0\n",
				"stream/stream.oak": strings.Replace(source, m.from, m.to, 1),
				"write_test.oak":    strings.Replace(string(fixture), `import("stream")`, `import("example.com/writewindow/stream")`, 1),
			})
			code, output := oak(t, "test", "--run", "^TestStreamWriteBoundaries$", dir)
			if code != 1 || !strings.Contains(output, "FAIL "+filepath.Join(dir, "TestStreamWriteBoundaries")) {
				t.Fatalf("mutation did not fail the Oak boundary test: exit %d\n%s", code, output)
			}
		})
	}
}
