package main

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// The Oak shell has a row for every theorem of a large file: its row table
// is sized for the file (prove/solver/lean.oak lem_layout_for). It had room
// for 4,096 rows, and a file's later theorems got none, unreported: 5,028
// theorems gave 4,096 rows.
func TestOakShellReportsEveryTheoremOfALargeFile(t *testing.T) {
	const n = 4200
	var source strings.Builder
	for i := 0; i < n; i++ {
		fmt.Fprintf(&source, "t_%d: theorem () { u32(%d) + u32(1) == u32(%d) }\n", i, i, i+1)
	}
	source.WriteString("\nmain: (): i32 = 0\n")
	file := filepath.Join(t.TempDir(), "many.oak")
	if err := os.WriteFile(file, []byte(source.String()), 0o644); err != nil {
		t.Fatal(err)
	}
	code, text := oak(t, "prove", "--solver", "self", "--cross", "none", file)
	decided := 0
	for _, line := range strings.Split(text, "\n") {
		if strings.HasPrefix(line, "decided   t_") {
			decided++
		}
	}
	if code != 0 || decided != n {
		t.Fatalf("exit %d, %d of %d theorems decided; tail:\n%s", code, decided, n, text[max(0, len(text)-400):])
	}
}
