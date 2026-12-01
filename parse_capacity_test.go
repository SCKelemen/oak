package main

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// The parser written in Oak sizes its tables for the file it parses
// (prove/solver/tree.oak par_layout_for): a source past the default
// capacity of 65,536 tokens is parsed, and its theorems are lowered and
// decided in Oak, both on the default path (prove/solver/hosted/main.oak)
// and under --solver self (prove/solver/shell.oak). Before, the file was
// refused (reason 250), and the default path left its theorems to the Go
// lowering. In the parity census of 2026-12-01 that was the two largest
// probe files, 4,111 rows.
func TestOakParserTakesAFilePastItsDefaultCapacity(t *testing.T) {
	var source strings.Builder
	// About 69,000 tokens of functions no theorem calls.
	for i := 0; i < 1100; i++ {
		fmt.Fprintf(&source, "filler_%d: (x: u32): u32 = ((x + u32(%d)) ^ (x >> u32(3))) & ((x << u32(2)) | u32(%d)) + (x * u32(3)) - (x / u32(5))\n", i, i, i)
	}
	source.WriteString("max_ge: theorem (x: u32, y: u32) { (x > y ? x | y) >= y }\n")
	source.WriteString("low_bit: theorem (x: u8) { (x & u8(1)) == u8(0) || (x % u8(2)) == u8(1) }\n\nmain: (): i32 = 0\n")
	file := filepath.Join(t.TempDir(), "large.oak")
	if err := os.WriteFile(file, []byte(source.String()), 0o644); err != nil {
		t.Fatal(err)
	}
	for _, c := range []struct {
		args []string
		// Per theorem, what its row must say.
		rows map[string]string
	}{
		{[]string{"prove", file}, map[string]string{
			"max_ge":  "lowered and decided in Oak",
			"low_bit": "enumerated in Oak",
		}},
		{[]string{"prove", "--solver", "self", "--cross", "none", file}, map[string]string{
			"max_ge":  "at the bit level (",
			"low_bit": "all 256 cases",
		}},
	} {
		code, text := oak(t, c.args...)
		if code != 0 || strings.Contains(text, "outside the Oak parser's subset") {
			t.Fatalf("%v: exit %d:\n%s", c.args, code, text)
		}
		for name, want := range c.rows {
			row := ""
			for _, line := range strings.Split(text, "\n") {
				if strings.HasPrefix(line, "decided   "+name+":") {
					row = line
				}
			}
			if !strings.Contains(row, want) {
				t.Fatalf("%v: want %s decided with %q in:\n%s", c.args, name, want, text)
			}
		}
	}
}
