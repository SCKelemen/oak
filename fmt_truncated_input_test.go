package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/internal/fmtcmd"
)

func TestFmtRefusesTruncatedInput(t *testing.T) {
	for name, input := range map[string]string{
		"block":    "fn bad6(): i32 = {\n    x: i32 = 10",
		"string":   `bad14: string = "hello`,
		"operator": "bad10: i32 = 5 ** 3",
	} {
		for _, mode := range []string{"stdout", "-l", "-w"} {
			t.Run(name+"/"+mode, func(t *testing.T) {
				file := filepath.Join(t.TempDir(), name+".oak")
				if err := os.WriteFile(file, []byte(input), 0600); err != nil {
					t.Fatal(err)
				}
				args := []string{file}
				if mode != "stdout" {
					args = append([]string{mode}, args...)
				}
				if code, out := oak(t, append([]string{"fmt"}, args...)...); code != 1 || !strings.Contains(out, "does not parse") {
					t.Fatalf("invalid input must fail the syntax guard: code=%d output=%q", code, out)
				}
				if got, err := os.ReadFile(file); err != nil || string(got) != input {
					t.Fatalf("invalid input was changed: %q, %v", got, err)
				}
			})
		}
	}
}

// A file that does not parse is reported and left alone whether or not
// formatting would change it (docs/spec/115-tooling.md section 2). The
// syntax guard ran only on a file whose white space was not canonical, so
// `x: [0b]u8` with one final newline was printed with status 0, and `oak
// fmt -l` and `oak fmt -w` passed over it with status 0 and no message.
// The guard runs for every file now. Each mode is held to the whole rule:
// status 1, the report and nothing before it, and the file as it was.
func TestFmtRefusesCanonicalInputThatDoesNotParse(t *testing.T) {
	for name, input := range map[string]string{
		"array length":   "x: [0b]u8\n",
		"unclosed group": "main: (): i32 = (1 +\n",
		"stray brace":    "main: (): i32 = 0\n}\n",
	} {
		if string(fmtcmd.CanonicalWhitespace([]byte(input))) != input {
			t.Fatalf("%s: the fixture's white space must already be canonical", name)
		}
		for _, mode := range []string{"stdout", "-l", "-w"} {
			t.Run(name+"/"+mode, func(t *testing.T) {
				file := filepath.Join(t.TempDir(), "input.oak")
				if err := os.WriteFile(file, []byte(input), 0600); err != nil {
					t.Fatal(err)
				}
				args := []string{file}
				if mode != "stdout" {
					args = append([]string{mode}, args...)
				}
				code, out := oak(t, append([]string{"fmt"}, args...)...)
				if want := "oak fmt: " + file + " left alone: does not parse: "; code != 1 || !strings.HasPrefix(out, want) {
					t.Fatalf("a file that does not parse must be reported and fail: code=%d output=%q", code, out)
				}
				if got, err := os.ReadFile(file); err != nil || string(got) != input {
					t.Fatalf("invalid input was changed: %q, %v", got, err)
				}
			})
		}
	}
}
