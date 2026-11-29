package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestWitnessPreservesOriginalMainAndIndirectCallers(t *testing.T) {
	const src = `wit_entry0: (): i32 = 40
wit_entry1: (): i32 = 2
main: (): i32 = wit_entry0() + wit_entry1()
helper: (): i32 = main()
direct: theorem () = main() == 42
indirect: theorem () = helper() == 42 // file ends in a comment`
	path := filepath.Join(t.TempDir(), "original.oak")
	if err := os.WriteFile(path, []byte(src), 0600); err != nil {
		t.Fatal(err)
	}
	for _, solver := range []string{"go", "self"} {
		t.Run(solver, func(t *testing.T) {
			code, out := oak(t, "prove", "--solver", solver, "--cross", "none", "--witness", path)
			if code != 0 || strings.Count(out, "witnessed in the compiled program") != 2 {
				t.Fatalf("witness exit %d:\n%s", code, out)
			}
		})
	}
}
