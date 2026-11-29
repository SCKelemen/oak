package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/prove"
)

func TestLeanShortCircuitCarriesOnlyExecutedWrites(t *testing.T) {
	const source = `
bomb: ():Bool { assert(false); true }
skip_call: theorem (x:u32) = true || bomb()
wrong_or: theorem (x:u32) { n:u32=0; b:Bool=true || (true ? { n=u32(1); true } | false); b && n==u32(1) }
right_or: theorem (x:u32) { n:u32=0; b:Bool=true || (true ? { n=u32(1); true } | false); b && n==u32(0) }
right_and: theorem (x:u32) { n:u32=0; b:Bool=false && (true ? { n=u32(1); true } | false); !b && n==u32(0) }
take_and: theorem (x:u32) { n:u32=0; b:Bool=true && (true ? { n=u32(1); true } | false); b && n==u32(1) }
take_or: theorem (x:u32) { n:u32=0; b:Bool=false || (true ? { n=u32(1); true } | false); b && n==u32(1) }
main: ():i32 = !wrong_or(u32(0)) && right_or(u32(0)) && right_and(u32(0)) && take_and(u32(0)) && take_or(u32(0)) ? 0 | 1
`
	dir := t.TempDir()
	path := filepath.Join(dir, "shortcut.oak")
	if err := os.WriteFile(path, []byte(source), 0600); err != nil {
		t.Fatal(err)
	}
	// Enumerate the same six bodies over a complete scalar domain through
	// the independent checked evaluator. The parameters are unused.
	finite := filepath.Join(dir, "finite.oak")
	header, _, _ := strings.Cut(source, "main:")
	if err := os.WriteFile(finite, []byte(strings.ReplaceAll(header, "(x:u32)", "(x:u8)")+"main: ():i32 = 0\n"), 0600); err != nil {
		t.Fatal(err)
	}
	code, executed := oak(t, "prove", "--solver", "go", "--cross", "none", finite)
	if code != 1 || !strings.Contains(executed, "refuted   wrong_or:") {
		t.Fatalf("executable oracle, exit %d: %s", code, executed)
	}
	for _, name := range []string{"right_or", "right_and", "take_or", "take_and", "skip_call"} {
		if !strings.Contains(executed, "decided   "+name+": all 256 cases") {
			t.Fatalf("executable oracle for %s: %s", name, executed)
		}
	}
	project := filepath.Join(dir, "Theorems.lean")
	if code, out := oak(t, "prove", "--solver", "self", "--cross", "go", "--lean", project, path); code > 1 || !strings.Contains(out, "the Lean projection agrees with the Go extractor") {
		t.Fatalf("two projections, exit %d: %s", code, out)
	}
	// Force the projection itself through the kernel for every source row.
	// A stronger BDD may already have refuted or decided some of them.
	projection, err := os.ReadFile(project)
	if err != nil {
		t.Fatal(err)
	}
	names := []string{"wrong_or", "right_or", "right_and", "take_or", "take_and", "skip_call"}
	pending := make([]prove.Result, len(names))
	for i, name := range names {
		if !strings.Contains(string(projection), "theorem "+name+"_holds") {
			t.Fatalf("missing theorem projection for %s", name)
		}
		pending[i] = prove.Result{Name: name, Status: prove.Open}
	}
	rows, err := prove.CheckWithLean(leanBinary(t), project, string(projection), pending)
	if err != nil {
		t.Fatal(err)
	}
	for i, row := range rows {
		want := prove.Proved
		if i == 0 {
			want = prove.Open
		}
		if row.Status != want {
			t.Errorf("%s: got %s, want %s: %s", row.Name, row.Status, want, row.Detail)
		}
	}
}
