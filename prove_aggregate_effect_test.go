package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// Width discovery and match dispatch both inspect the type of the access.
// Its index writes count exactly once, including when a signed leaf widens.
func TestProveAggregateContractDoesNotExecuteIndex(t *testing.T) {
	const source = `probe: (x: u32): u32 {
    count: u32 = 0
    a: [2]i16 = [2]i16{i16(0), i16(-1)}
    result: i32 = a[true ? { count = count + u32(1); x & u32(1) } | u32(0)]
    count
}
scrutinize: (x: u32): u32 {
    count: u32 = 0
    a: [2]u32 = [2]u32{x, x}
    result: u32 = a[true ? { count = count + u32(1); x & u32(1) } | u32(0)] ? | 0 => u32(0) | _ => u32(1)
    count
}
bad: theorem (x: u32) { probe(x) != u32(1) }
good: theorem (x: u32) { probe(x) == u32(1) }
match_bad: theorem (x: u32) { scrutinize(x) != u32(1) }
match_good: theorem (x: u32) { scrutinize(x) == u32(1) }
statement: (x: u32): u32 {
    count: u32 = 0
    a: [2]u32 = [2]u32{x, x}
    a[true ? { count = count + u32(1); x & u32(1) } | u32(0)] ? | 0 => { count = count + u32(3) } | _ => { count = count + u32(5) }
    count
}
stmt_good: theorem (x: u32) { statement(x) == (x == u32(0) ? u32(4) | u32(6)) }
finite: theorem (x: u8) { probe(u32(x)) == u32(1) && scrutinize(u32(x)) == u32(1) && statement(u32(x)) == (x == u8(0) ? u32(4) | u32(6)) }
main: (): i32 = 0
`
	path := filepath.Join(t.TempDir(), "index.oak")
	if err := os.WriteFile(path, []byte(source), 0600); err != nil {
		t.Fatal(err)
	}
	code, out := oak(t, "prove", "--cross", "go", path)
	if code != 1 || strings.Contains(out, "disagrees") {
		t.Fatalf("wrong exit or disagreement: %d\n%s", code, out)
	}
	for _, want := range []string{"refuted   bad: counterexample", "decided   good:", "refuted   match_bad: counterexample",
		"decided   match_good:", "decided   stmt_good:", "decided   finite: all 256 cases"} {
		if !strings.Contains(out, want) {
			t.Errorf("missing %q:\n%s", want, out)
		}
	}
}
