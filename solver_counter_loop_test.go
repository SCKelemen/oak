package main

import (
	"os"
	"path/filepath"
	"testing"
)

func TestOakSolverCounterLoops(t *testing.T) {
	const source = `
up: (a: u8, b: u8): u8 { n: u8 = a; while n < b { n = n + u8(1) }; n }
down: (a: u8, b: u8): u8 { n: u8 = a; while n > b { n = n - 1 }; n }
ascending: theorem (a: u8, b: u8) { up(a,b) == (a < b ? b | a) }
descending: theorem (a: u8, b: u8) { down(a,b) == (a > b ? b | a) }
byte_identity: theorem (x: u8) { n: u8 = 0; while n < x { n = n + u8(1) }; n == x }
false_zero_trip: theorem (a: u8, b: u8) { up(a,b) == b }
false_wide: theorem (x: u64) { n: u64 = 0; while n < x { n = n + u64(1) }; n != x }
stride: theorem (x: u8) { n: u8 = 0; while n < x { n = n + u8(2) }; n == x }
inclusive: theorem (x: u8) { n: u8 = 0; while n <= x { n = n + 1 }; n == x }
extra_write: theorem (x: u8) { n: u8 = 0; count: u8 = 0; while n < x { n = n + 1; count = count + 1 }; count == 0 }
changed_bound: theorem (x: u8) { n: u8 = 0; b: u8 = x; while n < b { b = b - 1 }; n == x }
main: (): i32 = 0
`
	file := filepath.Join(t.TempDir(), "counter.oak")
	if err := os.WriteFile(file, []byte(source), 0600); err != nil {
		t.Fatal(err)
	}
	code, out := oak(t, "prove", "--solver", "self", "--cross", "none", "--cases", "1", file)
	if code != 1 {
		t.Fatalf("exit %d\n%s", code, out)
	}
	want := map[string]string{"ascending": "decided", "descending": "decided", "byte_identity": "decided", "false_zero_trip": "refuted", "false_wide": "refuted",
		"stride": "open", "inclusive": "open", "extra_write": "open", "changed_bound": "open"}
	for _, row := range scalarProofRow.FindAllStringSubmatch(out, -1) {
		status, name := row[1], row[2]
		expected := want[name]
		// A concrete refutation of a near miss is also a sound answer.
		if status != expected && !(expected == "open" && status == "refuted") {
			t.Errorf("%s: %s; expected %s\n%s", name, status, expected, out)
		}
		delete(want, name)
	}
	if len(want) != 0 {
		t.Fatalf("missing verdicts %v\n%s", want, out)
	}
}
