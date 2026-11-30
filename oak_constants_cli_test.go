package main

import (
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/prove"
)

// Named constants in the prover written in Oak (docs/spec/125-verification.md
// section 7): a theorem, or a function it calls, that reads a global with a
// literal initializer is serialized and lowered in Oak, the constant
// written as its literal at the declared type. Both serializers refused
// every global, so `CAP: u32 = 8` left a theorem open under --solver self
// while the Go decider decided it, and the run failed on the disagreement.
// The serializer written in Oak and its Go twin must build the same table
// word for word, and the rows must agree. A Bool constant, like a `true`
// literal, in condition position stopped the Oak lowering (reason 17)
// before its literal had a one-bit contract.
func TestOakSerializesLiteralConstants(t *testing.T) {
	const src = `package main

CAP: u32 = 8
BIAS: i32 = -3
WIDE: u64 = 18446744073709551615
SMALL: u8 = 200
ON: Bool = true

scaled: (x: u32): u32 = (x & u32(7)) + CAP

under_cap: theorem (x: u32) { (x & u32(7)) < CAP }
in_callee: theorem (x: u32) { scaled(x) >= CAP }
negative: theorem (x: i32) { x < i32(0) - i32(2147483645) || x + BIAS < x }
wide: theorem (x: u64) { (x >> u64(1)) < WIDE }
small: theorem (x: u32) { u32(SMALL) + (x & u32(31)) <= u32(231) }
flag: theorem (x: u32) { (ON && (x & u32(1)) == u32(1)) || (x & u32(1)) <= u32(0) }
literal_flag: theorem (x: u32) { (true && (x & u32(1)) == u32(1)) || (x & u32(1)) <= u32(0) }

main: (): i32 = 0
`
	names, tables := oakSyntaxTables(t, src)
	if strings.Join(names, " ") != "under_cap in_callee negative wide small flag literal_flag" {
		t.Fatalf("pending theorems %v, want all seven at the bit level", names)
	}
	model := checkedProofModel(t, src)
	for i, name := range names {
		got, serialized := tables[i]
		if !serialized {
			t.Errorf("%s: not serialized in Oak", name)
			continue
		}
		want, ok := prove.GoSyntax(model, name)
		if !ok {
			t.Errorf("%s: serialized in Oak, refused by the Go serializer", name)
			continue
		}
		if len(got) != len(want) {
			t.Errorf("%s: %d words in Oak, %d in Go", name, len(got), len(want))
			continue
		}
		for k := range got {
			if got[k] != want[k] {
				t.Errorf("%s: word %d is %d in Oak, %d in Go", name, k, got[k], want[k])
				break
			}
		}
	}
	path := filepath.Join(t.TempDir(), "constants.oak")
	if err := os.WriteFile(path, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	code, out := oak(t, "prove", "--solver", "self", "--cross", "go", path)
	if code != 0 || strings.Contains(out, "disagrees") || !strings.Contains(out, "the Go ladder agrees on 7 of 7 rows") {
		t.Fatalf("--solver self: exit %d:\n%s", code, out)
	}
}

// The globals neither serializer reads: a constant whose initializer is
// not a literal (the Go decider folds it; the serializer written in Oak
// does not evaluate) and a global some function writes. Both refuse each
// theorem reading one, so the tables still agree on what is serialized; a
// literal constant beside them is read by both.
func TestOakSerializersRefuseOtherGlobals(t *testing.T) {
	const src = `package main

SHIFT: u32 = 1 << 3
COUNTER: u32 = 0
LIMIT: u32 = 9

bump: (): u32 = {
  COUNTER = COUNTER + u32(1)
  COUNTER
}

shifted: theorem (x: u32) { x > u32(536870911) || (x << SHIFT) >= x }
counted: theorem (x: u32) { (COUNTER & u32(1)) <= u32(1) }
limited: theorem (x: u32) { (x & u32(7)) < LIMIT }

main: (): i32 = 0
`
	names, tables := oakSyntaxTables(t, src)
	if strings.Join(names, " ") != "shifted counted limited" {
		t.Fatalf("pending theorems %v, want all three at the bit level", names)
	}
	model := checkedProofModel(t, src)
	for i, name := range names {
		_, serialized := tables[i]
		_, goOK := prove.GoSyntax(model, name)
		switch name {
		case "shifted", "counted":
			if serialized || goOK {
				t.Errorf("%s: serialized in Oak %v, in Go %v; want neither", name, serialized, goOK)
			}
		case "limited":
			if !serialized || !goOK {
				t.Errorf("%s: serialized in Oak %v, in Go %v; want both", name, serialized, goOK)
			}
		}
	}
}

// checkedProofModel checks a law file as `oak prove` does.
func checkedProofModel(t *testing.T, src string) *compiler.SemanticModel {
	t.Helper()
	model, err := compiler.New().WithSyntaxRewrite(prove.Obligations).WithSource("constants.oak", src).Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	return model
}

// oakSyntaxTables runs the solver written in Oak over a law file and
// returns its pending theorems in order and, by index, the syntax table
// the serializer written in Oak built for each (OAK_SOLVER_DUMP, as
// TestOakSyntaxAgrees reads it).
func oakSyntaxTables(t *testing.T, src string) ([]string, map[int][]uint32) {
	t.Helper()
	model := checkedProofModel(t, src)
	results, err := prove.TheoremsWith(model, prove.DefaultCases, true)
	if err != nil {
		t.Fatal(err)
	}
	var names []string
	for _, r := range results {
		if r.Status == prove.Pending {
			names = append(names, r.Name)
		}
	}
	dir := t.TempDir()
	path := filepath.Join(dir, "constants.oak")
	if err := os.WriteFile(path, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	dump := filepath.Join(dir, "dump.txt")
	t.Setenv("OAK_SOLVER_DUMP", dump)
	oak(t, "prove", "--solver", "oak", "--cross", "none", path)
	data, _ := os.ReadFile(dump)
	tables := map[int][]uint32{}
	for _, line := range strings.Split(string(data), "\n") {
		fields := strings.Fields(line) // slot k S index n words...
		if len(fields) < 5 || fields[2] != "S" {
			continue
		}
		index, _ := strconv.Atoi(fields[3])
		n, _ := strconv.Atoi(fields[4])
		if _, seen := tables[index]; seen || index >= len(names) || len(fields) != 5+n {
			continue
		}
		words := make([]uint32, n)
		for i := range words {
			x, _ := strconv.ParseUint(fields[5+i], 10, 32)
			words[i] = uint32(x)
		}
		tables[index] = words
	}
	return names, tables
}
