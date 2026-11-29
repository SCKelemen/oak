package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestProofQuantifiesPackageState(t *testing.T) {
	const src = `counter: u8 = 0
bump: (): u8 { counter = counter + u8(1); counter }
get: (): u8 = counter
read_identity: theorem () = get() == get()
write_identity: theorem () { counter = u8(7); get() == u8(7) }
pinned: theorem () = get() == u8(0)
main: (): i32 = 0
`
	path := filepath.Join(t.TempDir(), "state.oak")
	if err := os.WriteFile(path, []byte(src), 0600); err != nil {
		t.Fatal(err)
	}
	code, out := oak(t, "prove", "--solver", "go", "--lean", filepath.Join(t.TempDir(), "state.lean"), "--check", "--lean-binary", leanBinary(t), path)
	if code != 1 || !strings.Contains(out, "proved    read_identity:") || !strings.Contains(out, "proved    write_identity:") || !strings.Contains(out, "open      pinned:") {
		t.Fatalf("exit %d: %s", code, out)
	}
}

func TestProofAndCompiledAggregateBindings(t *testing.T) {
	const src = `Box: type = struct { flag: Bool }
MaybeBox: type = Absent | Present: Box
set_first: (v: Box, more: ...Bool): Bool { v.flag = true; true }
set_payload: (v: MaybeBox): Bool = v ? | .Present(box) => { box.flag = true; true } | .Absent => false
get_payload: (v: MaybeBox): Bool = v ? | .Present(box) => box.flag | .Absent => false
fixed_alias: theorem (b: Bool) { v: Box = Box { flag: false }; set_first(v,b); v.flag }
payload_alias: theorem () { p: MaybeBox = MaybeBox.Present(Box { flag: false }); set_payload(p); get_payload(p) }
match_alias: theorem () { p: MaybeBox = MaybeBox.Present(Box { flag: false }); q: Bool = p ? | .Present(x) => { x.flag = true; true } | .Absent => false; q && get_payload(p) }
store_alias: theorem () { x: Box = Box { flag: false }; cells: [1]Box; cells[0] = x; cells[0].flag = true; x.flag }
main: (): i32 = fixed_alias(false) || payload_alias() || match_alias() || store_alias() ? 1 | 0
`
	path := filepath.Join(t.TempDir(), "values.oak")
	if err := os.WriteFile(path, []byte(src), 0600); err != nil {
		t.Fatal(err)
	}
	if code, out := oak(t, "run", path); code != 0 {
		t.Fatalf("compiled result %d: %s", code, out)
	}
	if code, out := oak(t, "prove", "--solver", "go", path); code != 1 || !strings.Contains(out, "oak prove: 4 refuted") {
		t.Fatalf("proof result %d: %s", code, out)
	}
}
