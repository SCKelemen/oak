package compiler

import "testing"

// A view or span of a record declared in a library package can be sliced:
// the C slice helper must name the same view typedef the type pre-pass
// placed (codegen/slices.go; the helper used the unmangled element name,
// `oak_view_oak_random__Xoshiro`, which no typedef declares).
func TestE2EQualifiedRecordSlice(t *testing.T) {
	root := writeModule(t, map[string]string{
		"oak.mod": "module example.com/qualified_slice\noak 0.1.0\n",
		"main.oak": `package main
import("random")

first_key: (entries: []random.Xoshiro): u64 = entries[0].s0

main: (): i32 {
  store: [4]random.Xoshiro
  store[2] = random.Xoshiro { s0: u64(40), s1: u64(1), s2: u64(0), s3: u64(0) }
  true ? {
    all: []random.Xoshiro = view(&store)
    assert(first_key(all[u32(2):u32(3)]) == u64(40))
  }
  true ? {
    writable: [*]random.Xoshiro = span(&store)
    tail: [*]random.Xoshiro = writable[u32(1):u32(4)]
    tail[0] = random.Xoshiro { s0: u64(2), s1: u64(3), s2: u64(0), s3: u64(0) }
  }
  store[1].s0 == u64(2) ? 42 | 1
}
`,
	})
	code, abnormal := buildPackageAndRun(t, New().WithPackageDir(root))
	if abnormal || code != 42 {
		t.Fatalf("exit=(%d, abnormal=%v)", code, abnormal)
	}
}
