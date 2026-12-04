package asm

import "testing"

// The payloads of a union's variants share their bytes, so a record's
// leaves may stand at one offset, each under its tag
// (docs/spec/94-assembler.md §9, "Leaves at one offset"). What the record
// holds there is the leaf the tag selects, at any width it is read with.
func TestLeavesAtOneOffsetAreSelectedByTheTag(t *testing.T) {
	guard := func(tag int64) []leafGuard { return []leafGuard{{tag: "a.tag", value: tag}} }
	leaves := []compositeLeaf{
		{name: "a.tag", offset: 0, width: 32},
		{name: "a.Small", offset: 8, width: 8, guards: guard(0)},
		{name: "a.Mid", offset: 8, width: 32, guards: guard(1)},
		{name: "a.Pair.x", offset: 8, width: 64, guards: guard(2)},
		{name: "a.Pair.y", offset: 16, width: 8, guards: guard(2)},
		{name: "a.Wide", offset: 8, width: 64, guards: guard(3)},
	}
	env := map[string]uint64{
		"a.Small":  0xab,
		"a.Mid":    0x11223344,
		"a.Pair.x": 0x0102030405060708,
		"a.Pair.y": 0x5a,
		"a.Wide":   0xf1f2f3f4f5f6f7f8,
	}
	x := &pathExecutor{}
	cases := []struct {
		tag    uint64
		offset int64
		width  int
		want   uint64
	}{
		{0, 8, 8, 0xab},
		{1, 8, 8, 0x44},
		{2, 8, 8, 0x08},
		{3, 8, 8, 0xf8},
		{0, 8, 32, 0xab},
		{1, 8, 32, 0x11223344},
		{2, 8, 32, 0x05060708},
		{0, 8, 64, 0xab},
		{1, 8, 64, 0x11223344},
		{2, 8, 64, 0x0102030405060708},
		{3, 8, 64, 0xf1f2f3f4f5f6f7f8},
		{2, 16, 8, 0x5a},
		{3, 16, 8, 0},
	}
	for _, c := range cases {
		env["a.tag"] = c.tag
		value, ok := x.leafBytes(leaves, c.offset, c.width)
		if !ok {
			t.Errorf("tag %d: no leaf of width %d at offset %d", c.tag, c.width, c.offset)
			continue
		}
		if value.width != c.width {
			t.Errorf("tag %d, offset %d: the leaf is %d bits wide, want %d", c.tag, c.offset, value.width, c.width)
		}
		if got := value.eval(env); got != c.want {
			t.Errorf("tag %d: the leaf of width %d at offset %d is %#x, want %#x", c.tag, c.width, c.offset, got, c.want)
		}
		bytes, ok := x.recordBytes(leaves, c.offset, int64(c.width/8))
		if !ok {
			t.Errorf("tag %d: no bytes of width %d at offset %d", c.tag, c.width, c.offset)
			continue
		}
		if got := bytes.eval(env); got != c.want {
			t.Errorf("tag %d: the %d bits at offset %d are %#x, want %#x", c.tag, c.width, c.offset, got, c.want)
		}
	}
	// A byte inside a leaf is the leaf's byte there.
	env["a.tag"] = 2
	if bytes, ok := x.recordBytes(leaves, 10, 2); !ok || bytes.eval(env) != 0x0506 {
		t.Errorf("the two bytes at offset 10 are not the leaf's (read %v)", ok)
	}
	// No leaf starts inside a leaf, and a range that cuts through one is
	// not read.
	if _, ok := x.leafBytes(leaves, 10, 16); ok {
		t.Error("a leaf was found at an offset inside another")
	}
	if _, ok := x.recordBytes(leaves, 6, 4); ok {
		t.Error("a range that cuts through a leaf was read")
	}
	if _, ok := x.leafBytes(leaves, 24, 32); ok {
		t.Error("a leaf was found past the record's leaves")
	}
}
