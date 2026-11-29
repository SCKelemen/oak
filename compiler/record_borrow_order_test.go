package compiler

import (
	"strings"
	"testing"
)

func TestBorrowingRecordInitializersFollowSourceOrder(t *testing.T) {
	const header = `Item: type = struct { data: [*]u8, first: u8 }
Outer: type = struct { tail: u8, item: Item }
main: (): i32 {
 a: [1]u8 = [u8(21)]
`
	for _, c := range []struct {
		name, body string
		valid      bool
	}{
		{"read then span", "p: Item = Item { first: a[0], data: span(&a) }; i32(p.data[0]) + i32(p.first)", true},
		{"span then read", "p: Item = Item { data: span(&a), first: a[0] }; i32(p.first)", false},
		{"nested read then span", "p: Outer = Outer { tail: a[0], item: Item { data: span(&a), first: 0 } }; i32(p.item.data[0]) + i32(p.tail)", true},
		{"nested span then read", "p: Outer = Outer { item: Item { data: span(&a), first: 0 }, tail: a[0] }; i32(p.tail)", false},
		{"owner stays borrowed", "p: Item = Item { first: 0, data: span(&a) }; a[0] = 1; i32(p.first)", false},
	} {
		t.Run(c.name, func(t *testing.T) {
			src := header + c.body + "\n}"
			if !c.valid {
				_, err := New().WithSource("record.oak", src).Check().Get()
				if err == nil || !strings.Contains(err.Error(), "OAK-B0102") {
					t.Fatalf("expected exclusive owner diagnostic, got %v", err)
				}
				return
			}
			if got, abnormal := buildAndRun(t, "record", src); abnormal || got != 42 {
				t.Fatalf("compiled result %d, abnormal %v", got, abnormal)
			}
			if got := interpretChecked(t, src); got != 42 {
				t.Fatalf("interpreted result %d", got)
			}
		})
	}
}

func TestWritableRecordArgumentReturnsAuthorityToCaller(t *testing.T) {
	const src = `Pair[R]: type = struct { first: Span[u8,R], second: Span[u8,R] }
right[R]: (p: Pair[R]): Span[u8,R] = p.second
inspect: (s: [*]u8): u32 = len(s)
main: (): i32 {
 a: [1]u8
 b: [1]u8
 p: Pair = Pair { first: span(&a), second: span(&b) }
 n := inspect(right(p))
 p.second[0] = 41
 i32(p.second[0]) + i32_bits_u32(n)
}`
	if got, abnormal := buildAndRun(t, "record_call", src); abnormal || got != 42 {
		t.Fatalf("compiled result %d, abnormal %v", got, abnormal)
	}
	if got := interpretChecked(t, src); got != 42 {
		t.Fatalf("interpreted result %d", got)
	}
}
