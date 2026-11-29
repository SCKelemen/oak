package compiler

import (
	"strings"
	"testing"
)

func TestQuantifierChecksBorrowedStorage(t *testing.T) {
	for _, test := range []struct{ name, source, code string }{
		{"scoped owner", `probe: (): Bool { a: [1]u32; s := span(&a); ok := forall (b: Bool) { a[0] == 0 || b }; ok && s[0] == 0 }`, "OAK-B"},
		{"scoped write", `probe: (): Bool { a: [1]u32; v := view(&a); ok := exists (b: Bool) { a[0] = 42; b }; ok && v[0] == 42 }`, "OAK-B"},
		{"global read", `data: [1]u32
reads: (): Bool = forall (b: Bool) { data[0] == 0 || b }
probe: (): Bool { s := span(&data); ok := reads(); ok && s[0] == 0 }`, "OAK-B"},
		{"global write", `data: [1]u32
writes: (): Bool = exists (b: Bool) { data[0] = 42; b }
probe: (): Bool { v := view(&data); ok := writes(); ok && v[0] == 42 }`, "OAK-B"},
		{"binder shadows global", `data: [1]u32
read: (): Bool = forall (data: Bool) { data || !data }
probe: (): Bool { s := span(&data); ok := read(); ok && s[0] == 0 }`, ""},
		{"callee still reads global", `data: [1]u32
read: (): Bool = data[0] == 0
probe: (): Bool { s := span(&data); ok := exists (data: Bool) { read() && data }; ok && s[0] == 0 }`, "OAK-B"},
		{"singleton consumes once", `Only: type = | One
Holder: type = struct { data: Buffer[u8] }
probe: (raw: c.Ptr): Bool {
  result: Bool = false
  unsafe { b: Buffer[u8] = c.own[u8](raw,u32(0)); result = forall (q: Only) { item: Holder = Holder { data: b }; len(item.data) == 0 } }
  result
}`, ""},
		{"deciding literal consumes once", `Holder: type = struct { data: Buffer[u8] }
probe: (raw: c.Ptr): Bool {
  result: Bool = false
  unsafe { b: Buffer[u8] = c.own[u8](raw,u32(0)); result = exists (q: Bool) { item: Holder = Holder { data: b }; true } }
  result
}`, ""},
		{"legal span", `probe: (): Bool { a: [1]u32; s := span(&a); forall (b: Bool) { (s[0] == 0) || b } }`, ""},
		{"consumed outer buffer", `Holder: type = struct { data: Buffer[u8] }
probe: (raw: c.Ptr): Bool {
  result: Bool = false
  unsafe {
    b: Buffer[u8] = c.own[u8](raw,u32(0))
    result = forall (q: Bool) { item: Holder = Holder { data: b }; q || len(item.data) == 0 }
  }
  result
}`, "OAK-B0111"},
	} {
		t.Run(test.name, func(t *testing.T) {
			_, err := New().WithSource("quantifier.oak", test.source).Check().Get()
			if test.code == "" {
				if err != nil {
					t.Fatal(err)
				}
				return
			}
			if err == nil || !strings.Contains(err.Error(), test.code) {
				t.Fatalf("wanted %s, got %v", test.code, err)
			}
		})
	}
}

func TestQuantifierOperandOrder(t *testing.T) {
	for _, test := range []struct {
		name, body string
		want       int64
	}{
		{"stops at first assignment", `ok := exists (b: Bool) { n = n + 1; !b }; ok ? n | 0`, 1},
		{"last binder fastest", `ok := exists (x: Bool, y: Bool) { n = n * 2 + (y ? 1 | 0); x && !y }; ok ? n | 0`, 2},
		{"operand snapshot", `ok := n == (exists (b: Bool) { n = n + 1; b } ? u32(0) | u32(3)); ok ? n | 0`, 2},
		{"nested short circuit", `ok := false && exists (b: Bool) { n = n + 1; b }; ok ? 0 | n`, 0},
		{"break exits source loop", `while n < 2 { n = n + 1; ok := exists (b: Bool) { b ? { break }; false }; n = n + 5; _ = ok }; n`, 1},
		{"break exits nested source loop", `while n < 2 { n = n + 1; while n < 5 { ok := exists (b: Bool) { b ? { break }; false }; n = n + 10; _ = ok } }; n`, 2},
		{"body sequences calls", `ok := exists (b: Bool) { pair(next(span(&cursor)), next(span(&cursor))) == 12 || b }; ok ? cursor[0] | 0`, 2},
	} {
		t.Run(test.name, func(t *testing.T) {
			src := `next: (c: [*]u32): u32 { c[0] = c[0] + 1; c[0] }
pair: (a: u32, b: u32): u32 = a * 10 + b
main: (): u32 { n: u32 = 0; cursor: [1]u32; ` + test.body + " }"
			if got := interpretChecked(t, src); got != test.want {
				t.Fatalf("interpreter %d, want %d", got, test.want)
			}
			if got, abnormal := buildAndRun(t, "quantifier_order", src); abnormal || int64(got) != test.want {
				t.Fatalf("C result %d, abnormal %v, want %d", got, abnormal, test.want)
			}
		})
	}
}

func TestQuantifierInliningUsesLexicalBinders(t *testing.T) {
	tests := []struct{ name, source string }{
		{"binder and nominal type", `Color: type = Red | Blue
check_holds: (): Bool = exists (Color: Bool, c: Color) { Color && c == .Blue }
main: (): u32 = check_holds() ? 42 | 0`},
		{"outer value and inner binder", `value: Bool = true
check_holds: (): Bool { ok := exists (value: Bool) { !value }; value && ok }
main: (): u32 = check_holds() ? 42 | 0`},
		{"caller name and inner binder", `check_holds: (other: Bool): Bool = exists (b: Bool) { b && other }
main: (): u32 { b: Bool = false; check_holds(b) ? 0 | 42 }`},
		{"nested shadow", `check_holds: (b: Bool): Bool = b && forall (b: Bool) { b || exists (b: Bool) { !b } }
main: (): u32 = check_holds(true) ? 42 | 0`},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			if got := interpretChecked(t, test.source); got != 42 {
				t.Fatalf("interpreter %d, want 42", got)
			}
			if got, abnormal := buildAndRun(t, "quantifier_bindings", test.source); abnormal || got != 42 {
				t.Fatalf("C %d, abnormal %t, want 42", got, abnormal)
			}
		})
	}
}
