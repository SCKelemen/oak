package borrowchecker

import (
	"strings"
	"testing"
)

// The value of a block may not borrow what the block declares
// (docs/spec/50-borrowing.md section 5; borrowchecker/block_value.go).
// Finding F11 of docs/notes/v1-review-2026-11/borrowing-ownership.md: the
// value of a conditional whose arms are blocks, each yielding a view of an
// array it declares, was accepted when it was read where it stood.
//
// Every case is one of a pair: the block declares what its value borrows,
// or the same storage is declared before the conditional.

const blockValuePrelude = `Cursor[R]: type = struct { data: View[u8, R], pos: u32 }
open[R]: (buf: View[u8, R]): Cursor[R] = Cursor { data: buf, pos: 0 }
frame[R]: (buf: View[u8, R], at: u32): View[u8, R] = subslice(buf, at, len(buf) - at)
Frame[R]: type = struct { kind: u32, payload: View[u8, R] }
FrameError: type = | Short | Bad
Res[T, E]: type = Good: T | Fail: E
parse[R]: (src: View[u8, R]): Res[Frame[R], FrameError] = len(src) < u32(2) ? { .Fail(.Short) } | { .Good(Frame { kind: u32(src[0]), payload: subslice(src, u32(1), len(src) - u32(1)) }) }
Rec: type = struct { data: [4]u8, n: u32 }
Opt: type = Some: u32 | None
first: (v: []u8): u8 = v[0]
Mixed[R]: type = struct { data: View[u8, R], code: u8 }
wrap[R]: (buf: View[u8, R], code: u8): Mixed[R] = Mixed { data: buf, code: code }
name: (k: u8): string = k == u8(1) ? { "one" } | { "other" }
`

// blockValueCheck checks a function body. flag and sel are its parameters,
// so nothing in it is the function's result unless it stands last.
func blockValueCheck(t *testing.T, body string) *BorrowChecker {
	t.Helper()
	return checkTyped(t, blockValuePrelude+"use: (flag: Bool, sel: Opt): u32 {\n"+body+"\n}")
}

const (
	localA = "a: [4]u8 = [4]u8{ 1, 2, 3, 4 }\n"
	localB = "b: [4]u8 = [4]u8{ 5, 6, 7, 8 }\n"
	// An arm that yields a view of its own array, and one for the other arm.
	armA = "{\n" + localA + "view(&a)\n}"
	armB = "{\n" + localB + "view(&b)\n}"
)

// The ways the value is used where it stands: none takes a loan, so none
// was looked at.
func TestBlockValueMayNotBorrowTheBlocksLocal(t *testing.T) {
	for _, tc := range []struct {
		name, body string
		locals     []string // each is named by one diagnostic
	}{
		{"indexed", "x: u8 = (flag ? " + armA + " | " + armB + ")[0]\nu32(x)", []string{`"a"`, `"b"`}},
		{"arms of a match", "x: u8 = (sel ? | .Some(k) => " + armA + " | .None => " + armB + ")[0]\nu32(x)", []string{`"a"`, `"b"`}},
		{"sliced, then indexed", "x: u8 = (flag ? " + armA + " | " + armB + ")[u32(0):u32(2)][0]\nu32(x)", []string{`"a"`, `"b"`}},
		{"measured", "len(flag ? " + armA + " | " + armB + ")", []string{`"a"`, `"b"`}},
		{"one arm only", localA + "x: u8 = (flag ? { view(&a) } | " + armB + ")[0]\nu32(x)", []string{`"b"`}},
		{"in the condition of a loop", "n: u32 = 0\nwhile (flag ? " + armA + " | " + armB + ")[0] == u8(1) && n < u32(3) { n = n + u32(1) }\nn", []string{`"a"`, `"b"`}},
		{"the index of another read", localA + "x: u8 = a[u32((flag ? {\n" + localB + "view(&b)\n} | { view(&a) })[0]) - u32(5)]\nu32(x)", []string{`"b"`}},
		{"stored through", "(flag ? {\n" + localA + "span(&a)\n} | {\n" + localB + "span(&b)\n})[0] = u8(9)\nu32(1)", []string{`"a"`, `"b"`}},
		{"a field of a record a call returns", "x: u8 = (flag ? {\n" + localA + "open(view(&a))\n} | {\n" + localB + "open(view(&b))\n}).data[0]\nu32(x)", []string{`"a"`, `"b"`}},
		{"a scalar field of the record", "(flag ? {\n" + localA + "open(view(&a))\n} | {\n" + localB + "open(view(&b))\n}).pos", []string{`"a"`, `"b"`}},
		{"a record literal", "x: u8 = (flag ? {\n" + localA + "Cursor { data: view(&a), pos: u32(0) }\n} | {\n" + localB + "Cursor { data: view(&b), pos: u32(0) }\n}).data[0]\nu32(x)", []string{`"a"`, `"b"`}},
		{"a record bound in the block", "x: u8 = (flag ? {\n" + localA + "c: Cursor = open(view(&a))\nc\n} | {\n" + localB + "d: Cursor = open(view(&b))\nd\n}).data[0]\nu32(x)", []string{`"a"`, `"b"`}},
		{"a view bound in the block", "x: u8 = (flag ? {\n" + localA + "v: []u8 = view(&a)\nv\n} | " + armB + ")[0]\nu32(x)", []string{`"a"`, `"b"`}},
		{"a subslice of a view bound in the block", "x: u8 = (flag ? {\n" + localA + "v: []u8 = view(&a)\nsubslice(v, u32(0), u32(2))\n} | " + armB + ")[0]\nu32(x)", []string{`"a"`, `"b"`}},
		{"a slice of the array", "x: u8 = (flag ? {\n" + localA + "a[0:2]\n} | " + armB + ")[0]\nu32(x)", []string{`"a"`, `"b"`}},
		{"the result of a region-indexed call", "x: u8 = (flag ? {\n" + localA + "frame(view(&a), u32(1))\n} | " + armB + ")[0]\nu32(x)", []string{`"a"`, `"b"`}},
		{"a view of a span bound in the block", "x: u8 = (flag ? {\n" + localA + "s: [*]u8 = span(&a)\nview(s)\n} | " + armB + ")[0]\nu32(x)", []string{`"a"`, `"b"`}},
		{"a field of an element", "x: u8 = (flag ? {\nrs: [1]Rec\nview(&rs[0].data)\n} | " + armB + ")[0]\nu32(x)", []string{`"rs"`, `"b"`}},
		{"a field of a record", "x: u8 = (flag ? {\nr: Rec\nview(&r.data)\n} | " + armB + ")[0]\nu32(x)", []string{`"r"`, `"b"`}},
		{"the array behind a literal", "x: u8 = (flag ? {\nv: []u8 = [1, 2, 3, 4]\nv\n} | " + armB + ")[0]\nu32(x)", []string{`the array literal behind "v"`, `"b"`}},
		{"a literal passed to a region-indexed call", "x: u8 = (flag ? {\nframe([1, 2, 3, 4], u32(1))\n} | " + armB + ")[0]\nu32(x)", []string{"an array literal", `"b"`}},
		{"a string of the block's bytes", "len(flag ? {\nbytes: [2]u8 = [2]u8{ 104, 105 }\nv: []u8 = view(&bytes)\ns: string = str_from_utf8(v)\ns\n} | { \"no\" })", []string{`"bytes"`}},
		{"the local in the outer block, yielded by inner arms", "x: u8 = (flag ? {\n" + localA + "flag ? { view(&a) } | { view(&a) }\n} | " + armB + ")[0]\nu32(x)", []string{`"a"`, `"b"`}},
		{"the local in the inner block", "x: u8 = (flag ? {\nflag ? " + armA + " | {\nc: [4]u8 = [4]u8{ 1, 2, 3, 4 }\nview(&c)\n}\n} | " + armB + ")[0]\nu32(x)", []string{`"a"`, `"c"`, `"b"`}},
		{"a view bound in an inner block of the block that declares the array", "x: u8 = (flag ? {\n" + localA + "flag ? {\nv: []u8 = view(&a)\nv\n} | { view(&a) }\n} | " + armB + ")[0]\nu32(x)", []string{`"a"`, `"b"`}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			bc := blockValueCheck(t, tc.body)
			text := diagText(bc)
			if got := countDiagnosticsWithCode(bc, string(CodeBorrowEscape)); got != len(tc.locals) || len(bc.Diagnostics()) != got {
				t.Fatalf("want %d OAK-B0109 and nothing else, got:\n%s", len(tc.locals), text)
			}
			for _, local := range tc.locals {
				if !strings.Contains(text, "the value of this block borrows "+local) {
					t.Errorf("no diagnostic names %s:\n%s", local, text)
				}
			}
		})
	}
}

// The same uses of a value that borrows what was declared before the
// conditional, through arms that only yield it and through arms that
// declare and use an array of their own and bind the borrow before they
// yield it.
func TestBlockValueOfOuterStorageIsAccepted(t *testing.T) {
	const outer = localA + localB
	busy := func(s, value string) string {
		return "{\njunk" + s + ": [4]u8 = [4]u8{ 9, 9, 9, 9 }\njunk" + s + "[0] = u8(8)\n" + value + "\n}"
	}
	for name, body := range map[string]string{
		"indexed":                                 outer + "x: u8 = (flag ? { view(&a) } | { view(&b) })[0]\nu32(x)",
		"indexed, arms with their own arrays":     outer + "x: u8 = (flag ? " + busy("a", "view(&a)") + " | " + busy("b", "view(&b)") + ")[0]\nu32(x)",
		"arms of a match":                         outer + "x: u8 = (sel ? | .Some(k) => " + busy("a", "view(&a)") + " | .None => " + busy("b", "view(&b)") + ")[0]\nu32(x)",
		"measured":                                outer + "len(flag ? " + busy("a", "view(&a)") + " | " + busy("b", "view(&b)") + ")",
		"stored through":                          outer + "(flag ? " + busy("a", "span(&a)") + " | " + busy("b", "span(&b)") + ")[0] = u8(9)\nu32(1)",
		"a field of a record":                     outer + "x: u8 = (flag ? " + busy("a", "open(view(&a))") + " | " + busy("b", "open(view(&b))") + ").data[0]\nu32(x)",
		"a view bound in the block":               outer + "x: u8 = (flag ? " + busy("a", "v: []u8 = view(&a)\nv") + " | " + busy("b", "view(&b)") + ")[0]\nu32(x)",
		"a record bound in the block":             outer + "x: u8 = (flag ? " + busy("a", "c: Cursor = open(view(&a))\nc") + " | " + busy("b", "open(view(&b))") + ").data[0]\nu32(x)",
		"a subslice of a view bound in the block": outer + "x: u8 = (flag ? " + busy("a", "v: []u8 = view(&a)\nsubslice(v, u32(0), u32(2))") + " | " + busy("b", "view(&b)") + ")[0]\nu32(x)",
		"a region-indexed call":                   outer + "x: u8 = (flag ? " + busy("a", "frame(view(&a), u32(1))") + " | " + busy("b", "view(&b)") + ")[0]\nu32(x)",
		"a field of an element":                   "rs: [1]Rec\n" + localB + "x: u8 = (flag ? " + busy("a", "view(&rs[0].data)") + " | " + busy("b", "view(&b)") + ")[0]\nu32(x)",
		"the array behind a literal":              "v: []u8 = [1, 2, 3, 4]\n" + localB + "x: u8 = (flag ? " + busy("a", "v") + " | " + busy("b", "view(&b)") + ")[0]\nu32(x)",
		"a string literal":                        "len(flag ? " + busy("a", "\"yes\"") + " | { \"no\" })",
		"a string a function returns":             "len(flag ? {\n" + localA + "name(a[0])\n} | { \"none\" })",
		"a copy of an element":                    "x: u8 = flag ? {\n" + localA + "a[0]\n} | {\n" + localB + "b[1]\n}\nu32(x)",
		"a copy of the array":                     "c: [4]u8 = flag ? {\n" + localA + "a\n} | {\n" + localB + "b\n}\nu32(c[0])",
		"a record without borrows":                "r: Rec = flag ? {\n" + localA + "Rec { data: a, n: u32(1) }\n} | {\n" + localB + "Rec { data: b, n: u32(2) }\n}\nr.n",
		"the payload a match binds":               localA + "x: u8 = (parse(view(&a)) ? | .Good(f) => " + busy("a", "f.payload") + " | .Fail(e) => { view(&a) })[0]\nu32(x)",
		"the inner arms of a nested conditional":  outer + "x: u8 = (flag ? {\nflag ? { view(&a) } | { view(&b) }\n} | { view(&b) })[0]\nu32(x)",
	} {
		t.Run(name, func(t *testing.T) {
			if bc := blockValueCheck(t, body); len(bc.Diagnostics()) != 0 {
				t.Fatalf("expected clean, got:\n%s", diagText(bc))
			}
		})
	}
	// What a parameter or a global lends outlives every block of the body.
	for name, source := range map[string]string{
		"a view parameter": "use: (flag: Bool, pv: []u8): u32 {\nx: u8 = (flag ? " + busy("a", "pv") + " | { pv })[0]\nu32(x)\n}",
		"a span parameter": "use: (flag: Bool, ps: [*]u8): u32 {\n(flag ? " + busy("a", "ps") + " | { ps })[0] = u8(9)\nu32(1)\n}",
		"a global array":   "table: [4]u8 = [1, 2, 3, 4]\nuse: (flag: Bool): u32 {\nx: u8 = (flag ? " + busy("a", "view(&table)") + " | { view(&table) })[0]\nu32(x)\n}",
	} {
		t.Run(name, func(t *testing.T) {
			if bc := checkTyped(t, blockValuePrelude+source); len(bc.Diagnostics()) != 0 {
				t.Fatalf("expected clean, got:\n%s", diagText(bc))
			}
		})
	}
}

// A value nothing uses borrows nothing that matters: the statement is not
// its block's last.
func TestBlockValueNothingUsesIsAccepted(t *testing.T) {
	for name, body := range map[string]string{
		"a conditional as a statement":         "flag ? " + armA + " | " + armB + "\nu32(1)",
		"a match as a statement":               "sel ? | .Some(k) => " + armA + " | .None => " + armB + "\nu32(1)",
		"a nested conditional":                 "flag ? {\nflag ? " + armA + " | " + armB + "\n} | " + armB + "\nu32(1)",
		"a record as a statement":              "flag ? {\n" + localA + "open(view(&a))\n} | {\n" + localB + "open(view(&b))\n}\nu32(1)",
		"the last statement of a loop's body":  "n: u32 = 0\nwhile n < u32(3) {\nn = n + u32(1)\nflag ? " + armA + " | " + armB + "\n}\nn",
		"the last statement of a nested block": "{\nflag ? " + armA + " | " + armB + "\n}\nu32(1)",
	} {
		t.Run(name, func(t *testing.T) {
			if bc := blockValueCheck(t, body); len(bc.Diagnostics()) != 0 {
				t.Fatalf("expected clean, got:\n%s", diagText(bc))
			}
		})
	}
}

// The value of a function's body is its result, and the return rules decide
// it as before: one diagnostic, with their code.
func TestBlockValueOfAFunctionBodyIsTheReturnRules(t *testing.T) {
	for name, source := range map[string]string{
		"an arm of the body's conditional": "pick[R]: (anchor: View[u8, R], flag: Bool): View[u8, R] {\nflag ? " + armA + " | { anchor }\n}",
		"an arm of an expression body":     "pick[R]: (anchor: View[u8, R], flag: Bool): View[u8, R] = flag ? " + armA + " | { anchor }",
		"the body's own local":             "pick[R]: (anchor: View[u8, R], flag: Bool): View[u8, R] {\n" + localA + "view(&a)\n}",
	} {
		t.Run(name, func(t *testing.T) {
			bc := checkTyped(t, blockValuePrelude+source)
			if got := countDiagnosticsWithCode(bc, string(CodeReturnedBorrowRegion)); got != 1 || len(bc.Diagnostics()) != 1 {
				t.Fatalf("want one OAK-B0113 and nothing else, got:\n%s", diagText(bc))
			}
		})
	}
	// A block inside the body that is not its result is a block like any other.
	bc := checkTyped(t, blockValuePrelude+"pick[R]: (anchor: View[u8, R], flag: Bool): View[u8, R] {\nx: u8 = (flag ? "+armA+" | "+armB+")[0]\nframe(anchor, u32(x))\n}")
	if got := countDiagnosticsWithCode(bc, string(CodeBorrowEscape)); got != 2 || len(bc.Diagnostics()) != 2 {
		t.Fatalf("want two OAK-B0109 and nothing else, got:\n%s", diagText(bc))
	}
}

// The ways out that were refused already still are: the loan a binding, an
// argument or a scrutinee takes cannot be traced through the block. The
// block's own refusal comes with it now.
func TestBlockValueBoundPassedOrMatchedIsRefused(t *testing.T) {
	for name, body := range map[string]string{
		"bound":            "w: []u8 = flag ? " + armA + " | " + armB + "\nu32(w[0])",
		"an argument":      "x: u8 = first(flag ? " + armA + " | " + armB + ")\nu32(x)",
		"a slice argument": "x: u8 = first((flag ? " + armA + " | " + armB + ")[u32(0):u32(2)])\nu32(x)",
		"a scrutinee":      "x: u8 = (flag ? " + armA + " | " + armB + ") ? | m => m[0]\nu32(x)",
		"a field bound":    "w: []u8 = (flag ? {\n" + localA + "open(view(&a))\n} | {\n" + localB + "open(view(&b))\n}).data\nu32(w[0])",
	} {
		t.Run(name, func(t *testing.T) {
			bc := blockValueCheck(t, body)
			text := diagText(bc)
			if countDiagnosticsWithCode(bc, string(CodeBorrowEscape)) != len(bc.Diagnostics()) || !strings.Contains(text, `the value of this block borrows "a"`) || !strings.Contains(text, `the value of this block borrows "b"`) {
				t.Fatalf("want OAK-B0109 naming both locals, got:\n%s", text)
			}
		})
	}
}

// A value the return rule's provenance does not follow is followed by what
// its form says it is made of. A field of a call's result borrows what the
// call's region arguments lend, not what its other arguments read; a record
// literal borrows what its borrow fields borrow, not what a scalar field was
// copied from; and what an arm's binder holds is what the match inspects,
// which is looked at while the arm is live.
func TestBlockValueFollowsWhatTheValueIsMadeOf(t *testing.T) {
	const junk = "junk: [4]u8 = [4]u8{ 9, 9, 9, 9 }\njunk[0] = u8(8)\n"
	for _, tc := range []struct {
		name, body string
		local      string // the local one diagnostic names; empty when the program is accepted
	}{
		{"a field of a call that is lent the block's array",
			localA + "x: u8 = (flag ? {\n" + junk + "wrap(view(&junk), u8(1)).data\n} | { view(&a) })[0]\nu32(x)", `"junk"`},
		{"a field of a call that reads the block's array",
			localA + "x: u8 = (flag ? {\n" + junk + "wrap(view(&a), junk[0]).data\n} | { view(&a) })[0]\nu32(x)", ""},
		{"a record whose scalar field is copied from the block's array",
			localA + "x: u8 = (flag ? {\n" + junk + "Mixed { data: wrap(view(&a), u8(1)).data, code: junk[0] }\n} | { Mixed { data: view(&a), code: u8(0) } }).code\nu32(x)", ""},
		{"a record whose view field is of the block's array",
			localA + "x: u8 = (flag ? {\n" + junk + "Mixed { data: wrap(view(&junk), u8(1)).data, code: a[0] }\n} | { Mixed { data: view(&a), code: u8(0) } }).code\nu32(x)", `"junk"`},
		{"the payload an arm binds, of the block's array",
			localA + "x: u8 = (flag ? {\n" + junk + "parse(view(&junk)) ? | .Good(f) => f.payload | .Fail(e) => view(&a)\n} | { view(&a) })[0]\nu32(x)", `"junk"`},
		{"the payload an arm binds, of an array declared before",
			localA + "x: u8 = (flag ? {\n" + junk + "parse(view(&a)) ? | .Good(f) => f.payload | .Fail(e) => view(&a)\n} | { view(&a) })[0]\nu32(x)", ""},
		{"the payload an arm binds from a binding of the block",
			localA + "x: u8 = (flag ? {\n" + junk + "r: Res[Frame, FrameError] = parse(view(&junk))\nr ? | .Good(f) => f.payload | .Fail(e) => view(&a)\n} | { view(&a) })[0]\nu32(x)", `"junk"`},
	} {
		t.Run(tc.name, func(t *testing.T) {
			bc := blockValueCheck(t, tc.body)
			text := diagText(bc)
			if tc.local == "" {
				if len(bc.Diagnostics()) != 0 {
					t.Fatalf("expected clean, got:\n%s", text)
				}
				return
			}
			if len(bc.Diagnostics()) != 1 || !strings.Contains(text, "the value of this block borrows "+tc.local) {
				t.Fatalf("want one OAK-B0109 that names %s, got:\n%s", tc.local, text)
			}
		})
	}
}
