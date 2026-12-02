package compiler

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// A list literal in a view or span context is storage of its own, and the
// view or span selects it (docs/spec/10-syntax.md section 2c). A backend
// declares an unnamed array for the literal and a window over it
// (docs/spec/90-backend.md section 6a), so every copy of a span over a
// literal selects the same elements. The interpreter evaluated the literal
// to an array and copied it where the span was passed: a store through an
// argument, a field or a second binding was lost, and `oak prove`, whose
// exhaustive rung is the interpreter, decided a theorem that the built
// program contradicts.
//
// A twin is a program in which a view or a span is over a literal: a site
// (how the window comes to be), a kind and a use. Its oracle is the same
// program with the literal bound to an owned array first and the window
// taken with view(&a) or span(&a), which every lane has agreed on. A twin
// gives what its oracle gives, in the interpreter and in a build.

// literalStorageTwin is one twin and its oracle. Each program defines f,
// the theorem `right` that states what f gives, and main, which returns it.
type literalStorageTwin struct {
	name            string
	kind, site, use string
	// value is what f gives.
	value int
	// refused is the code the borrow checker refuses the literal form
	// with, where the literal's storage would end before its use; empty
	// for a form that is accepted.
	refused string
	// native marks a form the interpreter does not evaluate, in either
	// program: span_as aliases a record's storage as scalars, which takes
	// a backend (evaluator.evalBorrowInvocation).
	native         bool
	source, oracle string
}

// literalStorageUse is what is done with the window t: the declarations it
// needs, the statements, and the result, a u8.
type literalStorageUse struct {
	name, helpers string
	statements    []string
	result        string
	value         int
}

const (
	literalStoragePut  = "put: (s: [*]u8) {\n  s[1] = u8(9)\n}\n"
	literalStoragePut0 = "put0: (s: [*]u8) {\n  s[0] = u8(9)\n}\n"
	literalStorageBump = "bump: (s: [*]u8) {\n  s[0] = s[0] + u8(1)\n}\n"
	literalStorageSum  = "sum_view: (v: []u8): u8 = v[0] + v[1]\n"
	literalStorageHold = "Holder[R]: type = struct { items: Span[u8, R], tag: u32 }\n" +
		"hold[R]: (s: Span[u8, R]): Holder[R] = Holder { items: s, tag: u32(1) }\n" +
		"put_held[R]: (h: Holder[R]) {\n  h.items[1] = u8(9)\n}\n"
	literalStorageCursor = "Cursor[R]: type = struct { data: View[u8, R], pos: u32 }\n" +
		"open[R]: (buf: View[u8, R]): Cursor[R] = Cursor { data: buf, pos: 1 }\n" +
		"first[R]: (c: Cursor[R]): u8 = c.data[c.pos]\n"
)

// The uses of a span over [1, 2, 3]. A reborrow stands in a block of its
// own: the span it borrows from is suspended while it lives (OAK-B0107).
var literalStorageSpanUses = []literalStorageUse{
	{"store-callee", literalStoragePut, []string{"put(t)"}, "t[1] + t[0]", 10},
	{"read-callee", "sum: (s: [*]u8): u8 = s[0] + s[2]\n", nil, "sum(t)", 4},
	{"pass-on", literalStoragePut + "relay: (s: [*]u8) {\n  put(s)\n}\n", []string{"relay(t)"}, "t[1] + t[0]", 10},
	{"store-local", "", []string{"t[1] = u8(9)"}, "t[1] + t[0]", 10},
	{"twice", literalStorageBump, []string{"bump(t)", "bump(t)"}, "t[0]", 3},
	{"slice-store", "", []string{"true ? {\n  u: [*]u8 = t[1:3]\n  u[0] = u8(9)\n}"}, "t[1] + t[2]", 12},
	{"slice-passed", literalStoragePut0, []string{"put0(t[1:3])"}, "t[1] + t[2]", 12},
	{"subslice-store", "", []string{"true ? {\n  u: [*]u8 = subslice(t, u32(1), u32(2))\n  u[1] = u8(9)\n}"}, "t[2] + t[1]", 11},
	{"subslice-passed", literalStoragePut0, []string{"put0(subslice(t, u32(1), u32(2)))"}, "t[1] + t[2]", 12},
	{"volatile-zero", "", []string{"volatile_zero(t)"}, "t[1] + u8(5)", 5},
	{"record-held", literalStorageHold, []string{"put_held(hold(t))"}, "t[1] + t[0]", 10},
	{"second-binding", literalStoragePut, []string{"true ? {\n  u: [*]u8 = t\n  put(u)\n}"}, "t[1] + t[0]", 10},
	{"loop-store", literalStorageBump, []string{"k: u32 = 0", "while k < u32(3) {\n  bump(t)\n  k = k + u32(1)\n}"}, "t[0]", 4},
	{"view-of-span", literalStoragePut + literalStorageSum, []string{"put(t)"}, "sum_view(view(t))", 10},
	{"len-index", "", nil, "u8_trunc_u32(len(t)) + t[2]", 6},
}

// The uses of a view over [1, 2, 3].
var literalStorageViewUses = []literalStorageUse{
	{"read-callee", literalStorageSum, nil, "sum_view(t)", 3},
	{"pass-on", literalStorageSum + "relay_view: (v: []u8): u8 = sum_view(v)\n", nil, "relay_view(t)", 3},
	{"slice", literalStorageSum, nil, "sum_view(t[1:3])", 5},
	{"subslice", literalStorageSum, nil, "sum_view(subslice(t, u32(1), u32(2)))", 5},
	{"len-index", "", nil, "u8_trunc_u32(len(t)) + t[2]", 6},
	{"record-held", literalStorageCursor, nil, "first(open(t))", 2},
	{"second-binding", literalStorageSum, []string{"u: []u8 = t"}, "sum_view(u) + sum_view(t)", 6},
	{"loop-read", "", []string{"k: u32 = 0", "acc: u8 = 0", "while k < len(t) {\n  acc = acc + t[k]\n  k = k + u32(1)\n}"}, "acc", 6},
}

// The sites: a binding; a binding in a block of its own; a binding in the
// body of a loop, where each pass is new storage and the program gives the
// use's value twice over; the literal as an argument; a global.
var literalStorageSites = []string{"binding", "nested", "loop", "argument", "global"}

func literalStorageIndent(lines ...string) string {
	out := make([]string, len(lines))
	for i, line := range lines {
		out[i] = "  " + strings.ReplaceAll(line, "\n", "\n  ")
	}
	return strings.Join(out, "\n")
}

func literalStorageTail(value int) string {
	return fmt.Sprintf("right: theorem () { f() == u8(%d) }\nmain: (): i32 = i32_bits_u32(u32(f()))\n", value)
}

// literalStorageProgram writes the twin of a use at a site, or its oracle,
// and reports what f gives.
func literalStorageProgram(kind, site string, use literalStorageUse, oracle bool) (string, int) {
	typ, borrow := "[]u8", "view"
	if kind == "span" {
		typ, borrow = "[*]u8", "span"
	}
	binding := []string{"t: " + typ + " = [1, 2, 3]"}
	if oracle {
		binding = []string{"a: [3]u8 = [1, 2, 3]", "t: " + typ + " = " + borrow + "(&a)"}
	}
	body := func(last ...string) string {
		return literalStorageIndent(append(append(append([]string{}, binding...), use.statements...), last...)...)
	}
	switch site {
	case "binding":
		return use.helpers + "f: (): u8 {\n" + body(use.result) + "\n}\n" + literalStorageTail(use.value), use.value
	case "nested":
		return use.helpers + "f: (): u8 {\n  x: u8 = 0\n  true ? {\n" + literalStorageIndent(body("x = "+use.result)) + "\n  }\n  x\n}\n" +
			literalStorageTail(use.value), use.value
	case "loop":
		return use.helpers + "f: (): u8 {\n  x: u8 = 0\n  n: u32 = 0\n  while n < u32(2) {\n" +
			literalStorageIndent(body("x = x + "+use.result, "n = n + u32(1)")) + "\n  }\n  x\n}\n" + literalStorageTail(2*use.value), 2 * use.value
	}
	callee := "use: (t: " + typ + "): u8 {\n" + literalStorageIndent(append(append([]string{}, use.statements...), use.result)...) + "\n}\n"
	call := "f: (): u8 = use([1, 2, 3])\n"
	global := ""
	switch {
	case site == "argument" && oracle:
		call = "f: (): u8 {\n  a: [3]u8 = [1, 2, 3]\n  use(" + borrow + "(&a))\n}\n"
	case site == "global" && oracle:
		global, call = "A: [3]u8 = [1, 2, 3]\n", "f: (): u8 = use("+borrow+"(&A))\n"
	case site == "global":
		global, call = "T: "+typ+" = [1, 2, 3]\n", "f: (): u8 = use(T)\n"
	}
	return global + use.helpers + callee + call + literalStorageTail(use.value), use.value
}

const (
	literalStorageOpt = "Opt[T]: type = Some: T | None\n"
	literalStorageRec = "Rec: type = struct { p: u16, q: u16 }\n"
)

// The element types, at a binding: each twin and its oracle differ in the
// line that declares t. A generic sum, a function and a type parameter are
// element types the checker's stamp does not spell, so the literal carries
// no shape and the interpreter asks the checker
// (typechecker.ListLiteralBorrow).
var literalStorageElements = []struct {
	name, kind     string
	value          int
	native         bool
	before         string
	literal, owner string
	after          string
}{
	{"u64", "span", 10, false, "put: (s: [*]u64) {\n  s[1] = u64(9)\n}\nf: (): u8 {\n",
		"  t: [*]u64 = [1, 2, 3]\n", "  a: [3]u64 = [1, 2, 3]\n  t: [*]u64 = span(&a)\n",
		"  put(t)\n  u8_trunc_u64(t[1] + t[0])\n}\n"},
	{"record", "span", 10, false, literalStorageRec + "put: (s: [*]Rec) {\n  s[1].q = u16(9)\n}\nf: (): u8 {\n",
		"  t: [*]Rec = [Rec { p: 1, q: 2 }, Rec { p: 3, q: 4 }]\n", "  a: [2]Rec = [Rec { p: 1, q: 2 }, Rec { p: 3, q: 4 }]\n  t: [*]Rec = span(&a)\n",
		"  put(t)\n  u8_trunc_u16(t[1].q + t[0].p)\n}\n"},
	{"record-element", "span", 12, false, literalStorageRec + "put: (s: [*]Rec) {\n  s[1] = Rec { p: 5, q: 6 }\n}\nf: (): u8 {\n",
		"  t: [*]Rec = [Rec { p: 1, q: 2 }, Rec { p: 3, q: 4 }]\n", "  a: [2]Rec = [Rec { p: 1, q: 2 }, Rec { p: 3, q: 4 }]\n  t: [*]Rec = span(&a)\n",
		"  put(t)\n  u8_trunc_u16(t[1].q + t[1].p + t[0].p)\n}\n"},
	{"row", "span", 11, false, "put: (s: [*][2]u8) {\n  s[1][0] = u8(9)\n}\nf: (): u8 {\n",
		"  t: [*][2]u8 = [[1, 2], [3, 4]]\n", "  a: [2][2]u8 = [[1, 2], [3, 4]]\n  t: [*][2]u8 = span(&a)\n",
		"  put(t)\n  t[1][0] + t[0][1]\n}\n"},
	{"generic-sum", "span", 9, false,
		literalStorageOpt + "put: (s: [*]Opt[u8]) {\n  s[1] = .Some(u8(9))\n}\nf: (): u8 {\n  x: Opt[u8] = .Some(u8(1))\n  y: Opt[u8] = .None\n",
		"  t: [*]Opt[u8] = [x, y]\n", "  a: [2]Opt[u8] = [x, y]\n  t: [*]Opt[u8] = span(&a)\n",
		"  put(t)\n  t[1] ? | .Some(v) => v | .None => u8(0)\n}\n"},
	{"function", "span", 9, false,
		"inc: (x: u8): u8 = x + u8(1)\ndec: (x: u8): u8 = x - u8(1)\nput: (s: [*](u8) -> u8) {\n  s[1] = inc\n}\nf: (): u8 {\n",
		"  t: [*](u8) -> u8 = [dec, dec]\n", "  a: [2](u8) -> u8 = [dec, dec]\n  t: [*](u8) -> u8 = span(&a)\n",
		"  put(t)\n  t[1](u8(8))\n}\n"},
	{"type-parameter", "span", 9, false, "set[T]: (s: [*]T, v: T) {\n  s[1] = v\n}\npair[T]: (x: T, y: T): T {\n",
		"  t: [*]T = [x, x]\n", "  a: [2]T = [x, x]\n  t: [*]T = span(&a)\n",
		"  set(t, y)\n  t[1]\n}\nf: (): u8 = pair(u8(1), u8(9))\n"},
	{"span-as", "span", 9, true, literalStorageRec + "f: (): u8 {\n",
		"  t: [*]Rec = [Rec { p: 1, q: 2 }, Rec { p: 3, q: 4 }]\n", "  a: [2]Rec = [Rec { p: 1, q: 2 }, Rec { p: 3, q: 4 }]\n  t: [*]Rec = span(&a)\n",
		"  true ? {\n    s: [*]u16 = span_as[u16](t)\n    s[1] = u16(9)\n  }\n  u8_trunc_u16(t[0].q)\n}\n"},
	{"view-as", "view", 5, false, literalStorageRec + "f: (): u8 {\n",
		"  t: []Rec = [Rec { p: 1, q: 2 }, Rec { p: 3, q: 4 }]\n", "  a: [2]Rec = [Rec { p: 1, q: 2 }, Rec { p: 3, q: 4 }]\n  t: []Rec = view(&a)\n",
		"  v: []u16 = view_as[u16](t)\n  u8_trunc_u16(v[2] + v[1])\n}\n"},
	{"generic-sum", "view", 14, false,
		literalStorageOpt + "second: (v: []Opt[u8]): u8 = v[1] ? | .Some(x) => x | .None => u8(0)\nf: (): u8 {\n  x: Opt[u8] = .Some(u8(1))\n  y: Opt[u8] = .Some(u8(7))\n",
		"  t: []Opt[u8] = [x, y]\n", "  a: [2]Opt[u8] = [x, y]\n  t: []Opt[u8] = view(&a)\n",
		"  second(t) + second(subslice(t, u32(0), u32(2)))\n}\n"},
	{"type-parameter", "view", 16, false, "last[T]: (v: []T): T = v[len(v) - u32(1)]\npair[T]: (x: T, y: T): T {\n",
		"  t: []T = [x, y]\n", "  a: [2]T = [x, y]\n  t: []T = view(&a)\n",
		"  last(subslice(t, u32(0), u32(2)))\n}\nf: (): u8 = pair(u8(1), u8(9)) + pair(u8(2), u8(7))\n"},
	{"region-argument", "view", 2, false,
		"frame[R]: (buf: View[u8, R], at: u32): View[u8, R] = subslice(buf, at, len(buf) - at)\n",
		"f: (): u8 = frame([1, 2, 3, 4], u32(1))[0]\n", "f: (): u8 {\n  a: [4]u8 = [1, 2, 3, 4]\n  frame(view(&a), u32(1))[0]\n}\n", ""},
}

const literalStorageTwice = literalStorageBump + "twice: (s: [*]u8): u8 {\n  bump(s)\n  bump(s)\n  s[0]\n}\n"

// The forms in which the literal's storage would end before the window is
// used, or has no one owner: the borrow checker refuses each, and the
// oracle, over named arrays, is accepted and runs.
var literalStorageRefused = []struct {
	name, code     string
	value          int
	source, oracle string
}{
	{"conditional-binding", "OAK-B0109", 10,
		literalStoragePut + "f: (): u8 {\n  flag: Bool = true\n  t: [*]u8 = flag ? [1, 2, 3] | [4, 5, 6]\n  put(t)\n  t[1] + t[0]\n}\n",
		literalStoragePut + "f: (): u8 {\n  flag: Bool = true\n  a: [3]u8 = [1, 2, 3]\n  b: [3]u8 = [4, 5, 6]\n  t: [*]u8 = flag ? span(&a) | span(&b)\n  put(t)\n  t[1] + t[0]\n}\n"},
	{"conditional-argument", "OAK-B0109", 3,
		literalStorageTwice + "f: (): u8 {\n  flag: Bool = true\n  twice(flag ? [1, 2, 3] | [4, 5, 6])\n}\n",
		literalStorageTwice + "f: (): u8 {\n  flag: Bool = true\n  a: [3]u8 = [1, 2, 3]\n  b: [3]u8 = [4, 5, 6]\n  twice(flag ? span(&a) | span(&b))\n}\n"},
	{"block-argument", "OAK-B0109", 3,
		literalStorageTwice + "f: (): u8 {\n  flag: Bool = true\n  twice(flag ? { [1, 2, 3] } | { [4, 5, 6] })\n}\n",
		literalStorageTwice + "f: (): u8 {\n  flag: Bool = true\n  a: [3]u8 = [1, 2, 3]\n  b: [3]u8 = [4, 5, 6]\n  twice(flag ? { span(&a) } | { span(&b) })\n}\n"},
	{"returned", "OAK-B0109", 10,
		literalStoragePut + "make: (): [*]u8 = [1, 2, 3]\nf: (): u8 {\n  t: [*]u8 = make()\n  put(t)\n  t[1] + t[0]\n}\n",
		literalStoragePut + "f: (): u8 {\n  a: [3]u8 = [1, 2, 3]\n  t: [*]u8 = span(&a)\n  put(t)\n  t[1] + t[0]\n}\n"},
	{"record-of-argument", "OAK-B0109", 3,
		literalStorageHold + "bump_held[R]: (h: Holder[R]) {\n  h.items[0] = h.items[0] + u8(1)\n}\ntwice[R]: (h: Holder[R]): u8 {\n  bump_held(h)\n  bump_held(h)\n  h.items[0]\n}\n" +
			"f: (): u8 = twice(hold([1, 2, 3]))\n",
		literalStorageHold + "bump_held[R]: (h: Holder[R]) {\n  h.items[0] = h.items[0] + u8(1)\n}\ntwice[R]: (h: Holder[R]): u8 {\n  bump_held(h)\n  bump_held(h)\n  h.items[0]\n}\n" +
			"f: (): u8 {\n  a: [3]u8 = [1, 2, 3]\n  twice(hold(span(&a)))\n}\n"},
	{"derived-binding", "OAK-B0113", 6,
		"frame[R]: (buf: View[u8, R], at: u32): View[u8, R] = subslice(buf, at, len(buf) - at)\nf: (): u8 {\n  v: []u8 = frame([1, 2, 3, 4], u32(1))\n  v[0] + v[2]\n}\n",
		"frame[R]: (buf: View[u8, R], at: u32): View[u8, R] = subslice(buf, at, len(buf) - at)\nf: (): u8 {\n  a: [4]u8 = [1, 2, 3, 4]\n  t: []u8 = view(&a)\n  v: []u8 = frame(t, u32(1))\n  v[0] + v[2]\n}\n"},
	{"array-of-views", "OAK-B0109", 5,
		"f: (): u8 {\n  vs: [2][]u8 = [[1, 2], [3, 4]]\n  vs[1][0] + vs[0][1]\n}\n",
		"f: (): u8 {\n  a: [2]u8 = [1, 2]\n  b: [2]u8 = [3, 4]\n  b[0] + a[1]\n}\n"},
}

func literalStorageTwins() []literalStorageTwin {
	var twins []literalStorageTwin
	for _, family := range []struct {
		kind string
		uses []literalStorageUse
	}{{"span", literalStorageSpanUses}, {"view", literalStorageViewUses}} {
		for _, site := range literalStorageSites {
			for _, use := range family.uses {
				source, value := literalStorageProgram(family.kind, site, use, false)
				oracle, _ := literalStorageProgram(family.kind, site, use, true)
				twins = append(twins, literalStorageTwin{
					name: family.kind + "-" + site + "-" + use.name, kind: family.kind, site: site, use: use.name,
					value: value, source: source, oracle: oracle,
				})
			}
		}
	}
	for _, element := range literalStorageElements {
		tail := literalStorageTail(element.value)
		twins = append(twins, literalStorageTwin{
			name: element.kind + "-element-" + element.name, kind: element.kind, site: "element", use: element.name,
			value: element.value, native: element.native,
			source: element.before + element.literal + element.after + tail,
			oracle: element.before + element.owner + element.after + tail,
		})
	}
	for _, refused := range literalStorageRefused {
		tail := literalStorageTail(refused.value)
		twins = append(twins, literalStorageTwin{
			name: "refused-" + refused.name, kind: "span", site: "refused", use: refused.name,
			value: refused.value, refused: refused.code, source: refused.source + tail, oracle: refused.oracle + tail,
		})
	}
	return twins
}

// interpretedMain checks a program and evaluates main() in the interpreter
// with the checker installed, as `oak prove` and a session do. It reports
// the value, or the error the evaluation ended with.
func interpretedMain(t *testing.T, src string) (int64, string) {
	t.Helper()
	model, err := New().WithSource("twin.oak", src).Check().Get()
	if err != nil {
		t.Fatalf("check failed: %v\n%s", err, src)
	}
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	if failed, isErr := evaluator.Eval(model.Tree.Root, env).(*object.Error); isErr {
		return 0, failed.Message
	}
	switch result := evaluator.Eval(parser.New(layout.New(scanner.New("main()"))).ParseProgram(), env).(type) {
	case *object.Error:
		return 0, result.Message
	case *object.Integer:
		return result.Value, ""
	default:
		t.Fatalf("main() gave %s", result.Inspect())
		return 0, ""
	}
}

// TestE2ELiteralStorageTwinsRunAsTheirOwners holds every accepted twin and
// its oracle to the value, in the interpreter and in the built program.
// With OAK_E2E_SANITIZE the programs are built and run under the
// sanitizers, which is where storage read after its scope would show.
// OAK_LITERAL_STORAGE_TWINS=<dir> writes the twins, their oracles and an
// index (name, kind, site, use, value, `accept` or the refusal's code), for
// the lanes this package does not run: the modes of `oak prove`, a session,
// the optimization levels.
func TestE2ELiteralStorageTwinsRunAsTheirOwners(t *testing.T) {
	twins := literalStorageTwins()
	if dir := os.Getenv("OAK_LITERAL_STORAGE_TWINS"); dir != "" {
		var index strings.Builder
		for _, twin := range twins {
			for suffix, text := range map[string]string{".oak": twin.source, ".oracle.oak": twin.oracle} {
				if err := os.WriteFile(filepath.Join(dir, twin.name+suffix), []byte(text), 0o644); err != nil {
					t.Fatal(err)
				}
			}
			vet := "accept"
			if twin.refused != "" {
				vet = twin.refused
			}
			fmt.Fprintf(&index, "%s\t%s\t%s\t%s\t%d\t%s\n", twin.name, twin.kind, twin.site, twin.use, twin.value, vet)
		}
		if err := os.WriteFile(filepath.Join(dir, "index.tsv"), []byte(index.String()), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	accepted := 0
	for _, twin := range twins {
		if twin.refused != "" {
			continue
		}
		accepted++
		t.Run(twin.name, func(t *testing.T) {
			t.Parallel()
			for _, program := range []struct{ form, source string }{{"the twin", twin.source}, {"the oracle", twin.oracle}} {
				compiled, abnormal := buildAndRun(t, "twin", program.source)
				if abnormal || compiled != twin.value {
					t.Errorf("%s, built: exit %d (abnormal %v), want %d\n%s", program.form, compiled, abnormal, twin.value, program.source)
				}
				interpreted, failure := interpretedMain(t, program.source)
				switch {
				case twin.native:
					if !strings.Contains(failure, "requires the native backend") {
						t.Errorf("%s, interpreted: %d, %q; the interpreter does not alias a record's storage", program.form, interpreted, failure)
					}
				case failure != "" || interpreted != int64(twin.value):
					t.Errorf("%s, interpreted: %d (%s), want %d\n%s", program.form, interpreted, failure, twin.value, program.source)
				}
			}
		})
	}
	if accepted != 127 {
		t.Errorf("%d accepted twins, want 127", accepted)
	}
}

// TestLiteralStorageThatEndsBeforeItsUseIsRefused holds the other side: a
// literal is storage of the block it stands in, so a window on it that is
// the value of a conditional, a match or a block, that a function returns,
// or that a record or a binding takes out of the call it was an argument
// of, is refused where borrows are checked (docs/spec/10-syntax.md section
// 2c, docs/spec/50-borrowing.md). Nothing reads the storage after its
// scope, on any lane, because no lane runs the program. The oracle of each,
// over named arrays that outlive the use, is accepted and runs. A match of
// spans has no twin here: it is refused over named arrays as well.
func TestLiteralStorageThatEndsBeforeItsUseIsRefused(t *testing.T) {
	refused := 0
	for _, twin := range literalStorageTwins() {
		if twin.refused == "" {
			continue
		}
		refused++
		t.Run(twin.name, func(t *testing.T) {
			t.Parallel()
			_, err := New().WithSource("twin.oak", twin.source).Check().Get()
			expectCode(t, twin.name, err, twin.refused)
			compiled, abnormal := buildAndRun(t, "twin", twin.oracle)
			interpreted, failure := interpretedMain(t, twin.oracle)
			if abnormal || compiled != twin.value || failure != "" || interpreted != int64(twin.value) {
				t.Errorf("the oracle: built exit %d (abnormal %v), interpreted %d (%s), want %d\n%s", compiled, abnormal, interpreted, failure, twin.value, twin.oracle)
			}
		})
	}
	if refused != 7 {
		t.Errorf("%d refused twins, want 7", refused)
	}
}
