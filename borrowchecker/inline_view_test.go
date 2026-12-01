package borrowchecker

import (
	"sort"
	"strings"
	"testing"
)

// A view or span written in place borrows what the same expression borrows
// once it is bound (docs/spec/50-borrowing.md section 2): slicing does not
// make a new owner, `&s[i].field` names an owned-array field of an element
// of s, and `view(s)` of a named span lends s for reading. Each case below
// is a pair: the derivation written where it is used, and the same
// derivation on a binding of the view or span. The bound form is what the
// language already decides, so the pair must get one verdict.
const inlineViewPrelude = `find: (src: []u8, needle: u8): u32 {
  i: u32 = 0
  while i < len(src) && src[i] != needle { i = i + 1 }
  i
}
fill: (dst: [*]u8, x: u8): u32 {
  dst[0] = x
  len(dst)
}
clash: (a: []u8, b: [*]u8): u32 {
  b[0] = u8(9)
  len(a)
}
both: (a: []u8, b: []u8): u32 = len(a) + len(b)
frame[Rg]: (buf: View[u8, Rg], at: u32): View[u8, Rg] = subslice(buf, at, len(buf) - at)
Row: type = struct { data: [4]u8, n: u32 }
Inner: type = struct { data: [4]u8 }
Deep: type = struct { inner: Inner, n: u32 }
Cursor[Rg]: type = struct { data: View[u8, Rg], pos: u32 }
Parts[A, B]: type = struct { header: View[u8, A], payload: View[u8, B] }
parts[A, B]: (a: View[u8, A], b: View[u8, B]): Parts[A, B] = Parts { header: a, payload: b }
table: [2]Row
`

// inlineViewCodes checks a function body and returns the codes of what the
// borrow checker reported, sorted and without repeats; none is acceptance.
func inlineViewCodes(t *testing.T, params, result, body string) string {
	t.Helper()
	bc := checkTyped(t, inlineViewPrelude+"use: ("+params+"): "+result+" {\n"+body+"\n}")
	seen := make(map[string]bool)
	var codes []string
	for _, d := range bc.Diagnostics() {
		if !seen[d.Code] {
			seen[d.Code] = true
			codes = append(codes, d.Code)
		}
	}
	sort.Strings(codes)
	return strings.Join(codes, ",")
}

type inlineViewPair struct {
	name   string
	params string
	inline string
	bound  string
	want   string // codes both forms report; empty when both are accepted
}

func runInlineViewPairs(t *testing.T, pairs []inlineViewPair) {
	t.Helper()
	for _, tc := range pairs {
		t.Run(tc.name, func(t *testing.T) {
			bound := inlineViewCodes(t, tc.params, "u32", tc.bound)
			if bound != tc.want {
				t.Fatalf("the bound form is the oracle and reported %q, want %q", bound, tc.want)
			}
			if inline := inlineViewCodes(t, tc.params, "u32", tc.inline); inline != bound {
				t.Errorf("the inline form reported %q and the bound form %q", inline, bound)
			}
		})
	}
}

const (
	localRows = "rows: [1]Row\n"
	localDeep = "deep: [1]Deep\n"
	localXs   = "xs: [4]u8 = [1, 2, 3, 4]\n"
)

// The reduction of the defect: a slice of a view of an element's field,
// passed straight to a call, was refused with OAK-B0109 while the bound view
// was accepted. The positions and the bases one step away follow.
func TestInlineViewIsAcceptedWhereItsBindingIs(t *testing.T) {
	runInlineViewPairs(t, []inlineViewPair{
		{"slice of an element's field as an argument", "",
			localRows + "find(view(&rows[0].data)[u32(0):u32(4)], u8(3))",
			localRows + "v: []u8 = view(&rows[0].data)\nfind(v[u32(0):u32(4)], u8(3))", ""},
		{"constant bounds", "",
			localRows + "find(view(&rows[0].data)[0:4], u8(3))",
			localRows + "v: []u8 = view(&rows[0].data)\nfind(v[0:4], u8(3))", ""},
		{"no bounds", "",
			localRows + "find(view(&rows[0].data)[:], u8(3))",
			localRows + "v: []u8 = view(&rows[0].data)\nfind(v[:], u8(3))", ""},
		{"sliced twice", "",
			localRows + "find(view(&rows[0].data)[u32(0):u32(4)][u32(1):u32(3)], u8(3))",
			localRows + "v: []u8 = view(&rows[0].data)\nfind(v[u32(0):u32(4)][u32(1):u32(3)], u8(3))", ""},
		{"subslice of an element's field", "",
			localRows + "find(subslice(view(&rows[0].data), u32(0), u32(4)), u8(3))",
			localRows + "v: []u8 = view(&rows[0].data)\nfind(subslice(v, u32(0), u32(4)), u8(3))", ""},
		{"subslice of a view of an array", "",
			localXs + "find(subslice(view(&xs), u32(0), u32(4)), u8(3))",
			localXs + "v: []u8 = view(&xs)\nfind(subslice(v, u32(0), u32(4)), u8(3))", ""},
		{"subslice indexed", "",
			localXs + "u32(subslice(view(&xs), u32(0), u32(4))[u32(2)])",
			localXs + "v: []u8 = view(&xs)\nu32(subslice(v, u32(0), u32(4))[u32(2)])", ""},
		{"length of a subslice", "",
			localXs + "len(subslice(view(&xs), u32(0), u32(4)))",
			localXs + "v: []u8 = view(&xs)\nlen(subslice(v, u32(0), u32(4)))", ""},
		{"declared", "",
			localRows + "w: []u8 = view(&rows[0].data)[u32(0):u32(4)]\nu32(w[2])",
			localRows + "v: []u8 = view(&rows[0].data)\nw: []u8 = v[u32(0):u32(4)]\nu32(w[2])", ""},
		{"region argument", "",
			localRows + "t: []u8 = frame(view(&rows[0].data)[u32(0):u32(4)], u32(1))\nu32(t[1])",
			localRows + "v: []u8 = view(&rows[0].data)\nt: []u8 = frame(v[u32(0):u32(4)], u32(1))\nu32(t[1])", ""},
		{"whole view as a region argument", "",
			localRows + "t: []u8 = frame(view(&rows[0].data), u32(1))\nu32(t[1])",
			localRows + "v: []u8 = view(&rows[0].data)\nt: []u8 = frame(v, u32(1))\nu32(t[1])", ""},
		{"argument of a call with a region for each field", "",
			localRows + localXs + "p: Parts = parts(view(&rows[0].data)[u32(0):u32(2)], view(&xs))\nu32(p.header[1]) + u32(p.payload[0])",
			localRows + localXs + "v: []u8 = view(&rows[0].data)\np: Parts = parts(v[u32(0):u32(2)], view(&xs))\nu32(p.header[1]) + u32(p.payload[0])", ""},
		{"matched", "",
			localRows + "view(&rows[0].data)[u32(0):u32(4)] ? | m => u32(m[2])",
			localRows + "v: []u8 = view(&rows[0].data)\nv[u32(0):u32(4)] ? | m => u32(m[2])", ""},
		{"field below a field of the element", "",
			localDeep + "find(view(&deep[0].inner.data)[u32(0):u32(4)], u8(3))",
			localDeep + "v: []u8 = view(&deep[0].inner.data)\nfind(v[u32(0):u32(4)], u8(3))", ""},
		{"element of a span parameter", "rows: [*]Row",
			"find(view(&rows[0].data)[u32(0):u32(4)], u8(3))",
			"v: []u8 = view(&rows[0].data)\nfind(v[u32(0):u32(4)], u8(3))", ""},
		{"element of a view parameter", "rows: []Row",
			"find(view(&rows[0].data)[u32(0):u32(4)], u8(3))",
			"v: []u8 = view(&rows[0].data)\nfind(v[u32(0):u32(4)], u8(3))", ""},
		{"element of a global array", "",
			"find(view(&table[1].data)[u32(0):u32(4)], u8(3))",
			"v: []u8 = view(&table[1].data)\nfind(v[u32(0):u32(4)], u8(3))", ""},
		{"writable slice of an element's field", "",
			localRows + "fill(span(&rows[0].data)[u32(0):u32(4)], u8(9))",
			localRows + "v: [*]u8 = span(&rows[0].data)\nfill(v[u32(0):u32(4)], u8(9))", ""},
		{"writable slice through a span parameter", "rows: [*]Row",
			"fill(span(&rows[0].data)[u32(0):u32(4)], u8(9))",
			"v: [*]u8 = span(&rows[0].data)\nfill(v[u32(0):u32(4)], u8(9))", ""},
		{"writable subslice declared", "",
			localRows + "w: [*]u8 = subslice(span(&rows[0].data), u32(0), u32(4))\nw[0] = u8(9)\nu32(w[0])",
			localRows + "v: [*]u8 = span(&rows[0].data)\nw: [*]u8 = subslice(v, u32(0), u32(4))\nw[0] = u8(9)\nu32(w[0])", ""},
	})
}

// The loan the inline form takes is the loan the bound form takes: the
// owner cannot be written, or lent for writing, while the result is live.
func TestInlineViewHoldsItsOwner(t *testing.T) {
	runInlineViewPairs(t, []inlineViewPair{
		{"owner written while the declared slice is live", "",
			localRows + "w: []u8 = view(&rows[0].data)[u32(0):u32(4)]\nrows[0].data[0] = u8(9)\nu32(w[2])",
			localRows + "v: []u8 = view(&rows[0].data)\nw: []u8 = v[u32(0):u32(4)]\nrows[0].data[0] = u8(9)\nu32(w[2])", "OAK-B0103"},
		{"owner written in the arm that holds the slice", "",
			localRows + "view(&rows[0].data)[u32(0):u32(4)] ? | m => { rows[0].data[0] = u8(9)\n u32(m[2]) }",
			localRows + "v: []u8 = view(&rows[0].data)\nv[u32(0):u32(4)] ? | m => { rows[0].data[0] = u8(9)\n u32(m[2]) }", "OAK-B0103"},
		{"owner written while the region result is live", "",
			localRows + "t: []u8 = frame(view(&rows[0].data)[u32(0):u32(4)], u32(1))\nrows[0].data[0] = u8(9)\nu32(t[1])",
			localRows + "v: []u8 = view(&rows[0].data)\nt: []u8 = frame(v[u32(0):u32(4)], u32(1))\nrows[0].data[0] = u8(9)\nu32(t[1])", "OAK-B0103"},
		{"span of the owner beside the slice in one call", "",
			localRows + "clash(view(&rows[0].data)[u32(0):u32(4)], span(&rows[0].data))",
			localRows + "v: []u8 = view(&rows[0].data)\nclash(v[u32(0):u32(4)], span(&rows[0].data))", "OAK-B0105"},
		{"span of the owner beside a subslice in one call", "",
			localXs + "clash(subslice(view(&xs), u32(0), u32(4)), span(&xs))",
			localXs + "v: []u8 = view(&xs)\nclash(subslice(v, u32(0), u32(4)), span(&xs))", "OAK-B0105"},
	})
}

// A writable field span needs s to be a span (section 2): through a view
// parameter the slice written in place is refused for the reason the
// binding is, and for that reason alone.
func TestInlineSpanOfAViewElementIsRefused(t *testing.T) {
	bc := checkTyped(t, inlineViewPrelude+"use: (rows: []Row): u32 {\nfill(span(&rows[0].data)[u32(0):u32(4)], u8(9))\n}")
	text := diagText(bc)
	if len(bc.Diagnostics()) != 1 || !strings.Contains(text, "is a read-only view; a writable field span needs a span") {
		t.Fatalf("want the one refusal of a writable field span through a view, got:\n%s", text)
	}
}

// A borrow passed straight to a callee lives for the call (section 2): the
// owner is written again in the next statement.
func TestInlineViewLoanEndsWithTheCall(t *testing.T) {
	for name, body := range map[string]string{
		"slice of an element's field": localRows + "n: u32 = find(view(&rows[0].data)[u32(0):u32(4)], u8(3))\nrows[0].data[0] = u8(9)\nn + u32(rows[0].data[0])",
		"subslice of a view":          localXs + "n: u32 = find(subslice(view(&xs), u32(0), u32(4)), u8(3))\nxs[0] = u8(9)\nn + u32(xs[0])",
		"writable slice":              localRows + "n: u32 = fill(span(&rows[0].data)[u32(0):u32(4)], u8(9))\nrows[0].data[1] = u8(7)\nn + u32(rows[0].data[1])",
		"matched":                     localRows + "n: u32 = view(&rows[0].data)[u32(0):u32(4)] ? | m => u32(m[2])\nrows[0].data[0] = u8(9)\nn",
	} {
		t.Run(name, func(t *testing.T) {
			if codes := inlineViewCodes(t, "", "u32", body); codes != "" {
				t.Fatalf("expected clean, got %s", codes)
			}
		})
	}
}

// `view(s)` of a named span is a reader of s: readers overlap, a writable
// sibling must be disjoint from every live reader, and the span itself is
// not used while a reader lives (section 2). What is derived from `view(s)`
// written in place — a slice, a subslice, the result of a region-indexed
// call — is that reader, and not a writable reborrow of s.
func TestInlineViewOfASpanIsAReader(t *testing.T) {
	runInlineViewPairs(t, []inlineViewPair{
		{"a slice beside the whole view", "sp: [*]u8",
			"both(view(sp)[u32(0):u32(2)], view(sp))",
			"v: []u8 = view(sp)\nboth(v[u32(0):u32(2)], view(sp))", ""},
		{"a subslice beside the whole view", "sp: [*]u8",
			"both(subslice(view(sp), u32(0), u32(2)), view(sp))",
			"v: []u8 = view(sp)\nboth(subslice(v, u32(0), u32(2)), view(sp))", ""},
		{"a declared slice beside a later reader", "sp: [*]u8",
			"a: []u8 = view(sp)[u32(0):u32(2)]\nr: []u8 = view(sp)\nboth(a, r)",
			"v: []u8 = view(sp)\na: []u8 = v[u32(0):u32(2)]\nr: []u8 = view(sp)\nboth(a, r)", ""},
		{"two region results", "sp: [*]u8",
			"a: []u8 = frame(view(sp), u32(0))\nb: []u8 = frame(view(sp), u32(2))\nboth(a, b)",
			"v1: []u8 = view(sp)\na: []u8 = frame(v1, u32(0))\nv2: []u8 = view(sp)\nb: []u8 = frame(v2, u32(2))\nboth(a, b)", ""},
		{"a region result beside a reader", "sp: [*]u8",
			"r: []u8 = view(sp)\na: []u8 = frame(view(sp), u32(2))\nboth(a, r)",
			"r: []u8 = view(sp)\nv: []u8 = view(sp)\na: []u8 = frame(v, u32(2))\nboth(a, r)", ""},
		{"argument of a call with a region for each field", "sp: [*]u8",
			localXs + "p: Parts = parts(view(sp), view(&xs))\nu32(p.header[1]) + u32(p.payload[0])",
			localXs + "v: []u8 = view(sp)\np: Parts = parts(v, view(&xs))\nu32(p.header[1]) + u32(p.payload[0])", ""},
		{"the span written beside a slice of its view", "sp: [*]u8",
			"clash(view(sp)[u32(0):u32(2)], sp)",
			"v: []u8 = view(sp)\nclash(v[u32(0):u32(2)], sp)", "OAK-B0107"},
		{"a writable child beside a slice of the view", "sp: [*]u8",
			"clash(view(sp)[u32(0):u32(2)], subslice(sp, u32(2), u32(2)))",
			"v: []u8 = view(sp)\nclash(v[u32(0):u32(2)], subslice(sp, u32(2), u32(2)))", "OAK-B0108"},
		{"the span written while a declared slice is live", "sp: [*]u8",
			"a: []u8 = view(sp)[u32(0):u32(2)]\nsp[0] = u8(9)\nu32(a[1])",
			"v: []u8 = view(sp)\na: []u8 = v[u32(0):u32(2)]\nsp[0] = u8(9)\nu32(a[1])", "OAK-B0107"},
		{"the span read while a declared slice is live", "sp: [*]u8",
			"a: []u8 = view(sp)[u32(0):u32(2)]\nu32(a[1]) + u32(sp[0])",
			"v: []u8 = view(sp)\na: []u8 = v[u32(0):u32(2)]\nu32(a[1]) + u32(sp[0])", "OAK-B0107"},
		{"the span written while a region result is live", "sp: [*]u8",
			"a: []u8 = frame(view(sp), u32(2))\nsp[0] = u8(9)\nu32(a[1])",
			"v: []u8 = view(sp)\na: []u8 = frame(v, u32(2))\nsp[0] = u8(9)\nu32(a[1])", "OAK-B0107"},
	})
}

// Not settled, and so pinned as it is: `view(s)` that is not itself bound
// or passed (the operand of a slice, of subslice, of an index) is checked as
// a direct use of s, which any live reader suspends, where the bound
// `view(s)` joins the readers. The slice below is refused beside a reader
// that its bound form is accepted beside. Widening this is a decision about
// what a use of a suspended span is, not about whose storage a view borrows.
func TestUnboundViewOfASuspendedSpanIsADirectUse(t *testing.T) {
	for name, body := range map[string]string{
		"a slice after a reader":         "r: []u8 = view(sp)\nboth(r, view(sp)[u32(2):u32(4)])",
		"two slices in one call":         "both(view(sp)[u32(0):u32(2)], view(sp)[u32(2):u32(4)])",
		"an element read after a reader": "r: []u8 = view(sp)\nu32(r[0]) + u32(view(sp)[u32(1)])",
	} {
		t.Run(name, func(t *testing.T) {
			if codes := inlineViewCodes(t, "sp: [*]u8", "u32", body); codes != "OAK-B0107" {
				t.Fatalf("want OAK-B0107, got %q", codes)
			}
		})
	}
}

// What the bound form may not do, the inline form may not do: the view does
// not outlive its owner. Each program is refused, and was before the owner
// of the inline form could be established.
func TestInlineViewDoesNotEscape(t *testing.T) {
	for _, tc := range []struct{ name, params, result, body, want string }{
		{"returned", "", "[]u8",
			localRows + "view(&rows[0].data)[u32(0):u32(4)]", "OAK-B0109"},
		{"subslice returned", "", "[]u8",
			localXs + "subslice(view(&xs), u32(0), u32(4))", "OAK-B0109"},
		{"returned in another parameter's region", "anchor: View[u8, Rg]", "View[u8, Rg]",
			localRows + "view(&rows[0].data)[u32(0):u32(4)]", "OAK-B0113"},
		{"returned in a record", "anchor: View[u8, Rg]", "Cursor[Rg]",
			localRows + "Cursor { data: view(&rows[0].data)[u32(0):u32(4)], pos: u32(0) }", "OAK-B0113"},
		{"stored in a binding of the enclosing block", "", "u32",
			"keep: [4]u8 = [5, 6, 7, 8]\nw: []u8 = view(&keep)\n{\n" + localRows + "w = view(&rows[0].data)[u32(0):u32(4)]\n}\nu32(w[2])", "OAK-B0101"},
		{"stored in a record of the enclosing block", "", "u32",
			"keep: [4]u8 = [5, 6, 7, 8]\nc: Cursor = Cursor { data: view(&keep), pos: u32(0) }\n{\n" + localRows + "c.data = view(&rows[0].data)[u32(0):u32(4)]\n}\nu32(c.data[2])", "OAK-B0109"},
		{"the value of the block that declares the owner", "", "u32",
			"keep: [4]u8 = [5, 6, 7, 8]\nflag: Bool = keep[0] == u8(5)\nw: []u8 = flag ? {\n" + localRows + "view(&rows[0].data)[u32(0):u32(4)]\n} | {\nview(&keep)\n}\nu32(w[2])", "OAK-B0109"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			generics := ""
			if strings.Contains(tc.params+tc.result, "Rg") {
				generics = "[Rg]"
			}
			bc := checkTyped(t, inlineViewPrelude+"use"+generics+": ("+tc.params+"): "+tc.result+" {\n"+tc.body+"\n}")
			if got := countDiagnosticsWithCode(bc, tc.want); got == 0 {
				t.Fatalf("want %s, got: %s", tc.want, diagText(bc))
			}
		})
	}
}

// A block that declares the owner and yields the view, with the conditional
// read where it stands, takes no loan: the owner derivation is not asked,
// and what refuses the program is the rule for the value of a block (review
// finding borrowing-ownership F11). There too the inline form gets the
// verdict of the bound form, whatever that is.
func TestInlineViewInABlockFollowsItsBinding(t *testing.T) {
	const keep = "keep: [4]u8 = [5, 6, 7, 8]\nflag: Bool = keep[0] == u8(5)\n"
	arm := func(value string) string {
		return "(flag ? {\n" + localRows + value + "\n} | {\nview(&keep)\n})"
	}
	const bind = "v: []u8 = view(&rows[0].data)\n"
	for name, forms := range map[string][2]string{
		"a slice, indexed":         {"u32(" + arm("view(&rows[0].data)[u32(0):u32(4)]") + "[u32(2)])", "u32(" + arm(bind+"v[u32(0):u32(4)]") + "[u32(2)])"},
		"a subslice, indexed":      {"u32(" + arm("subslice(view(&rows[0].data), u32(0), u32(4))") + "[u32(2)])", "u32(" + arm(bind+"subslice(v, u32(0), u32(4))") + "[u32(2)])"},
		"a subslice, measured":     {"len(" + arm("subslice(view(&rows[0].data), u32(0), u32(4))") + ")", "len(" + arm(bind+"subslice(v, u32(0), u32(4))") + ")"},
		"the whole view, measured": {"len(" + arm("view(&rows[0].data)") + ")", "len(" + arm(bind+"v") + ")"},
	} {
		t.Run(name, func(t *testing.T) {
			inline := inlineViewCodes(t, "", "u32", keep+forms[0])
			bound := inlineViewCodes(t, "", "u32", keep+forms[1])
			if inline != bound {
				t.Errorf("the inline form reported %q and the bound form %q", inline, bound)
			}
		})
	}
}
