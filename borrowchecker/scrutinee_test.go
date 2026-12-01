package borrowchecker

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
)

// The value a match inspects (docs/spec/50-borrowing.md section 8c,
// increment 7): a temporary scrutinee that carries borrows is held by the
// match until its last arm ends, and every binder reborrows the part of
// the scrutinee it names.

// checkTyped is checkSource for programs that must also type check, so a
// test cannot pass on a program the pipeline would have refused earlier.
func checkTyped(t *testing.T, src string) *BorrowChecker {
	t.Helper()
	bc, program, tc := setupBorrowCheckerForTest(src)
	if program == nil {
		t.Fatalf("failed to parse:\n%s", src)
	}
	if errs := tc.Errors(); len(errs) != 0 {
		t.Fatalf("type errors: %v\n%s", errs, src)
	}
	bc.CheckProgram(program, tc.Env())
	return bc
}

const scrutineePrelude = framePrelude +
	"Tail[R]: type = struct { rest: Span[u8, R] }\n" +
	"tail[R]: (buf: Span[u8, R]): Result[Tail[R], FrameError] = len(buf) < u32(2) ? { .Err(.Short) } | { .Ok(Tail { rest: subslice(buf, u32(1), len(buf) - u32(1)) }) }\n" +
	"frame[R]: (buf: View[u8, R], at: u32): View[u8, R] = subslice(buf, at, len(buf) - at)\n" +
	"Cursor[R]: type = struct { data: View[u8, R], pos: u32 }\n" +
	"open[R]: (buf: View[u8, R]): Cursor[R] = Cursor { data: buf, pos: u32(0) }\n" +
	"find[R]: (src: View[u8, R]): Option[Result[Frame[R], FrameError]] = len(src) == u32(0) ? { .None } | { .Some(parse(src)) }\n"

const scrutineeOwner = "use: (flag: Bool): u32 {\n  data: [4]u8 = [4]u8{ 1, 2, 3, 4 }\n  other: [4]u8 = [4]u8{ 5, 6, 7, 8 }\n  "

func TestTemporaryScrutineeHoldsItsBorrows(t *testing.T) {
	for _, tc := range []struct{ name, body, code string }{
		{"owner written in the payload's arm",
			"parse(view(&data)) ? | .Ok(f) => { data[1] = 9\n u32(f.payload[0]) } | .Err(e) => u32(0)", "OAK-B0103"},
		{"span of the owner in the payload's arm",
			"parse(view(&data)) ? | .Ok(f) => { s: [*]u8 = span(&data)\n s[1] = 9\n u32(f.payload[0]) } | .Err(e) => u32(0)", "OAK-B0105"},
		{"owner written in an arm that binds no borrow",
			"parse(view(&data)) ? | .Ok(f) => u32(f.payload[0]) | .Err(e) => { data[1] = 9\n u32(0) }", "OAK-B0103"},
		// `_` in a pattern is a binding like any other: the arm can read it.
		{"payload bound to an underscore",
			"parse(view(&data)) ? | .Ok(_) => { data[1] = 9\n u32(_.payload[0]) } | .Err(e) => u32(0)", "OAK-B0103"},
		{"catch-all binder",
			"parse(view(&data)) ? | whole => { data[1] = 9\n whole ? | .Ok(f) => u32(f.payload[0]) | .Err(e) => u32(0) }", "OAK-B0103"},
		{"nested variant binder",
			"find(view(&data)) ? | .Some(.Ok(f)) => { data[1] = 9\n u32(f.payload[0]) } | .Some(.Err(e)) => u32(0) | .None => u32(0)", "OAK-B0103"},
		{"nested match over the payload",
			"parse(view(&data)) ? | .Ok(f) => (parse(f.payload) ? | .Ok(g) => { data[2] = 9\n u32(g.payload[0]) } | .Err(e) => u32(0)) | .Err(e) => u32(0)", "OAK-B0103"},
		{"view-valued call",
			"frame(view(&data), u32(1)) ? | v => { data[1] = 9\n u32(v[0]) }", "OAK-B0103"},
		{"record-valued call",
			"open(view(&data)) ? | c => { data[1] = 9\n u32(c.data[1]) }", "OAK-B0103"},
		{"slice of the owner",
			"data[1:3] ? | v => { data[1] = 9\n u32(v[0]) }", "OAK-B0103"},
		{"record literal",
			"Cursor { data: view(&data), pos: u32(0) } ? | c => { data[1] = 9\n u32(c.data[1]) }", "OAK-B0103"},
		{"conditional between views",
			"(flag ? frame(view(&data), u32(1)) | frame(view(&other), u32(1))) ? | v => { other[1] = 9\n u32(v[0]) }", "OAK-B0103"},
		{"match in a while condition",
			"n: u32 = 0\n  while (parse(view(&data)) ? | .Ok(f) => { data[1] = 9\n u32(f.payload[0]) < n } | .Err(e) => false) { n = n + u32(1) }\n  n", "OAK-B0103"},
		{"match as an operand",
			"u32(1) + (parse(view(&data)) ? | .Ok(f) => { data[1] = 9\n u32(f.payload[0]) } | .Err(e) => u32(0))", "OAK-B0103"},
		{"view of the owner beside a payload span",
			"tail(span(&data)) ? | .Ok(t) => { v: []u8 = view(&data)\n t.rest[0] = 9\n u32(v[1]) } | .Err(e) => u32(0)", "OAK-B0104"},
		{"owner used beside a payload span",
			"tail(span(&data)) ? | .Ok(t) => { t.rest[0] = 9\n u32(data[1]) } | .Err(e) => u32(0)", "OAK-B0102"},
		{"span argument used beside the payload it lent",
			"s: [*]u8 = span(&data)\n  tail(s) ? | .Ok(t) => { s[1] = 7\n t.rest[0] = 9\n u32(t.rest[0]) } | .Err(e) => u32(0)", "OAK-B0107"},
		{"conditional between calls is not traced",
			"(flag ? parse(view(&data)) | parse(view(&other))) ? | .Ok(f) => { data[1] = 9\n u32(f.payload[0]) } | .Err(e) => u32(0)", "OAK-B0109"},
		// The arms borrow what is declared before the conditional: a value
		// that borrows a local of its own block is refused where the block
		// ends as well (block_value_test.go).
		{"block arms that build the value are not traced",
			"(flag ? { pad: u32 = u32(0)\n parse(view(&data)) } | { parse(view(&other)) }) ? | .Ok(f) => u32(f.payload[0]) | .Err(e) => u32(0)", "OAK-B0109"},
		{"field of a call's result is not traced",
			"open(view(&data)).data ? | v => { data[1] = 9\n u32(v[0]) }", "OAK-B0109"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			bc := checkTyped(t, scrutineePrelude+scrutineeOwner+tc.body+"\n}")
			if got := countDiagnosticsWithCode(bc, tc.code); got != 1 {
				t.Fatalf("want one %s, got %d: %s", tc.code, got, diagText(bc))
			}
			if text := diagText(bc); strings.Contains(text, scrutineePrefix) {
				t.Errorf("diagnostic exposed the temporary's private name: %s", text)
			}
		})
	}
}

func TestTemporaryScrutineeIsReleasedWithTheMatch(t *testing.T) {
	for _, tc := range []struct{ name, body string }{
		{"owner read in the arm",
			"parse(view(&data)) ? | .Ok(f) => u32(f.payload[0]) + u32(data[0]) | .Err(e) => u32(0)"},
		{"owner written after the match",
			"n: u32 = parse(view(&data)) ? | .Ok(f) => u32(f.payload[0]) | .Err(e) => u32(0)\n  data[1] = 9\n  n + u32(data[1])"},
		{"span of the owner after the match",
			"n: u32 = parse(view(&data)) ? | .Ok(f) => u32(f.payload[0]) | .Err(e) => u32(0)\n  s: [*]u8 = span(&data)\n  s[1] = 9\n  n"},
		{"two matches in sequence",
			"a: u32 = tail(span(&data)) ? | .Ok(t) => { t.rest[0] = 9\n u32(t.rest[0]) } | .Err(e) => u32(0)\n  b: u32 = parse(view(&data)) ? | .Ok(f) => u32(f.payload[0]) | .Err(e) => u32(0)\n  a + b"},
		{"payload passed on and rebound in the arm",
			"parse(view(&data)) ? | .Ok(f) => { rest: []u8 = frame(f.payload, u32(1))\n whole: []u8 = body(f)\n u32(rest[0]) + u32(whole[0]) } | .Err(e) => u32(0)"},
		{"nested match over the payload",
			"parse(view(&data)) ? | .Ok(f) => (parse(f.payload) ? | .Ok(g) => u32(g.payload[0]) | .Err(e) => u32(0)) | .Err(e) => u32(0)"},
		{"catch-all binder matched again",
			"parse(view(&data)) ? | whole => (whole ? | .Ok(f) => u32(f.payload[0]) | .Err(e) => u32(0))"},
		{"span argument usable after the match",
			"s: [*]u8 = span(&data)\n  n: u32 = tail(s) ? | .Ok(t) => { t.rest[0] = 9\n u32(t.rest[0]) } | .Err(e) => u32(0)\n  s[0] = 7\n  n + u32(s[0])"},
		{"scrutinee without borrows writes the owner in its arms",
			"len(view(&data)) ? | 4 => { data[1] = 9\n u32(data[1]) } | n => { data[2] = 9\n n }"},
		{"match in a while condition, owner written in the body",
			"n: u32 = 0\n  while (parse(view(&data)) ? | .Ok(f) => u32(f.payload[0]) < u32(9) | .Err(e) => false) { data[1] = data[1] + u8(1)\n n = n + u32(1) }\n  n"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			bc := checkTyped(t, scrutineePrelude+scrutineeOwner+tc.body+"\n}")
			if len(bc.Diagnostics()) != 0 {
				t.Fatalf("expected clean, got %s", diagText(bc))
			}
		})
	}
}

// A conflict names the arm's binder when one holds the borrow, and the
// matched value itself when none does.
func TestScrutineeDiagnosticsNameTheBinder(t *testing.T) {
	for _, tc := range []struct{ name, body, want string }{
		{"view held by a binder",
			"parse(view(&data)) ? | .Ok(f) => { data[1] = 9\n u32(f.payload[0]) } | .Err(e) => u32(0)",
			`read-only view "f.payload" observes this owner`},
		{"view held by the match alone",
			"parse(view(&data)) ? | .Ok(f) => u32(f.payload[0]) | .Err(e) => { data[1] = 9\n u32(0) }",
			`read-only view "(matched value).$Ok.payload" observes this owner`},
		{"span held by a binder",
			"s: [*]u8 = span(&data)\n  tail(s) ? | .Ok(t) => { s[1] = 7\n u32(t.rest[0]) } | .Err(e) => u32(0)",
			`writable span "s" is suspended by reborrow "t.rest"`},
		{"span held by the match alone",
			"s: [*]u8 = span(&data)\n  tail(s) ? | .Ok(t) => u32(t.rest[0]) | .Err(e) => { s[1] = 7\n u32(0) }",
			`writable span "s" is suspended by reborrow "(matched value).$Ok.rest"`},
		{"view held by an underscore binder",
			"parse(view(&data)) ? | .Ok(_) => { data[1] = 9\n u32(_.payload[0]) } | .Err(e) => u32(0)",
			`read-only view "_.payload" observes this owner`},
		{"untraced temporary",
			"(flag ? parse(view(&data)) | parse(view(&other))) ? | .Ok(f) => u32(f.payload[0]) | .Err(e) => u32(0)",
			"cannot establish the backing owners of the value this match inspects"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			bc := checkTyped(t, scrutineePrelude+scrutineeOwner+tc.body+"\n}")
			if text := diagText(bc); !strings.Contains(text, tc.want) {
				t.Fatalf("want %q in:\n%s", tc.want, text)
			}
		})
	}
}

// A binder that copies a writable path of a named scrutinee suspends that
// path for its arm, whatever shape the pattern has.
func TestBinderSuspendsTheWritablePathItCopies(t *testing.T) {
	const bound = "r: Result[Tail, FrameError] = tail(span(&data))\n  "
	for _, tc := range []struct{ name, body, code string }{
		{"payload", "r ? | .Ok(t) => (r ? | .Ok(u) => u32(u.rest[0]) + u32(t.rest[0]) | .Err(e) => u32(0)) | .Err(e) => u32(0)", "OAK-B0108"},
		{"catch-all", "r ? | whole => (r ? | .Ok(u) => u32(u.rest[0]) | .Err(e) => u32(0)) + (whole ? | .Ok(t) => u32(t.rest[0]) | .Err(e) => u32(0))", "OAK-B0108"},
		{"catch-all, clean", "r ? | whole => (whole ? | .Ok(t) => { t.rest[0] = 9\n u32(t.rest[0]) } | .Err(e) => u32(0))", ""},
	} {
		t.Run(tc.name, func(t *testing.T) {
			bc := checkTyped(t, scrutineePrelude+scrutineeOwner+bound+tc.body+"\n}")
			if tc.code == "" {
				if len(bc.Diagnostics()) != 0 {
					t.Fatalf("expected clean, got %s", diagText(bc))
				}
				return
			}
			if got := countDiagnosticsWithCode(bc, tc.code); got == 0 {
				t.Fatalf("want %s, got %s", tc.code, diagText(bc))
			}
		})
	}
}

func TestBoundPart(t *testing.T) {
	ident := func(name string) *ast.Identifier { return &ast.Identifier{Value: name} }
	binder := &ast.BindingPattern{Name: ident("x")}
	variant := func(name string, payload ast.Pattern) ast.Pattern {
		return &ast.VariantPattern{Variant: ident(name), Payload: payload}
	}
	for _, tc := range []struct {
		name    string
		pattern ast.Pattern
		path    string
		binds   bool
	}{
		{"catch-all", binder, "", true},
		{"payload", variant("Ok", binder), "$Ok", true},
		{"nested payload", variant("Ok", variant("Some", binder)), "$Ok.$Some", true},
		{"bare variant", &ast.VariantPattern{Variant: ident("None")}, "", false},
		{"wildcard payload", variant("Ok", &ast.WildcardPattern{}), "", false},
		{"wildcard", &ast.WildcardPattern{}, "", false},
		{"literal", &ast.LiteralPattern{Value: &ast.IntegerLiteral{Value: 1}}, "", false},
		{"unnamed binder", &ast.BindingPattern{}, "", false},
	} {
		path, found := boundPart(tc.pattern)
		if (found != nil) != tc.binds || path != tc.path {
			t.Errorf("%s: boundPart = %q, binder %v; want %q, binder %v", tc.name, path, found != nil, tc.path, tc.binds)
		}
		if tc.binds && found != binder {
			t.Errorf("%s: boundPart returned another binder", tc.name)
		}
	}
}

func TestScrutineeTemporaryDisplayName(t *testing.T) {
	for name, want := range map[string]string{
		scrutineePrefix + "7":             "(matched value)",
		scrutineePrefix + "7.$Ok.payload": "(matched value).$Ok.payload",
		scrutineePrefix + "12.data":       "(matched value).data",
		"frame.payload":                   "frame.payload",
		"$arm:3:frame.payload":            "frame.payload",
	} {
		if got := borrowDisplayName(name); got != want {
			t.Errorf("borrowDisplayName(%q) = %q, want %q", name, got, want)
		}
	}
}
