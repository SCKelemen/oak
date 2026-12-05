package asm

import (
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"sort"
	"strconv"
	"strings"
	"testing"
)

// A verdict that declined the unit because the verifier could not type
// its own body is told from one that declined it for a callee's body or
// for anything else.
func TestUntypedBodyIsTheUnitsOwnTypingReason(t *testing.T) {
	trusted := func(reason string) Verdict {
		return Verdict{Kind: VerdictTrusted, Message: "asm unit f: not verified (" + reason + ") — trusted per docs/spec/94-assembler.md §5"}
	}
	for _, reason := range untypedBodyReasons {
		text := reason
		if reason == "from an operand of unknown width" {
			text = "conversion to f32 " + reason
		}
		if got, untyped := UntypedBody(trusted("the Oak body contains " + text)); !untyped || got != reason {
			t.Errorf("%q in the unit's own body: %q, %v", text, got, untyped)
		}
		if _, untyped := UntypedBody(trusted("a call to g whose body contains " + text)); untyped {
			t.Errorf("%q in a callee's body is taken for the unit's own", text)
		}
		proven := Verdict{Kind: VerdictProven, Message: "asm unit f: proven (the Oak body contains " + text + ")"}
		if _, untyped := UntypedBody(proven); untyped {
			t.Errorf("a proven verdict is taken for an untyped body: %q", text)
		}
	}
	for _, other := range []string{
		"the Oak body contains call to is_valid_utf8",
		"the Oak body contains an expression statement before the end of a block",
		"more paths than the verifier's budget",
		"every path traps",
	} {
		if _, untyped := UntypedBody(trusted(other)); untyped {
			t.Errorf("%q is taken for a body the verifier does not type", other)
		}
	}
}

// Every reason of the Oak-side lowering that speaks of a type or a width
// it does not know, or of the checker's context, is in the list: one
// written later that is not fails here, to be put in the list or said
// here not to be one.
func TestUntypedBodyReasonsAreAllListed(t *testing.T) {
	// Reasons with such words that are about something else.
	apart := map[string]bool{
		// The machine side: an instruction the executor does not model.
		"a lane insert of an unknown width": true,
	}
	listed := func(text string) bool {
		for _, reason := range untypedBodyReasons {
			if strings.Contains(text, reason) {
				return true
			}
		}
		return false
	}
	entries, err := os.ReadDir(".")
	if err != nil {
		t.Fatal(err)
	}
	fset := token.NewFileSet()
	var missing []string
	for _, entry := range entries {
		name := entry.Name()
		if !strings.HasSuffix(name, ".go") || strings.HasSuffix(name, "_test.go") {
			continue
		}
		file, err := parser.ParseFile(fset, name, nil, 0)
		if err != nil {
			t.Fatal(err)
		}
		ast.Inspect(file, func(n ast.Node) bool {
			lit, isLit := n.(*ast.BasicLit)
			if !isLit || lit.Kind != token.STRING {
				return true
			}
			text, err := strconv.Unquote(lit.Value)
			if err != nil {
				return true
			}
			speaks := strings.Contains(text, "unknown type") || strings.Contains(text, "unknown width") || strings.Contains(text, "unknown result width") ||
				strings.Contains(text, "width is unknown") || strings.Contains(text, "types by its context") || strings.Contains(text, "types it by its context") ||
				strings.Contains(text, "unambiguous source primitive type") || strings.Contains(text, "outside a float context")
			if speaks && !listed(text) && !apart[text] {
				missing = append(missing, name+": "+text)
			}
			return true
		})
	}
	sort.Strings(missing)
	if len(missing) > 0 {
		t.Errorf("reasons that speak of an unknown type or width and are not in untypedBodyReasons:\n%s", strings.Join(missing, "\n"))
	}
}

// Each of the reasons, reached: a body handed to the verifier without the
// checker's types, for which the lowering gives that reason and
// UntypedBody says so. The machine side only writes a result; what is
// held is the reason the Oak side declines the body for. Some of the
// bodies are ones the checker would refuse: the verifier is handed
// bodies, not programs, and these are the shortest that reach each
// reason.
func TestEachUntypedBodyReasonIsReached(t *testing.T) {
	reached := map[string]bool{}
	for _, c := range []struct{ decl, body, reason string }{
		{"f: (a: u64) -> u64", "{\n  q := 7 | a\n  q + 10\n}", "an inferred local without an unambiguous source primitive type"},
		{"f: () -> Bool", "7 > 3", "a comparison with no parameter operand (its width is unknown)"},
		{"f: (a: u8, b: Bool) -> u16", "-(b ? a | a)", contextTypedReason},
		{"f: (c: Bool, x: f64) -> f64", "(c ? 1.5 | 2.5) + x", floatLiteralCompositeReason},
		{"f: () -> u16", "1.5", "a float literal outside a float context"},
		{"f: (c: u16) -> u32", "^u16_checked_add(c, c)", "a negation or complement of an operand of unknown type"},
		{"f: (c: u16) -> u32", "u16_checked_add(c, c) + 1", "an arithmetic operand with unknown result width"},
		{"f: () -> f32", "f32(7 + 1)", "from an operand of unknown width"},
	} {
		write := "  mov w0, wzr"
		switch {
		case strings.HasSuffix(c.decl, "u64"):
			write = "  mov x0, xzr"
		case strings.HasSuffix(c.decl, "f64"):
			write = "  fmov d0, xzr"
		case strings.HasSuffix(c.decl, "f32"):
			write = "  fmov s0, wzr"
		}
		unit, errs := ParseUnit("v.oakasm", c.decl+" = {\n"+write+"\n  ret\n}\n")
		if len(errs) != 0 {
			t.Fatal(errs)
		}
		sig, err := parseSignature(c.decl)
		if err != nil {
			t.Fatal(err)
		}
		spec, err := parseSignatureWithBody(c.decl + " = " + c.body)
		if err != nil {
			t.Fatalf("%s: %v", c.body, err)
		}
		verdict := Verify(unit.Functions[0], sig, spec.Body)
		if got, untyped := UntypedBody(verdict); !untyped || got != c.reason {
			t.Errorf("%s = %s: want the reason %q, got %q (%v): %s", c.decl, c.body, c.reason, got, untyped, verdict.Message)
		}
		reached[c.reason] = true
	}
	for _, reason := range untypedBodyReasons {
		if !reached[reason] {
			t.Errorf("no body here reaches %q", reason)
		}
	}
}
