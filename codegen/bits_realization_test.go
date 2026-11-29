package codegen

import (
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/stdlib"
	"github.com/SCKelemen/oak/token"
)

// The builtin forms of the `bits` operations are transliterated in
// spec/lean/Oak/Stdlib/BitsRealization.lean, where each is proved equal to
// the extracted Oak definition over the builtins' contract. That proof is
// about the C text quoted in the module's doc comments; this test requires
// the text the backend emits to be that text, statement for statement, and
// every realized operation to have its transliteration and its `_eq`
// theorem, so a change to either side has to visit the other.
func TestBitsRealizationsMatchLeanTransliteration(t *testing.T) {
	text, err := os.ReadFile(filepath.Join("..", "spec", "lean", "Oak", "Stdlib", "BitsRealization.lean"))
	if err != nil {
		t.Fatal(err)
	}
	lean := string(text)
	if regexp.MustCompile(`\b(sorry|admit)\b|^\s*axiom\b`).MatchString(strings.Join(leanCode(lean), "\n")) {
		t.Fatal("BitsRealization.lean contains sorry, admit, or an axiom")
	}
	records := map[string]string{"add_carry": "Sum", "sub_borrow": "Difference", "mul_wide": "Product"}
	names := make([]string, 0, len(bitsRealizations))
	for name := range bitsRealizations {
		names = append(names, name)
	}
	sort.Strings(names)
	for _, name := range names {
		realization := bitsRealizations[name]
		// The doc comment that precedes the transliteration's definition.
		definition := regexp.MustCompile(`(?s)/--((?:[^-]|-[^/])*?)-/\ndef ` + name + ` `).FindStringSubmatch(lean)
		if definition == nil {
			t.Errorf("BitsRealization.lean has no documented `def %s`", name)
			continue
		}
		result := ""
		for prefix, record := range records {
			if strings.HasPrefix(name, prefix+"_u") {
				result = record + "U" + strings.TrimPrefix(name, prefix+"_u")
			}
		}
		body := strings.ReplaceAll(realization.body, "RESULT", result)
		for _, statement := range strings.Split(strings.TrimRight(body, "\n"), "\n") {
			if statement = strings.TrimSpace(statement); !strings.Contains(definition[1], statement) {
				t.Errorf("%s: emitted statement\n  %s\nis not in the Lean transliteration's quoted C:\n%s", name, statement, definition[1])
			}
		}
		if !regexp.MustCompile(`(?m)^theorem ` + name + `_eq `).MatchString(lean) {
			t.Errorf("BitsRealization.lean has no theorem %s_eq", name)
		}
	}
	// Every theorem of the module is about an emitted realization: none is
	// left proving a form the backend no longer emits.
	for _, match := range regexp.MustCompile(`(?m)^theorem (\w+)_eq `).FindAllStringSubmatch(lean, -1) {
		if _, emitted := bitsRealizations[match[1]]; !emitted {
			t.Errorf("BitsRealization.lean proves %s_eq, which the backend does not emit", match[1])
		}
	}
	for _, macro := range []string{"OAK_BITS_CARRY", "OAK_BITS_COUNT_ONES", "OAK_BITS_COUNT_ZEROS", "OAK_BITS_MUL_WIDE"} {
		if !strings.Contains(bitsRealizationGates, "#define "+macro+" 1\n") {
			t.Errorf("the gates do not define %s", macro)
		}
	}
	for _, realization := range bitsRealizations {
		if !strings.Contains(bitsRealizationGates, "#define "+realization.gate+" 1\n") {
			t.Errorf("gate %s is tested but never defined", realization.gate)
		}
	}
	// The contract's operand widths and the portable override are part of
	// what the transliteration assumes.
	for _, condition := range []string{"!defined(OAK_PORTABLE_INTRINSICS)", "__SIZEOF_INT__ == 4", "__SIZEOF_LONG_LONG__ == 8"} {
		if !strings.Contains(bitsRealizationGates, condition) {
			t.Errorf("the gates do not test %s", condition)
		}
	}
}

// leanCode drops the block and line comments of a Lean source.
func leanCode(source string) []string {
	source = regexp.MustCompile(`(?s)/-.*?-/`).ReplaceAllString(source, "")
	var lines []string
	for _, line := range strings.Split(source, "\n") {
		if i := strings.Index(line, "--"); i >= 0 {
			line = line[:i]
		}
		lines = append(lines, line)
	}
	return lines
}

// A realization is keyed to the pinned body of the embedded library source
// (bitsRealizationFor). The positive case and the fallback when a body
// changes are exercised through the module loader in
// stdlib/bits_realization_key_test.go; here, trees that are not that
// source are refused: another context, another name, a method, and the
// right context and name over a tree whose tokens do not cover the
// declaration in the embedded text.
func TestBitsRealizationIsKeyedToTheEmbeddedPackage(t *testing.T) {
	function := func(name, context string) *ast.FunctionStatement {
		return &ast.FunctionStatement{
			Token: token.Token{SemanticContext: context},
			Name:  &ast.Identifier{Value: name},
		}
	}
	none := func(string) *ast.FunctionStatement { return nil }
	internal := bitsRealizationPrefix + modules.Escape("count_ones_u32")
	source := stdlib.Packages["bits"]
	start := strings.Index(source, "count_ones_u32: (x: u32): u32 {")
	if start < 0 {
		t.Fatal("bits.oak has no count_ones_u32")
	}
	end := start + strings.Index(source[start:], "\n}\n") + 2
	// The right context, name, and token range, but not the tree parsed
	// from that text: the printed tree differs, so the fingerprint does.
	forged := function(internal, bitsRealizationContext)
	forged.Name.Token = token.Token{ByteStart: start, ByteEnd: start + len("count_ones_u32")}
	forged.EndToken = token.Token{ByteStart: end - 1, ByteEnd: end}
	if text, ok := stdlibDeclarationText(source, forged, "count_ones_u32"); !ok || !strings.HasPrefix(text, "count_ones_u32: (x: u32): u32 { pairs: u32 =") {
		t.Fatalf("the forged range does not cover the declaration: %q", text)
	}
	shifted := function(internal, bitsRealizationContext)
	shifted.Name.Token = token.Token{ByteStart: start + 1, ByteEnd: start + len("count_ones_u32")}
	shifted.EndToken = token.Token{ByteStart: end - 1, ByteEnd: end}
	method := function(internal, bitsRealizationContext)
	method.Receiver = &ast.FunctionParameter{}
	for _, other := range []*ast.FunctionStatement{
		forged,
		shifted,
		method,
		function(internal, bitsRealizationContext),
		function(internal, "bits#/home/user/project/bits/bits.oak"),
		function(internal, "example.com/m/bits#<stdlib>/bits.oak"),
		function(internal, ""),
		function("count_ones_u32", bitsRealizationContext),
		function(bitsRealizationPrefix+"count_ones_u32", bitsRealizationContext),
		function(bitsRealizationPrefix+modules.Escape("rotate_left_u32"), bitsRealizationContext),
		nil,
	} {
		if _, ok := bitsRealizationFor(other, none); ok {
			t.Errorf("%+v is realized, but it is not the pinned body of a realized operation of the embedded bits package", other)
		}
	}
	// Every realized operation has a pin and every pin a realized operation.
	for name := range bitsRealizations {
		if len(bitsRealizationPins[name]) != 64 {
			t.Errorf("%s has no pinned fingerprint", name)
		}
	}
	for name := range bitsRealizationPins {
		if _, realized := bitsRealizations[name]; !realized {
			t.Errorf("%s is pinned but not realized", name)
		}
	}
}
