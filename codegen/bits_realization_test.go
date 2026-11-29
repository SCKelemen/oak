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

// A realization is keyed to the embedded library source: the same names in
// a user package, or the library source under another path, keep their Oak
// bodies.
func TestBitsRealizationIsKeyedToTheEmbeddedPackage(t *testing.T) {
	function := func(name, context string) *ast.FunctionStatement {
		return &ast.FunctionStatement{
			Token: token.Token{SemanticContext: context},
			Name:  &ast.Identifier{Value: name},
		}
	}
	internal := bitsRealizationPrefix + modules.Escape("count_ones_u32")
	if _, ok := bitsRealizationFor(function(internal, bitsRealizationContext)); !ok {
		t.Fatalf("%s of the embedded package has no realization", internal)
	}
	for _, other := range []*ast.FunctionStatement{
		function(internal, "bits#/home/user/project/bits/bits.oak"),
		function(internal, "example.com/m/bits#<stdlib>/bits.oak"),
		function(internal, ""),
		function("count_ones_u32", bitsRealizationContext),
		function(bitsRealizationPrefix+"count_ones_u32", bitsRealizationContext),
		function(bitsRealizationPrefix+modules.Escape("rotate_left_u32"), bitsRealizationContext),
		nil,
	} {
		if _, ok := bitsRealizationFor(other); ok {
			t.Errorf("%+v is realized, but it is not a realized operation of the embedded bits package", other)
		}
	}
	method := function(internal, bitsRealizationContext)
	method.Receiver = &ast.FunctionParameter{}
	if _, ok := bitsRealizationFor(method); ok {
		t.Error("a method is realized")
	}
}
