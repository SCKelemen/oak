package diagnostic

import (
	"regexp"
	"testing"

	"github.com/SCKelemen/oak/lsp"
)

// Every diagnostic has a code, whatever source it is built with. The
// sources of the assembler stitcher, the native backend and the derived
// codecs belonged to no family, so what they reported without a code
// printed `OAK-0000`, which is not one. They are stages of the build
// pipeline and take its fallback; a source no family claims takes the
// internal one. A code is `OAK-`, the family letter and four digits
// (docs/spec/15-diagnostics.md section 2.1).
func TestFallbackOfEverySourceIsACode(t *testing.T) {
	aCode := regexp.MustCompile(`^OAK-[A-Z][0-9]{4}$`)
	for source, want := range map[string]Code{
		"parser":                    CodeParserGeneric,
		"typechecker":               CodeTypeGeneric,
		"borrowchecker":             CodeBorrowGeneric,
		"compiler":                  CodeCompilerGeneric,
		"asm":                       CodeCompilerGeneric,
		"native":                    CodeCompilerGeneric,
		"codec":                     CodeCompilerGeneric,
		"internal":                  CodeInternalGeneric,
		"a source no family claims": CodeInternalGeneric,
		"":                          CodeInternalGeneric,
	} {
		for name, build := range map[string]func(lsp.Range, string, string) *Diagnostic{
			"NewDiagnostic": NewDiagnostic, "NewWarning": NewWarning, "NewInformation": NewInformation, "NewHint": NewHint,
		} {
			d := build(lsp.Range{}, source, "message")
			if d.Code != string(want) || !aCode.MatchString(d.Code) {
				t.Errorf("%s with the source %q: code %q, want %s", name, source, d.Code, want)
			}
		}
	}
	for _, source := range []string{"asm", "native", "codec"} {
		if category := NewDiagnostic(lsp.Range{}, source, "message").Category; category != CategoryCompiler {
			t.Errorf("the source %q is of category %q, want %q", source, category, CategoryCompiler)
		}
	}
}
