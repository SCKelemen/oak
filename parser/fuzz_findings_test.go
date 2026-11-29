package parser

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/token"
)

// TestFuzzFindingsReportParseErrors pins inputs FuzzParse found (their corpus
// entries are in testdata/fuzz/FuzzParse): each is rejected with a positioned
// diagnostic, with and without layout, instead of a diagnostic at no position,
// a panic, or a silently accepted tree with a missing child.
func TestFuzzFindingsReportParseErrors(t *testing.T) {
	cases := []struct {
		name, input, message string
		line, column         int
	}{
		// The layout normalizer answered past its end with a positionless EOF.
		{"missing token at the end", "(", "expected next token to be ')'", 1, 2},
		// The array-type parser asserted a malformed length was a literal.
		{"malformed array length", "A:[0B", `could not parse "0B" as integer`, 1, 4},
		// A delimiter ended the optional condition, leaving it nil.
		{"loop without a condition", "f: (): () {\n  while ) {\n  }\n}", "expected a loop condition after 'while'", 2, 9},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			for _, normalize := range []bool{false, true} {
				var src token.Source = scanner.New(tc.input)
				if normalize {
					src = layout.New(src)
				}
				p := New(src)
				p.ParseProgram()
				found := false
				for _, d := range p.Diagnostics() {
					if strings.Contains(d.Message, tc.message) && d.Range.Start.Line+1 == tc.line && d.Range.Start.Character+1 == tc.column {
						found = true
					}
				}
				if !found {
					t.Errorf("layout=%v: want %q at %d:%d, got %+v", normalize, tc.message, tc.line, tc.column, p.Diagnostics())
				}
			}
		})
	}
}
