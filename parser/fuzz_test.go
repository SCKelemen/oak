package parser

import (
	"strings"
	"testing"
	"time"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/internal/fuzzseed"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/token"
)

// FuzzParse drives the parser over arbitrary input, through the layout
// normalizer as compilation does and over the raw token stream as tools
// that skip layout do. Parsing must finish without panicking and return a
// program; rejected input must say so with diagnostics placed inside the
// source; an accepted program must print (String is a debugging rendering,
// not concrete syntax, so the printed form is not re-parsed).
func FuzzParse(f *testing.F) {
	for _, src := range fuzzseed.Sources(f, fuzzseed.MaxSeedBytes) {
		f.Add(src)
	}
	f.Fuzz(func(t *testing.T, src string) {
		lines := strings.Count(src, "\n")
		for _, normalize := range []bool{true, false} {
			var (
				parsed      bool
				diagnostics []*diagnostic.Diagnostic
				errors      []string
			)
			fuzzseed.Within(t, 10*time.Second, func() {
				var tokens token.Source = scanner.New(src)
				if normalize {
					tokens = layout.New(tokens)
				}
				p := New(tokens)
				root := p.ParseProgram()
				parsed = root != nil
				diagnostics = p.Diagnostics()
				errors = p.Errors()
				if parsed && len(errors) == 0 {
					_ = root.String()
				}
			})
			if !parsed {
				t.Fatalf("layout=%v: ParseProgram returned no program", normalize)
			}
			for _, d := range diagnostics {
				start, end := d.Range.Start, d.Range.End
				if start.Line < 0 || start.Character < 0 || start.Line > lines ||
					end.Line < start.Line || (end.Line == start.Line && end.Character < start.Character) {
					t.Fatalf("layout=%v: diagnostic %q has range %d:%d-%d:%d outside a %d-line source",
						normalize, d.Message, start.Line, start.Character, end.Line, end.Character, lines+1)
				}
			}
		}
	})
}
