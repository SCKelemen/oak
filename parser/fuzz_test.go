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
// source; the tree must print, rejected or not (String is a debugging
// rendering, not concrete syntax, so the printed form is not re-parsed);
// and the tree of an accepted program must be whole, with no nil in a list
// of nodes and no node without a child its grammar requires
// (docs/spec/15-diagnostics.md section 10, missingChildren). Whatever the
// input, the parser reports no more errors than its limit and returns a
// tree no deeper than its bound (docs/spec/10-syntax.md section 15).
func FuzzParse(f *testing.F) {
	for _, src := range fuzzseed.Sources(f, fuzzseed.MaxSeedBytes) {
		f.Add(src)
	}
	// The malformed sources the parser used to drop, and their neighbors.
	for _, tc := range malformedInputs {
		f.Add(tc.input)
	}
	for _, tc := range wellFormedNeighbors {
		f.Add(tc.input)
	}
	// Each way a source nests, a little past the limit, and each list the
	// lowering of early returns makes a chain of.
	for _, nesting := range nestings {
		f.Add(nesting.build(MaxNestingDepth + 8))
	}
	for _, chain := range returnChains {
		f.Add(chain.build(MaxNestingDepth + 8))
	}
	f.Fuzz(func(t *testing.T, src string) {
		lines := strings.Count(src, "\n")
		for _, normalize := range []bool{true, false} {
			var (
				parsed      bool
				diagnostics []*diagnostic.Diagnostic
				errors      []string
				printed     error
				missing     []string
				tooDeep     bool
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
				if parsed {
					height, over := treeHeight(root, loweredTreeBound)
					if tooDeep = over; tooDeep {
						return // not a tree to print: its depth is the finding
					}
					// String() takes the square of a tree's depth, and a
					// long chain of early returns is a deep tree within
					// the bound: the tree is printed where that is short
					// work.
					if height <= 4*treeBound {
						printed = treePrints(root)
					}
					if len(errors) == 0 {
						missing = missingChildren(root)
					}
				}
			})
			if !parsed {
				t.Fatalf("layout=%v: ParseProgram returned no program", normalize)
			}
			if tooDeep {
				t.Fatalf("layout=%v: the tree is deeper than %d nodes", normalize, loweredTreeBound)
			}
			if len(errors) > MaxSyntaxErrors {
				t.Fatalf("layout=%v: %d errors, more than the limit of %d", normalize, len(errors), MaxSyntaxErrors)
			}
			if printed != nil {
				t.Fatalf("layout=%v: String() on the tree panics: %v", normalize, printed)
			}
			if len(missing) != 0 {
				t.Fatalf("layout=%v: no diagnostic, yet the tree is incomplete: %s", normalize, strings.Join(missing, "; "))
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
