package parser

import (
	"runtime"
	"testing"

	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/token"
)

// The front end's work is linear in its input (road map A14, review
// `syntax-frontend` F8). The review measured seconds: 80 KB of `fn(` took
// the layout pass six of them and the parser fifteen, and each doubling of
// the input took four times as long. Seconds mean little on a machine that
// is busy, so the test counts instead: the tokens the scanner makes, the
// tokens the parser takes from its source, read and looked at, and the
// bytes the parser allocates. Each count for an input twice as long is
// held under two and a half times the count for the input. The layout
// pass counts its own steps (layout/scaling_test.go); what it allocates is
// its copy of the token stream, whose growth is the allocator's and not
// the pass's.

// hostileInputs are the generators the review timed, by the names of its
// probes, and the open form of each nesting.
var hostileInputs = []struct {
	name  string
	build func(n int) string
	// scansAhead marks the two inputs whose work under the limits is not
	// linear in the parser alone: a `?` looks ahead for its branches as far
	// as the file goes (positionalArmsAhead), once for each conditional the
	// parser tries. The limit on errors bounds how often.
	scansAhead bool
}{
	{"fn_nested", func(n int) string { return "x := " + repeat("fn(", n) + repeat(")", n) + "\n" }, false},
	{"fn_open", func(n int) string { return "x := " + repeat("fn(", n) + "\n" }, false},
	{"colon_paren", func(n int) string { return repeat("a: (", n) + "\n" }, false},
	{"struct_open", func(n int) string { return "x: " + repeat("struct { a: ", n) + "\n" }, false},
	{"amp_chain", func(n int) string { return inMain("  x := " + repeat("&", n) + "y") }, false},
	{"garbage_close", func(n int) string { return repeat(")", n) }, false},
	{"slash_star", func(n int) string { return repeat("/*", n) }, false},
	{"string_join", func(n int) string { return inMain("  x: string = \"a\"" + repeat(" + \"a\"", n)) }, false},
	{"cond_chain", func(n int) string { return inMain("  x := " + repeat("a ? ", n) + "1") }, true},
	{"qmark_line", func(n int) string { return inMain("  " + repeat("a ? ", n)) }, true},
}

// frontEndWork is what reading one source costs, in units that do not
// depend on the machine or on what else it is doing.
type frontEndWork struct {
	scanned   int    // tokens the scanner made
	taken     int    // tokens the parser took from its source, read and looked at
	allocated uint64 // bytes the parser allocated
}

// countingTokens counts the tokens a source makes.
type countingTokens struct {
	token.Source
	made int
}

func (c *countingTokens) NextToken() token.Token {
	c.made++
	return c.Source.NextToken()
}

// readSource scans, normalizes and parses input and returns what that cost.
// With lifted set the parser's limits are out of the way, so the count
// is the work of the algorithms under them.
func readSource(input string, lifted bool) frontEndWork {
	scanned := &countingTokens{Source: scanner.New(input)}
	taken := &countingSource{LookaheadSource: layout.New(scanned)}
	var before, after runtime.MemStats
	runtime.ReadMemStats(&before)
	p := New(taken)
	if lifted {
		p.maxDepth, p.maxErrors, p.maxRun = 1<<30, 1<<30, 1<<30
	}
	p.ParseProgram()
	runtime.ReadMemStats(&after)
	return frontEndWork{scanned: scanned.made, taken: taken.taken, allocated: after.TotalAlloc - before.TotalAlloc}
}

func TestFrontEndWorkIsLinear(t *testing.T) {
	const (
		units = 5000
		bound = 2.5
	)
	for _, input := range hostileInputs {
		for _, lifted := range []bool{false, true} {
			name := input.name
			if lifted {
				name += "/without the limits"
			}
			t.Run(name, func(t *testing.T) {
				if lifted && input.scansAhead {
					t.Skip("each of its conditionals looks ahead to the end of the file: the limit on errors is what bounds it")
				}
				once, twice := readSource(input.build(units), lifted), readSource(input.build(2*units), lifted)
				for _, count := range []struct {
					what        string
					once, twice float64
				}{
					{"tokens scanned", float64(once.scanned), float64(twice.scanned)},
					{"tokens the parser took", float64(once.taken), float64(twice.taken)},
					{"bytes allocated", float64(once.allocated), float64(twice.allocated)},
				} {
					if count.once == 0 || count.twice > bound*count.once {
						t.Errorf("%s: %.0f for %d units and %.0f for %d, %.2f times as many (the bound is %.1f)",
							count.what, count.once, units, count.twice, 2*units, count.twice/count.once, bound)
					}
				}
			})
		}
	}
}
