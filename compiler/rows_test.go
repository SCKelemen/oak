package compiler

import (
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/internal/scaling"
	"github.com/SCKelemen/oak/internal/stats"
)

// What a row costs (docs/spec/115-tooling.md section 3.3; road map D47).
// TestCountersGrowLinearlyWithAProgram grows a program by its functions.
// The rows of internal/scaling grow one function by what stands in a row
// in the source: guard clauses, the operands of a line of `&&`, the calls
// of `x.f().f()`, the arms of a match. Each of them is a tree as deep as
// the row is long when the parser is done with it (docs/spec/10-syntax.md
// section 15), and each cost the front end the square of the row or worse:
// `oak vet` passed 4 GB on 1,200 guard clauses that return in their second
// branch and a minute on 3,200 operands of `&&`. No test saw it, because
// no test counts.
//
// The test checks each row at three lengths, as `oak vet` checks it, with
// the checks of the code generator and no code generated, and compares
// what the process counted. What the first length costs is taken off the
// other two, so that what is compared is what the row costs and not what
// every compile does: the 600 terms on top of it may cost at most four and
// a half times what the 150 on top of it do. A pass that reads the row
// once for each of its terms costs sixteen times as much.

// frontEndCounts checks a program as `oak vet` does and returns what the
// process counted for it.
func frontEndCounts(t *testing.T, source string) stats.Counts {
	t.Helper()
	before := stats.Snapshot()
	if _, err := New().WithSource("main.oak", source).WithCodegenChecks().SemanticModel().Get(); err != nil {
		t.Fatalf("the program is rejected: %v", err)
	}
	return stats.Snapshot().Since(before)
}

func TestCountersGrowLinearlyWithARow(t *testing.T) {
	const floor, small, large = 50, 200, 650
	for _, row := range scaling.Rows {
		t.Run(row, func(t *testing.T) {
			base := frontEndCounts(t, scaling.Row(row, floor))
			few := frontEndCounts(t, scaling.Row(row, small))
			many := frontEndCounts(t, scaling.Row(row, large))
			var table strings.Builder
			for i, count := range few {
				// The runtime's two counts are not exact from run to run
				// (a table grows when its seed says so): a difference
				// that is nothing is not one that fell.
				least, grown := int64(count.Value)-int64(base[i].Value), int64(many[i].Value)-int64(base[i].Value)
				ratio := "-"
				if least > 0 {
					ratio = fmt.Sprintf("%.2f", float64(grown)/float64(least))
				}
				fmt.Fprintf(&table, "\n  %-24s %12d %12d %12d  %s", count.Name, base[i].Value, count.Value, many[i].Value, ratio)
				switch {
				case least <= 0 && grown > 0 && count.Name != stats.AllocBytes && count.Name != stats.Mallocs:
					t.Errorf("%s: nothing for the %d terms after the first %d and %d for the %d after them", count.Name, small-floor, floor, grown, large-floor)
				case least > 0 && 10*grown > 45*least:
					t.Errorf("%s: %d for the %d terms after the first %d and %d for the %d after them: more than 4.5 times as much for four times the row",
						count.Name, least, small-floor, floor, grown, large-floor)
				}
			}
			t.Logf("%-26s %12d %12d %12d  ratio%s", "terms", floor, small, large, table.String())
		})
	}
}
