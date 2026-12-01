package main

import (
	"fmt"
	"strings"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/prove"
)

// A shell verdict occupies one line. Keep the surrounding witness and
// diagnostic lines so checking can replace individual rows in place.
type selfShellOutput struct {
	lines     []string
	results   []prove.Result
	positions []int
	summary   int
	skipped   bool
}

func parseSelfOutput(text string) (selfShellOutput, error) {
	output := selfShellOutput{lines: strings.Split(text, "\n")}
	for i, line := range output.lines {
		if row, ok := selfShellRow(line); ok {
			// skipped_rows runs before the shell's proof table. A skipped
			// declaration has no projection and is outside its summary.
			if row.Status == prove.Open && strings.HasPrefix(row.Detail, "outside the Oak parser's subset (reason ") {
				output.skipped = true
				continue
			}
			output.results = append(output.results, row)
			output.positions = append(output.positions, i)
		} else if summary, ok := strings.CutPrefix(line, "oak prove: "); ok {
			if summary == prove.Summary(output.results) || (len(output.results) == 0 && summary == "no theorems") {
				output.summary = i
				return output, nil
			}
		}
	}
	return selfShellOutput{}, fmt.Errorf("incomplete shell row summary")
}

// Only a newly proved row can clear the shell's exit 1. The public Lean
// gate also checks axiom reports, source totality and NaN observations.
func (s selfShellOutput) checkWithLean(model *compiler.SemanticModel, binary, path, projection string, refuted map[string]bool) (string, bool, error) {
	checked, err := prove.CheckProgramWithLean(model, binary, path, projection, s.results)
	if err != nil {
		return "", false, err
	}
	promoted, settled := false, !s.skipped
	for i, r := range checked {
		// In the NaN cases a shell open and an independent refutation
		// can agree. Preserve the falsifier when checking the projection.
		if r.Status == prove.Proved && refuted[r.Name] {
			r = s.results[i]
			checked[i] = r
		}
		if r.Detail != s.results[i].Detail || r.Status != s.results[i].Status {
			s.lines[s.positions[i]] = fmt.Sprintf("%-10s%s: %s", r.Status, r.Name, r.Detail)
		}
		if r.Status == prove.Proved && s.results[i].Status == prove.Open {
			promoted = true
		}
		if !s.results[i].Advisory && r.Status != prove.Decided && r.Status != prove.Proved {
			settled = false
		}
	}
	if promoted {
		s.lines[s.summary] = "oak prove: " + prove.Summary(checked)
	}
	return strings.Join(s.lines, "\n"), settled && promoted, nil
}

// print_rows in prove/solver/explore.oak writes a ten-byte status column.
// Guard-exclusivity advisories have a second ": " after their group name.
func selfShellRow(line string) (prove.Result, bool) {
	if len(line) < 10 {
		return prove.Result{}, false
	}
	var status prove.Status
	switch line[:10] {
	case "decided   ":
		status = prove.Decided
	case "refuted   ":
		status = prove.Refuted
	case "open      ":
		status = prove.Open
	default:
		return prove.Result{}, false
	}
	name, detail, found := strings.Cut(line[10:], ": ")
	if !found || name == "" {
		return prove.Result{}, false
	}
	advisory := strings.HasPrefix(detail, "guards of ")
	if advisory {
		group, rest, found := strings.Cut(detail, ": ")
		if !found {
			return prove.Result{}, false
		}
		name += ": " + group
		detail = rest
	}
	return prove.Result{Name: name, Status: status, Detail: detail, Advisory: advisory}, true
}
