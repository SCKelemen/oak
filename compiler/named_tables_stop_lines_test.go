package compiler

import (
	"path/filepath"
	"regexp"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/internal/builtinnamed"
)

// The three tables of library request D70 compare the unit of a row with
// the unit of its reading line for line, but for the one stop line the two
// cannot share (withoutTheRowsStopLine). The test holds that nothing else
// is left out, by units changed by hand: each change of a unit of a row
// that the tables hold as its reading must be seen as a difference by the
// table's own comparison.
//
// Two rows of each table are taken where the table has them. In a field's
// row both units hold a block of stop lines, the reading's with the one
// line more. In a result's row the named unit writes no name of the
// program as the program spelled it and has no block, and the reading's
// block holds the one line alone.

// nameStopsBlock is the block of stop lines of a unit with the empty line
// that ends it.
var nameStopsBlock = regexp.MustCompile(`(?s)/\* names of the program \(docs/spec/90-backend\.md.*?\n#endif\n\n`)

// unitMutants are the changes. Each takes a unit and reports whether it
// applies: all but the first need a block.
var unitMutants = []struct {
	name   string
	change func(unit string) (string, bool)
}{
	{"a line added after the block", func(unit string) (string, bool) {
		at := nameStopsBlock.FindStringIndex(unit)
		if at == nil {
			return unit, false
		}
		return unit[:at[1]] + "static int zq_added_by_hand;\n" + unit[at[1]:], true
	}},
	{"a line added at the unit's end", func(unit string) (string, bool) {
		return unit + "static int zq_added_by_hand;\n", true
	}},
	{"a stop line more", func(unit string) (string, bool) {
		at := nameStopsBlock.FindStringIndex(unit)
		if at == nil {
			return unit, false
		}
		end := at[1] - len("#endif\n\n")
		return unit[:end] + "OAK_NAME_IS_FREE(zq_added_by_hand);\n" + unit[end:], true
	}},
	{"no block", func(unit string) (string, bool) {
		at := nameStopsBlock.FindStringIndex(unit)
		if at == nil {
			return unit, false
		}
		return unit[:at[0]] + unit[at[1]:], true
	}},
	{"the block twice", func(unit string) (string, bool) {
		at := nameStopsBlock.FindStringIndex(unit)
		if at == nil {
			return unit, false
		}
		return unit[:at[1]] + unit[at[0]:at[1]] + unit[at[1]:], true
	}},
	{"the block's end moved past a line of the program", func(unit string) (string, bool) {
		at := nameStopsBlock.FindStringIndex(unit)
		if at == nil {
			return unit, false
		}
		// The first line of the program after the block comes to stand
		// inside it. The comments that name a place of the source, which
		// the tables do not compare, are passed over with it.
		rest := unit[at[1]:]
		moved := 0
		for moved < len(rest) {
			end := strings.Index(rest[moved:], "\n")
			if end < 0 {
				return unit, false
			}
			line := strings.TrimSpace(rest[moved : moved+end])
			moved += end + 1
			if line != "" && !strings.HasPrefix(line, "//") {
				break
			}
		}
		block := unit[at[0] : at[1]-len("#endif\n\n")]
		return unit[:at[0]] + block + rest[:moved] + "#endif\n\n" + rest[moved:], true
	}},
}

// holdsEveryOtherLine applies each change to each unit of a row and
// requires the table's comparison to see it. own is the name of the row's
// declaration in the reading. One change is what the tables leave out and
// is not made: taking the block from a unit in which it holds the row's
// own line alone.
func holdsEveryOtherLine(t *testing.T, row, own, named, other string, compare func(named, other string) string) (seen int) {
	t.Helper()
	if got := compare(named, other); got != "same" {
		t.Fatalf("%s: the row is not emitted as its reading before any change: %s", row, got)
	}
	onlyTheRows := func(unit string) bool {
		block := nameStopsBlock.FindString(unit)
		return strings.Count(block, "\nOAK_NAME_IS_FREE(") == 1 && strings.Contains(block, "\nOAK_NAME_IS_FREE("+own+");\n")
	}
	for _, mutant := range unitMutants {
		for side, unit := range map[string]string{"the row's unit": named, "the reading's unit": other} {
			changed, applies := mutant.change(unit)
			if !applies || (mutant.name == "no block" && onlyTheRows(unit)) {
				continue
			}
			if changed == unit {
				t.Fatalf("%s: %s changes nothing of %s", row, mutant.name, side)
			}
			got := compare(changed, other)
			if side == "the reading's unit" {
				got = compare(named, changed)
			}
			if !strings.HasPrefix(got, "differs") {
				t.Errorf("%s: %s in %s is not seen: the comparison says %q", row, mutant.name, side, got)
			}
			seen++
		}
	}
	return seen
}

func TestTheNamedTablesLeaveOutOneStopLineAndNothingElse(t *testing.T) {
	seen := 0
	blocks := func(unit string) int { return len(nameStopsBlock.FindAllStringIndex(unit, -1)) }

	// The first table: a type under a builtin's name in a file.
	rows := map[string]builtinnamed.Row{}
	for _, row := range builtinnamed.Rows() {
		rows[row.Name] = row
	}
	for name, wantBlocks := range map[string][2]int{"alias.Bool.field.as-builtin": {1, 1}, "alias.Bool.result.as-builtin": {0, 1}} {
		row, listed := rows[name]
		if !listed {
			t.Fatalf("the first table has no row %s", name)
		}
		_, named := builtinNamedProgram(row.Named)
		_, reading := builtinNamedProgram(row.Reading)
		if got := [2]int{blocks(named), blocks(reading)}; got != wantBlocks {
			t.Fatalf("%s: the row's unit and its reading's hold %v blocks of stop lines, want %v", name, got, wantBlocks)
		}
		seen += holdsEveryOtherLine(t, name, builtinnamed.Own(row.Spelling), named, reading, func(named, other string) string {
			return builtinNamedCompare(named, other, builtinnamed.Own(row.Spelling), row)
		})
	}

	// The second: the same in a module, against the row's twin.
	modules := map[string]builtinnamed.ModuleRow{}
	for _, row := range builtinnamed.ModuleRows() {
		modules[row.Name] = row
	}
	dir := t.TempDir()
	for name, wantBlocks := range map[string][2]int{"single-file.alias.u8.field.as-builtin": {1, 1}, "single-file.alias.u8.result.as-builtin": {0, 1}} {
		row, listed := modules[name]
		if !listed {
			t.Fatalf("the second table has no row %s", name)
		}
		namedDir, twinDir := filepath.Join(dir, name+".named"), filepath.Join(dir, name+".twin")
		if err := moduleNamedWrite(namedDir, row.Named); err != nil {
			t.Fatal(err)
		}
		if err := moduleNamedWrite(twinDir, row.Twin); err != nil {
			t.Fatal(err)
		}
		_, named := moduleNamedProgram(namedDir)
		_, twin := moduleNamedProgram(twinDir)
		if got := [2]int{blocks(named), blocks(twin)}; got != wantBlocks {
			t.Fatalf("%s: the row's unit and its twin's hold %v blocks of stop lines, want %v", name, got, wantBlocks)
		}
		seen += holdsEveryOtherLine(t, name, builtinnamed.Own(row.Spelling), named, twin, func(named, other string) string {
			return moduleNamedCompare(named, other, builtinnamed.Own(row.Spelling), row)
		})
	}

	// The third: under a derive.
	derives := map[string]builtinnamed.DeriveRow{}
	for _, row := range builtinnamed.DeriveRows() {
		derives[row.Name] = row
	}
	const derived = "alias-over-u8.Bool.equal.member"
	row, listed := derives[derived]
	if !listed {
		t.Fatalf("the third table has no row %s", derived)
	}
	_, named := builtinNamedProgram(row.Named)
	_, reading := builtinNamedProgram(row.Reading)
	if got := [2]int{blocks(named), blocks(reading)}; got != [2]int{1, 1} {
		t.Fatalf("%s: the row's unit and its reading's hold %v blocks of stop lines, want one each", derived, got)
	}
	seen += holdsEveryOtherLine(t, derived, builtinnamed.Own(row.Spelling), named, reading, func(named, other string) string {
		return deriveNamedCompare(named, other, builtinnamed.Own(row.Spelling), row)
	})

	// Five rows, six changes, two units. A result's row has no block in
	// the unit of the row, where only a line added at the end applies, and
	// its reading's block holds the row's line alone, so it is not taken
	// away.
	if want := 3*12 + 2*(1+5); seen != want {
		t.Errorf("%d changed units were compared, want %d", seen, want)
	}
}
