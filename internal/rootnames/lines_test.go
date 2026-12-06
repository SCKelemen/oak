package rootnames_test

import (
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/internal/ice"
	"github.com/SCKelemen/oak/internal/pkgargs"
	"github.com/SCKelemen/oak/internal/rootnames"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	oakparser "github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// This file stands alone beside lines.go: the two are what records the
// table of a protocol's lines on a tree that has no other file of the
// package.

const (
	// envLines set to "all" runs every line of the table of a
	// protocol's lines; without it the test runs every fifth and each
	// line the table records a move for.
	envLines = "OAK_PROTOCOL_LINES"
	// envLinesOut names a file that takes one line for each file of the
	// table: its label, and what the file is told and gives. With it set
	// the test records and holds nothing, so that the table can be
	// recorded on a compiler in which no declaration gives its name up.
	envLinesOut = "OAK_PROTOCOL_LINES_OUT"
	// linesTable is the recorded table: a label, what the file is told
	// and gives where no declaration of the root gives its name up, and
	// for a line that is told another thing since one does, what it is
	// told now and the move it is one of.
	linesTable = "testdata/protocol-lines.tsv"
)

// lineMoves are the moves of the table, each with the number of its
// lines. A line of the table is held to what one file was told and gave
// before the root gave a name up, and these are the two ways a file is
// told another thing since:
//
//   - a builtin type's name written alone where a type stands is the
//     builtin type beside a generic type of the root under the name,
//     where the name alone was refused as an application without its
//     arguments (docs/spec/83-modules.md section 3.4);
//   - the second argument of a two-argument quantifier form is the label
//     of a field beside a function of the root under the name of a
//     builtin that is called, where it took the function's internal
//     spelling and the form asked for a field the record does not have.
var lineMoves = map[string]int{
	"the-builtin-type-beside-a-generic-type": 40,
	"a-label-beside-a-function":              5,
}

// recordedLine is one line of the recorded table.
type recordedLine struct{ before, now, move string }

func recordedLines(t *testing.T) map[string]recordedLine {
	t.Helper()
	text, err := os.ReadFile(linesTable)
	if err != nil {
		t.Fatal(err)
	}
	recorded := map[string]recordedLine{}
	for n, line := range strings.Split(strings.TrimRight(string(text), "\n"), "\n") {
		fields := strings.Split(line, "\t")
		if len(fields) != 2 && len(fields) != 4 {
			t.Fatalf("%s:%d: %d fields, want a label and what it was told, or those two with what it is told now and its move", linesTable, n+1, len(fields))
		}
		entry := recordedLine{before: fields[1]}
		if len(fields) == 4 {
			entry.now, entry.move = fields[2], fields[3]
		}
		recorded[fields[0]] = entry
	}
	return recorded
}

// lineOutcome is what one file is told and gives: "ok, " and the value
// of main in the interpreter, or "refused: " and the first error, with
// the file named as the command names a file it is given alone.
func lineOutcome(dir string, n int, source string) (out string) {
	outer := ice.Current()
	defer func() {
		if value := recover(); value != nil {
			out = "internal: " + strings.Join(strings.Fields(fmt.Sprint(value)), " ")
			ice.Resume(outer)
		}
	}()
	home := filepath.Join(dir, strconv.Itoa(n))
	path := filepath.Join(home, "line.oak")
	if err := os.MkdirAll(home, 0o755); err != nil {
		return "internal: " + err.Error()
	}
	if err := os.WriteFile(path, []byte(source), 0o644); err != nil {
		return "internal: " + err.Error()
	}
	comp, err := pkgargs.Compilation(path)
	if err != nil {
		return "internal: " + err.Error()
	}
	model, err := comp.WithCodegenChecks().SemanticModel().Get()
	if err != nil {
		for _, line := range strings.Split(err.Error(), "\n") {
			if line = strings.TrimSpace(line); strings.HasPrefix(line, "error[") {
				return "refused: " + strings.ReplaceAll(line, home+string(filepath.Separator), "")
			}
		}
		return "refused: " + strings.Join(strings.Fields(strings.ReplaceAll(err.Error(), home+string(filepath.Separator), "")), " ")
	}
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	if e, isErr := evaluator.Eval(model.Tree.Root, env).(*object.Error); isErr {
		return "ok, stopped: " + e.Message
	}
	switch value := evaluator.Eval(oakparser.New(layout.New(scanner.New("main()"))).ParseProgram(), env).(type) {
	case *object.Error:
		return "ok, stopped: " + value.Message
	case *object.Integer:
		return "ok, " + fmt.Sprint(value.Value)
	default:
		return "ok, a value that is no integer"
	}
}

// A protocol's line reads what one file reads. Each file of the table
// (rootnames.ProtocolLines) writes a form that the lowering of a protocol
// reads by its spelling, beside a declaration of the root under that
// spelling, and is held to the recorded table: what the same file was
// told and gave on a compiler in which no declaration gives its name up.
// Beside a value `any` of the root the guard `any(data.acks)` was a call
// of the value; the label of a field, the binder of a predicate form, the
// type of its element and a width conversion beside a refinement of the
// root took the declaration's internal spelling the same way, and 92 of
// the first 404 files of this table were told another thing than one
// file, 71 of them refused where one file gives 42.
func TestAProtocolsLineReadsWhatOneFileReads(t *testing.T) {
	lines := rootnames.ProtocolLines()
	dir := t.TempDir()
	if out := os.Getenv(envLinesOut); out != "" {
		var record strings.Builder
		for n, line := range lines {
			record.WriteString(line.Label() + "\t" + lineOutcome(dir, n, line.Source) + "\n")
		}
		if err := os.WriteFile(out, []byte(record.String()), 0o644); err != nil {
			t.Fatal(err)
		}
		t.Logf("%d lines recorded in %s", len(lines), out)
		return
	}
	recorded := recordedLines(t)
	if len(recorded) != len(lines) {
		t.Errorf("the recorded table has %d lines and the table %d", len(recorded), len(lines))
	}
	whole := os.Getenv(envLines) == "all"
	moves := map[string]int{}
	for _, entry := range recorded {
		if entry.move != "" {
			moves[entry.move]++
		}
	}
	var names []string
	for move := range lineMoves {
		names = append(names, move)
	}
	for move := range moves {
		if _, known := lineMoves[move]; !known {
			names = append(names, move)
		}
	}
	sort.Strings(names)
	for _, move := range names {
		if moves[move] != lineMoves[move] {
			t.Errorf("the recorded table has %d lines of the move %q, want %d", moves[move], move, lineMoves[move])
		}
	}
	ran, held := 0, 0
	for n, line := range lines {
		want, known := recorded[line.Label()]
		if !known {
			t.Errorf("%s: no line of the recorded table", line.Label())
			continue
		}
		if !whole && n%5 != 0 && want.move == "" {
			continue
		}
		ran++
		expected := want.before
		if want.move != "" {
			expected = want.now
		}
		if got := lineOutcome(dir, n, line.Source); got != expected {
			t.Errorf("%s\n   is told: %s\n   one file: %s\n%s", line.Label(), got, expected, line.Source)
			continue
		}
		held++
	}
	t.Logf("%d of the table's %d lines ran, %d held to the recorded table", ran, len(lines), held)
}
