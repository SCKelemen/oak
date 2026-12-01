package compiler

import (
	"bufio"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strconv"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/internal/scaling"
	"github.com/SCKelemen/oak/internal/stats"
	"github.com/SCKelemen/oak/stdlib"
)

// The gate on what a compile costs (docs/spec/115-tooling.md section 3.3).
// The compiler counts its work in units that depend on the program and not
// on the machine (internal/stats), and the tests below hold three things
// about the counts, with no clock:
//
//   - how each grows with a program (TestCountersGrowLinearlyWithAProgram);
//   - what each is, for a token of source, on three fixed inputs
//     (TestCounterBaseline, testdata/counters/baseline.txt);
//   - the budgets that are absolute (TestCounterBudgets).
//
// A test that reads the counters must not run in parallel with another
// compilation: the counters are the process's.

// countsOf compiles a program to C and returns what the process counted
// for it.
func countsOf(t *testing.T, comp Compilation) stats.Counts {
	t.Helper()
	before := stats.Snapshot()
	if _, err := comp.EmitC().Get(); err != nil {
		t.Fatalf("the program is rejected: %v", err)
	}
	return stats.Snapshot().Since(before)
}

// TestCountersGrowLinearlyWithAProgram compiles each of the six shapes of
// internal/scaling with 500 functions and with 2,000, and requires of every
// count that four times the program costs at most 4.4 times as much. A
// count that fails is a pass that looks at the whole program once for each
// declaration: the two costs that entered the front end in November 2026
// were of that kind, and neither moved a test.
func TestCountersGrowLinearlyWithAProgram(t *testing.T) {
	const small, large = 500, 2000
	for _, shape := range scaling.Shapes {
		t.Run(shape, func(t *testing.T) {
			few := countsOf(t, New().WithSource("main.oak", scaling.Program(shape, small)))
			many := countsOf(t, New().WithSource("main.oak", scaling.Program(shape, large)))
			var table strings.Builder
			for i, count := range few {
				grown := many[i].Value
				ratio := "-"
				if count.Value != 0 {
					ratio = fmt.Sprintf("%.2f", float64(grown)/float64(count.Value))
				}
				fmt.Fprintf(&table, "\n  %-24s %12d %12d  %s", count.Name, count.Value, grown, ratio)
				switch {
				case count.Value == 0 && grown != 0:
					t.Errorf("%s: nothing for %d functions and %d for %d", count.Name, small, grown, large)
				case 10*grown > 44*count.Value:
					t.Errorf("%s: %d for %d functions and %d for %d: more than 4.4 times as much for four times the program",
						count.Name, count.Value, small, grown, large)
				}
			}
			t.Logf("%-26s %12d %12d  ratio%s", "functions", small, large, table.String())
		})
	}
}

// counterInput is one of the fixed inputs whose counts are held: a hello
// world, a program that imports one library package and calls it once, and
// the largest Oak package in the tree.
type counterInput struct {
	name string
	// files are the sources of a small program, written to a module of
	// its own; dir is a package of the tree instead.
	files map[string]string
	dir   string
}

func counterInputs() []counterInput {
	return []counterInput{
		{name: "hello", files: map[string]string{"main.oak": `package main
import("host")

main: (): i32 {
  host.host_write_all(host.host_stdout(), text_literal("hi\n"))
  0
}
`}},
		{name: "strings", files: map[string]string{"main.oak": `package main
import("strings")

main: (): i32 {
  src: []u8 = text_literal("Strasse 12345")
  strings.utf8_validate(src) ? 0 | 1
}
`}},
		{name: "solver", dir: filepath.Join("..", "prove", "solver")},
	}
}

// compilation is the input as the compiler is given it, and sources the
// texts of its own package.
func (in counterInput) compilation(t *testing.T) (comp Compilation, sources []string) {
	t.Helper()
	if in.dir == "" {
		files := map[string]string{"oak.mod": helloManifest}
		for name, text := range in.files {
			files[name] = text
			sources = append(sources, text)
		}
		return New().WithPackageDir(writeModule(t, files)), sources
	}
	paths, err := filepath.Glob(filepath.Join(in.dir, "*.oak"))
	if err != nil || len(paths) == 0 {
		t.Fatalf("no sources in %s: %v", in.dir, err)
	}
	for _, path := range paths {
		text, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		sources = append(sources, string(text))
	}
	return New().WithPackageDir(in.dir), sources
}

// The counts a baseline holds as they are, and the ones it holds for each
// thousand tokens of source. The inputs are sources of the tree and change
// daily, so a count of work is held as a rate: what a token costs. A rate
// did not move by more than 4 percent over three days in which the solver
// package grew by 12 percent.
var (
	countersHeldExactly = map[string]bool{"type-checks": true}
	countersNotHeld     = map[string]bool{
		// The size of the input, and what the budgets hold absolutely.
		"files": true, "tokens": true, "library-packages": true, "export-parses": true,
	}
)

// countersHeldFrom is the smallest count that is held as a rate: under it a
// count moves by whole percents when a declaration is added.
const countersHeldFrom = 1000

const counterBaselineFile = "testdata/counters/baseline.txt"

// counterBaseline is the baseline file: the margins it states, and a value
// for each input and counter it holds.
type counterBaseline struct {
	margin  map[string]float64 // percent, by counter; "" is every other counter
	values  map[string]float64 // "input counter"
	written []string           // the keys in file order
}

func readCounterBaseline(t *testing.T) counterBaseline {
	t.Helper()
	baseline := counterBaseline{margin: map[string]float64{}, values: map[string]float64{}}
	file, err := os.Open(counterBaselineFile)
	if err != nil {
		t.Fatalf("%v (write it with OAK_COUNTERS=write go test ./compiler -run TestCounterBaseline)", err)
	}
	defer file.Close()
	lines := bufio.NewScanner(file)
	for number := 1; lines.Scan(); number++ {
		fields := strings.Fields(lines.Text())
		if len(fields) == 0 || strings.HasPrefix(fields[0], "#") {
			continue
		}
		value, err := strconv.ParseFloat(fields[len(fields)-1], 64)
		switch {
		case err != nil:
			t.Fatalf("%s:%d: %q is not a number", counterBaselineFile, number, fields[len(fields)-1])
		case fields[0] == "margin" && len(fields) == 2:
			baseline.margin[""] = value
		case fields[0] == "margin" && len(fields) == 3:
			baseline.margin[fields[1]] = value
		case len(fields) == 3:
			key := fields[0] + " " + fields[1]
			baseline.values[key] = value
			baseline.written = append(baseline.written, key)
		default:
			t.Fatalf("%s:%d: want `margin [counter] percent` or `input counter value`", counterBaselineFile, number)
		}
	}
	if _, stated := baseline.margin[""]; !stated {
		t.Fatalf("%s states no margin", counterBaselineFile)
	}
	return baseline
}

// marginFor is the margin, in percent, the baseline states for a counter.
func (b counterBaseline) marginFor(counter string) float64 {
	if margin, own := b.margin[counter]; own {
		return margin
	}
	return b.margin[""]
}

// heldCounts is what the baseline holds of one input's counts: the exact
// ones as they are, the others for each thousand tokens.
func heldCounts(counts stats.Counts) (held []stats.Count, values []float64) {
	tokens, _ := counts.Value("tokens")
	for _, count := range counts {
		switch {
		case countersNotHeld[count.Name]:
		case countersHeldExactly[count.Name]:
			held, values = append(held, count), append(values, float64(count.Value))
		case count.Value >= countersHeldFrom && tokens != 0:
			held, values = append(held, count), append(values, 1000*float64(count.Value)/float64(tokens))
		}
	}
	return held, values
}

// TestCounterBaseline holds what a compile costs on three fixed inputs to
// testdata/counters/baseline.txt: a count that is held may not differ from
// its baseline by more than the margin the file states. A rise is a cost
// that entered with the change under test; a fall is a gain, which the
// baseline has to record or the next rise is not seen. Either way the
// change that moves a count moves the baseline with it:
//
//	OAK_COUNTERS=write go test ./compiler -run TestCounterBaseline
//
// rewrites the file from the counts of the tree as it stands, and the diff
// of the file is what the change costs.
func TestCounterBaseline(t *testing.T) {
	write := os.Getenv("OAK_COUNTERS") == "write"
	var baseline counterBaseline
	if write {
		baseline = counterBaseline{margin: map[string]float64{"": 10, stats.AllocBytes: 25}, values: map[string]float64{}}
		if _, err := os.Stat(counterBaselineFile); err == nil {
			baseline.margin = readCounterBaseline(t).margin
		}
	} else {
		baseline = readCounterBaseline(t)
	}
	// The first compilation of a process fills the compiler's lazy tables
	// (the fields the syntax walks visit, the library's export spellings):
	// some 3,000 objects, which is 4 percent of a hello world. They are
	// filled here, so that what is measured does not depend on which test
	// ran first.
	warm, _ := counterInputs()[0].compilation(t)
	countsOf(t, warm)
	var body strings.Builder
	seen := map[string]bool{}
	for _, input := range counterInputs() {
		comp, _ := input.compilation(t)
		counts := countsOf(t, comp)
		t.Logf("%s: %s", input.name, counts)
		held, values := heldCounts(counts)
		for i, count := range held {
			key := input.name + " " + count.Name
			seen[key] = true
			if countersHeldExactly[count.Name] {
				fmt.Fprintf(&body, "%s %s %d\n", input.name, count.Name, count.Value)
			} else {
				fmt.Fprintf(&body, "%s %s %.2f\n", input.name, count.Name, values[i])
			}
			if write {
				continue
			}
			want, recorded := baseline.values[key]
			margin := baseline.marginFor(count.Name)
			switch {
			case !recorded:
				t.Errorf("%s: %s is %.2f and the baseline has no line for it", input.name, count.Name, values[i])
			case countersHeldExactly[count.Name] && values[i] != want:
				t.Errorf("%s: %s is %.0f, the baseline says %.0f", input.name, count.Name, values[i], want)
			case values[i] > want*(1+margin/100):
				t.Errorf("%s: %s is %.2f for a thousand tokens, %.1f%% above the baseline's %.2f (margin %.0f%%): a cost has entered",
					input.name, count.Name, values[i], 100*(values[i]/want-1), want, margin)
			case values[i] < want*(1-margin/100):
				t.Errorf("%s: %s is %.2f for a thousand tokens, %.1f%% below the baseline's %.2f (margin %.0f%%): record the gain",
					input.name, count.Name, values[i], 100*(1-values[i]/want), want, margin)
			}
		}
	}
	if write {
		var header strings.Builder
		header.WriteString(counterBaselineHeader)
		margins := make([]string, 0, len(baseline.margin))
		for counter := range baseline.margin {
			margins = append(margins, counter)
		}
		sort.Strings(margins)
		for _, counter := range margins {
			if counter == "" {
				fmt.Fprintf(&header, "margin %g\n", baseline.margin[counter])
			} else {
				fmt.Fprintf(&header, "margin %s %g\n", counter, baseline.margin[counter])
			}
		}
		if err := os.MkdirAll(filepath.Dir(counterBaselineFile), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(counterBaselineFile, []byte(header.String()+"\n"+body.String()), 0o644); err != nil {
			t.Fatal(err)
		}
		t.Logf("wrote %s", counterBaselineFile)
		return
	}
	for _, key := range baseline.written {
		if !seen[key] {
			t.Errorf("the baseline holds %q, which is no longer counted or has fallen under %d: remove the line or write the baseline again", key, countersHeldFrom)
		}
	}
	if t.Failed() {
		t.Log("if the change is meant to move these counts, move the baseline in the same change: OAK_COUNTERS=write go test ./compiler -run TestCounterBaseline")
	}
}

const counterBaselineHeader = `# What a compile costs on three fixed inputs, held by TestCounterBaseline
# (compiler/counters_test.go; docs/spec/115-tooling.md section 3.3).
#
# The inputs: a hello world that imports host; a program that imports
# strings and calls it once; the package prove/solver. Each is compiled to
# C, and the compiler's counters (OAK_STATS, internal/stats) are read.
#
# A line is: input, counter, value. type-checks is the count itself. Every
# other value is the count for each thousand tokens of the input, because
# the inputs are sources of this tree and grow: what is held is what a
# token costs. A count under 1,000 is not held, and neither are the counts
# that are the size of the input (files, tokens) or have a budget of their
# own (library-packages, export-parses: TestCounterBudgets).
#
# The rule: a value may not differ from its line by more than the margin,
# in percent, stated below (alloc-bytes has its own: the bytes a token
# costs depend on the shape of the code more than the other counts do).
# A rise is a cost that entered; a fall is a gain to record. The change
# that moves a count moves this file with it:
#
#   OAK_COUNTERS=write go test ./compiler -run TestCounterBaseline
#
`

// importPath finds the library packages a source text imports.
var importPath = regexp.MustCompile(`import\("([^"]+)"\)`)

// TestCounterBudgets holds the budgets that are absolute, on the same three
// inputs: no library package is loaded that the program does not import,
// each one that is imported is loaded once, and none is parsed to advise on
// a name when the program is accepted. (A program that names an unimported
// member is advised, and pays for the packages that could export it:
// TestExportTableParsesNothingForAcceptedPrograms.)
func TestCounterBudgets(t *testing.T) {
	for _, input := range counterInputs() {
		comp, sources := input.compilation(t)
		// What the program imports, from the text of its sources and of
		// the packages they import, without the loader.
		imported := map[string]bool{}
		var follow func(text string)
		follow = func(text string) {
			for _, match := range importPath.FindAllStringSubmatch(text, -1) {
				if library, registered := stdlib.Packages[match[1]]; registered && !imported[match[1]] {
					imported[match[1]] = true
					follow(library)
				}
			}
		}
		for _, text := range sources {
			follow(text)
		}

		before := stats.Snapshot()
		tree, err := comp.Parse().Get()
		if err != nil {
			t.Fatalf("%s: %v", input.name, err)
		}
		counts := stats.Snapshot().Since(before)
		loaded, _ := counts.Value("library-packages")
		for path := range tree.Modules.StandardLibrary {
			if !imported[path] {
				t.Errorf("%s: the library package %q is loaded and nothing imports it", input.name, path)
			}
		}
		if int(loaded) != len(tree.Modules.StandardLibrary) || int(loaded) != len(imported) {
			t.Errorf("%s: %d library packages loaded, for the %d the program holds and the %d it imports", input.name, loaded, len(tree.Modules.StandardLibrary), len(imported))
		}

		counts = countsOf(t, comp)
		if parses, _ := counts.Value("export-parses"); parses != 0 {
			t.Errorf("%s: %d library packages parsed to advise on a name, in a program that is accepted", input.name, parses)
		}
		if loaded, _ := counts.Value("library-packages"); int(loaded) != len(imported) {
			t.Errorf("%s: a build loads %d library packages, the program imports %d", input.name, loaded, len(imported))
		}
		t.Logf("%s: imports %d library package(s), loads %d; none parsed for advice", input.name, len(imported), loaded)
	}
}
