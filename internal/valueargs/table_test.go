package valueargs_test

import (
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"sync"
	"testing"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/internal/ice"
	"github.com/SCKelemen/oak/internal/valueargs"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/target"
)

const (
	// envOut names a file that takes one line for each row of the table:
	// its name, whether the value fits the kind, the class the test
	// counts the row in, and what the program was told and gave. With it
	// set the test counts and does not fail, so the table can be read on
	// a compiler that does not hold it yet.
	envOut = "OAK_VALUEARGS_OUT"
	// envKeep names a directory that takes each row's program, for the
	// commands.
	envKeep = "OAK_VALUEARGS_KEEP"
)

// outcome is what the front end, the C emitter and the interpreter make
// of one program.
type outcome struct {
	// verdict is "ok", "refused: " and the first error, "emit: " and the
	// first error of the build's own stages, or "internal: " and the
	// compiler's own failure. text is everything a refusal said.
	verdict, text string
	// value is what main gives in the interpreter, which `oak prove` and
	// a session evaluate with: a number, or "stopped: " and why.
	value string
}

var codeOf = regexp.MustCompile(`OAK-[A-Z][0-9]+`)

// minusInAName finds a name of the emitted C that holds a minus sign: the
// name of an instance at a negative argument.
var minusInAName = regexp.MustCompile(`\boak_[A-Za-z0-9_]*_-[0-9]+`)

// firstLine is the first line of an error that names a code, without the
// directory.
func firstLine(err error, dir string) string {
	first := ""
	for _, line := range strings.Split(err.Error(), "\n") {
		line = strings.Join(strings.Fields(line), " ")
		if line == "" {
			continue
		}
		if first == "" {
			first = line
		}
		if codeOf.MatchString(line) {
			first = line
			break
		}
	}
	return strings.ReplaceAll(first, dir+string(filepath.Separator), "")
}

// run checks the program as `oak vet` does, emits its C as a build does,
// and runs its main in the interpreter. With checkOnly it checks the
// program as a command that generates no code does, and emits nothing.
func run(dir, source string, checkOnly bool) (out outcome) {
	outer := ice.Current()
	defer func() {
		if value := recover(); value != nil {
			out = outcome{verdict: "internal: " + strings.Join(strings.Fields(fmt.Sprint(value)), " ")}
			ice.Resume(outer)
		}
	}()
	path := filepath.Join(dir, "main.oak")
	if err := os.MkdirAll(dir, 0o755); err != nil {
		return outcome{verdict: "internal: " + err.Error()}
	}
	if err := os.WriteFile(path, []byte(source), 0o644); err != nil {
		return outcome{verdict: "internal: " + err.Error()}
	}
	compilation := compiler.New().WithFile(path, source)
	if !checkOnly {
		compilation = compilation.WithCodegenChecks()
	}
	model, err := compilation.SemanticModel().Get()
	if err != nil {
		return outcome{verdict: "refused: " + firstLine(err, dir), text: err.Error()}
	}
	if !checkOnly {
		emitted, err := compilation.EmitC().Get()
		if err != nil {
			return outcome{verdict: "emit: " + firstLine(err, dir), text: err.Error()}
		}
		// An instance is named by its arguments, and the C compiler is
		// not run here: a name it would stop at is found in the text.
		if name := minusInAName.FindString(emitted); name != "" {
			return outcome{verdict: "emit: the emitted C names " + name + ", which no C compiler takes"}
		}
	}
	out.verdict = "ok"
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	if e, isErr := evaluator.Eval(model.Tree.Root, env).(*object.Error); isErr {
		out.value = "stopped: " + e.Message
		return out
	}
	result := evaluator.Eval(parser.New(layout.New(scanner.New("main()"))).ParseProgram(), env)
	switch value := result.(type) {
	case *object.Error:
		out.value = "stopped: " + value.Message
	case *object.Integer:
		out.value = fmt.Sprint(value.Value)
	default:
		out.value = "value: " + result.Inspect()
	}
	return out
}

func (o outcome) String() string {
	if o.verdict == "ok" {
		return "ok " + o.value
	}
	return o.verdict
}

// The classes a row is counted in.
const (
	// held: the value fits and the program gives 42, or it does not fit
	// and the program is refused where the argument is given, with the
	// place's code and the words that name the number, the kind and the
	// parameter.
	held = "held"
	// acceptedPast: the value does not fit the kind and the program is
	// accepted.
	acceptedPast = "accepted past the kind"
	// refusedWithin: the value fits the kind and the program is refused.
	refusedWithin = "refused within the kind"
	// otherWords: the value does not fit and the program is refused, but
	// not by the place: with another code, or in words that do not name
	// the number the program wrote, the kind and the parameter.
	otherWords = "refused in other words"
	// otherValue: the value fits, the program is accepted, and main does
	// not give 42.
	otherValue = "accepted with another value"
	// stopped: the program is accepted and a stage behind the checker
	// stops.
	stopped = "accepted and stopped later"
	// unwritten: no program writes the argument, and the row is refused.
	unwritten = "not written"
	// unwrittenTaken: no program writes the argument, and the row is
	// accepted.
	unwrittenTaken = "not written, and accepted"
	// noPlace: the place takes no value argument at all (its control is
	// refused), so its rows say nothing of the kind.
	noPlace = "no place"
)

// parameter is the name of the value parameter a place's rows are about.
func parameter(place valueargs.Place) string {
	if place.Group == valueargs.Refinement {
		return "L"
	}
	return "N"
}

// classify counts one row.
func classify(row valueargs.Row, got outcome) string {
	accepted := got.verdict == "ok"
	refused := strings.HasPrefix(got.verdict, "refused: ")
	switch {
	case row.Unwritten != "" && accepted:
		return unwrittenTaken
	case row.Unwritten != "":
		return unwritten
	case !accepted && !refused:
		return stopped
	case row.Fits && refused:
		return refusedWithin
	case row.Fits && got.value != fmt.Sprint(valueargs.Gives):
		return otherValue
	case row.Fits:
		return held
	case accepted:
		return acceptedPast
	}
	words := fmt.Sprintf("literal %s does not fit in type %s (const parameter %s)", row.Value.Number, row.Kind.Name, parameter(row.Place))
	for _, line := range strings.Split(got.text, "\n") {
		if strings.Contains(line, row.Place.Code) && strings.Contains(line, words) {
			return held
		}
	}
	return otherWords
}

var notInAName = regexp.MustCompile(`[^a-z0-9]+`)

// fileName is a row's name as a file's.
func fileName(name string) string {
	return strings.Trim(notInAName.ReplaceAllString(strings.ToLower(name), "-"), "-")
}

// TestAValueArgumentIsHeldToItsKind holds every row of the table
// (docs/spec/20-types.md section 11.0): at every place where a value
// parameter is given an argument, for every kind, a value within the kind
// is the parameter's value and a value outside it is refused there.
func TestAValueArgumentIsHeldToItsKind(t *testing.T) {
	rows := valueargs.Rows(target.Host().DataModel())
	if len(rows) < 2500 {
		t.Fatalf("%d rows: the table lost some", len(rows))
	}
	base := t.TempDir()
	keep := os.Getenv(envKeep)
	if keep != "" {
		base = keep
	}
	names := map[string]bool{}
	for _, row := range rows {
		name := fileName(row.Name())
		if names[name] {
			t.Fatalf("two rows are named %s", name)
		}
		names[name] = true
	}
	// A place whose control is refused takes no value argument.
	places := map[string]outcome{}
	for index, place := range valueargs.Places() {
		places[place.Name] = run(filepath.Join(base, fmt.Sprintf("control-%02d", index)), valueargs.Control(place), place.CheckOnly)
	}
	results := make([]outcome, len(rows))
	jobs := make(chan int)
	var wait sync.WaitGroup
	for worker := 0; worker < 3; worker++ {
		wait.Add(1)
		go func() {
			defer wait.Done()
			for index := range jobs {
				results[index] = run(filepath.Join(base, fileName(rows[index].Name())), rows[index].Source, rows[index].Place.CheckOnly)
			}
		}()
	}
	for index := range rows {
		jobs <- index
	}
	close(jobs)
	wait.Wait()

	counts := map[string]int{}
	byGroup := map[string]map[string]int{}
	var lines []string
	for index, row := range rows {
		class := classify(row, results[index])
		if control := places[row.Place.Name]; control.verdict != "ok" || control.value != fmt.Sprint(valueargs.Gives) {
			class = noPlace
		}
		counts[class]++
		if byGroup[row.Place.Group] == nil {
			byGroup[row.Place.Group] = map[string]int{}
		}
		byGroup[row.Place.Group][class]++
		lines = append(lines, fmt.Sprintf("%s\t%s\t%t\t%s\t%s", row.Place.Group, row.Name(), row.Fits, class, results[index]))
		if class != held && class != unwritten && os.Getenv(envOut) == "" {
			t.Errorf("%s: %s: %s", row.Name(), class, results[index])
		}
	}
	for name, control := range places {
		if control.verdict != "ok" || control.value != fmt.Sprint(valueargs.Gives) {
			lines = append(lines, fmt.Sprintf("control\t%s\ttrue\t%s\t%s", name, noPlace, control))
			if os.Getenv(envOut) == "" {
				t.Errorf("%s: the place's control is not accepted with 42: %s", name, control)
			}
		}
	}
	summary := func(of map[string]int) string {
		classes := make([]string, 0, len(of))
		for class := range of {
			classes = append(classes, class)
		}
		sort.Strings(classes)
		parts := make([]string, 0, len(classes))
		for _, class := range classes {
			parts = append(parts, fmt.Sprintf("%s %d", class, of[class]))
		}
		return strings.Join(parts, "; ")
	}
	t.Logf("%d rows: %s", len(rows), summary(counts))
	groups := make([]string, 0, len(byGroup))
	for group := range byGroup {
		groups = append(groups, group)
	}
	sort.Strings(groups)
	for _, group := range groups {
		t.Logf("  %s: %s", group, summary(byGroup[group]))
	}
	if out := os.Getenv(envOut); out != "" {
		if err := os.WriteFile(out, []byte(strings.Join(lines, "\n")+"\n"), 0o644); err != nil {
			t.Fatal(err)
		}
	}
}

// TestAnArgumentIsALiteral holds the other ways an argument is written:
// a literal in another base is the number it writes, held to the kind as
// its decimal is, and what is no literal is no argument, whatever its
// value (docs/spec/20-types.md section 11.0a).
func TestAnArgumentIsALiteral(t *testing.T) {
	base := t.TempDir()
	if keep := os.Getenv(envKeep); keep != "" {
		base = keep
	}
	var lines []string
	for index, form := range valueargs.Forms() {
		got := run(filepath.Join(base, fmt.Sprintf("form-%02d", index)), form.Source, false)
		accepted := got.verdict == "ok" && got.value == fmt.Sprint(valueargs.Gives)
		class := held
		switch {
		case !form.Taken && got.verdict == "ok":
			class = unwrittenTaken
		case !form.Taken:
			class = unwritten
		case form.Fits && !accepted:
			class = refusedWithin
		case !form.Fits && got.verdict == "ok":
			class = acceptedPast
		case !form.Fits && !(strings.Contains(got.text, "OAK-T1501") && strings.Contains(got.text, "literal 300 does not fit in type u8 (const parameter N)")):
			class = otherWords
		}
		lines = append(lines, fmt.Sprintf("form\t%s / %s / fits %t\t%t\t%s\t%s", form.Name, form.Place, form.Fits, form.Fits, class, got))
		if class != held && class != unwritten && os.Getenv(envOut) == "" {
			t.Errorf("%s at %s (fits %t): %s: %s", form.Name, form.Place, form.Fits, class, got)
		}
	}
	if out := os.Getenv(envOut); out != "" {
		if err := os.WriteFile(out+".forms", []byte(strings.Join(lines, "\n")+"\n"), 0o644); err != nil {
			t.Fatal(err)
		}
	}
}

// TestAnArgumentNamesItsInstance holds the instances to their arguments
// (docs/spec/20-types.md section 11.0): one number written two ways is one
// instance, two numbers are two, and each is named by the number the
// program wrote, in a name a C compiler takes.
func TestAnArgumentNamesItsInstance(t *testing.T) {
	base := t.TempDir()
	if keep := os.Getenv(envKeep); keep != "" {
		base = keep
	}
	var lines []string
	for index, pair := range valueargs.Pairs() {
		got := run(filepath.Join(base, fmt.Sprintf("pair-%02d", index)), pair.Source, false)
		class := held
		switch {
		case pair.Accepted && strings.HasPrefix(got.verdict, "refused: "):
			class = refusedWithin
		case pair.Accepted && got.verdict != "ok":
			class = stopped
		case pair.Accepted && got.value != fmt.Sprint(valueargs.Gives):
			class = otherValue
		case !pair.Accepted && !strings.HasPrefix(got.verdict, "refused: "):
			class = acceptedPast
		}
		lines = append(lines, fmt.Sprintf("pair\t%s\t%t\t%s\t%s", pair.Name, pair.Accepted, class, got))
		if class != held && os.Getenv(envOut) == "" {
			t.Errorf("%s: %s: %s", pair.Name, class, got)
		}
	}
	if out := os.Getenv(envOut); out != "" {
		if err := os.WriteFile(out+".pairs", []byte(strings.Join(lines, "\n")+"\n"), 0o644); err != nil {
			t.Fatal(err)
		}
	}
}
