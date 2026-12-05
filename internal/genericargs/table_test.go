package genericargs_test

import (
	"fmt"
	"os"
	"path/filepath"
	"reflect"
	"regexp"
	"runtime"
	"sort"
	"strings"
	"sync"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/internal/genericargs"
	"github.com/SCKelemen/oak/internal/ice"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/prove"
	"github.com/SCKelemen/oak/scanner"
)

const (
	// envOut names a file that takes one line for each row of the table:
	// its name, what the row's module and its twin's are told and give,
	// and the class the test counts the row in. With it set the test
	// counts and does not fail, so the table can be read on a compiler
	// that does not hold it yet.
	envOut = "OAK_GENERICARGS_OUT"
	// envKeep names a directory that takes each row's modules,
	// <row>.row/ and <row>.twin/, for the commands.
	envKeep = "OAK_GENERICARGS_KEEP"
)

// outcome is what the front end, the C emitter and the interpreter make
// of one module.
type outcome struct {
	// verdict is "ok", "refused: " and the first error, "emit: " and the
	// first error of the build's own stages, or "internal: " and the
	// compiler's own failure. code is the first code of a refusal.
	verdict, code string
	// value is what main gives in the interpreter, which `oak prove` and
	// a session evaluate with: a number, or "stopped: " and why.
	value string
	// theorem is what the decider written in Go says of the theorem
	// `gives`, which states that the row gives 42.
	theorem string
	// strayed names a resolved name of an instance that is not a name
	// of one of the instance's arguments, "" where there is none.
	strayed string
}

var codeOf = regexp.MustCompile(`OAK-[A-Z][0-9]+`)

// firstLines is the first two lines of an error without the directory.
func firstLines(err error, dir string) string {
	var kept []string
	for _, line := range strings.Split(err.Error(), "\n") {
		if line = strings.TrimSpace(line); line != "" {
			kept = append(kept, line)
		}
		if len(kept) == 2 {
			break
		}
	}
	text := strings.Join(strings.Fields(strings.Join(kept, " // ")), " ")
	return strings.ReplaceAll(text, dir+string(filepath.Separator), "")
}

// run checks the module at dir as `oak vet` does, emits its C as a build
// does, and runs its main in the interpreter.
func run(dir string) (out outcome) {
	outer := ice.Current()
	defer func() {
		if value := recover(); value != nil {
			out = outcome{verdict: "internal: " + strings.Join(strings.Fields(fmt.Sprint(value)), " ")}
			ice.Resume(outer)
		}
	}()
	model, err := compiler.New().WithPackageDir(dir).WithCodegenChecks().SemanticModel().Get()
	if err != nil {
		return outcome{verdict: "refused: " + firstLines(err, dir), code: codeOf.FindString(err.Error())}
	}
	if _, err := compiler.New().WithPackageDir(dir).WithCodegenChecks().EmitC().Get(); err != nil {
		return outcome{verdict: "emit: " + firstLines(err, dir), code: codeOf.FindString(err.Error())}
	}
	out.verdict = "ok"
	out.strayed = strayedName(model)
	out.theorem = theoremOf(dir)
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
	if o.verdict != "ok" {
		return o.verdict
	}
	text := "ok " + o.value + ", gives " + o.theorem
	if o.strayed != "" {
		text += ", strayed: " + o.strayed
	}
	return text
}

// theoremOf is what the decider written in Go says of the theorem `gives`
// of the module at dir.
func theoremOf(dir string) string {
	model, err := compiler.New().WithPackageDir(dir).WithSyntaxRewrite(prove.Obligations).Check().Get()
	if err != nil {
		return "unchecked: " + firstLines(err, dir)
	}
	results, err := prove.Theorems(model, prove.DefaultCases)
	if err != nil {
		return "undecided: " + err.Error()
	}
	for _, result := range results {
		if result.Name == "gives" {
			return string(result.Status)
		}
	}
	return "not stated"
}

// atomNames lists the names an atom of an instance's path is made of: the
// atom itself, and for an application or an array the atoms it encodes.
func atomNames(atom string, into map[string]bool) {
	if head, args, encoded := modules.DemangleSpecialization(atom); encoded {
		atomNames(head, into)
		for _, arg := range args {
			atomNames(arg, into)
		}
		return
	}
	into[atom] = true
}

// strayedName walks the program a module was elaborated into and returns
// the first name the module pass resolved for an instance of a generic
// package (ast.ResolvedIdentifier) that is not a name of one of that
// instance's arguments: a later walk renamed it, or read it as something
// the instance binds. The names of an instance's arguments are the atoms
// of its path (docs/spec/83-modules.md section 7).
func strayedName(model *compiler.SemanticModel) (strayed string) {
	arguments := map[string]map[string]bool{}
	var walk func(value reflect.Value)
	walk = func(value reflect.Value) {
		if strayed != "" {
			return
		}
		switch value.Kind() {
		case reflect.Interface:
			if !value.IsNil() {
				walk(value.Elem())
			}
		case reflect.Pointer:
			if value.IsNil() {
				return
			}
			if id, isIdentifier := value.Interface().(*ast.Identifier); isIdentifier {
				if id.Origin != ast.ResolvedIdentifier {
					return
				}
				pkg, _ := id.Token.Origin()
				names, known := arguments[pkg]
				if !known {
					names = map[string]bool{}
					if _, rest, isInstance := strings.Cut(pkg, modules.InstanceMark); isInstance {
						rest, _, _ = strings.Cut(rest, "/")
						for _, atom := range strings.Split(rest, modules.AtomSeparator) {
							atomNames(atom, names)
						}
					}
					arguments[pkg] = names
				}
				if !names[id.Value] {
					strayed = fmt.Sprintf("%s in %s", id.Value, pkg)
				}
				return
			}
			walk(value.Elem())
		case reflect.Struct:
			for i := 0; i < value.NumField(); i++ {
				if value.Type().Field(i).IsExported() {
					walk(value.Field(i))
				}
			}
		case reflect.Slice:
			for i := 0; i < value.Len(); i++ {
				walk(value.Index(i))
			}
		case reflect.Map:
			for entries := value.MapRange(); entries.Next(); {
				walk(entries.Value())
			}
		}
	}
	walk(reflect.ValueOf(model.Tree.Root))
	return strayed
}

// write writes a module's files under dir.
func write(dir string, files map[string]string) error {
	for name, text := range files {
		file := filepath.Join(dir, filepath.FromSlash(name))
		if err := os.MkdirAll(filepath.Dir(file), 0o755); err != nil {
			return err
		}
		if err := os.WriteFile(file, []byte(text), 0o644); err != nil {
			return err
		}
	}
	return nil
}

// The classes a row is counted in.
const (
	// held: the row is told what its twin is told and gives what it
	// gives, 42; or is refused with the code the chapter names.
	held = "held"
	// refusedAlone: the row is refused where its twin is accepted.
	refusedAlone = "refused where the twin is accepted"
	// otherValue: both are accepted and the row gives another value.
	otherValue = "accepted with another value than the twin"
	// acceptedAlone: the row is accepted where it must be refused.
	acceptedAlone = "accepted where it is refused"
	// otherCode: the row is refused with another code than the chapter's.
	otherCode = "refused with another code"
	// notSettled: the chapter does not say what the row means.
	notSettled = "not settled"
	// twinWrong: the twin is not accepted with 42, so the row's texts
	// are wrong.
	twinWrong = "the twin is not what the table says"
	// otherVerdict: both give 42 and the decider does not say of the
	// row's theorem what it says of the twin's, decided.
	otherVerdict = "accepted with another verdict of the prover than the twin"
	// strayedAway: a name the module pass resolved for an instance is no
	// longer a name of one of the instance's arguments.
	strayedAway = "a resolved name is not its argument's"
)

// result is one row with what was made of it.
type result struct {
	row       genericargs.Row
	got, twin outcome
	class     string
}

func classify(r *result) {
	want := fmt.Sprint(genericargs.Gives)
	switch {
	case r.got.strayed != "":
		r.class = strayedAway
	case r.row.Open != "":
		r.class = notSettled
	case r.row.Code != "":
		switch {
		case r.got.verdict == "ok":
			r.class = acceptedAlone
		case r.got.code != r.row.Code:
			r.class = otherCode
		default:
			r.class = held
		}
	case r.row.AsTwin:
		switch {
		case r.got.verdict == "ok" && r.twin.verdict == "ok":
			r.class = held
			if r.got.value != r.twin.value {
				r.class = otherValue
			}
		case r.got.verdict == "ok":
			r.class = acceptedAlone
		case r.twin.verdict == "ok":
			r.class = refusedAlone
		case r.got.code != r.twin.code:
			r.class = otherCode
		default:
			r.class = held
		}
	case r.twin.verdict != "ok" || r.twin.value != want:
		r.class = twinWrong
	case r.got.verdict != "ok":
		r.class = refusedAlone
	case r.got.value != r.twin.value:
		r.class = otherValue
	case r.got.theorem != r.twin.theorem || r.twin.theorem != string(prove.Decided):
		r.class = otherVerdict
	default:
		r.class = held
	}
}

// TestAnInstanceReadsItsArgumentAsItsTwinDoes holds every row of the
// table to its twin (docs/spec/83-modules.md section 6.7): the module
// that imports a generic package at an argument is told what the same
// program with the package written out for that argument is told, and
// gives what it gives.
func TestAnInstanceReadsItsArgumentAsItsTwinDoes(t *testing.T) {
	rows := genericargs.Rows()
	if len(rows) < 400 {
		t.Fatalf("%d rows: the table lost some", len(rows))
	}
	names := map[string]bool{}
	for _, row := range rows {
		if names[row.Name()] {
			t.Fatalf("two rows are named %s", row.Name())
		}
		names[row.Name()] = true
		if (row.Twin == nil) == (row.Code == "" && row.Open == "") {
			t.Fatalf("%s: a row has a twin, a code or a reason for having neither", row.Name())
		}
	}
	base := t.TempDir()
	if keep := os.Getenv(envKeep); keep != "" {
		base = keep
	}
	results := make([]result, len(rows))
	jobs := make(chan int)
	var wait sync.WaitGroup
	workers := runtime.GOMAXPROCS(0)
	if workers > 4 {
		workers = 4
	}
	var failed sync.Once
	var failure error
	for w := 0; w < workers; w++ {
		wait.Add(1)
		go func() {
			defer wait.Done()
			for i := range jobs {
				row := rows[i]
				name := strings.ReplaceAll(row.Name(), "/", ".")
				results[i].row = row
				dir := filepath.Join(base, name+".row")
				if err := write(dir, row.Files); err != nil {
					failed.Do(func() { failure = err })
					continue
				}
				results[i].got = run(dir)
				if row.Twin != nil {
					dir := filepath.Join(base, name+".twin")
					if err := write(dir, row.Twin); err != nil {
						failed.Do(func() { failure = err })
						continue
					}
					results[i].twin = run(dir)
				}
				classify(&results[i])
			}
		}()
	}
	for i := range rows {
		jobs <- i
	}
	close(jobs)
	wait.Wait()
	if failure != nil {
		t.Fatal(failure)
	}

	counts := map[string]int{}
	byKind := map[string]map[string]int{}
	var lines []string
	for _, r := range results {
		counts[r.class]++
		key := r.row.Kind + " in " + r.row.Importer
		if byKind[key] == nil {
			byKind[key] = map[string]int{}
		}
		byKind[key][r.class]++
		line := fmt.Sprintf("%s\t%s\trow: %s", r.row.Name(), r.class, r.got)
		if r.row.Twin != nil {
			line += fmt.Sprintf("\ttwin: %s", r.twin)
		}
		if r.row.Code != "" {
			line += "\twants: " + r.row.Code
		}
		lines = append(lines, line)
	}
	var classes []string
	for class := range counts {
		classes = append(classes, class)
	}
	sort.Strings(classes)
	summary := fmt.Sprintf("%d rows", len(results))
	for _, class := range classes {
		summary += fmt.Sprintf("; %d %s", counts[class], class)
	}
	t.Log(summary)

	if out := os.Getenv(envOut); out != "" {
		var kinds []string
		for key := range byKind {
			kinds = append(kinds, key)
		}
		sort.Strings(kinds)
		text := "# " + summary + "\n"
		for _, key := range kinds {
			text += "# " + key + ":"
			var parts []string
			for class, n := range byKind[key] {
				parts = append(parts, fmt.Sprintf(" %d %s", n, class))
			}
			sort.Strings(parts)
			text += strings.Join(parts, ";") + "\n"
		}
		text += strings.Join(lines, "\n") + "\n"
		if err := os.WriteFile(out, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
		return
	}
	for _, r := range results {
		switch r.class {
		case held, notSettled:
		default:
			t.Errorf("%s: %s\n  row:  %s\n  twin: %s", r.row.Name(), r.class, r.got, r.twin)
		}
	}
}
