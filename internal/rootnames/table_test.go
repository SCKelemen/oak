package rootnames_test

import (
	"crypto/sha256"
	"errors"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"reflect"
	"regexp"
	"runtime"
	"sort"
	"strconv"
	"strings"
	"sync"
	"testing"

	oakast "github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/internal/ice"
	"github.com/SCKelemen/oak/internal/rootnames"
	"github.com/SCKelemen/oak/layout"
	oakmodules "github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/object"
	oakparser "github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/prove"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/stdlib"
	"github.com/SCKelemen/oak/typechecker"
)

const (
	// envOut names a file that takes one line for each row of the table:
	// its name, the class the test counts it in, and what the row's
	// module and its twin's are told and give. With it set the test
	// counts and does not fail, so the table can be read on a compiler
	// that does not hold it yet.
	envOut = "OAK_ROOTNAMES_OUT"
	// envKeep names a directory that takes each row's modules,
	// <row>.row/ and <row>.twin/, for the commands.
	envKeep = "OAK_ROOTNAMES_KEEP"
	// envOnly is a regular expression: the test runs the rows whose name
	// it matches and no other.
	envOnly = "OAK_ROOTNAMES_ONLY"
	// envLibrary set to "all" runs every row of the standard library's
	// text. Each of them checks the whole spliced text, so the test runs
	// a sample of them where the variable is not set
	// (rootnames.Row.Sampled).
	envLibrary = "OAK_ROOTNAMES_LIBRARY"
)

// outcome is what the front end, the C emitter, the interpreter and the
// decider written in Go make of one module.
type outcome struct {
	// verdict is "ok", "refused: " and the first error, "emit: " and the
	// first error of the build's own stages, or "internal: " and the
	// compiler's own failure. code is the first code of a refusal.
	verdict, code string
	// value is what main gives in the interpreter: a number, or
	// "stopped: " and why.
	value string
	// theorem is what the decider written in Go says of the theorem
	// `gives`, which states that the row gives 42.
	theorem string
	// calls lists the calls of every package but the root, each with what
	// the checker bound it to (ast.CallBinding): a builtin, a function of
	// its package, a value in scope, a refinement's construction.
	calls string
	// c is the emitted C.
	c string
	// bytes names the emitted C, the header and the Lean extraction of a
	// module by what they hold (runWhole), so that the report of one
	// compiler can be held to the report of another byte for byte.
	bytes string
	// said is the first line the module is told that holds the spelling
	// a declaration of the root takes for a name it gives up, "" where
	// none does (spellingSaid).
	said string
}

// spellingSaid is the first line a program is told that holds the
// spelling a declaration of the root takes for a name it gives up
// (ast.GivenUpName): a line of a refusal, whichever, or of a diagnostic
// of an accepted program, a warning with its notes. No text the compiler
// hands a user holds it, whatever else a row is held to; the table held
// an accepted row by its value, its theorem and its emitted text and
// read no diagnostic of it, and of a refusal the first two lines, while
// the warning of a loop in the reader of a record `len` of the root said
// "loop in the JSON reader of 0own_len".
func spellingSaid(model *compiler.SemanticModel, err error) string {
	internal := oakast.GivenUpName("")
	var texts []string
	if err != nil {
		texts = append(texts, err.Error())
		var refused *compiler.DiagnosticError
		if errors.As(err, &refused) && refused != nil {
			for _, d := range refused.Diagnostics {
				texts = append(texts, toldBy(d))
			}
		}
	}
	if model != nil {
		for _, d := range model.Diagnostics {
			texts = append(texts, toldBy(d))
		}
	}
	for _, text := range texts {
		if strings.Contains(text, internal) {
			return lineWith(text, internal)
		}
	}
	return ""
}

// toldBy is every text of a diagnostic: what it prints, and its message
// and the messages of its related places, which a language server shows.
func toldBy(d *diagnostic.Diagnostic) string {
	if d == nil {
		return ""
	}
	text := d.PlainText() + "\n" + d.Message
	for _, related := range d.RelatedInformation {
		text += "\n" + related.Message
	}
	return text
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

// lineWith is the first line of text that holds part.
func lineWith(text, part string) string {
	for _, line := range strings.Split(text, "\n") {
		if strings.Contains(line, part) {
			return strings.TrimSpace(line)
		}
	}
	return ""
}

// vet checks the module at dir as `oak vet` does.
func vet(dir string) (out outcome) {
	outer := ice.Current()
	defer func() {
		if value := recover(); value != nil {
			out = outcome{verdict: "internal: " + strings.Join(strings.Fields(fmt.Sprint(value)), " ")}
			ice.Resume(outer)
		}
	}()
	model, err := compiler.New().WithPackageDir(dir).WithCodegenChecks().SemanticModel().Get()
	if err != nil {
		return outcome{verdict: "refused: " + firstLines(err, dir), code: codeOf.FindString(err.Error()), said: spellingSaid(nil, err)}
	}
	return outcome{verdict: "ok", said: spellingSaid(model, nil)}
}

// run checks the module at dir as `oak vet` does, emits its C as a build
// does, runs its main in the interpreter and asks the decider written in
// Go for its theorem.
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
		return outcome{verdict: "refused: " + firstLines(err, dir), code: codeOf.FindString(err.Error()), said: spellingSaid(nil, err)}
	}
	c, err := compiler.New().WithPackageDir(dir).WithCodegenChecks().EmitC().Get()
	if err != nil {
		return outcome{verdict: "emit: " + firstLines(err, dir), code: codeOf.FindString(err.Error()), said: spellingSaid(model, err)}
	}
	out.verdict = "ok"
	out.c = c
	out.said = spellingSaid(model, nil)
	// The emitted C names a declaration as the program does: the spelling
	// a declaration of the root takes for a builtin's name is no part of
	// any C name (ast.GivenUpName).
	if internal := oakast.GivenUpName(""); strings.Contains(c, internal) {
		return outcome{verdict: "emit: the emitted C holds the internal spelling " + internal + ": " + lineWith(c, internal)}
	}
	out.calls = callsOf(model)
	out.theorem = theoremOf(dir)
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	if e, isErr := evaluator.Eval(model.Tree.Root, env).(*object.Error); isErr {
		out.value = "stopped: " + e.Message
		return out
	}
	result := evaluator.Eval(oakparser.New(layout.New(scanner.New("main()"))).ParseProgram(), env)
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

// runWhole is run, and reads the header and the Lean extraction of the
// module as run reads its C: neither holds the spelling a declaration of
// the root takes for a builtin's name. A module that has no header or no
// extraction says nothing here.
func runWhole(dir string) (out outcome) {
	out = run(dir)
	if out.verdict != "ok" {
		return out
	}
	outer := ice.Current()
	defer func() {
		if value := recover(); value != nil {
			out = outcome{verdict: "internal: " + strings.Join(strings.Fields(fmt.Sprint(value)), " ")}
			ice.Resume(outer)
		}
	}()
	digest := func(text string) string {
		return fmt.Sprintf("%x", sha256.Sum256([]byte(strings.ReplaceAll(text, dir, "DIR"))))[:12]
	}
	out.bytes = "c " + digest(out.c)
	internal := oakast.GivenUpName("")
	for _, emitted := range []struct {
		what string
		emit func() (string, error)
	}{
		{"header", func() (string, error) {
			return compiler.New().WithPackageDir(dir).WithCodegenChecks().EmitHeader().Get()
		}},
		{"lean", func() (string, error) {
			return compiler.New().WithPackageDir(dir).WithCodegenChecks().EmitLean("Row").Get()
		}},
	} {
		text, err := emitted.emit()
		if err != nil {
			out.bytes += ", " + emitted.what + " none"
			if out.said == "" {
				out.said = spellingSaid(nil, err)
			}
			continue
		}
		if strings.Contains(text, internal) {
			return outcome{verdict: "emit: the " + emitted.what + " holds the internal spelling " + internal + ": " + lineWith(text, internal)}
		}
		out.bytes += ", " + emitted.what + " " + digest(text)
	}
	return out
}

// callsOf lists the calls of the packages of a program that are not its
// root, each as its callee and the binding the checker recorded for it,
// in the order of their spelling: the tree holds maps, which have no
// order of their own.
func callsOf(model *compiler.SemanticModel) string {
	root := ""
	if model.Tree.Modules != nil {
		root = model.Tree.Modules.RootPackage
	}
	var calls []string
	var walk func(value reflect.Value)
	walk = func(value reflect.Value) {
		switch value.Kind() {
		case reflect.Interface:
			if !value.IsNil() {
				walk(value.Elem())
			}
		case reflect.Pointer:
			if value.IsNil() {
				return
			}
			if call, isCall := value.Interface().(*oakast.InvocationExpression); isCall && call.Function != nil {
				if pkg, _ := call.Token.Origin(); pkg != root {
					calls = append(calls, fmt.Sprintf("%s=%d", oakmodules.DemangleText(oakast.SourceSpelling(call.Function.String())), call.CheckedBinding))
				}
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
	sort.Strings(calls)
	return strings.Join(calls, " ")
}

// otherCall is the first call of a row that the checker bound to another
// thing than the twin's, for the report.
func otherCall(got, twin string) string {
	count := map[string]int{}
	for _, call := range strings.Fields(got) {
		count[call]++
	}
	for _, call := range strings.Fields(twin) {
		count[call]--
	}
	var rows, twins []string
	for call, n := range count {
		switch {
		case n > 0:
			rows = append(rows, fmt.Sprintf("%s x%d", call, n))
		case n < 0:
			twins = append(twins, fmt.Sprintf("%s x%d", call, -n))
		}
	}
	sort.Strings(rows)
	sort.Strings(twins)
	if len(rows) > 3 {
		rows = append(rows[:3], "...")
	}
	if len(twins) > 3 {
		twins = append(twins[:3], "...")
	}
	return fmt.Sprintf("the row alone has %s; the twin alone has %s", strings.Join(rows, ", "), strings.Join(twins, ", "))
}

func (o outcome) String() string {
	if o.verdict != "ok" {
		return o.verdict
	}
	return "ok " + o.value + ", gives " + o.theorem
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
		return "undecided: " + strings.Join(strings.Fields(err.Error()), " ")
	}
	for _, result := range results {
		if result.Name == "gives" {
			return string(result.Status)
		}
	}
	return "not stated"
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

// keyOf names a module by its files.
func keyOf(files map[string]string) string {
	names := make([]string, 0, len(files))
	for name := range files {
		names = append(names, name)
	}
	sort.Strings(names)
	sum := sha256.New()
	for _, name := range names {
		fmt.Fprintf(sum, "%d:%s%d:%s", len(name), name, len(files[name]), files[name])
	}
	return fmt.Sprintf("%x", sum.Sum(nil))[:24]
}

// modules runs each module once, however many rows hold it: a twin is the
// twin of every row that differs from it by the root's name alone.
type modules struct {
	base string
	lock sync.Mutex
	made map[string]*made
}

type made struct {
	once sync.Once
	out  outcome
	err  error
}

// of is what make gives for the module with the files given, written
// under the directory named.
func (m *modules) of(name string, files map[string]string, make func(dir string) outcome) (outcome, error) {
	key := keyOf(files)
	m.lock.Lock()
	entry := m.made[key]
	if entry == nil {
		entry = &made{}
		m.made[key] = entry
	}
	m.lock.Unlock()
	entry.once.Do(func() {
		dir := filepath.Join(m.base, name)
		if entry.err = write(dir, files); entry.err == nil {
			entry.out = make(dir)
		}
	})
	return entry.out, entry.err
}

// The classes a row is counted in.
const (
	// heldAccepted: the row and its twin are accepted, give one value,
	// and the decider says one thing of their theorems.
	heldAccepted = "held: accepted as the twin, with its value and its verdict"
	// heldRefused: the row and its twin are refused with one code and in
	// the same words.
	heldRefused = "held: refused as the twin, in its words"
	// rootRefused: the root is refused for its declaration with nothing
	// beside it, so the row says nothing about another package.
	rootRefused = "the root's declaration is refused where it stands alone"
	// refusedAlone: the row is refused where its twin is accepted.
	refusedAlone = "refused where the twin is accepted"
	// acceptedAlone: the row is accepted where its twin is refused.
	acceptedAlone = "accepted where the twin is refused"
	// otherValue: both are accepted and the row gives another value.
	otherValue = "accepted with another value than the twin"
	// otherVerdict: both give one value and the decider does not say of
	// the row's theorem what it says of the twin's.
	otherVerdict = "accepted with another verdict of the prover than the twin"
	// otherCode: both are refused, with different codes.
	otherCode = "refused with another code than the twin"
	// otherWords: both are refused with one code, in different words.
	otherWords = "refused with the twin's code in other words"
	// otherBinding: both are accepted with one value and one verdict,
	// and the checker bound a call of another package to another thing in
	// the row than in the twin: a call the root's declaration took, which
	// gives the builtin's value at this argument.
	otherBinding = "accepted as the twin, with a call bound to another declaration"
	// otherName: the row is accepted as its twin, and a name the compiler
	// makes from the declaration's name is not made from the name the
	// program gave (rootnames.Row.Emits).
	otherName = "accepted as the twin, with a made name that is not the program's"
	// notSettled: the row is not its twin, and for a reason that is
	// another question's. `never` and `any` are arguments of a generic
	// package only beside a declaration of the importer under the name
	// (docs/spec/83-modules.md section 6.7 does not list them; requests
	// note, D91), so the import of such a row is told another thing than
	// its twin's whatever a package means.
	notSettled = "not settled: whether never and any are arguments of a generic package"
)

// result is one row with what was made of it.
type result struct {
	row              rootnames.Row
	got, twin, alone outcome
	class            string
}

// spelledAlike is the note a message gives a type that is spelled like
// another type of the message (typechecker, spellTypes).
var spelledAlike = regexp.MustCompile(` \(type [0-9]+ of the [0-9]+ spelled this way\)`)

// placeOf is the line and the column of a diagnostic after its file.
var placeOf = regexp.MustCompile(`(\.oak):[0-9]+:[0-9]+`)

func classify(r *result) {
	// The twin of a row of the root's own text writes the name of its
	// own where the root means its declaration, and so does what it is
	// told of that text; and the two names are not of one length, so
	// what follows them on a line stands at another column.
	gotVerdict, twinVerdict := r.got.verdict, r.twin.verdict
	gotCalls, twinCalls := r.got.calls, r.twin.calls
	if r.row.Part == rootnames.ComposedName {
		// Where a message names the root's type and the builtin type of
		// its name, it says which of the two types spelled alike it
		// means; the twin's two types are spelled apart.
		gotVerdict = spelledAlike.ReplaceAllString(gotVerdict, "")
	}
	if r.row.Part == rootnames.RootOwnText || r.row.Part == rootnames.PackageOwnText || r.row.Part == rootnames.ComposedName {
		gotVerdict = placeOf.ReplaceAllString(gotVerdict, "$1")
		twinVerdict = placeOf.ReplaceAllString(strings.ReplaceAll(twinVerdict, rootnames.OwnName, r.row.Name), "$1")
		// The calls of a package's own text name its declaration, which
		// the twin has under the name of its own; and a binder of the
		// package that is spelled like its declaration is held under the
		// declaration's name in the one and under the binder's own in
		// the other, which is no other binding.
		own := strings.NewReplacer(rootnames.OwnName, r.row.Name, rootnames.Module+"/p.", "")
		calls := strings.Fields(own.Replace(twinCalls))
		sort.Strings(calls)
		twinCalls = strings.Join(calls, " ")
		calls = strings.Fields(own.Replace(gotCalls))
		sort.Strings(calls)
		gotCalls = strings.Join(calls, " ")
	}
	switch {
	case r.alone.verdict != "ok":
		r.class = rootRefused
	case r.got.verdict == "ok" && r.twin.verdict == "ok":
		switch {
		case r.got.value != r.twin.value:
			r.class = otherValue
		case r.got.theorem != r.twin.theorem:
			r.class = otherVerdict
		case gotCalls != twinCalls:
			r.class = otherBinding
		default:
			r.class = heldAccepted
		}
	case r.got.verdict == "ok":
		r.class = acceptedAlone
	case r.twin.verdict == "ok":
		r.class = refusedAlone
	case r.got.code != r.twin.code:
		r.class = otherCode
	case gotVerdict != twinVerdict:
		r.class = otherWords
	default:
		r.class = heldRefused
	}
	if r.class != heldAccepted && r.class != heldRefused && r.row.Other == rootnames.AtTheBuiltin && (r.row.Name == "never" || r.row.Name == "any") {
		r.class = notSettled
	}
	if r.class == heldAccepted {
		for _, name := range r.row.Emits {
			if !strings.Contains(r.got.c, name) {
				r.class = otherName
			}
		}
	}
}

// missingNames lists the names of a row that its emitted C does not hold.
func missingNames(r result) string {
	var missing []string
	for _, name := range r.row.Emits {
		if !strings.Contains(r.got.c, name) {
			missing = append(missing, strings.TrimSpace(name))
		}
	}
	return strings.Join(missing, ", ")
}

// emitted is the C of a module as the report compares it: without its
// comments, which hold the places of the source; with the root's own name
// where the twin has the name of its own; and without the marks the C
// backend puts on a name that a program may not spell in C or that the
// elaborator gave a package's binder. The report says where the row's
// differs from the twin's then. It is no class of the table: the C of the
// root's own declaration under a builtin's name is spelled another way
// than under any other, and that is the root's.
func emitted(c, name string) string {
	c = strings.ReplaceAll(c, rootnames.OwnName, name)
	for _, mark := range []string{"oak_id_", "oak_0_", "0fn_"} {
		c = strings.ReplaceAll(c, mark+name, name)
	}
	c = strings.ReplaceAll(c, "oak_"+name, name)
	var kept []string
	for _, line := range strings.Split(c, "\n") {
		if !strings.HasPrefix(strings.TrimSpace(line), "//") {
			kept = append(kept, line)
		}
	}
	return strings.Join(kept, "\n")
}

// firstDifference is the first line of the row's C that is not the
// twin's, "" where there is none.
func firstDifference(r result) string {
	twin := strings.Split(emitted(r.twin.c, r.row.Name), "\n")
	got := strings.Split(emitted(r.got.c, r.row.Name), "\n")
	for i := 0; i < len(got) && i < len(twin); i++ {
		if got[i] != twin[i] {
			return fmt.Sprintf("row %q, twin %q", strings.TrimSpace(got[i]), strings.TrimSpace(twin[i]))
		}
	}
	if len(got) != len(twin) {
		return fmt.Sprintf("%d lines against %d", len(got), len(twin))
	}
	return ""
}

// TestTheNamesOfTheTableAreTheCheckers holds the builtin types of the
// table to the checker's list, and the names of the library to the
// library's text.
func TestTheNamesOfTheTableAreTheCheckers(t *testing.T) {
	file, err := parser.ParseFile(token.NewFileSet(), filepath.Join("..", "..", "typechecker", "type_arguments.go"), nil, 0)
	if err != nil {
		t.Fatal(err)
	}
	checkers := map[string]bool{}
	ast.Inspect(file, func(node ast.Node) bool {
		spec, isValue := node.(*ast.ValueSpec)
		if !isValue || len(spec.Names) != 1 || spec.Names[0].Name != "builtinTypeNames" || len(spec.Values) != 1 {
			return true
		}
		literal, isLiteral := spec.Values[0].(*ast.CompositeLit)
		if !isLiteral {
			return true
		}
		for _, element := range literal.Elts {
			if pair, isPair := element.(*ast.KeyValueExpr); isPair {
				if key, isString := pair.Key.(*ast.BasicLit); isString {
					if name, err := strconv.Unquote(key.Value); err == nil {
						checkers[name] = true
					}
				}
			}
		}
		return false
	})
	// `()` is a builtin type that no identifier spells.
	delete(checkers, "()")
	if len(checkers) < 20 {
		t.Fatalf("read %d builtin types from the checker's table: the table moved", len(checkers))
	}
	tables := map[string]bool{}
	for _, name := range rootnames.BuiltinNames() {
		tables[name] = true
		if !typechecker.BuiltinType(name) {
			t.Errorf("%s is in the table and is no builtin type to the checker", name)
		}
	}
	for name := range checkers {
		if !tables[name] {
			t.Errorf("%s is a builtin type to the checker and is not in the table", name)
		}
	}
	for _, name := range rootnames.CalledBuiltinNames() {
		if !typechecker.CallBuiltinName(name) && !typechecker.LayoutQueryName(name) && !typechecker.FloatIntrinsicName(name) {
			t.Errorf("%s is in the table and is no builtin called by its name", name)
		}
	}
	queries := map[string]bool{}
	for _, name := range rootnames.QueryNames() {
		queries[name] = true
		if !typechecker.LayoutQueryName(name) && !typechecker.ReinterpretingCastName(name) {
			t.Errorf("%s is in the table and is no layout query and no reinterpreting cast", name)
		}
	}
	for _, name := range typechecker.NamedCallBuiltinNames() {
		if typechecker.ReinterpretingCastName(name) && !queries[name] {
			t.Errorf("%s is a reinterpreting cast to the checker and is not in the table", name)
		}
	}
	for _, name := range []string{"size_of", "align_of", "offset_of"} {
		if typechecker.LayoutQueryName(name) && !queries[name] {
			t.Errorf("%s is a layout query to the checker and is not in the table", name)
		}
	}
	for _, name := range rootnames.OtherLanguageNames {
		if !typechecker.BuiltinTypeName(name) && !typechecker.CompilerKnownLibrary(name) {
			t.Errorf("%s is in the table and is no name the language means in a type or before a dot", name)
		}
	}
	flat := stdlib.FlatSource() + "\n" + stdlib.TestingSource
	for _, name := range rootnames.LibraryNames {
		binds := regexp.MustCompile(`(?m)(\(|, )` + name + `: |^\s+` + name + `(: [^=\n]+)? :?= `)
		if !binds.MatchString(flat) {
			t.Errorf("%s is in the table and no function of the library's text binds it", name)
		}
	}
}

// left are the rows the table counts and does not hold, each kind with
// why. A row of the list that is its twin's fails the test, so that the
// list does not outlive what it excuses.
var left = []struct {
	rows *regexp.Regexp
	why  string
}{
	{
		regexp.MustCompile(`^called-builtin/abs/(refinement-[a-z-]+|struct)/`),
		"a floating-point intrinsic steps aside for a declaration of its name where the checker asks its scope, which is one for the program: a refinement or a record of the root under `abs` takes a package's call. Which of the root's own uses mean the declaration is the checker's to say, so the root cannot give the name up from the syntax",
	},
	{
		regexp.MustCompile(`^library-builtin/c/(refinement-[a-z-]+|struct)/`),
		"the library binds `c` as a parameter and names the compiler-known library `c`: beside a type of the root under the name both are read as the type. As for a floating-point intrinsic, the root cannot give the name up from the syntax",
	},
	{
		regexp.MustCompile(`^(root|package)-own-text/u128/refinement-below/the-(root|package)-itself/(calls-it|converts-with-it)$`),
		"the decider written in Go says another thing of a theorem whose body stops at a refinement under `u128` than at one under any other name: prove/ reads the name's spelling. Not this package's to change",
	},
	// A package's own text, where the module pass and the checker do not
	// read it as the checker reads one file (library request D103). The
	// pass renames what it takes for a use of a member of the package
	// before the checker runs, and the root's text is not renamed so.
	// Each kind is as it was before the root's declarations were kept to
	// the root: that change is the root's, and these are a package's.
	{
		regexp.MustCompile(`^package-own-text/(align_of|assert|assert_eq|f32|f64|i16|i32|i64|i8|int|len|rune|size_of|u128|u16|u32|u32_saturating_add|u64|u8|u8_trunc_u32|uint|uptr)/binding/the-package-itself/calls-it$`),
		"a binding of a package that holds no function, under a builtin's name: one file reads a call of the name as the builtin's (docs/spec/83-modules.md section 3.4, \"a binding that holds no function is never called\"); in a package the callee is renamed to the binding, and the call is refused as a call of a value that is no function",
	},
	{
		regexp.MustCompile(`^package-own-text/(bf16|f16|f32|f64|f8e4m3|f8e5m2|i16|i32|i64|i8|int|rune|u128|u16|u32|u64|u8|uint|uptr)/binding/the-package-itself/converts-with-it$`),
		"the same binding, and a conversion written with the builtin type's name",
	},
	{
		regexp.MustCompile(`^package-own-text/(any|bf16|f16|f64|f8e4m3|f8e5m2|i16|i64|i8|never|ptr|string|u128|u16|u64|u8|uptr)/binding/the-package-itself/size-of$`),
		"a binding of a package under a builtin type's name, and a layout query of that name: one file asks the builtin type's size (docs/spec/20-types.md section 11.0c); in a package the bracket is renamed to the binding, and the query gives the size of the binding's type: another value in an accepted program, at every name whose size is not that",
	},
	{
		regexp.MustCompile(`^package-own-text/(abs|align_of|assert|assert_eq|len|size_of|u32_saturating_add|u8_trunc_u32)/(another-type|sum)/the-package-itself/calls-it$`),
		"a type of a package that is no refinement, under the name of a builtin that is called by its name: one file reads the call as the builtin's, since such a type is not called by its name; in a package the callee is renamed to the type, and the call is refused",
	},
	{
		regexp.MustCompile(`^package-own-text/(align_of|assert|assert_eq|len|size_of|u32_saturating_add|u8_trunc_u32)/struct/the-package-itself/calls-it$`),
		"the same for a record. Under a floating-point intrinsic's name one file refuses the call beside a record too, so that row is its twin's",
	},
	{
		regexp.MustCompile(`^package-own-text/(align_of|size_of)/(function|refinement-[a-z-]+)/the-package-itself/calls-it$`),
		"a function or a refinement of a package under a layout query's name: one file keeps the callee of a query, the name before a type argument, for the query; in a package it is renamed to the declaration",
	},
	{
		regexp.MustCompile(`^package-own-text/Bool/(another-type|struct|sum)/the-package-itself/calls-it$`),
		"`Bool` has no constructor, and a call of the name is looked up: one file finds its own type under the name and says so; in a package the callee keeps the builtin's spelling and is an undefined name. Refused in both, in other words",
	},
	{
		regexp.MustCompile(`^package-own-text/(Bool|f32|f64|i16|i32|i64|i8|int|rune|u128|u16|u32|u64|u8|uint|uptr)/binding/the-package-itself/(a-type-argument|a-scalar-view)$`),
		"a binding of a package under a builtin type's name, and the name as the type argument of a generic function or of a reinterpreting cast: one file reads the builtin type; in a package the bracket is renamed to the binding, which is no type",
	},
	{
		regexp.MustCompile(`^package-own-text/(bf16|Bool|f16|f32|f64|f8e4m3|f8e5m2|i16|i32|i64|i8|rune|u16|u32|u64|u8)/binding/the-package-itself/the-element-of-an-owned-buffer$`),
		"the same binding, and the name as the element's type of a buffer the program owns, `c.own[u8](p, n)`: one file reads the builtin type; in a package the bracket is renamed to the binding, which is no type",
	},
	{
		regexp.MustCompile(`^package-own-text/(bf16|Bool|f16|f32|f64|f8e4m3|f8e5m2|i16|i32|i64|i8|int|ptr|rune|string|u128|u16|u32|u64|u8|uint|uptr)/binding/the-package-itself/the-element-of-a-borrowed-(view|span)$`),
		"the same for a view and a span the program borrows, `c.borrow[u8](p, n)` and `c.borrow_mut[u8](p, n)`; under a name whose builtin type no buffer carries both are refused, in other words",
	},
	{
		regexp.MustCompile(`^package-own-text/[A-Za-z0-9]+/(another-type|refinement-above|struct|sum)/the-package-itself/a-subscript$`),
		"a type of a package under a builtin type's name, and the name as a subscript: one file reads the declaration, which is no value; in a package the bracket keeps the builtin's spelling and is an undefined name. Refused in both, in other words",
	},
	{
		regexp.MustCompile(`^package-own-text/len/(binding|struct)/the-package-itself/calls-it-after-a-dot$`),
		"the call after a dot beside a binding or a record of the package under the builtin's name: in one file the declaration makes the name visible and the call is the builtin's; in a package the label is given the declaration's name, which is not called",
	},
	{
		regexp.MustCompile(`^package-own-text/u8/(another-type|binding|refinement-above|struct|sum)/the-package-itself/a-type-parameter$`),
		"a type parameter of a function of a package under the name of a declaration of the package under a builtin type's name: in one file the parameter is what the function's annotations name; in a package the parameter is renamed to the declaration and the annotations keep the builtin's name, so that an instance takes the builtin type whatever its argument is",
	},
	{
		regexp.MustCompile(`^package-own-text/len/function/the-package-itself/a-parameter-that-holds-a-function$`),
		"a function of a package under a builtin's name, and a parameter of function type under the same name in another function: one file holds both under one internal name and refuses the parameter as a second declaration; in a package the function has the package's name and the parameter is accepted",
	},
}

// leftWhy is why a row is counted and not held, "" for a row the table
// holds.
func leftWhy(label string) string {
	for _, kind := range left {
		if kind.rows.MatchString(label) {
			return kind.why
		}
	}
	return ""
}

// TestAPackageMeansWhatItMeansBesideAnyRoot holds every row of the table
// to its twin (docs/spec/83-modules.md section 3.4): the module whose
// root declares a name another text writes is told what the same module
// is told with the root's declaration under a name of its own, and gives
// what it gives. The rows of the root's own text are held the same way to
// a twin that says what the root means by the name, so that the root's
// own reading of its own text is what it was; and the same text written
// in a package is counted against the same twin, which says where a
// package's own text is not read as one file is (left).
func TestAPackageMeansWhatItMeansBesideAnyRoot(t *testing.T) {
	rows := rootnames.Rows()
	if only := os.Getenv(envOnly); only != "" {
		pattern, err := regexp.Compile(only)
		if err != nil {
			t.Fatal(err)
		}
		var kept []rootnames.Row
		for _, row := range rows {
			if pattern.MatchString(row.Label()) {
				kept = append(kept, row)
			}
		}
		rows = kept
	} else {
		if len(rows) < 9000 {
			t.Fatalf("%d rows: the table lost some", len(rows))
		}
		if os.Getenv(envLibrary) != "all" {
			var kept []rootnames.Row
			for _, row := range rows {
				if row.Sampled() {
					kept = append(kept, row)
				}
			}
			rows = kept
		}
	}
	names := map[string]bool{}
	for _, row := range rows {
		if names[row.Label()] {
			t.Fatalf("two rows are named %s", row.Label())
		}
		names[row.Label()] = true
	}
	base := t.TempDir()
	if keep := os.Getenv(envKeep); keep != "" {
		base = keep
	}
	all := &modules{base: base, made: map[string]*made{}}
	results := make([]result, len(rows))
	jobs := make(chan int)
	var wait sync.WaitGroup
	workers := runtime.GOMAXPROCS(0)
	if workers > 4 {
		workers = 4
	}
	var failed sync.Once
	var failure error
	fail := func(err error) {
		if err != nil {
			failed.Do(func() { failure = err })
		}
	}
	for w := 0; w < workers; w++ {
		wait.Add(1)
		go func() {
			defer wait.Done()
			for i := range jobs {
				row := rows[i]
				name := strings.ReplaceAll(row.Label(), "/", ".")
				results[i].row = row
				var err error
				results[i].alone, err = all.of(name+".alone", row.Alone, vet)
				fail(err)
				if results[i].alone.verdict == "ok" {
					// A row of a made name is read whole: its header
					// and its extraction with its C.
					reader := run
					if row.Part == rootnames.ComposedName {
						reader = runWhole
					}
					results[i].got, err = all.of(name+".row", row.Files, reader)
					fail(err)
					results[i].twin, err = all.of(name+".twin", row.Twin, run)
					fail(err)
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
	byPart := map[string]map[string]int{}
	var lines []string
	// otherC counts the rows that are accepted beside an accepted twin
	// and whose emitted C is not the twin's (emitted), and told the rows
	// that are told the spelling of a name the root gave up
	// (spellingSaid).
	otherC, told := 0, 0
	for _, r := range results {
		counts[r.class]++
		key := r.row.Part + " in " + r.row.Other
		if byPart[key] == nil {
			byPart[key] = map[string]int{}
		}
		byPart[key][r.class]++
		line := fmt.Sprintf("%s\t%s", r.row.Label(), r.class)
		switch r.class {
		case rootRefused:
			line += "\talone: " + r.alone.String()
		case otherBinding:
			line += fmt.Sprintf("\trow: %s\ttwin: %s\tcall: %s", r.got, r.twin, otherCall(r.got.calls, r.twin.calls))
		case otherName:
			line += fmt.Sprintf("\trow: %s\ttwin: %s\tnot in the C: %s", r.got, r.twin, missingNames(r))
		default:
			line += fmt.Sprintf("\trow: %s\ttwin: %s", r.got, r.twin)
		}
		if r.got.verdict == "ok" && r.twin.verdict == "ok" {
			if difference := firstDifference(r); difference != "" {
				otherC++
				line += "\tc: " + difference
			}
		}
		if r.got.bytes != "" {
			line += "\tbytes: " + r.got.bytes
		}
		if r.got.said != "" || r.alone.said != "" {
			told++
			line += "\tsaid: " + r.got.said + r.alone.said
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
	summary += fmt.Sprintf("; of the accepted beside an accepted twin, %d with other emitted C; %d told the internal spelling", otherC, told)
	t.Log(summary)

	if out := os.Getenv(envOut); out != "" {
		var parts []string
		for key := range byPart {
			parts = append(parts, key)
		}
		sort.Strings(parts)
		text := "# " + summary + "\n"
		for _, key := range parts {
			text += "# " + key + ":"
			var counted []string
			for class, n := range byPart[key] {
				counted = append(counted, fmt.Sprintf(" %d %s", n, class))
			}
			sort.Strings(counted)
			text += strings.Join(counted, ";") + "\n"
		}
		text += strings.Join(lines, "\n") + "\n"
		if err := os.WriteFile(out, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
		return
	}
	for _, r := range results {
		// Whatever class a row is counted in, no line it is told holds
		// the spelling of a name the root gave up (spellingSaid).
		for _, told := range []struct {
			what string
			out  outcome
		}{{"the row", r.got}, {"the root's declaration alone", r.alone}} {
			if told.out.said != "" {
				t.Errorf("%s: %s is told the internal spelling: %s", r.row.Label(), told.what, told.out.said)
			}
		}
		why := leftWhy(r.row.Label())
		switch r.class {
		case heldAccepted, heldRefused:
			if why != "" {
				t.Errorf("%s is told what its twin is told, and the table lists it as left: take it off the list\n  row:  %s\n  twin: %s", r.row.Label(), r.got, r.twin)
			}
		case rootRefused, notSettled:
		case otherName:
			t.Errorf("%s: %s: %s", r.row.Label(), r.class, missingNames(r))
		default:
			if why == "" {
				t.Errorf("%s: %s\n  row:  %s\n  twin: %s", r.row.Label(), r.class, r.got, r.twin)
			}
		}
	}
}
