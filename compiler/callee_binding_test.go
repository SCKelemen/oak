package compiler

import (
	"fmt"
	"os"
	"path/filepath"
	"reflect"
	"regexp"
	"sort"
	"strings"
	"sync"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/internal/calleebinding"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/regressions"
	"github.com/SCKelemen/oak/scanner"
)

// calleeFacts is what the compiler says of one row of the table of
// internal/calleebinding, without building anything.
type calleeFacts struct {
	// vet is "accepted", or "refused" with the phase and the codes, as
	// `oak vet` reads the program.
	vet string
	// binding is what the checker bound the row's call to: the names of
	// the bindings of every call whose callee the program spells as the
	// row's name, or "-" where the checker typed none.
	binding string
	// interpreted is what the interpreter gives for the row: 1, 2, 3, or
	// what stopped it.
	interpreted string
	// emitted says which of the row's two twins the emitted C is, up to
	// the names: "builtin", "declared", "both" where the two twins are one
	// program, "neither", or "refused" with the codes.
	emitted string
}

var calleeBindingNames = map[ast.CallBinding]string{
	ast.CallUnresolved:     "unresolved",
	ast.CallIntrinsic:      "intrinsic",
	ast.CallPackageBinding: "package",
	ast.CallValue:          "value",
	ast.CallRefinement:     "refinement",
	ast.CallSelf:           "self",
	ast.CallLibrary:        "library",
}

var calleeCode = regexp.MustCompile(`OAK-[A-Z]\d{4}`)

// calleeRefusal names the phase and the codes of a rejection.
func calleeRefusal(err error) string {
	text := err.Error()
	phase := ""
	if at := strings.Index(text, " failed:"); at > 0 && !strings.Contains(text[:at], "\n") {
		phase = text[:at]
	}
	var codes []string
	seen := map[string]bool{}
	for _, code := range calleeCode.FindAllString(text, -1) {
		if !seen[code] {
			seen[code] = true
			codes = append(codes, code)
		}
	}
	if len(codes) == 0 {
		first, _, _ := strings.Cut(text, "\n")
		if len(first) > 200 {
			first = first[:200]
		}
		return "refused (" + phase + ") " + strings.ReplaceAll(first, "\t", " ")
	}
	return "refused (" + phase + ") " + strings.Join(codes, " ")
}

// calleeCompilation is the compilation of a row's program as a command
// makes it for a file given alone.
func calleeCompilation(dir, source string) Compilation {
	return New().WithFile(filepath.Join(dir, "main.oak"), source)
}

// bindingsOf lists what the checker bound the calls of name to in a
// checked program: the calls whose callee the program spelled so.
func bindingsOf(program *ast.Program, name string) string {
	seen := map[string]bool{}
	var found []string
	walkSyntax(reflect.ValueOf(program), func(node any) bool {
		call, isCall := node.(*ast.InvocationExpression)
		if !isCall {
			return true
		}
		callee, named := call.Function.(*ast.Identifier)
		if !named || ast.SourceSpelling(callee.Value) != name {
			return true
		}
		binding := calleeBindingNames[call.CheckedBinding]
		if !seen[binding] {
			seen[binding] = true
			found = append(found, binding)
		}
		return true
	})
	if len(found) == 0 {
		return "-"
	}
	sort.Strings(found)
	return strings.Join(found, ",")
}

// interpretRow runs main of a checked program in the interpreter, which is
// what `oak prove` and a session evaluate with.
func interpretRow(model *SemanticModel) (out string) {
	defer func() {
		if r := recover(); r != nil {
			out = fmt.Sprintf("panic: %v", r)
		}
	}()
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	if e, isErr := evaluator.Eval(model.Tree.Root, env).(*object.Error); isErr {
		return "stopped: " + e.Message
	}
	result := evaluator.Eval(parser.New(layout.New(scanner.New("main()"))).ParseProgram(), env)
	if e, isErr := result.(*object.Error); isErr {
		return "stopped: " + e.Message
	}
	if integer, ok := result.(*object.Integer); ok {
		return fmt.Sprint(integer.Value - calleebinding.Alone)
	}
	return "value: " + result.Inspect()
}

var (
	cComment = regexp.MustCompile(`(?s)/\*.*?\*/|//[^\n]*|(?m)^#line[^\n]*$`)
	cToken   = regexp.MustCompile(`[A-Za-z_][A-Za-z0-9_]*|"(?:[^"\\]|\\.)*"|[0-9][A-Za-z0-9_.]*|\S`)
	cName    = regexp.MustCompile(`^[A-Za-z_]`)
)

// cTokens reads C into tokens. A member of a struct or a union is in a
// name space of its own in C, so the name of one is told from the same
// spelling used as a name of the file or of a function: it is written
// here with a dot before it. A member is a name after `.` or `->`, a name
// declared in the body of a struct or a union, and the second operand of
// offsetof.
func cTokens(code string) []string {
	tokens := cToken.FindAllString(cComment.ReplaceAllString(code, " "), -1)
	// aggregate holds, for each open brace, whether it is the body of a
	// struct or a union.
	var aggregate []bool
	pending := false
	for i, tok := range tokens {
		switch tok {
		case "struct", "union":
			// The body follows the keyword, with a tag between or not.
			if i+1 < len(tokens) && tokens[i+1] == "{" || i+2 < len(tokens) && cName.MatchString(tokens[i+1]) && tokens[i+2] == "{" {
				pending = true
			}
			continue
		case "{":
			aggregate = append(aggregate, pending)
			pending = false
			continue
		case "}":
			if len(aggregate) > 0 {
				aggregate = aggregate[:len(aggregate)-1]
			}
			continue
		}
		if !cName.MatchString(tok) || i == 0 || i+1 >= len(tokens) {
			continue
		}
		before, after := tokens[i-1], tokens[i+1]
		member := before == "." || before == "->"
		if len(aggregate) > 0 && aggregate[len(aggregate)-1] {
			member = member || after == ";" || after == "[" || after == ":" || (before == "*" && after == ")")
		}
		if i >= 4 && tokens[i-4] == "offsetof" && before == "," && after == ")" {
			member = true
		}
		if member {
			tokens[i] = "." + tok
		}
	}
	return tokens
}

// sameUpToNames reports whether two C texts are one program up to the
// names: the same tokens, with one name of the first standing wherever
// one name of the second does, and a member's name only where a member's
// does.
func sameUpToNames(a, b string) bool {
	left, right := cTokens(a), cTokens(b)
	if len(left) != len(right) {
		return false
	}
	named := func(tok string) bool { return cName.MatchString(strings.TrimPrefix(tok, ".")) }
	forward, backward := map[string]string{}, map[string]string{}
	for i := range left {
		l, r := left[i], right[i]
		if !named(l) || !named(r) {
			if l != r {
				return false
			}
			continue
		}
		if strings.HasPrefix(l, ".") != strings.HasPrefix(r, ".") {
			return false
		}
		if to, mapped := forward[l]; mapped && to != r {
			return false
		}
		if from, mapped := backward[r]; mapped && from != l {
			return false
		}
		forward[l], backward[r] = r, l
	}
	return true
}

// guarded runs one stage of the compiler, and reports a failure of the
// compiler itself as an error: one row's internal error is that row's
// cell, and the other rows go on.
func guarded[T any](stage func() (T, error)) (value T, err error) {
	defer func() {
		if r := recover(); r != nil {
			text := fmt.Sprint(r)
			if first, _, cut := strings.Cut(text, "\n"); cut {
				text = first
			}
			if len(text) > 160 {
				text = text[:160]
			}
			err = fmt.Errorf("internal failed: %s", text)
		}
	}()
	return stage()
}

// factsOfRow asks the compiler about one row.
func factsOfRow(dir string, row calleebinding.Row) calleeFacts {
	var facts calleeFacts
	source := row.Source(calleebinding.AsWritten)
	comp := calleeCompilation(dir, source)

	vetted, err := guarded(func() (*SemanticModel, error) { return comp.WithCodegenChecks().SemanticModel().Get() })
	facts.vet = "accepted"
	if err != nil {
		facts.vet = calleeRefusal(err)
	}
	checked, checkErr := guarded(func() (*SemanticModel, error) { return comp.Check().Get() })
	facts.binding, facts.interpreted = "-", "-"
	switch {
	case vetted != nil:
		facts.binding = bindingsOf(vetted.Tree.Root, row.Spelling.Name)
	case checked != nil:
		facts.binding = bindingsOf(checked.Tree.Root, row.Spelling.Name)
	}
	if checkErr != nil {
		facts.interpreted = calleeRefusal(checkErr)
	} else {
		facts.interpreted = interpretRow(checked)
	}

	emit := func(text string) (string, error) {
		return guarded(func() (string, error) { return calleeCompilation(dir, text).EmitC().Get() })
	}
	emitted, err := emit(source)
	if err != nil {
		facts.emitted = calleeRefusal(err)
		return facts
	}
	builtin, builtinErr := emit(row.Source(calleebinding.BuiltinTwin))
	declared, declaredErr := emit(row.Source(calleebinding.DeclaredTwin))
	if dump := os.Getenv("OAK_CALLEE_BINDING_DUMP"); dump != "" {
		name := filepath.Join(dump, strings.NewReplacer("/", "__", "[", "_", "]", "_").Replace(row.ID()))
		_ = os.WriteFile(name+".oak", []byte(source), 0o644)
		_ = os.WriteFile(name+".c", []byte(emitted), 0o644)
		_ = os.WriteFile(name+".builtin.c", []byte(builtin), 0o644)
		_ = os.WriteFile(name+".declared.c", []byte(declared), 0o644)
	}
	isBuiltin := builtinErr == nil && sameUpToNames(emitted, builtin)
	isDeclared := declaredErr == nil && sameUpToNames(emitted, declared)
	switch {
	case isBuiltin && isDeclared:
		facts.emitted = "both"
	case isBuiltin:
		facts.emitted = "builtin"
	case isDeclared:
		facts.emitted = "declared"
	default:
		facts.emitted = "neither"
		if builtinErr != nil {
			facts.emitted += " (the builtin's twin does not build)"
		}
	}
	return facts
}

// TestCalleeBindingFacts writes what the compiler says of every row of the
// table to the file OAK_CALLEE_BINDING_OUT names, one line a row, and the
// programs to the directory OAK_CALLEE_BINDING_PROGRAMS names. With
// OAK_CALLEE_BINDING_ROWS, a regular expression, only the rows whose name
// matches.
func TestCalleeBindingFacts(t *testing.T) {
	out := os.Getenv("OAK_CALLEE_BINDING_OUT")
	if out == "" {
		t.Skip("set OAK_CALLEE_BINDING_OUT to a file for the table of rows")
	}
	rows := calleebinding.Rows()
	if pattern := os.Getenv("OAK_CALLEE_BINDING_ROWS"); pattern != "" {
		match := regexp.MustCompile(pattern)
		var kept []calleebinding.Row
		for _, row := range rows {
			if match.MatchString(row.ID()) {
				kept = append(kept, row)
			}
		}
		rows = kept
	}
	lines := make([]string, len(rows))
	var group sync.WaitGroup
	slots := make(chan struct{}, 6)
	for i, row := range rows {
		group.Add(1)
		slots <- struct{}{}
		go func() {
			defer group.Done()
			defer func() { <-slots }()
			dir := filepath.Join(t.TempDir(), fmt.Sprint(i))
			if err := os.MkdirAll(dir, 0o755); err != nil {
				t.Error(err)
				return
			}
			facts := factsOfRow(dir, row)
			lines[i] = strings.Join([]string{row.ID(), row.Spelling.Family, facts.vet, facts.binding, facts.interpreted, facts.emitted}, "\t")
		}()
	}
	group.Wait()
	if err := os.WriteFile(out, []byte(strings.Join(lines, "\n")+"\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if programs := os.Getenv("OAK_CALLEE_BINDING_PROGRAMS"); programs != "" {
		for _, row := range rows {
			name := strings.NewReplacer("/", "__", "[", "_", "]", "_").Replace(row.ID())
			if err := os.WriteFile(filepath.Join(programs, name+".oak"), []byte(row.Source(calleebinding.AsWritten)), 0o644); err != nil {
				t.Fatal(err)
			}
		}
	}
	t.Logf("%d rows written to %s", len(rows), out)
}

// calleeAudit counts, in the tree a build hands the emitter, the calls
// whose callee is a name, by what the checker bound them to. A call no
// checker bound is counted under its callee.
type calleeAudit struct {
	bound      map[string]int
	unresolved map[string]int
}

func auditCallees(program *ast.Program, audit *calleeAudit) {
	walkSyntax(reflect.ValueOf(program), func(node any) bool {
		if fn, isFunction := node.(*ast.FunctionStatement); isFunction && len(fn.TypeParams) != 0 {
			// The declaration of a template, which a body keeps beside
			// its instances: no checker types it and no lane lowers it.
			return false
		}
		call, isCall := node.(*ast.InvocationExpression)
		if !isCall {
			return true
		}
		callee, named := call.Function.(*ast.Identifier)
		if !named {
			return true
		}
		audit.bound[calleeBindingNames[call.CheckedBinding]]++
		if call.CheckedBinding == ast.CallUnresolved {
			audit.unresolved[ast.SourceSpelling(callee.Value)]++
		}
		return true
	})
}

// TestCalleeAuditCorpus reads every case of the regression corpus the
// front end accepts, as a build lowers it, and counts the calls by their
// binding.
func TestCalleeAuditCorpus(t *testing.T) {
	if os.Getenv("OAK_CALLEE_AUDIT") == "" {
		t.Skip("set OAK_CALLEE_AUDIT=1 for the count of calls by binding over the corpus and the library")
	}
	cases, err := regressions.LoadCases(libraryMarkCorpus)
	if err != nil {
		t.Fatal(err)
	}
	audit := &calleeAudit{bound: map[string]int{}, unresolved: map[string]int{}}
	programs, refused := 0, 0
	lower := func(comp Compilation) bool {
		comp.options.InlineHelpers = true
		lowered, err := comp.Lower().Get()
		if err != nil {
			return false
		}
		auditCallees(lowered.Root, audit)
		return true
	}
	for _, c := range cases {
		if !c.Frontend.Accept {
			continue
		}
		comp, err := libraryMarkCompilation(c.Path)
		if err != nil {
			t.Fatal(err)
		}
		if lower(comp) {
			programs++
		} else {
			refused++
		}
	}
	source, packages := libraryMarkLibrarySource()
	if !lower(New().WithSessionSources(t.TempDir(), map[string]string{"main.oak": source + "\nmain: (): i32 = 0\n"})) {
		t.Errorf("the program that imports the %d packages of the library does not lower", packages)
	}
	t.Logf("%d programs of the corpus (%d not lowered) and the library: calls by binding %v; without a binding, by callee: %v", programs, refused, audit.bound, audit.unresolved)
}

// typeFacts is what the compiler says of one row of the second table of
// internal/calleebinding, without building anything.
type typeFacts struct {
	// vet and interpreted are as in calleeFacts.
	vet, interpreted string
	// emitted compares the emitted C with that of the same program under
	// a name that is no builtin type's: "same", "differs", or "refused"
	// with the codes; "-" for a row that writes the name where a type
	// stands, whose program under another name is another program.
	emitted string
}

func factsOfTypeRow(dir string, row calleebinding.TypeRow) typeFacts {
	var facts typeFacts
	source := row.Source(row.Type.Name)
	comp := calleeCompilation(dir, source)
	_, err := guarded(func() (*SemanticModel, error) { return comp.WithCodegenChecks().SemanticModel().Get() })
	facts.vet = "accepted"
	if err != nil {
		facts.vet = calleeRefusal(err)
	}
	checked, checkErr := guarded(func() (*SemanticModel, error) { return comp.Check().Get() })
	if checkErr != nil {
		facts.interpreted = calleeRefusal(checkErr)
	} else {
		facts.interpreted = interpretRow(checked)
	}
	emit := func(text string) (string, error) {
		return guarded(func() (string, error) { return calleeCompilation(dir, text).EmitC().Get() })
	}
	emitted, err := emit(source)
	switch {
	case err != nil:
		facts.emitted = calleeRefusal(err)
	case calleebinding.Written(row.Use):
		facts.emitted = "-"
	default:
		twin, twinErr := emit(row.Source(calleebinding.Twin))
		switch {
		case twinErr != nil:
			facts.emitted = "differs (the twin does not build)"
		case sameUpToNames(emitted, twin):
			facts.emitted = "same"
		default:
			facts.emitted = "differs"
		}
		if dump := os.Getenv("OAK_CALLEE_BINDING_DUMP"); dump != "" {
			name := filepath.Join(dump, strings.NewReplacer("/", "__").Replace(row.ID()))
			_ = os.WriteFile(name+".oak", []byte(source), 0o644)
			_ = os.WriteFile(name+".c", []byte(emitted), 0o644)
			_ = os.WriteFile(name+".twin.c", []byte(twin), 0o644)
		}
	}
	return facts
}

// TestCalleeTypeFacts writes what the compiler says of every row of the
// second table to the file OAK_CALLEE_TYPES_OUT names, and the programs,
// numbered, with their index, to the directory OAK_CALLEE_TYPES_PROGRAMS
// names.
func TestCalleeTypeFacts(t *testing.T) {
	out := os.Getenv("OAK_CALLEE_TYPES_OUT")
	if out == "" {
		t.Skip("set OAK_CALLEE_TYPES_OUT to a file for the table of rows")
	}
	rows := calleebinding.TypeRows()
	if pattern := os.Getenv("OAK_CALLEE_BINDING_ROWS"); pattern != "" {
		match := regexp.MustCompile(pattern)
		var kept []calleebinding.TypeRow
		for _, row := range rows {
			if match.MatchString(row.ID()) {
				kept = append(kept, row)
			}
		}
		rows = kept
	}
	lines := make([]string, len(rows))
	var group sync.WaitGroup
	slots := make(chan struct{}, 6)
	for i, row := range rows {
		group.Add(1)
		slots <- struct{}{}
		go func() {
			defer group.Done()
			defer func() { <-slots }()
			dir := filepath.Join(t.TempDir(), fmt.Sprint(i))
			if err := os.MkdirAll(dir, 0o755); err != nil {
				t.Error(err)
				return
			}
			facts := factsOfTypeRow(dir, row)
			lines[i] = strings.Join([]string{row.ID(), row.Declared, facts.vet, facts.interpreted, facts.emitted}, "\t")
		}()
	}
	group.Wait()
	if err := os.WriteFile(out, []byte(strings.Join(lines, "\n")+"\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if programs := os.Getenv("OAK_CALLEE_TYPES_PROGRAMS"); programs != "" {
		var index strings.Builder
		for i, row := range rows {
			name := fmt.Sprintf("t%05d", i)
			fmt.Fprintf(&index, "%s\t%s\n", name, row.ID())
			if err := os.WriteFile(filepath.Join(programs, name+".oak"), []byte(row.Source(row.Type.Name)), 0o644); err != nil {
				t.Fatal(err)
			}
		}
		if err := os.WriteFile(filepath.Join(programs, "index.tsv"), []byte(index.String()), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	t.Logf("%d rows written to %s", len(rows), out)
}
