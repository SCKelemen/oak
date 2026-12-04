package compiler

import (
	"crypto/sha256"
	"encoding/hex"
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
	"github.com/SCKelemen/oak/codegen"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/internal/calleebinding"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/regressions"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/typechecker"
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
	// emitted says which of the row's two twins the function that holds
	// the call is in the emitted C, up to the names: "builtin",
	// "declared", "both" where the two twins are one program, "neither",
	// or "refused" with the phase and the codes.
	emitted string
	// failClosed is the first name in the emitted C that the emitter wrote
	// for something it could not emit, or "".
	failClosed string
	// unit names the emitted C of the row's program by its digest, or is
	// "-" where the row is refused. Two compilers that give a row the
	// same unit build the same program of it.
	unit string
}

// unitDigest names emitted C by the beginning of its SHA-256, without
// the directory the program was compiled in, which its line directives
// name.
func unitDigest(code, dir string) string {
	sum := sha256.Sum256([]byte(strings.ReplaceAll(code, dir, "")))
	return hex.EncodeToString(sum[:6])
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

var (
	// cRefinement is the definition of a refinement in emitted C: its
	// base's typedef, followed by its guard.
	cRefinement = regexp.MustCompile(`(?m)^typedef (\w+) (oak_\w+);\nstatic inline (oak_\w+) oak_refine_`)
	// cRowFunction is the first line of the definition of a function a
	// row is made of: the row itself, the function that holds the call
	// where the row calls one, and an instance of it.
	cRowFunction = regexp.MustCompile(`^(?:OAK_INLINE |OAK_PRIVATE )?(.*\boak_(row|inner|tail)0\w*\(.*\) \{)$`)
	// cRowBinding is the definition of the binding of the package a row
	// initializes with its call.
	cRowBinding = regexp.MustCompile(`^static .*\bg0\b.*=`)
)

// rowC is the part of emitted C that a row's call stands in: the
// definition of the function that holds the call, without its linkage,
// and of the binding of the package the row initializes with it. A
// refinement is written as its base, which is what its name is in C.
//
// The rest of the unit is not compared. A declaration under a builtin's
// name changes it in ways that are no part of what a call means: the
// loader brings the library's validator in for a program that spells
// is_valid_utf8, whatever the name is bound to, and a function whose local
// or parameter has the name of a builtin it calls is no leaf to the
// inliner, so it keeps its own linkage and its caller keeps the call
// (discipline.InlineHelperShape).
func rowC(code string) string {
	for _, refinement := range cRefinement.FindAllStringSubmatch(code, -1) {
		if refinement[2] == refinement[3] {
			code = regexp.MustCompile(`\b`+regexp.QuoteMeta(refinement[2])+`\b`).ReplaceAllString(code, refinement[1])
		}
	}
	// The function that holds the call: the one the row calls where it
	// calls one, and the row itself otherwise.
	functions := map[string]string{}
	var bindings strings.Builder
	holder, inside := "", false
	for _, line := range strings.Split(code, "\n") {
		switch {
		case inside:
			functions[holder] += line + "\n"
			inside = line != "}"
		case cRowBinding.MatchString(line):
			bindings.WriteString(line + "\n")
		default:
			if definition := cRowFunction.FindStringSubmatch(line); definition != nil {
				holder, inside = definition[2], true
				functions[holder] += definition[1] + "\n"
			}
		}
	}
	for _, name := range []string{"inner", "tail", "row"} {
		if text := functions[name]; text != "" {
			return bindings.String() + text
		}
	}
	return bindings.String()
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
	facts.unit = "-"
	emitted, err := emit(source)
	if err != nil {
		facts.emitted = calleeRefusal(err)
		return facts
	}
	facts.failClosed = codegen.FailClosedName(emitted)
	facts.unit = unitDigest(emitted, dir)
	builtin, builtinErr := emit(row.Source(calleebinding.BuiltinTwin))
	declared, declaredErr := emit(row.Source(calleebinding.DeclaredTwin))
	if dump := os.Getenv("OAK_CALLEE_BINDING_DUMP"); dump != "" {
		name := filepath.Join(dump, strings.NewReplacer("/", "__", "[", "_", "]", "_").Replace(row.ID()))
		_ = os.WriteFile(name+".oak", []byte(source), 0o644)
		_ = os.WriteFile(name+".c", []byte(emitted), 0o644)
		_ = os.WriteFile(name+".builtin.c", []byte(builtin), 0o644)
		_ = os.WriteFile(name+".declared.c", []byte(declared), 0o644)
	}
	isBuiltin := builtinErr == nil && sameUpToNames(rowC(emitted), rowC(builtin))
	isDeclared := declaredErr == nil && sameUpToNames(rowC(emitted), rowC(declared))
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

// eachRow runs ask for the rows numbered below count, a few at a time, and
// hands each a directory of its own.
func eachRow(t *testing.T, count int, ask func(i int, dir string)) {
	t.Helper()
	var group sync.WaitGroup
	slots := make(chan struct{}, 4)
	root := t.TempDir()
	for i := 0; i < count; i++ {
		group.Add(1)
		slots <- struct{}{}
		go func() {
			defer group.Done()
			defer func() { <-slots }()
			dir := filepath.Join(root, fmt.Sprint(i))
			if err := os.MkdirAll(dir, 0o755); err != nil {
				t.Error(err)
				return
			}
			ask(i, dir)
		}()
	}
	group.Wait()
}

// calleeRowsOutsideTheRule are the rows a defect of another stage keeps
// from what the rule says, each with the defect. The defect is repaired
// where its stage is (the source inliner, with the rewrites after the
// check), on a change that lands beside this one in an order nobody
// fixed: a recorded row may fail as recorded or hold the rule, and the
// test says which, so that the record goes once every row holds it.
var calleeRowsOutsideTheRule = map[string]string{
	"u32_checked_add/package-fn/statement": "a helper whose tail is a variant of a generic sum, called where nothing reads its value: the source inliner puts the tail there without the type its declared result gave it, the check of the expanded program refuses it, and every build of a program `oak vet` accepts ends on OAK-I0001, under any name",
	"u8_checked_u32/package-fn/statement":  "the same defect of the source inliner",
}

// A call means what the checker bound it to, in the emitted C as in the
// interpreter (docs/spec/83-modules.md section 3.4, library request D58).
//
// Each row of internal/calleebinding calls a name the checker gives a
// meaning without a declaration, where the program declares something
// under that name: a local, a parameter, the binder of an arm, a function
// of the body or of the package, a type, a refinement, a module, a type
// parameter, a method, a field, a variant. Every spelling the checker
// knows, under every kind, in the positions a call can stand in. For each
// row the test asks three stages that do not consult each other: the
// checker, for what it bound the call to; the interpreter, which `oak
// prove` and a session evaluate with, for the value; and the C backend,
// for the function that holds the call, which is compared with the same
// function of the row's two twins. One twin declares the row's
// declaration under another name, so its call can only be the builtin's;
// the other spells the callee that way too, so its call can only be the
// declaration's.
//
// The rule: a row `oak vet` accepts is one the code generator accepts,
// its C holds no name the emitter writes for what it cannot emit, and the
// three stages agree, the builtin for a call the checker bound to the
// builtin and the declaration for a call it bound to the declaration. A
// row `oak vet` refuses is refused by the code generator in the same
// phase with the same codes.
//
// What the C cannot say: where the builtin is itself emitted as a call of
// a helper with the row's arguments, a conversion or a checked operation
// beside a function of the body or of the package, the two twins are one
// program up to the names, and the comparison holds for either reading.
// Close to six hundred rows are so. The interpreter's value tells the two
// readings apart there, and the table that runs through the commands
// builds those rows.
//
// Before the emitter read the binding, the rows that hold a function in a
// local, a parameter or the binder of an arm named `int`, `uint`, `ptr`
// or `uptr` called that function in the built program, where the checker
// had typed the call as the builtin's constructor and `oak prove` decided
// the theorem that says so. Under `string` the built program called the
// function as well, and so does the interpreter, which has no builtin of
// that name.
//
// OAK_CALLEE_BINDING_OUT names a file to write the rows to, one line a
// row, which is the table the commands are then run on
// (OAK_CALLEE_BINDING_ROWS, a regular expression, keeps the rows whose
// name matches). A line ends with the digest of the row's emitted C: two
// compilers that agree on a line build the same program of the row.
func TestACallMeansWhatTheCheckerBoundIt(t *testing.T) {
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
	facts := make([]calleeFacts, len(rows))
	eachRow(t, len(rows), func(i int, dir string) { facts[i] = factsOfRow(dir, rows[i]) })
	if out := os.Getenv("OAK_CALLEE_BINDING_OUT"); out != "" {
		var lines strings.Builder
		for i, row := range rows {
			f := facts[i]
			fmt.Fprintf(&lines, "%s\t%s\t%s\t%s\t%s\t%s\t%s\n", row.ID(), row.Spelling.Family, f.vet, f.binding, f.interpreted, f.emitted, f.unit)
		}
		if err := os.WriteFile(out, []byte(lines.String()), 0o644); err != nil {
			t.Fatal(err)
		}
	}

	counts := map[string]int{}
	outside, held := map[string]bool{}, map[string]bool{}
	for i, row := range rows {
		f := facts[i]
		fail := func(format string, args ...any) {
			if _, recorded := calleeRowsOutsideTheRule[row.ID()]; recorded {
				outside[row.ID()] = true
				return
			}
			t.Errorf("%s: %s\n  oak vet: %s; bound: %s; interpreted: %s; emitted: %s\n%s", row.ID(), fmt.Sprintf(format, args...),
				f.vet, f.binding, f.interpreted, f.emitted, row.Source(calleebinding.AsWritten))
		}
		if f.vet != "accepted" {
			counts["refused"]++
			if f.emitted != f.vet {
				fail("`oak vet` and the code generator do not refuse it alike")
			}
			continue
		}
		if strings.HasPrefix(f.emitted, "refused") {
			fail("`oak vet` accepts it and the code generator refuses it")
			continue
		}
		if f.failClosed != "" {
			fail("`oak vet` accepts it and its C holds %s, which the emitter writes for what it cannot emit", f.failClosed)
			continue
		}
		// What the checker bound the call to, and so what the other two
		// stages give. A call the checker rewrote to another callee, the
		// instance of a generic function or the conversion to a type
		// parameter's argument, is no longer spelled as the row spells
		// it: such a row declares a callable or a type under the name,
		// and its call is the declaration's.
		reading, value := "", ""
		switch f.binding {
		case "intrinsic":
			reading, value = "builtin", "1"
		case "value", "package", "self":
			reading, value = "declared", "2"
		case "refinement":
			reading, value = "declared", "2"
			if row.Kind == calleebinding.RefinementTrap {
				value = "stopped: assertion failed"
			}
		case "-":
			switch {
			case row.Kind == calleebinding.GenericFn:
				reading, value = "declared", "2"
			case row.Kind == calleebinding.TypeParameter:
				reading, value = "declared", f.interpreted
			default:
				// A claim the compiler decided and took out of the tree.
				reading, value = "builtin", "1"
			}
		default:
			fail("the calls of the name are bound in more ways than one")
			continue
		}
		counts[f.binding+" "+reading]++
		if f.emitted != reading && f.emitted != "both" {
			fail("the checker bound the call to the %s, and the C of the function that holds it is not that twin's", reading)
			continue
		}
		if f.interpreted != value {
			fail("the checker bound the call to the %s, and the interpreter gives %s", reading, f.interpreted)
			continue
		}
		if _, recorded := calleeRowsOutsideTheRule[row.ID()]; recorded {
			held[row.ID()] = true
		}
	}
	if os.Getenv("OAK_CALLEE_BINDING_ROWS") != "" {
		return
	}
	for id := range calleeRowsOutsideTheRule {
		switch {
		case held[id]:
			t.Logf("%s holds the rule: its line of calleeRowsOutsideTheRule can go", id)
		case !outside[id]:
			t.Errorf("%s is recorded as a row outside the rule and the table has no such row", id)
		}
	}
	// The table is the rule's evidence only while it holds both readings.
	for _, want := range []string{"refused", "intrinsic builtin", "value declared", "package declared", "refinement declared"} {
		if counts[want] < 100 {
			t.Errorf("%d rows are %q: the table no longer holds this reading in numbers", counts[want], want)
		}
	}
	t.Logf("%d rows: %v", len(rows), counts)
}

// calleeAudit counts, in the tree a build hands the emitter, the calls
// whose callee is a name, by what the checker bound them to. A call
// without a binding is counted under its callee, by what it is: one the
// rewrite of an operator wrote; one the checker did not type, in an arm
// of a match in an instance of a generic function; another the checker
// did not type; or one it typed and did not bind.
type calleeAudit struct {
	bound      map[string]int
	operators  map[string]int
	instances  map[string]int
	unresolved map[string]int
	untyped    map[string]int
	misspelled map[string]int
}

func newCalleeAudit() *calleeAudit {
	return &calleeAudit{bound: map[string]int{}, operators: map[string]int{}, instances: map[string]int{},
		unresolved: map[string]int{}, untyped: map[string]int{}, misspelled: map[string]int{}}
}

// Where a call stands, for the audit: the one arm the checker does not
// check is an arm of a match in an instance of a generic function.
const (
	outsideAnInstance = iota
	inAnInstance
	inAnArmOfAnInstance
)

func auditCallees(program *ast.Program, tc *typechecker.TypeChecker, audit *calleeAudit) {
	var walk func(root reflect.Value, where int)
	walk = func(root reflect.Value, where int) {
		walkSyntax(root, func(node any) bool {
			switch node := node.(type) {
			case *ast.FunctionStatement:
				if len(node.TypeParams) != 0 {
					// The declaration of a template, which a body keeps
					// beside its instances: no checker types it and no
					// lane lowers it.
					return false
				}
				if _, isInstance := ast.InstanceNamed(node.Name.Value); isInstance && where == outsideAnInstance {
					walk(reflect.ValueOf(node), inAnInstance)
					return false
				}
			case *ast.MatchArm:
				if where == inAnInstance && node.Body != nil {
					walk(reflect.ValueOf(node.Body), inAnArmOfAnInstance)
					return false
				}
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
			if call.CheckedBinding != ast.CallUnresolved {
				return true
			}
			spelled := ast.SourceSpelling(callee.Value)
			if written, resolved := tc.OperatorCallee(call.Token); resolved && written == callee.Value {
				// The checker resolved the operator at this place to the
				// function, and the rewrite wrote the call of it. The
				// emitter reads the name it wrote, so that name is no
				// builtin's.
				if builtinSpelling(callee.Value) {
					audit.misspelled[callee.Value]++
				}
				audit.operators[spelled]++
				return true
			}
			typed := tc.Env().CheckedExpressionType(call) != nil
			if tok, positioned := ast.ExpressionToken(call); positioned && !typed {
				_, typed = tc.ExpressionTypeAt(tok)
			}
			switch {
			case typed:
				audit.unresolved[spelled]++
			case where == inAnArmOfAnInstance:
				audit.instances[spelled]++
			default:
				audit.untyped[spelled]++
			}
			return true
		})
	}
	walk(reflect.ValueOf(program), outsideAnInstance)
}

// held reports what of an audit the emitter cannot read right: the calls
// without a binding that are neither the rewrite of an operator's nor in
// an arm of a match in an instance of a generic function, where the one
// arm the checker does not check stands.
func (audit *calleeAudit) held() []string {
	var out []string
	for name, count := range audit.unresolved {
		out = append(out, fmt.Sprintf("%d calls of %s that the checker typed carry no binding", count, name))
	}
	for name, count := range audit.untyped {
		out = append(out, fmt.Sprintf("%d calls of %s that the checker did not type stand outside every arm of a match in an instance of a generic function", count, name))
	}
	for name, count := range audit.misspelled {
		out = append(out, fmt.Sprintf("%d calls that the rewrite of an operator wrote are spelled %s, a builtin's name,", count, name))
	}
	sort.Strings(out)
	return out
}

// builtinSpelling reports a name the checker gives a meaning in a call
// without a declaration of the program.
func builtinSpelling(name string) bool {
	return typechecker.CallBuiltinName(name) || typechecker.ConstructorTypeName(name) ||
		typechecker.LayoutQueryName(name) || typechecker.FloatIntrinsicName(name) ||
		name == "core_index" || name == "core_slice"
}

// The emitter reads what a call is a call of from the checker's binding
// (codegen/callee.go), so every call it is handed has to carry one, or be
// one of the two it is known to read without. This lowers every case of
// the regression corpus the front end accepts, and the program that
// imports the whole library, as a build does, and reads every call whose
// callee is a name.
//
// A pass writes one call behind the checker without a binding: the
// rewrite of an operator the program binds to a function writes a call of
// that function (compiler/operators.go), which the emitter reads as a
// call of a declaration. The checker resolved the operator, and is asked
// here that it did.
//
// The checker leaves one call untyped: a call in the arm of a variant
// that an instance of a generic function excludes, which is the arm of
// another instance (docs/spec/35-pattern-analysis.md section 7.1). The arm
// is still handed to the emitter, which reads a call in it by its
// spelling (codegen.untypedBuiltin). It left more: the body of every arm
// that a match rules out, until it checked them (library request D60).
// What is told here of such a call is where it stands, in an arm of a
// match in an instance of a generic function; that the instance excludes
// the arm's variant is the checker's to know.
//
// No other call reaches the emitter without a binding. One the checker
// typed would be read by a spelling where the checker had a scope, which
// is how a builtin's call was lost before the checker's rewrites of a
// layout query and of a reinterpretation carried their binding. One it
// did not type anywhere else is a place the checker leaves unread that
// nothing says it does.
func TestEveryCallTheEmitterReadsIsBound(t *testing.T) {
	cases, err := regressions.LoadCases(libraryMarkCorpus)
	if err != nil {
		t.Fatal(err)
	}
	audit := newCalleeAudit()
	programs, refused := 0, 0
	lower := func(comp Compilation) bool {
		comp.options.InlineHelpers = true
		lowered, err := comp.Lower().Get()
		if err != nil {
			return false
		}
		auditCallees(lowered.Root, lowered.Model.TypeChecker, audit)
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
	if !lower(New().WithSessionSources(t.TempDir(), map[string]string{"main.oak": source}).WithImportsBeforeUse()) {
		t.Errorf("the program that imports the %d packages of the library does not lower", packages)
	}
	for _, what := range audit.held() {
		t.Errorf("%s and reach the emitter, which reads such a call by its spelling (codegen/callee.go)", what)
	}
	if audit.bound["intrinsic"] == 0 || audit.bound["package"] == 0 || audit.bound["value"] == 0 {
		t.Errorf("the corpus and the library hold no call of some binding: %v", audit.bound)
	}
	if len(audit.operators) == 0 {
		t.Error("the corpus and the library hold no operator that the program binds to a function: the call a pass writes without a binding is no longer shown")
	}
	if len(audit.instances) == 0 {
		t.Error("the corpus holds no call in the arm of a variant that an instance of a generic function excludes: the call the checker does not type is no longer shown")
	}
	t.Logf("%d programs of the corpus (%d not lowered) and the library: calls by binding %v; without a binding, by callee: written by the rewrite of an operator %v, not typed in an arm of an instance of a generic function %v",
		programs, refused, audit.bound, audit.operators, audit.instances)
}

// An arm of a match that the scrutinee's narrowing rules out (OAK-T0203)
// or that earlier arms cover (OAK-T0202) is accepted, with a warning, and
// is part of the program a build is handed: the emitter writes it, as
// code that never runs. The checker checks its body as the body of any
// arm (docs/spec/35-pattern-analysis.md section 7.1, library request
// D60), so a call in it carries what the checker bound it to, and the
// emitter reads that (codegen/callee.go).
//
// The checker used to leave the body of such an arm unread. A call in it
// had no type and no binding, and an emitter that reads bindings had
// nothing to read: `u32(0)` there was written as a call of the name, and
// every build of a program `oak vet` accepts stopped in the C compiler,
// where the same program had built while the emitter compared spellings.
// So the emitter reads a call without a binding by its spelling, and was
// held to the old emitter's C for the call of every name of the table of
// this file, under every kind of declaration, in five positions of such
// an arm: 134,923 programs, compared once. With these arms checked that
// comparison has no subject left in them: read again, no program of the
// 134,923 that `oak vet` accepts holds a call of its name without a
// binding. What holds them now is the checker's rule, with this test and
// the table's calls in such an arm on this side of it
// (TestACallOfTheTableInAnArmThatIsNeverTakenIsBound). The emitter's
// reading by spelling stays for the one arm the checker still leaves
// unread (TestACallInTheArmOfAnotherInstanceIsBuilt).
//
// The programs are the ones that showed the defect, one of each kind. In
// four the call is bound and built. Three were accepted while their arm
// went unread and are refused now, as the same call is in an arm that is
// taken: under a local that holds a function, the name of a primitive
// type is still the type's (docs/spec/83-modules.md section 3.4), and the
// call is the constructor, which the compiled lanes have no lowering for
// or the type has none of.
func TestACallInAnArmThatIsNeverTakenIsBound(t *testing.T) {
	const preamble = "Opt: type = None | Some: u32\nseven: (v: u32): u32 = v + 7\n"
	for _, c := range []struct {
		name string
		// source declares f, whose match holds the call in an arm that is
		// never taken, and taken is the same with the call in an arm that
		// is: the two are refused alike.
		source, taken string
		// callee is the name called in the arm and bound what the checker
		// binds the call to.
		callee, bound string
		// code and says are the refusal of a program the checker refuses.
		code, says string
	}{
		{name: "a constructor in an arm the narrowing rules out",
			source: "f: (o: Opt): u32 = o ? .Some(k) => (o ? .Some(j) => j + 2 | .None => u32(0)) | .None => u32(7)\nmain: (): i32 = i32(u8_trunc_u32(f(.Some(40))))\n",
			callee: "u32", bound: "intrinsic"},
		{name: "a length and a conversion in an arm the narrowing rules out",
			source: "f: (o: Opt, v: [4]u8): u32 = o ? .Some(k) => (o ? .Some(j) => j + 2 | .None => len(v) + u32_trunc_u64(u64(k))) | .None => u32(7)\nmain: (): i32 = i32(u8_trunc_u32(f(.Some(40), [1, 2, 3, 4])))\n",
			callee: "len", bound: "intrinsic"},
		{name: "a constructor in an arm that earlier arms cover",
			source: "f: (o: Opt): u32 = o ? .Some(k) => k + 2 | .None => u32(7) | .None => u32(0)\nmain: (): i32 = i32(u8_trunc_u32(f(.Some(40))))\n",
			callee: "u32", bound: "intrinsic"},
		{name: "a float intrinsic's name beside a parameter that holds a function",
			source: "f: (o: Opt, sqrt: (u32) -> u32): u32 = o ? .Some(k) => (o ? .Some(j) => j + 2 | .None => sqrt(5)) | .None => u32(7)\nmain: (): i32 = i32(u8_trunc_u32(f(.Some(40), seven)))\n",
			callee: "sqrt", bound: "value"},
		{name: "the name of a machine-sized type beside a local that holds a function",
			source: "f: (o: Opt): u32 {\n  uint: (u32) -> u32 = seven\n  o ? .Some(k) => (o ? .Some(j) => j + 2 | .None => uint(5)) | .None => u32(7)\n}\nmain: (): i32 = i32(u8_trunc_u32(f(.Some(40))))\n",
			taken:  "f: (o: Opt): u32 {\n  uint: (u32) -> u32 = seven\n  o ? .Some(k) => k + 2 | .None => uint(5)\n}\nmain: (): i32 = i32(u8_trunc_u32(f(.Some(40))))\n",
			code:   "OAK-T1105", says: "uint(...) is the builtin constructor here, and the compiled lanes have no lowering for it"},
		{name: "the name of a string beside a local that holds a function",
			source: "f: (o: Opt): u32 {\n  string: (u32) -> u32 = seven\n  o ? .Some(k) => (o ? .Some(j) => j + 2 | .None => string(5)) | .None => u32(7)\n}\nmain: (): i32 = i32(u8_trunc_u32(f(.Some(40))))\n",
			taken:  "f: (o: Opt): u32 {\n  string: (u32) -> u32 = seven\n  o ? .Some(k) => k + 2 | .None => string(5)\n}\nmain: (): i32 = i32(u8_trunc_u32(f(.Some(40))))\n",
			code:   "OAK-T0000", says: "does not implement Castable[string]"},
		{name: "the name of a storage format beside a local that holds a function, in an arm that earlier arms cover",
			source: "f: (o: Opt): u32 {\n  f16: (u32) -> u32 = seven\n  o ? .Some(k) => k + 2 | .None => u32(7) | .None => f16(5)\n}\nmain: (): i32 = i32(u8_trunc_u32(f(.Some(40))))\n",
			taken:  "f: (o: Opt): u32 {\n  f16: (u32) -> u32 = seven\n  o ? .Some(k) => k + 2 | .None => f16(5)\n}\nmain: (): i32 = i32(u8_trunc_u32(f(.Some(40))))\n",
			code:   "OAK-T0000", says: "f16 has no constructor"},
	} {
		t.Run(c.name, func(t *testing.T) {
			comp := calleeCompilation(t.TempDir(), preamble+c.source)
			vetted, err := comp.WithCodegenChecks().SemanticModel().Get()
			if c.code != "" {
				if err == nil {
					t.Fatalf("`oak vet` accepts the program, want %s: the body of the arm is no longer checked, or the call there is no longer the builtin's", c.code)
				}
				if got := calleeRefusal(err); !strings.Contains(got, c.code) || !strings.Contains(err.Error(), c.says) {
					t.Fatalf("`oak vet` refuses the program with %s, want %s, %q:\n%v", got, c.code, c.says, err)
				}
				_, twin := calleeCompilation(t.TempDir(), preamble+c.taken).WithCodegenChecks().SemanticModel().Get()
				if twin == nil {
					t.Fatal("`oak vet` accepts the same call in an arm that is taken")
				}
				if got, want := calleeRefusal(err), calleeRefusal(twin); got != want {
					t.Fatalf("the call is refused with %s in the arm that is never taken and with %s in one that is", got, want)
				}
				return
			}
			if err != nil {
				t.Fatalf("`oak vet` refuses the program: %v", err)
			}
			audit := newCalleeAudit()
			auditCallees(vetted.Tree.Root, vetted.TypeChecker, audit)
			for _, what := range audit.held() {
				t.Errorf("%s: the body of an arm is not checked", what)
			}
			if got := bindingsOf(vetted.Tree.Root, c.callee); got != c.bound {
				t.Errorf("the calls of %s are bound to %s, want %s", c.callee, got, c.bound)
			}
			emitted, err := comp.EmitC().Get()
			if err != nil {
				t.Fatalf("the code generator refuses the program: %v", err)
			}
			if name := codegen.FailClosedName(emitted); name != "" {
				t.Fatalf("the emitted C holds %s", name)
			}
			if _, code, abnormal := buildAndRunFrom(t, "never_taken_arm", comp); abnormal || code != 42 {
				t.Fatalf("the built program exits (%d, %v), want 42", code, abnormal)
			}
		})
	}
}

// One arm the checker leaves unread. In an instance of a generic
// function, the arm for a variant that the instance's indices exclude is
// the arm of another instance: the template writes it for the instance
// that has the variant, where it is checked, and in the instance that
// excludes it nothing in it has a type or a binding
// (docs/spec/35-pattern-analysis.md section 7.1). The arm is part of the
// function a build is handed, and what a lane writes for it is not
// settled; the C backend writes it, as code that never runs.
//
// A call in it is read by its spelling, as the emitter read every call
// before it read bindings (codegen/callee.go): a builtin's call there
// builds. With that answer taken out, `u32(7)` in such an arm is written
// as a call of the name, and every build of a program `oak vet` accepts,
// which builds without this change, stops in the C compiler: `call to
// undeclared function 'oak_id_u32'`. A call there that no case of the
// emitter takes is a call of the name, as it was: beside a parameter
// `uint` that holds a function, `uint(5)` is the parameter's call, in
// code that never runs, where the same call in an arm the checker reads
// is the constructor and is refused (OAK-T1105).
//
// Each program is held from both sides: the instance holds a call the
// checker did not type, which is why the emitter still reads a spelling,
// and the program builds and gives its value. A program that no longer
// holds such a call says that the arm is checked, or is no longer handed
// to a lane: the emitter's answer for a call without a binding goes then,
// with this test.
func TestACallInTheArmOfAnotherInstanceIsBuilt(t *testing.T) {
	const preamble = "Expr[T]: type =\n  | Int: u32   => Expr[u32]\n  | Flag: Bool => Expr[Bool]\n  | Id: T      => Expr[T]\n\nseven: (v: u32): u32 = v + 7\n\n"
	for _, c := range []struct {
		name, source string
		// untyped are the names called in the arm of the instance at u32.
		untyped []string
	}{
		{"a constructor",
			"eval[T]: (e: Expr[T]): u32 = e ? .Int(k) => k + 2 | .Flag(b) => u32(7) | .Id(x) => 9\nmain: (): i32 {\n  e: Expr[u32] = .Int(40)\n  i32(u8_trunc_u32(eval[u32](e)))\n}\n",
			[]string{"u32"}},
		{"a length and a conversion",
			"eval[T]: (e: Expr[T], v: [4]u8): u32 = e ? .Int(k) => k + 2 | .Flag(b) => len(v) + u32_trunc_u64(u64(3)) | .Id(x) => 9\nmain: (): i32 {\n  e: Expr[u32] = .Int(40)\n  i32(u8_trunc_u32(eval[u32](e, [1, 2, 3, 4])))\n}\n",
			[]string{"len", "u32_trunc_u64", "u64"}},
		{"a constructor, where the program has the instance that has the variant as well",
			"eval[T]: (e: Expr[T]): u32 = e ? .Int(k) => k + 2 | .Flag(b) => u32(7) | .Id(x) => 9\nmain: (): i32 {\n  e: Expr[u32] = .Int(33)\n  flag: Expr[Bool] = .Flag(true)\n  i32(u8_trunc_u32(eval[u32](e) + eval[Bool](flag)))\n}\n",
			[]string{"u32"}},
		{"the name of a machine-sized type beside a parameter that holds a function",
			"eval[T]: (e: Expr[T], uint: (u32) -> u32): u32 = e ? .Int(k) => k + 2 | .Flag(b) => uint(5) | .Id(x) => 9\nmain: (): i32 {\n  e: Expr[u32] = .Int(40)\n  i32(u8_trunc_u32(eval[u32](e, seven)))\n}\n",
			[]string{"uint"}},
		{"the name of a storage format and of a float intrinsic beside parameters that hold functions",
			"eval[T]: (e: Expr[T], f16: (u32) -> u32, sqrt: (u32) -> u32): u32 = e ? .Int(k) => k + 2 | .Flag(b) => f16(5) + sqrt(5) | .Id(x) => 9\nmain: (): i32 {\n  e: Expr[u32] = .Int(40)\n  i32(u8_trunc_u32(eval[u32](e, seven, seven)))\n}\n",
			[]string{"f16", "sqrt"}},
	} {
		t.Run(c.name, func(t *testing.T) {
			comp := calleeCompilation(t.TempDir(), preamble+c.source)
			lowering := comp.WithCodegenChecks()
			lowering.options.InlineHelpers = true
			lowered, err := lowering.Lower().Get()
			if err != nil {
				t.Fatalf("the program is refused: %v", err)
			}
			audit := newCalleeAudit()
			auditCallees(lowered.Root, lowered.Model.TypeChecker, audit)
			for _, what := range audit.held() {
				t.Errorf("%s", what)
			}
			for _, name := range c.untyped {
				if audit.instances[name] == 0 {
					t.Fatalf("the instance holds no call of %s that the checker did not type (%v): the arm of another instance is checked, or is no longer handed to the emitter, and the emitter's answer for a call without a binding can go (codegen/callee.go)", name, audit.instances)
				}
			}
			emitted, err := comp.EmitC().Get()
			if err != nil {
				t.Fatalf("the code generator refuses the program: %v", err)
			}
			if name := codegen.FailClosedName(emitted); name != "" {
				t.Fatalf("the emitted C holds %s", name)
			}
			if _, code, abnormal := buildAndRunFrom(t, "arm_of_another_instance", comp); abnormal || code != 42 {
				t.Fatalf("the built program exits (%d, %v), want 42", code, abnormal)
			}
		})
	}
}

// neverTaken is the row's program with the statement that holds its call
// moved into an arm of a match that is never taken: the third arm of a
// match whose second covers it, or, ruledOut, the arm that a match inside
// a constructor's arm has for the other constructor. The second result
// says why a row has no such program.
func neverTaken(row calleebinding.Row, ruledOut bool) (string, string) {
	name := row.Spelling.Name
	lines := strings.Split(row.Source(calleebinding.AsWritten), "\n")
	at, found := -1, 0
	for i, line := range lines {
		trimmed := strings.TrimLeft(line, " ")
		holds := false
		switch row.Position {
		case calleebinding.Statement:
			// `name[T]: (` declares a generic function of the name.
			holds = strings.HasPrefix(trimmed, name+"(") || strings.HasPrefix(trimmed, name+"[") && !strings.Contains(trimmed, "]: (")
		default:
			holds = strings.HasPrefix(trimmed, "y0 := "+name+"(") || strings.HasPrefix(trimmed, "y0 := "+name+"[") ||
				strings.HasPrefix(trimmed, "y0: ") && (strings.Contains(trimmed, " = "+name+"(") || strings.Contains(trimmed, " = "+name+"["))
		}
		if holds {
			at = i
			found++
		}
	}
	switch {
	case found == 0:
		return "", "no line holds the call"
	case found > 1:
		return "", "several lines hold the call"
	}
	line := lines[at]
	trimmed := strings.TrimLeft(line, " ")
	pad := line[:len(line)-len(trimmed)]
	moved := []string{
		pad + "sel0: Sel0 = .On0(1)",
		pad + "pick0: u32 = sel0 ? .On0(k0) => 1 | .Off0 => 2 | .Off0 => {",
		pad + "  " + trimmed,
		pad + "  3",
		pad + "}",
	}
	if ruledOut {
		moved[1] = pad + "pick0: u32 = sel0 ? .Off0 => 2 | .On0(k0) => (sel0 ? .On0(j0) => 1 | .Off0 => {"
		moved[4] = pad + "})"
	}
	rest := lines[at+1:]
	if row.Position != calleebinding.Statement {
		// The line after reads the local the moved statement declares.
		if len(rest) == 0 {
			return "", "nothing reads the local"
		}
		rest = append([]string{pad + "pick0 == 1 ? 1 | 3"}, rest[1:]...)
	}
	var all []string
	all = append(all, "Sel0: type = Off0 | On0: u32", "")
	all = append(all, lines[:at]...)
	all = append(all, moved...)
	all = append(all, rest...)
	return strings.Join(all, "\n"), ""
}

// The call of every name of the table of this file, under every kind of
// declaration, as a statement of an arm that is never taken (the
// initializer of a local of the arm where the table has no statement of
// the name), in an arm that earlier arms cover and in an arm the
// narrowing rules out. A program `oak vet` accepts is lowered as a build
// lowers it, and every call of it whose callee is a name carries a
// binding: in these arms the emitter is handed nothing it would have to
// read by a spelling (TestACallInAnArmThatIsNeverTakenIsBound). What the
// emitter writes for a call that carries a binding is held by the table
// itself, where the call stands in code that runs; the emitter does not
// know which arm is taken.
//
// OAK_CALLEE_BINDING_ARMS names a file to write the rows to, one line a
// program: the row, the arm, what the lowering says of the program and
// the bindings of the calls of the row's name, and the same two for the
// row as the table has it, with its call where it runs.
func TestACallOfTheTableInAnArmThatIsNeverTakenIsBound(t *testing.T) {
	type program struct {
		row      calleebinding.Row
		ruledOut bool
	}
	var programs []program
	var match *regexp.Regexp
	if pattern := os.Getenv("OAK_CALLEE_BINDING_ROWS"); pattern != "" {
		match = regexp.MustCompile(pattern)
	}
	for _, spelling := range calleebinding.Spellings() {
		for _, kind := range calleebinding.Kinds() {
			// A function literal of the table counts its calls in a
			// binding of the package where its call is a statement, which
			// the checker refuses of a literal: its row is the one with a
			// local.
			positions := []calleebinding.Position{calleebinding.Statement, calleebinding.InferInit, calleebinding.LocalInit}
			if kind == calleebinding.LocalLiteral {
				positions = []calleebinding.Position{calleebinding.InferInit, calleebinding.LocalInit, calleebinding.Statement}
			}
			for _, position := range positions {
				row := calleebinding.Row{Spelling: spelling, Kind: kind, Position: position}
				if !row.Applies() {
					continue
				}
				if match == nil || match.MatchString(row.ID()) {
					programs = append(programs, program{row, false}, program{row, true})
				}
				break
			}
		}
	}
	type outcome struct {
		vet, bindings string
		held          []string
	}
	lower := func(dir, source, name string) outcome {
		comp := calleeCompilation(dir, source).WithCodegenChecks()
		comp.options.InlineHelpers = true
		lowered, err := guarded(func() (*LoweredProgram, error) { return comp.Lower().Get() })
		if err != nil {
			return outcome{vet: calleeRefusal(err)}
		}
		audit := newCalleeAudit()
		auditCallees(lowered.Root, lowered.Model.TypeChecker, audit)
		return outcome{vet: "accepted", bindings: bindingsOf(lowered.Root, name), held: audit.held()}
	}
	outcomes := make([]outcome, len(programs))
	taken := make([]outcome, len(programs))
	eachRow(t, len(programs), func(i int, dir string) {
		row := programs[i].row
		source, why := neverTaken(row, programs[i].ruledOut)
		if why != "" {
			outcomes[i] = outcome{vet: why}
			return
		}
		outcomes[i] = lower(dir, source, row.Spelling.Name)
		if os.Getenv("OAK_CALLEE_BINDING_ARMS") != "" {
			taken[i] = lower(dir, row.Source(calleebinding.AsWritten), row.Spelling.Name)
		}
	})
	arm := func(ruledOut bool) string {
		if ruledOut {
			return "ruled out"
		}
		return "covered"
	}
	counts := map[string]int{}
	var lines []string
	for i, got := range outcomes {
		id, kind := programs[i].row.ID(), arm(programs[i].ruledOut)
		lines = append(lines, strings.Join([]string{id, kind, got.vet, got.bindings, taken[i].vet, taken[i].bindings}, "\t"))
		switch {
		case got.vet == "accepted":
			counts[kind+", accepted"]++
			if strings.Contains(got.bindings, "intrinsic") {
				counts[kind+", accepted, a builtin's call"]++
			}
		case strings.HasPrefix(got.vet, "refused"):
			counts[kind+", refused"]++
		default:
			counts[kind+", "+got.vet]++
		}
		for _, what := range got.held {
			t.Errorf("%s, in an arm that is %s: %s and reach the emitter, which reads a call by its binding", id, kind, what)
		}
	}
	if out := os.Getenv("OAK_CALLEE_BINDING_ARMS"); out != "" {
		if err := os.WriteFile(out, []byte(strings.Join(lines, "\n")+"\n"), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	if match == nil {
		// The table shows nothing of an arm it has no accepted program in.
		for _, kind := range []string{"covered", "ruled out"} {
			if counts[kind+", accepted"] < 10000 || counts[kind+", accepted, a builtin's call"] < 2000 {
				t.Errorf("an arm that is %s: %d programs are accepted and %d of them call a builtin there; the table no longer shows what a call in such an arm is bound to",
					kind, counts[kind+", accepted"], counts[kind+", accepted, a builtin's call"])
			}
		}
	}
	t.Logf("%d programs: %v", len(programs), counts)
}

// typeFacts is what the compiler says of one row of the second table of
// internal/calleebinding, without building anything.
type typeFacts struct {
	// vet and interpreted are as in calleeFacts.
	vet, interpreted string
	// emitted compares the function that holds the value with that of the
	// same program under a name that is no builtin type's: "same",
	// "differs", or "refused" with the codes; "-" for a row that writes
	// the name where a type stands, whose program under another name is
	// another program.
	emitted string
	// stored are the C types the function declares the value's storage
	// with: its temporaries, the elements of its list, the binding of the
	// package.
	stored []string
	// unit is as in calleeFacts.
	unit string
}

var (
	cTemporary = regexp.MustCompile(`(?m)^\s*(\w+) oak__seq_\d+ =`)
	cElements  = regexp.MustCompile(`\(\((\w+)\[\]\)\{|\{ \((\w+)\[\]\)\{`)
	cPackage   = regexp.MustCompile(`(?m)^static (?:const )?(\w+) held0\b`)
)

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
	facts.unit = "-"
	emitted, err := emit(source)
	if err != nil {
		facts.emitted = calleeRefusal(err)
		return facts
	}
	facts.unit = unitDigest(emitted, dir)
	for _, pattern := range []*regexp.Regexp{cTemporary, cElements, cPackage} {
		for _, found := range pattern.FindAllStringSubmatch(emitted, -1) {
			for _, typ := range found[1:] {
				if typ != "" {
					facts.stored = append(facts.stored, typ)
				}
			}
		}
	}
	if !row.SameUnderAnotherName() {
		facts.emitted = "-"
		return facts
	}
	twin, twinErr := emit(row.Source(calleebinding.Twin))
	switch {
	case twinErr != nil:
		facts.emitted = "differs (the twin does not build)"
	case sameUpToNames(rowC(emitted), rowC(twin)):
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
	return facts
}

// A value is stored as the type the checker gave it, whatever the type is
// called (docs/spec/20-types.md section 12, library request D58).
//
// A program may declare a type under the name of a builtin type. A call of
// a refinement's name constructs the refinement, and where a type is
// written the name is the builtin's, so the type of such a value is not
// its spelling. Each row of the second table of internal/calleebinding
// declares a refinement, or a type that is another type, under a builtin
// type's name, and holds a value of it in one place: a local, a parameter,
// a result, a field, an element, a payload, a binding of the package, a
// local of a helper, the value of a propagation, a temporary of the
// backend. The value is one the builtin's width would cut, or one inside
// it.
//
// A row shows its place only while the program still has it when the
// backend reads it. The rows of a temporary called a function that the
// source inliner expands: no call was left to hold an argument for, and
// the rows held on a compiler that declares the temporary with the
// builtin of the refinement's name. They call functions with a loop
// now, which the inliner leaves, and the test fails a row of a
// temporary, of an inferred list and of an inferred binding of the
// package whose emitted C does not declare the storage the row is about.
//
// A type parameter may be named like a builtin type as well,
// `same[u8]: (x: u8): u8`: it is its argument at each instance, in an
// annotation and in a call of the name alike. The table has rows for a
// generic function and a generic sum type whose parameter is named so,
// instantiated at a wider type: the parameter and the result, a local
// annotated with the parameter, an inferred one, the call of the name,
// the payload, a temporary.
//
// The rule: a row `oak vet` refuses is refused by the code generator
// alike. A row it accepts keeps its value in the interpreter, and the C
// backend declares the storage with the base of the refinement: the
// function that holds the value is the one the same program has under a
// name that is no builtin's, where the two programs are one, and the
// temporaries, the elements of a list and a binding of the package are
// declared with the base's C type. An instance of a function or of a sum
// type whose parameter is named like a builtin type is the instance the
// program has with the parameter under another name.
//
// Before the rule was one place, an inferred local of a refinement named
// `uint`, `int`, `uptr` or `ptr` was declared at the target's width, and
// the elements of a list of a refinement under any builtin type's name
// with the builtin's type: every build cut the value, and `oak prove`
// decided the theorem that says it is kept.
//
// OAK_CALLEE_TYPES_OUT names a file to write the rows to, and
// OAK_CALLEE_TYPES_PROGRAMS a directory for their programs, numbered, with
// an index.
func TestAValueIsStoredAsTheCheckerTypedIt(t *testing.T) {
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
	facts := make([]typeFacts, len(rows))
	eachRow(t, len(rows), func(i int, dir string) { facts[i] = factsOfTypeRow(dir, rows[i]) })
	if out := os.Getenv("OAK_CALLEE_TYPES_OUT"); out != "" {
		var lines strings.Builder
		for i, row := range rows {
			f := facts[i]
			fmt.Fprintf(&lines, "%s\t%s\t%s\t%s\t%s\t%s\t%s\n", row.ID(), row.Declared, f.vet, f.interpreted, f.emitted, strings.Join(f.stored, ","), f.unit)
		}
		if err := os.WriteFile(out, []byte(lines.String()), 0o644); err != nil {
			t.Fatal(err)
		}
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

	counts := map[string]int{}
	for i, row := range rows {
		f := facts[i]
		fail := func(format string, args ...any) {
			t.Errorf("%s: %s\n  oak vet: %s; interpreted: %s; emitted: %s; stored as: %v\n%s", row.ID(), fmt.Sprintf(format, args...),
				f.vet, f.interpreted, f.emitted, f.stored, row.Source(row.Type.Name))
		}
		if f.vet != "accepted" {
			counts["refused"]++
			if f.emitted != f.vet {
				fail("`oak vet` and the code generator do not refuse it alike")
			}
			continue
		}
		counts[row.Declared+" "+row.Use]++
		if strings.HasPrefix(f.emitted, "refused") {
			fail("`oak vet` accepts it and the code generator refuses it")
			continue
		}
		if f.interpreted != "1" {
			fail("the interpreter does not keep the value")
		}
		base := row.Type.BaseCType()
		if row.Declared == calleebinding.AsTypeParameter {
			// A type parameter is its argument at the instance, whatever
			// it is named.
			if f.emitted != "same" {
				fail("the instance is not the one the program has with its type parameter under a name that is no builtin type's")
			}
			if row.Use == "sequenced" {
				if len(f.stored) == 0 {
					fail("the emitted C holds no temporary: the row shows nothing")
				}
				for _, stored := range f.stored {
					if stored != base {
						fail("a temporary is declared %s, and the instance is at %s", stored, base)
					}
				}
			}
			continue
		}
		if row.Declared != calleebinding.AsRefinement {
			continue
		}
		switch row.Use {
		case "inferred-local", "inlined", "sequenced":
			if f.emitted != "same" {
				fail("the function that holds the value is not the one the program has under a name that is no builtin type's")
			}
		}
		for _, stored := range f.stored {
			if stored != base {
				fail("the storage is declared %s, and the base of the refinement is %s", stored, base)
			}
		}
		if (row.Use == "inferred-element" || row.Use == "inferred-package" || row.Use == "sequenced") && len(f.stored) == 0 {
			fail("the emitted C declares no storage this test knows for the value: the row shows nothing")
		}
	}
	if os.Getenv("OAK_CALLEE_BINDING_ROWS") != "" {
		return
	}
	for _, want := range []string{"refused", "refinement inferred-local", "refinement inferred-element", "refinement inlined", "refinement sequenced", "refinement inferred-package",
		"type-parameter parameter", "type-parameter annotated-local", "type-parameter inferred-local", "type-parameter constructor", "type-parameter payload", "type-parameter sequenced"} {
		if counts[want] < 20 {
			t.Errorf("%d rows are %q: the table no longer holds this place in numbers", counts[want], want)
		}
	}
	t.Logf("%d rows: %v", len(rows), counts)
}
