package compiler

import (
	"fmt"
	"os"
	"reflect"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/typechecker"
)

// A member of a compiler-known library under a binding of the library's
// name, by where the binding stands (docs/spec/92-ffi.md section 2,
// docs/spec/10-syntax.md section 3, library request D76).
//
// `arm64.rev32(y)` is the library's where no binding named `arm64` is in
// scope where the call is written, and a member of the program's where
// one is: a method of the binding's type, or a function `rev32` that takes
// the binding first. A row here is a library, a thing the program binds
// under the library's name, where the binding stands, and what makes the
// call.

// scopeLibrary is one member of a compiler-known library and the member of
// its own a program declares under the same name: a method of a sum type,
// and a function that takes a record first. call writes the call with the
// name before the dot and the argument; its value is library for the
// library's member and own for the program's.
type scopeLibrary struct {
	name, member, call, argument, library, own, method, function string
}

var scopeLibraries = []scopeLibrary{
	{"arm64", "rev32", "%s.rev32(%s)", "1", "16777216", "7",
		"fn (k: Kind) rev32(x: u32) -> u32 { 7 }", "rev32: (r: Rec, x: u32): u32 = 7"},
	{"simd", "popcount_u32", "%s.popcount_u32(%s)", "7", "3", "70",
		"fn (k: Kind) popcount_u32(x: u32) -> u32 { 70 }", "popcount_u32: (r: Rec, x: u32): u32 = 70"},
	{"c", "Int", "u32_bits_i32(i32(%s.Int(i32_bits_u32(%s))))", "5", "5", "70",
		"fn (k: Kind) Int(v: i32) -> i32 { 70 }", "Int: (r: Rec, v: i32): i32 = 70"},
}

// scopeReceiver is the type of the binding: a sum type, whose member is a
// method, or a record, whose member is a function.
type scopeReceiver struct {
	name, typ, declared, value, holder, held string
}

var scopeReceivers = []scopeReceiver{
	{"sum", "Kind", "Kind: type = Near | Far", ".Near", "Holder: type = Empty | Has: Kind", ".Has(.Near)"},
	{"record", "Rec", "Rec: type = struct { v: u32 }", "Rec { v: 1 }", "Holder: type = Empty | Has: Rec", ".Has(Rec { v: 1 })"},
}

// scopeShape is where the binding stands and what makes the call. In its
// lines P is the name the binding is declared under, T its type, V its
// value, H a holder of it, CALL(y) the call with the argument y, and ARG
// the argument the row passes.
type scopeShape struct {
	name, what string
	lines      []string
}

var scopeShapes = []scopeShape{
	{"local-after-a-body-function", "a local declared after the function of the body that calls",
		[]string{"f: (x: u32): u32 {", "  g: (y: u32): u32 = CALL(y)", "  P: T = V", "  g(x)", "}", "row: (): i32 = cls(f(ARG))"}},
	{"local-before-a-body-function", "a local declared before the function of the body that calls, which captures it",
		[]string{"f: (x: u32): u32 {", "  P: T = V", "  g: (y: u32): u32 = CALL(y)", "  g(x)", "}", "row: (): i32 = cls(f(ARG))"}},
	{"local-after-an-annotated-literal", "a local declared after a function literal bound to an annotated local",
		[]string{"f: (x: u32): u32 {", "  g: (u32) -> u32 = fn(y: u32): u32 { CALL(y) }", "  P: T = V", "  g(x)", "}", "row: (): i32 = cls(f(ARG))"}},
	{"local-after-an-inferred-literal", "a local declared after a function literal bound to an inferred local",
		[]string{"f: (x: u32): u32 {", "  g := fn(y: u32): u32 = CALL(y)", "  P: T = V", "  g(x)", "}", "row: (): i32 = cls(f(ARG))"}},
	{"local-before-a-literal", "a local declared before a function literal, which captures it",
		[]string{"f: (x: u32): u32 {", "  P: T = V", "  g: (u32) -> u32 = fn(y: u32): u32 { CALL(y) }", "  g(x)", "}", "row: (): i32 = cls(f(ARG))"}},
	{"local-of-the-enclosing-body-after", "a local of the body around the body that declares the caller, declared after it",
		[]string{"f: (x: u32): u32 {", "  outer: (z: u32): u32 {", "    g: (y: u32): u32 = CALL(y)", "    g(z)", "  }", "  P: T = V", "  outer(x)", "}", "row: (): i32 = cls(f(ARG))"}},
	{"local-of-the-enclosing-body-before", "a local of the body around the body that declares the caller, declared before it",
		[]string{"f: (x: u32): u32 {", "  P: T = V", "  outer: (z: u32): u32 {", "    g: (y: u32): u32 = CALL(y)", "    g(z)", "  }", "  outer(x)", "}", "row: (): i32 = cls(f(ARG))"}},
	{"local-after-a-body-function-passed-as-a-value", "a local declared after a function of the body that a function of the package is handed and calls",
		[]string{"apply: (h: (u32) -> u32, y: u32): u32 = h(y)", "f: (x: u32): u32 {", "  g: (y: u32): u32 = CALL(y)", "  P: T = V", "  apply(g, x)", "}", "row: (): i32 = cls(f(ARG))"}},
	{"local-of-an-inner-block-that-calls", "a local of a block inside the body, which calls the function declared above the block",
		[]string{"f: (x: u32): u32 {", "  g: (y: u32): u32 = CALL(y)", "  r: u32 = 0", "  {", "    P: T = V", "    r = g(x)", "  }", "  r", "}", "row: (): i32 = cls(f(ARG))"}},
	{"local-of-a-loop-that-calls", "a local of a loop's body, which calls the function declared above the loop",
		[]string{"f: (x: u32): u32 {", "  g: (y: u32): u32 = CALL(y)", "  r: u32 = 0", "  i: u32 = 0", "  while i < 1 {", "    P: T = V", "    r = g(x)", "    i = i + 1", "  }", "  r", "}", "row: (): i32 = cls(f(ARG))"}},
	{"local-of-the-caller-of-a-package-function", "a local of the function that calls a function of the package, which makes the call",
		[]string{"use: (y: u32): u32 = CALL(y)", "f: (x: u32): u32 {", "  P: T = V", "  use(x)", "}", "row: (): i32 = cls(f(ARG))"}},
	{"parameter-of-the-enclosing-function", "a parameter of the function around the function of the body that calls, which captures it",
		[]string{"f: (P: T, x: u32): u32 {", "  g: (y: u32): u32 = CALL(y)", "  g(x)", "}", "row: (): i32 = cls(f(V, ARG))"}},
	{"parameter-of-another-body-function", "a parameter of another function of the body, which calls the function that makes the call",
		[]string{"f: (x: u32): u32 {", "  g: (y: u32): u32 = CALL(y)", "  via: (P: T, z: u32): u32 = g(z)", "  via(V, x)", "}", "row: (): i32 = cls(f(ARG))"}},
	{"parameter-of-a-literal-that-calls", "a parameter of a function literal, which calls the function of the body that makes the call",
		[]string{"f: (x: u32): u32 {", "  g: (y: u32): u32 = CALL(y)", "  via: (T, u32) -> u32 = fn(P: T, z: u32): u32 { g(z) }", "  via(V, x)", "}", "row: (): i32 = cls(f(ARG))"}},
	{"parameter-of-the-caller", "a parameter of the function that makes the call",
		[]string{"f: (P: T, x: u32): u32 = CALL(x)", "row: (): i32 = cls(f(V, ARG))"}},
	{"receiver-of-a-method-that-calls", "the receiver of the method that makes the call",
		[]string{"fn (P: T) run(y: u32) -> u32 { CALL(y) }", "f: (x: u32): u32 {", "  k: T = V", "  k.run(x)", "}", "row: (): i32 = cls(f(ARG))"}},
	{"parameter-of-a-method-that-calls", "a parameter of the method that makes the call",
		[]string{"Runner: type = Fast | Slow", "fn (r: Runner) run(P: T, y: u32) -> u32 { CALL(y) }", "f: (x: u32): u32 {", "  r: Runner = .Fast", "  r.run(V, x)", "}", "row: (): i32 = cls(f(ARG))"}},
	{"local-of-the-caller-of-a-method", "a local of the function that calls a method, which makes the call",
		[]string{"Runner: type = Fast | Slow", "fn (r: Runner) run(y: u32) -> u32 { CALL(y) }", "f: (x: u32): u32 {", "  P: T = V", "  r: Runner = .Fast", "  r.run(x)", "}", "row: (): i32 = cls(f(ARG))"}},
	{"method-of-a-body-above-a-local", "a local declared after a method that the body declares, which makes the call",
		[]string{"Runner: type = Fast | Slow", "f: (x: u32): u32 {", "  fn (r: Runner) run(y: u32) -> u32 { CALL(y) }", "  P: T = V", "  r: Runner = .Fast", "  r.run(x)", "}", "row: (): i32 = cls(f(ARG))"}},
	{"binder-of-an-arm-that-calls", "the binder of an arm, which calls the function of the body declared above the match",
		[]string{"f: (h: Holder, x: u32): u32 {", "  g: (y: u32): u32 = CALL(y)", "  h ? .Has(P) => g(x) | .Empty => 0", "}", "row: (): i32 = cls(f(H, ARG))"}},
	{"binder-of-an-arm-that-declares-the-caller", "the binder of an arm whose body declares the function that calls, which captures it",
		[]string{"f: (h: Holder, x: u32): u32 = h ? .Has(P) => {", "  g: (y: u32): u32 = CALL(y)", "  g(x)", "} | .Empty => 0", "row: (): i32 = cls(f(H, ARG))"}},
	{"binder-of-the-arm-that-makes-the-call", "the binder of the arm that makes the call",
		[]string{"f: (h: Holder, x: u32): u32 = h ? .Has(P) => CALL(x) | .Empty => 0", "row: (): i32 = cls(f(H, ARG))"}},
	{"package-binding-below-the-caller", "a binding of the package declared below the function that calls",
		[]string{"f: (x: u32): u32 = CALL(x)", "P: T = V", "row: (): i32 = cls(f(ARG))"}},
	{"package-binding-above-the-caller", "a binding of the package declared above the function that calls",
		[]string{"P: T = V", "f: (x: u32): u32 = CALL(x)", "row: (): i32 = cls(f(ARG))"}},
	{"package-binding-below-an-initializer-that-calls", "a binding of the package declared below a binding whose initializer calls the function that makes the call",
		[]string{"f: (x: u32): u32 = CALL(x)", "early: u32 = f(ARG)", "P: T = V", "row: (): i32 = cls(early)"}},
	{"package-binding-above-an-initializer-that-calls", "a binding of the package declared above a binding whose initializer calls the function that makes the call",
		[]string{"f: (x: u32): u32 = CALL(x)", "P: T = V", "early: u32 = f(ARG)", "row: (): i32 = cls(early)"}},
	{"package-binding-and-a-body-function", "a binding of the package, and a function of a body that makes the call",
		[]string{"P: T = V", "f: (x: u32): u32 {", "  g: (y: u32): u32 = CALL(y)", "  g(x)", "}", "row: (): i32 = cls(f(ARG))"}},
}

// scopeTwin is a name no compiler-known library has.
const scopeTwin = "zq9"

// scopeProgram writes a row: the binding declared under declared and the
// call made through called. The row itself spells both as the library; its
// twins spell the binding, or the binding and the callee, as scopeTwin.
// row() is 1 where the call gave the library's value, 2 where it gave the
// value of the program's own member, and 3 otherwise.
func scopeProgram(library scopeLibrary, receiver scopeReceiver, shape scopeShape, declared, called string) string {
	member := library.method
	if receiver.name == "record" {
		member = library.function
	}
	lines := []string{receiver.declared, receiver.holder, member,
		fmt.Sprintf("cls: (v: u32): i32 = v == %s ? 1 | (v == %s ? 2 | 3)", library.library, library.own)}
	for _, line := range shape.lines {
		for {
			at := strings.Index(line, "CALL(")
			if at < 0 {
				break
			}
			end := at + strings.Index(line[at:], ")")
			line = line[:at] + fmt.Sprintf(library.call, called, line[at+len("CALL("):end]) + line[end+1:]
		}
		line = strings.ReplaceAll(line, "ARG", library.argument)
		// P, T, V and H stand as whole words.
		var out strings.Builder
		token := ""
		flush := func() {
			switch token {
			case "P":
				out.WriteString(declared)
			case "T":
				out.WriteString(receiver.typ)
			case "V":
				out.WriteString(receiver.value)
			case "H":
				out.WriteString(receiver.held)
			default:
				out.WriteString(token)
			}
			token = ""
		}
		for _, r := range line {
			if r == '_' || r >= '0' && r <= '9' || r >= 'a' && r <= 'z' || r >= 'A' && r <= 'Z' {
				token += string(r)
				continue
			}
			flush()
			out.WriteRune(r)
		}
		flush()
		lines = append(lines, out.String())
	}
	lines = append(lines, "library: theorem () { row() == 1 }", "own: theorem () { row() == 2 }", "main: (): i32 = row()")
	return strings.Join(lines, "\n") + "\n"
}

// scopeBinding says what the checker bound the calls of library.member to
// in a typed program: "library" for a call it marked as the library's,
// "own" for a method it resolved or a function it rewrote the call to, and
// "-" where it typed no such call.
func scopeBinding(program *ast.Program, library, member string) string {
	seen := map[string]bool{}
	walkSyntax(reflect.ValueOf(program), func(node any) bool {
		call, isCall := node.(*ast.InvocationExpression)
		if !isCall {
			return true
		}
		switch callee := call.Function.(type) {
		case *ast.Identifier:
			// A uniform call is rewritten to the function's name.
			if ast.SourceSpelling(callee.Value) == member && call.CheckedBinding == ast.CallPackageBinding {
				seen["own"] = true
			}
		case *ast.IndexExpression:
			base, isBase := callee.Left.(*ast.Identifier)
			name, isName := callee.Index.(*ast.Identifier)
			if !callee.Dot || !isBase || !isName || base.Value != library || name.Value != member {
				return true
			}
			switch {
			case call.CheckedBinding == ast.CallLibrary:
				seen["library"] = true
			case call.ResolvedMethod != "":
				seen["own"] = true
			default:
				seen["unbound"] = true
			}
		}
		return true
	})
	if len(seen) == 0 {
		return "-"
	}
	var found []string
	for binding := range seen {
		found = append(found, binding)
	}
	sort.Strings(found)
	return strings.Join(found, ",")
}

// scopeInterpreted runs main of a checked program in the interpreter,
// which is what `oak prove` and a session evaluate with: the value of
// row(), or what stopped the load of the program or the call.
func scopeInterpreted(model *SemanticModel) (out string) {
	defer func() {
		if r := recover(); r != nil {
			out = fmt.Sprintf("panic: %v", r)
		}
	}()
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	if e, isErr := evaluator.Eval(model.Tree.Root, env).(*object.Error); isErr {
		return "the load stops: " + e.Message
	}
	result := evaluator.Eval(parser.New(layout.New(scanner.New("main()"))).ParseProgram(), env)
	if e, isErr := result.(*object.Error); isErr {
		return "stops: " + e.Message
	}
	if integer, ok := result.(*object.Integer); ok {
		return fmt.Sprint(integer.Value)
	}
	return "value: " + result.Inspect()
}

// scopeFacts is what the checker and the interpreter say of one program.
type scopeFacts struct {
	// checked is "accepted", or the refusal of a command that generates
	// no code, which is what `oak prove` and a session run.
	checked string
	// binding is what the checker bound the call to (scopeBinding).
	binding string
	// interpreted is what the interpreter gives (scopeInterpreted).
	interpreted string
}

func scopeFactsOf(dir, source, library, member string) scopeFacts {
	facts := scopeFacts{checked: "accepted", binding: "-", interpreted: "-"}
	comp := calleeCompilation(dir, source)
	comp.typedObserver = func(program *ast.Program, _ *typechecker.TypeChecker) {
		facts.binding = scopeBinding(program, library, member)
	}
	checked, err := guarded(func() (*SemanticModel, error) { return comp.Check().Get() })
	if err != nil {
		facts.checked = calleeRefusal(err)
		return facts
	}
	facts.interpreted = scopeInterpreted(checked)
	return facts
}

// The interpreter reads a call of a library's member as the checker bound
// it (docs/spec/92-ffi.md section 2, library request D76).
//
// The checker decides whether `arm64.rev32(y)` is the library's by the
// scope the call is written in, and writes it on the call. The
// interpreter asked the scope the call runs in, which also holds what the
// body around a function declares below it: a function of a body, a
// function literal or a method of a body that calls the library above a
// local of the library's name ran the method of the local's type, where
// every build runs the instruction. `oak prove` decided the theorem `own`
// of fifteen of these rows, and refuted `library`, against every build;
// with a record for the local the evaluation stopped and both stayed
// open. The other way round, a call the checker bound to a method of a
// binding of the package ran as the library's while the binding's
// initializer had not run.
//
// The rule: where the checker bound the call to the library the
// interpreter gives the library's value, and where it bound the call to a
// member of the program's the member's. A program that reads a binding of
// the package before its initializer has run stops there, as the same
// program under a name of its own does.
//
// OAK_CALLEE_SCOPE_OUT names a file to write the rows to, one line a
// row, and OAK_CALLEE_SCOPE_DUMP a directory to write each row's program
// and its two twins to: the table that is then run through the commands.
func TestTheInterpreterReadsALibraryCallAsTheCheckerBoundIt(t *testing.T) {
	type row struct {
		id, what              string
		library               scopeLibrary
		source, libraryTwin   string
		ownTwin               string
		facts, own, asLibrary scopeFacts
	}
	var rows []row
	for _, library := range scopeLibraries {
		for _, receiver := range scopeReceivers {
			for _, shape := range scopeShapes {
				rows = append(rows, row{
					id:          library.name + "-" + receiver.name + "-" + shape.name,
					what:        shape.what,
					library:     library,
					source:      scopeProgram(library, receiver, shape, library.name, library.name),
					libraryTwin: scopeProgram(library, receiver, shape, scopeTwin, library.name),
					ownTwin:     scopeProgram(library, receiver, shape, scopeTwin, scopeTwin),
				})
			}
		}
	}
	eachRow(t, len(rows), func(i int, dir string) {
		r := &rows[i]
		r.facts = scopeFactsOf(dir, r.source, r.library.name, r.library.member)
		r.asLibrary = scopeFactsOf(dir, r.libraryTwin, r.library.name, r.library.member)
		r.own = scopeFactsOf(dir, r.ownTwin, scopeTwin, r.library.member)
	})
	if dump := os.Getenv("OAK_CALLEE_SCOPE_DUMP"); dump != "" {
		for _, r := range rows {
			for suffix, text := range map[string]string{"": r.source, ".lib": r.libraryTwin, ".own": r.ownTwin} {
				if err := os.WriteFile(dump+"/"+r.id+suffix+".oak", []byte("// call: "+r.library.name+"."+r.library.member+"\n"+text), 0o644); err != nil {
					t.Fatal(err)
				}
			}
		}
	}
	if out := os.Getenv("OAK_CALLEE_SCOPE_OUT"); out != "" {
		var lines strings.Builder
		for _, r := range rows {
			fmt.Fprintf(&lines, "%s\t%s\t%s\t%s\t%s\t%s\t%s\n", r.id, r.facts.checked, r.facts.binding, r.facts.interpreted, r.asLibrary.interpreted, r.own.interpreted, r.what)
		}
		if err := os.WriteFile(out, []byte(lines.String()), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	counts := map[string]int{}
	for _, r := range rows {
		fail := func(format string, args ...any) {
			t.Errorf("%s (%s): %s\n  bound: %s; interpreted: %s; with the binding under a name of its own: %s; with the callee under it too: %s\n%s",
				r.id, r.what, fmt.Sprintf(format, args...), r.facts.binding, r.facts.interpreted, r.asLibrary.interpreted, r.own.interpreted, r.source)
		}
		if r.facts.checked != "accepted" {
			counts["refused by the checker"]++
			continue
		}
		// The twin whose binding has a name of its own can only call the
		// library.
		if r.asLibrary.checked == "accepted" && r.asLibrary.interpreted != "1" {
			fail("the same program with the binding under a name of its own does not give the library's value")
			continue
		}
		switch r.facts.binding {
		case "library":
			counts["the library's"]++
			if r.facts.interpreted != "1" {
				fail("the checker bound the call to the library, and the interpreter does not give the library's value")
			}
		case "own":
			if r.facts.interpreted == "2" {
				counts["the program's own"]++
				continue
			}
			// A binding of the package that is read before its
			// initializer has run: the load stops, under either name.
			stopped := "the load stops: identifier not found: "
			if r.facts.interpreted == stopped+r.library.name && r.own.interpreted == stopped+scopeTwin {
				counts["the program's own, read before its initializer has run"]++
				continue
			}
			fail("the checker bound the call to a member of the program's, and the interpreter gives neither its value nor the stop the same program under a name of its own gives")
		default:
			fail("the calls of the member are bound in more ways than one, or in none")
		}
	}
	for _, want := range []string{"the library's", "the program's own", "the program's own, read before its initializer has run", "refused by the checker"} {
		if counts[want] == 0 {
			t.Errorf("no row is %q: the table no longer holds this reading", want)
		}
	}
	t.Logf("%d rows: %v", len(rows), counts)
}
