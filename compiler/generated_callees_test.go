package compiler

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/typechecker"
)

// A call the compiler generates says what it is a call of (library request
// D77; docs/spec/83-modules.md section 3.4; compiler/generated_calls.go).
// This file reads the sources of the generators and holds them to that:
//
//   - no generator writes a call by a bare spelling: the builder's
//     callOfName is used in synth.go alone, and a call node is built by
//     hand only in the files listed below, each with what it writes;
//   - a name handed to callOfBuiltin or conv as a literal is one the
//     checker reads as a builtin before any declaration of the program
//     (typechecker.WrittenBuiltinName), which a floating-point intrinsic
//     and a layout query are not, since each steps aside for the program;
//     a name that is computed is a named conversion made from two types,
//     and the builder refuses any other when the generator runs;
//   - a literal handed to callOfMember, callOfHelper or constructionOf is
//     no builtin's name;
//   - text a generator writes is parsed in the places listed below, and a
//     function that parses it marks the builtin calls of what it parsed,
//     or is listed with the reason it does not;
//   - the wrappers of `oak test`, of a Launch target and of a session
//     build no call of Oak at all: the first two write C, the third wraps
//     an expression the session was given.

// builtCallsByHand are the files of the compiler package that build a call
// node themselves, with what the call is.
var builtCallsByHand = map[string]string{
	"compiler/synth.go":     "the builder: callExpr, under the four functions that say what a call is",
	"compiler/inline.go":    "the source inliner: a call the program wrote, moved with its binding, after the check",
	"compiler/modules.go":   "the elaborator: a call the program wrote, respelled with the package's name",
	"compiler/operators.go": "the operator rewrite: the function an operator is bound to, after the check",
}

// parsesText are the files of the compiler package that hand text to the
// parser, with what the text is.
var parsesText = map[string]string{
	"compiler/generated_calls.go": "parseGeneratedDeclaration: one declaration a generator wrote, marked",
	"compiler/literals.go":        "parseGeneratedOak: the lines of a literal set, marked by their caller, and the library's kernel",
	"compiler/compilation.go":     "the program's own source",
	"compiler/modules.go":         "a package's own source",
	"compiler/module_tidy.go":     "a package's source, for its imports",
	"compiler/native_realize.go":  "the native lane's realization of a body, read after the check",
}

// parsesLibraryText are the functions that call parseGeneratedOak on text
// that is the library's own and not a generator's: its calls are not
// marked (the capture of the library's text by a declaration of the
// program is road map decision Q74's).
var parsesLibraryText = map[string]string{
	"literalsKernel": "the text of stdlib/literals.oak",
}

// writesNoCall are the wrappers that are no generators of Oak calls, with
// what each writes. The first two write C and parse no Oak text; the
// session parses what it was given, and the text it adds is a binding's
// name and `:=` (sessionWrapper).
var writesNoCall = map[string]string{
	"testrunner/native.go": "the C of the test program's entry: it calls the tests by their C symbols",
	"codegen/launch.go":    "the C that records a launch",
	sessionFile:            "`oak_repl_value := <expression>` around an expression the session was given",
}

const (
	sessionFile    = "repl/session.go"
	sessionWrapper = `fmt.Fprintf(&out, "%s := %s\n", resultBinding, expression)`
)

// generatedCallFaults reads Go sources by path and says what breaks the
// rules above.
func generatedCallFaults(sources map[string]string) []string {
	var faults []string
	fault := func(fset *token.FileSet, at token.Pos, format string, args ...any) {
		position := fset.Position(at)
		faults = append(faults, fmt.Sprintf("%s:%d: %s", position.Filename, position.Line, fmt.Sprintf(format, args...)))
	}
	paths := make([]string, 0, len(sources))
	for path := range sources {
		paths = append(paths, path)
	}
	sort.Strings(paths)
	for _, path := range paths {
		fset := token.NewFileSet()
		file, err := parser.ParseFile(fset, path, sources[path], 0)
		if err != nil {
			faults = append(faults, fmt.Sprintf("%s: %v", path, err))
			continue
		}
		for _, decl := range file.Decls {
			fn, isFunc := decl.(*ast.FuncDecl)
			if !isFunc || fn.Body == nil {
				continue
			}
			parses, marks := false, false
			ast.Inspect(fn.Body, func(node ast.Node) bool {
				switch n := node.(type) {
				case *ast.CompositeLit:
					if selector, isSelector := n.Type.(*ast.SelectorExpr); isSelector && selector.Sel.Name == "InvocationExpression" {
						if _, listed := writesNoCall[path]; listed {
							fault(fset, n.Pos(), "a wrapper that is listed as writing no call of Oak builds one")
						} else if _, listed := builtCallsByHand[path]; !listed && strings.HasPrefix(path, "compiler/") {
							fault(fset, n.Pos(), "a call is built by hand: ask the builder what it is a call of (callOfBuiltin, callOfMember, callOfHelper, constructionOf)")
						}
					}
				case *ast.CallExpr:
					switch callee := n.Fun.(type) {
					case *ast.Ident:
						switch callee.Name {
						case "parseGeneratedOak":
							parses = true
						case "markWrittenBuiltins":
							marks = true
						}
					case *ast.SelectorExpr:
						if base, isBase := callee.X.(*ast.Ident); isBase && base.Name == "parser" && callee.Sel.Name == "New" {
							if _, listed := parsesText[path]; !listed && strings.HasPrefix(path, "compiler/") {
								fault(fset, n.Pos(), "text is handed to the parser: a generator's text is parsed by parseGeneratedDeclaration or parseGeneratedOak, which mark its builtin calls")
							}
							if _, listed := writesNoCall[path]; listed && path != sessionFile {
								fault(fset, n.Pos(), "a wrapper that writes C parses Oak text")
							}
						}
						if len(n.Args) == 0 {
							break
						}
						literal, isLiteral := "", false
						if lit, ok := n.Args[0].(*ast.BasicLit); ok && lit.Kind == token.STRING {
							literal, _ = strconv.Unquote(lit.Value)
							isLiteral = true
						}
						switch callee.Sel.Name {
						case "callOfName":
							if path != "compiler/synth.go" {
								fault(fset, n.Pos(), "a call is written by a bare spelling: say what it is a call of")
							}
						case "callOfBuiltin", "conv":
							switch {
							case isLiteral && !typechecker.WrittenBuiltinName(literal):
								fault(fset, n.Pos(), "%s is handed to %s and is no name the checker reads as a builtin before the program's declarations (a floating-point intrinsic and a layout query step aside for the program)", literal, callee.Sel.Name)
							case !isLiteral && callee.Sel.Name == "callOfBuiltin" && path != "compiler/synth.go" && !namedConversionOfTwoTypes(n.Args[0]):
								fault(fset, n.Pos(), "a builtin's name is computed and is no named conversion made from two types")
							}
						case "callOfMember", "callOfHelper", "constructionOf":
							if isLiteral && typechecker.WrittenBuiltinName(literal) {
								fault(fset, n.Pos(), "%s is a builtin's name and is handed to %s: a builtin's call is written by callOfBuiltin", literal, callee.Sel.Name)
							}
						}
					}
				}
				return true
			})
			if _, library := parsesLibraryText[fn.Name.Name]; parses && !marks && !library && fn.Name.Name != "parseGeneratedOak" {
				fault(fset, fn.Pos(), "%s parses generated text and does not mark its builtin calls (markWrittenBuiltins)", fn.Name.Name)
			}
		}
	}
	return faults
}

// namedConversionOfTwoTypes reports an expression that builds a name with
// `_trunc_` or `_bits_` in the middle: <target>_trunc_<source>.
func namedConversionOfTwoTypes(expr ast.Expr) bool {
	found := false
	ast.Inspect(expr, func(node ast.Node) bool {
		if lit, ok := node.(*ast.BasicLit); ok && lit.Kind == token.STRING {
			if text, err := strconv.Unquote(lit.Value); err == nil && (strings.Contains(text, "_trunc_") || strings.Contains(text, "_bits_")) {
				found = true
			}
		}
		return true
	})
	return found
}

// generatorSources reads the sources the rules are held over: every file
// of the compiler package that is no test, and the wrappers.
func generatorSources(t *testing.T) map[string]string {
	t.Helper()
	sources := map[string]string{}
	entries, err := os.ReadDir(".")
	if err != nil {
		t.Fatal(err)
	}
	for _, entry := range entries {
		name := entry.Name()
		if entry.IsDir() || !strings.HasSuffix(name, ".go") || strings.HasSuffix(name, "_test.go") {
			continue
		}
		text, err := os.ReadFile(name)
		if err != nil {
			t.Fatal(err)
		}
		sources["compiler/"+name] = string(text)
	}
	for path := range writesNoCall {
		text, err := os.ReadFile(filepath.Join("..", filepath.FromSlash(path)))
		if err != nil {
			t.Fatal(err)
		}
		sources[path] = string(text)
	}
	return sources
}

func TestAGeneratedCallSaysWhatItIsACallOf(t *testing.T) {
	sources := generatorSources(t)
	for _, listed := range []map[string]string{builtCallsByHand, parsesText, writesNoCall} {
		for path := range listed {
			if _, read := sources[path]; !read {
				t.Errorf("%s is listed and is no file of the tree", path)
			}
		}
	}
	for _, what := range generatedCallFaults(sources) {
		t.Error(what)
	}
	if !strings.Contains(sources[sessionFile], sessionWrapper) {
		t.Errorf("%s no longer wraps an expression as `name := expression`: say here what it writes, and whether it writes a call", sessionFile)
	}
	// The functions are used: a generator that stopped asking them would
	// leave the rules above with nothing to hold.
	uses := map[string]int{}
	for _, text := range sources {
		for _, name := range []string{"callOfBuiltin(", "callOfMember(", "callOfHelper(", "constructionOf(", "markWrittenBuiltins(", "parseGeneratedDeclaration("} {
			uses[name] += strings.Count(text, "."+name) + strings.Count(text, "\t"+name) + strings.Count(text, " "+name)
		}
	}
	for name, n := range uses {
		if n < 2 {
			t.Errorf("%s) is used %d times in the sources: the test reads another tree than the one it was written for", name, n)
		}
	}
}

// The reader above sees what it holds: each rule, broken in a source of
// one function, is reported.
func TestTheGeneratedCallTestSeesWhatItHolds(t *testing.T) {
	const head = "package compiler\n\n"
	broken := map[string]struct{ path, text, want string }{
		"a bare spelling":                {"compiler/derive.go", head + `func f(s *synth) { s.callOfName("len", nil) }`, "bare spelling"},
		"a call built by hand":           {"compiler/derive.go", head + `func f() any { return &ast.InvocationExpression{} }`, "built by hand"},
		"a float intrinsic as a builtin": {"compiler/derive.go", head + `func f(s *synth) { s.callOfBuiltin("sqrt", nil) }`, "sqrt is handed to callOfBuiltin"},
		"a float intrinsic converted":    {"compiler/derive.go", head + `func f(s *synth) { s.conv("min", nil) }`, "min is handed to conv"},
		"a layout query as a builtin":    {"compiler/derive.go", head + `func f(s *synth) { s.callOfBuiltin("size_of", nil) }`, "size_of is handed to callOfBuiltin"},
		"a library member as a builtin":  {"compiler/codecs.go", head + `func f(s *synth) { s.callOfBuiltin("json_token", nil) }`, "json_token is handed to callOfBuiltin"},
		"a computed builtin":             {"compiler/codecs.go", head + `func f(s *synth, name string) { s.callOfBuiltin(name, nil) }`, "is computed"},
		"a builtin as a member":          {"compiler/codecs.go", head + `func f(s *synth) { s.callOfMember("len", nil) }`, "len is a builtin's name"},
		"a builtin as a helper":          {"compiler/protocols.go", head + `func f(s *synth) { s.callOfHelper("assert", nil) }`, "assert is a builtin's name"},
		"a builtin as a refinement":      {"compiler/derive_testing.go", head + `func f(s *synth) { s.constructionOf("u8", nil) }`, "u8 is a builtin's name"},
		"a parse of its own":             {"compiler/protocols.go", head + `func f(src string) { parser.New(nil) }`, "handed to the parser"},
		"parsed and not marked":          {"compiler/literals.go", head + `func f(src string) { parseGeneratedOak(src, "", nil) }`, "does not mark"},
		"a wrapper that builds a call":   {"testrunner/native.go", "package testrunner\n\n" + `func f() any { return &ast.InvocationExpression{} }`, "listed as writing no call"},
		"a wrapper of C that parses":     {"codegen/launch.go", "package codegen\n\n" + `func f() { parser.New(nil) }`, "parses Oak text"},
	}
	for name, row := range broken {
		faults := generatedCallFaults(map[string]string{row.path: row.text})
		if len(faults) != 1 || !strings.Contains(faults[0], row.want) {
			t.Errorf("%s: the reader says %q, want one fault that holds %q", name, faults, row.want)
		}
	}
	sound := map[string]struct{ path, text string }{
		"a builtin by its name":       {"compiler/derive.go", head + `func f(s *synth) { s.callOfBuiltin("len", nil); s.conv("u32", nil); s.callOfBuiltin(typ+"_trunc_i64", nil) }`},
		"a conversion to a read type": {"compiler/derive.go", head + `func f(s *synth, scalar string) { s.conv(scalar, nil) }`},
		"a member and a helper":       {"compiler/codecs.go", head + `func f(s *synth, name string) { s.callOfMember("json_token", nil); s.callOfHelper(name, nil); s.constructionOf(name, nil) }`},
		"parsed and marked":           {"compiler/literals.go", head + `func f(src string) { statements, _ := parseGeneratedOak(src, "", nil); markWrittenBuiltins(statements...) }`},
		"the library's text":          {"compiler/literals.go", head + `func literalsKernel(src string) { parseGeneratedOak(src, "", nil) }`},
	}
	for name, row := range sound {
		if faults := generatedCallFaults(map[string]string{row.path: row.text}); len(faults) != 0 {
			t.Errorf("%s: the reader says %q of a source that keeps the rules", name, faults)
		}
	}
}
