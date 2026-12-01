package typechecker

import (
	goast "go/ast"
	goparser "go/parser"
	gotoken "go/token"
	"os"
	"regexp"
	"sort"
	"strconv"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// BuiltinTypeName lists the names the resolver gives a meaning in a type
// without a declaration of it, for the pass that reads the names of a type
// before the checker runs (compiler/unqualified.go). That pass kept a list
// of its own, which had the builtin types and not the constructors View,
// Span, Buffer and Str or the encodings of Str: a package that exported a
// type of one of those names made the builtin an error (OAK-M0117) in
// every package that imported it.
//
// The resolver has no list. It reads each name where it meets it: a switch
// in parseTypeExpression, a comparison in parseGenericTypeApplication and
// in checkTypeApplication, a table of encodings. So the list is held to the
// resolver by asking it: about every name its own sources spell.

// resolverProbes are the places a name can stand in a type: alone, as a
// constructor of one argument, as a constructor of an element type and a
// region, and as the encoding of a Str. NAME is the name asked about. The
// other names are the probe's own, spelled so that nothing asked about is
// one of them.
var resolverProbes = []struct {
	place, source string
	// encoding marks the place where a name the resolver does not know is
	// refused as an encoding, not reported as an unknown type.
	encoding bool
}{
	{place: "a type", source: "probe_function: (probe_value: NAME): i32 = 0\n"},
	{place: "a constructor of one argument", source: "probe_function: (probe_value: NAME[u8]): i32 = 0\n"},
	{place: "a constructor of an element type and a region", source: "probe_function[ProbeRegion]: (probe_value: NAME[u8, ProbeRegion]): i32 = 0\n"},
	{place: "the encoding of a Str", source: "probe_function: (probe_value: Str[NAME]): i32 = 0\n", encoding: true},
}

// resolverKnows asks the resolver about a name in a program that declares
// no type: it reports the first place where the name is given a meaning.
// A name the resolver does not know is `unknown type NAME` (OAK-T1002)
// wherever a type or a constructor stands, and is no encoding.
func resolverKnows(name string) (place string, known bool) {
	for _, probe := range resolverProbes {
		p := parser.New(scanner.New(strings.ReplaceAll(probe.source, "NAME", name)))
		program := p.ParseProgram()
		if len(p.Errors()) != 0 {
			continue // the name cannot be written there: a keyword
		}
		tc := New(object.NewEnvironment())
		tc.CheckProgram(program)
		refused := false
		for _, d := range tc.Diagnostics() {
			if probe.encoding || (d.Code == CodeUnknownType && strings.Contains(d.Message, "unknown type "+name)) {
				refused = true
			}
		}
		if !refused {
			return probe.place, true
		}
	}
	return "", false
}

// parseTypeSyntax parses a type as the type of a function's parameter.
func parseTypeSyntax(t *testing.T, text string) ast.Expression {
	t.Helper()
	p := parser.New(scanner.New("probe_function: (probe_value: " + text + "): i32 = 0\n"))
	program := p.ParseProgram()
	if len(p.Errors()) != 0 || len(program.Statements) != 1 {
		t.Fatalf("%s does not parse as a type: %v", text, p.Errors())
	}
	function, isFunction := program.Statements[0].(*ast.FunctionStatement)
	if !isFunction || len(function.Parameters) != 1 {
		t.Fatalf("%s: the probe is not one function of one parameter", text)
	}
	return function.Parameters[0].Type
}

var oakIdentifier = regexp.MustCompile(`^[A-Za-z_][A-Za-z0-9_]*$`)

// resolverSpelledNames collects every string literal of the package's own
// sources that is spelled like an Oak identifier. A name the resolver
// compares a type's name with is among them, whichever function does it.
func resolverSpelledNames(t *testing.T) map[string]bool {
	t.Helper()
	entries, err := os.ReadDir(".")
	if err != nil {
		t.Fatal(err)
	}
	names := map[string]bool{}
	files := 0
	for _, entry := range entries {
		if entry.IsDir() || !strings.HasSuffix(entry.Name(), ".go") || strings.HasSuffix(entry.Name(), "_test.go") {
			continue
		}
		file, err := goparser.ParseFile(gotoken.NewFileSet(), entry.Name(), nil, goparser.SkipObjectResolution)
		if err != nil {
			t.Fatal(err)
		}
		files++
		goast.Inspect(file, func(node goast.Node) bool {
			if literal, isLiteral := node.(*goast.BasicLit); isLiteral && literal.Kind == gotoken.STRING {
				if text, err := strconv.Unquote(literal.Value); err == nil && oakIdentifier.MatchString(text) {
					names[text] = true
				}
			}
			return true
		})
	}
	if files == 0 || len(names) == 0 {
		t.Fatalf("read %d source files and %d names: the test must run in the package's directory", files, len(names))
	}
	return names
}

// TestBuiltinTypeNamesAreWhatTheResolverKnows holds BuiltinTypeName to the
// resolver both ways. A name the resolver knows without a declaration and
// the table lacks fails here, so a builtin added to the resolver cannot be
// left out of the table; a name the table has and the resolver does not
// know fails too.
func TestBuiltinTypeNamesAreWhatTheResolverKnows(t *testing.T) {
	// The names of the table the probes cannot ask about. `()` is not
	// spelled like a name; TestBuiltinTypeNamesAreTheResolversOwn asks the
	// resolver about it. A custody state is any name not declared
	// (docs/spec/92-ffi.md section 2.8.5), so asking tells nothing: Host is
	// the one the resolver has by name, held below.
	unasked := map[string]bool{"()": true, HostCustody: true}

	candidates := resolverSpelledNames(t)
	spelled := len(candidates)
	for name := range namesWithoutDeclaration {
		candidates[name] = true
	}
	sorted := make([]string, 0, len(candidates))
	for name := range candidates {
		sorted = append(sorted, name)
	}
	sort.Strings(sorted)

	var known []string
	for _, name := range sorted {
		if unasked[name] {
			continue
		}
		place, isKnown := resolverKnows(name)
		switch listed := BuiltinTypeName(name); {
		case isKnown && !listed:
			t.Errorf("the resolver knows %s without a declaration, as %s, and BuiltinTypeName does not list it: add it to the table it belongs to (type_arguments.go)", name, place)
		case !isKnown && listed:
			t.Errorf("BuiltinTypeName lists %s, and the resolver reports it as an unknown type wherever it stands", name)
		}
		if isKnown {
			known = append(known, name)
		}
	}
	t.Logf("%d names spelled in the package's sources, %d asked: the resolver knows %d without a declaration: %s", spelled, len(sorted)-len(unasked), len(known), strings.Join(known, " "))
	if len(known) < len(builtinTypeNames)-1+len(builtinTypeConstructors)+len(stringEncodings) {
		t.Errorf("the resolver knows %d names; the tables list more, so the probes have stopped asking", len(known))
	}

	// The control: a name nothing declares is not known, in any place.
	if place, isKnown := resolverKnows("NoSuchBuiltin"); isKnown {
		t.Errorf("the resolver is said to know NoSuchBuiltin as %s: the probes no longer tell a known name from an unknown one", place)
	}

	// Host is the custody state Buffer[T] has (HostCustody), by that name.
	tc := New(object.NewEnvironment())
	short := tc.parseTypeExpression(parseTypeSyntax(t, "Buffer[u8]"))
	long := tc.parseTypeExpression(parseTypeSyntax(t, "Buffer[u8, "+HostCustody+"]"))
	other := tc.parseTypeExpression(parseTypeSyntax(t, "Buffer[u8, Device]"))
	if short == nil || long == nil || other == nil || !short.Equals(long) || short.Equals(other) {
		t.Errorf("Buffer[u8] = %v, Buffer[u8, %s] = %v, Buffer[u8, Device] = %v: want the first two one type and the third another", short, HostCustody, long, other)
	}
	if !BuiltinTypeName(HostCustody) {
		t.Errorf("BuiltinTypeName does not list %s, the custody state the resolver gives Buffer[T]", HostCustody)
	}
}
