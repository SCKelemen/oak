package evaluator

import (
	goast "go/ast"
	goparser "go/parser"
	gotoken "go/token"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/object"
)

// What an index expression is, is read in one place (index_reading.go,
// library request D84): the interpreter asks what the type checker wrote
// on the expression, and its own table of declared types only for an
// expression that carries nothing of the checker's, and then only where a
// dot is written. index_reading_checked_test.go evaluates checked
// programs; this file holds the reading itself and the package's source.

// The reading the checker wrote is the reading: the same expression, with
// the same scope and the same table of types, is an element under one
// record, a field under another and a variant under the third.
func TestTheRecordSaysWhatAnIndexIs(t *testing.T) {
	scope := func() *object.Environment {
		env := object.NewEnvironment()
		env.SetADTType("zq", &object.ADTType{Name: "zq", Variants: []*object.ADTVariantDef{{Name: "i"}, {Name: "raw"}}})
		env.Set("i", &object.Integer{Value: 1})
		env.Set("raw", &object.Integer{Value: 2})
		return env
	}
	elements := &object.Array{Elements: []object.Object{&object.Integer{Value: 10}, &object.Integer{Value: 20}, &object.Integer{Value: 30}}}
	fields := &object.Record{Fields: map[string]object.Object{"i": &object.Integer{Value: 7}, "raw": &object.Integer{Value: 8}}, Order: []string{"i", "raw"}}
	name := func(value string) *ast.Identifier { return &ast.Identifier{Value: value} }
	for _, c := range []struct {
		what  string
		bound object.Object
		ie    *ast.IndexExpression
		want  string
	}{
		{"an element the checker read, by a name", elements, &ast.IndexExpression{Left: name("zq"), Index: name("i"), Read: ast.IndexElement}, "20"},
		{"an element the checker read, by a name spelled raw", elements, &ast.IndexExpression{Left: name("zq"), Index: name("raw"), Read: ast.IndexElement}, "30"},
		{"a field the checker read", fields, &ast.IndexExpression{Left: name("zq"), Index: name("i"), Dot: true, Read: ast.IndexField}, "7"},
		{"a field named raw the checker read", fields, &ast.IndexExpression{Left: name("zq"), Index: name("raw"), Dot: true, Read: ast.IndexField}, "8"},
		{"a variant the checker read", elements, &ast.IndexExpression{Left: name("zq"), Index: name("i"), Dot: true, Read: ast.IndexVariant}, "zq.i"},
		// No record: the syntax, by the rule the checker applies.
		{"brackets no checker read, after a value with elements", elements, &ast.IndexExpression{Left: name("zq"), Index: name("i")}, "20"},
		{"brackets no checker read, by a name spelled raw", elements, &ast.IndexExpression{Left: name("zq"), Index: name("raw")}, "30"},
		{"a dot no checker read, after the name of a type", elements, &ast.IndexExpression{Left: name("zq"), Index: name("i"), Dot: true}, "zq.i"},
		{"a dot no checker read, after the name of a record type", fields, &ast.IndexExpression{Left: name("point"), Index: name("i"), Dot: true}, "7"},
	} {
		env := scope()
		env.Set("zq", c.bound)
		// A record type, and a value of its name: the binder of a pattern
		// may carry one.
		env.SetADTType("point", &object.ADTType{Name: "point", Variants: []*object.ADTVariantDef{{Name: "point"}}})
		env.SetRecordDecl("point", &ast.RecordLiteral{})
		env.Set("point", fields)
		got := Eval(c.ie, env)
		said := got.Inspect()
		if value, isSum := got.(*object.ADTValue); isSum {
			said = value.TypeName + "." + value.Variant
		}
		if said != c.want {
			t.Errorf("%s: %s, want %s", c.what, said, c.want)
		}
	}
}

// A tree no checker read is read by its syntax, as it was but for the two
// readings that did not ask for a dot: a variant is one after a dot, the
// accessor `raw` and a lifted field are members of a sum value, and
// brackets after a value with elements hold an expression.
func TestAnIndexNoCheckerReadIsReadByItsSyntax(t *testing.T) {
	for _, c := range []struct {
		what, source, want string
	}{
		{"a variant after a dot", "Color: type = Red | Green\nc := Color.Green\nc ? .Red => 1 | .Green => 2\n", "2"},
		{"an element under the name of a type", "zq: type = Red | Green\nfirst: (zq: [4]u8, i: u32): u8 = zq[i]\nfirst([1, 2, 3, 4], 2)\n", "3"},
		{"an element by a name spelled raw", "second: (v: [4]u8, raw: u32): u8 = v[raw]\nsecond([1, 2, 3, 4], 1)\n", "2"},
		{"the accessor raw of a sum value", "Status: type = Ok: 200 | NotFound: 404\ns: Status = .NotFound\ns.raw\n", "404"},
		{"a field named raw of a record", "p := { raw: 5, x: 6 }\np.raw + p.x\n", "11"},
	} {
		got := testEval(c.source)
		if got == nil {
			t.Errorf("%s: no value", c.what)
			continue
		}
		if got.Inspect() != c.want {
			t.Errorf("%s: %s, want %s", c.what, got.Inspect(), c.want)
		}
	}
}

// typeTableReaders are the methods that read the interpreter's tables of
// declared types (object.Environment), and notTypeCached, which answers
// from one of them whether a name is the name of a type.
var typeTableReaders = map[string]bool{
	"GetADTType": true, "GetAllADTTypes": true, "GetRecordDecl": true, "GetRecordTemplate": true,
	"GetRefinementBase": true, "RefinementConstructor": true, "TypesOnlyAtRoot": true, "notTypeCached": true,
}

// typeTableReads records every function of the interpreter that reads a
// table of declared types: in how many places, and what for. One of them
// decides what an expression is by it, and is the one function of
// index_reading.go; no other tells a value from a type by a table of
// names.
var typeTableReads = map[string]struct {
	places int
	what   string
}{
	"indexReading":  {2, "what an index expression is, for an expression that carries no reading of the checker's and is written with a dot: the checker's rule on the syntax, a variant after the name of a declared type that is no record type"},
	"notTypeCached": {2, "the answer itself: the table, and whether every type stands at the root, which lets the answer be kept on the name"},
	"evalIdentifier": {1, "a name that no binding of the scope holds: the name of a type evaluates to nothing where a value stands, " +
		"which is not settled (docs/spec/90-backend.md section 5b); a binding of the scope is asked first, so a value under a type's name is the value"},
	"eval":                  {1, "the constructor of the refinement the checker bound a call to (ast.CallRefinement)"},
	"evalVariantExpression": {1, "that the type a variant names, or the checker resolved it to, is declared"},
	"findADTTypeForVariant": {1, "the type of a variant written without one, for a variant the checker resolved to none: a tree no checker read"},
	"evalRecordLiteral":     {1, "the order of the fields of the record type the checker gave the literal, or the literal names"},
	"evalRawAccessor":       {1, "the type of a sum value, by the name the value carries"},
	"quantifierDomain":      {1, "the values of the sum type a binder's type names: a type position"},
	"zeroLeaves":            {6, "the zero of a declared type, by the type a declaration writes: a type position"},
	"zeroValue":             {6, "the zero of a declared type, by the type a declaration writes: a type position"},
	"typeDeclared":          {4, "whether a type a declaration writes is one the interpreter has been told, for the words of the error where its storage has no zero value: a type position"},
	"evalArithmeticCall":    {2, "the library's types Result and Overflow, by their own names, for the value a checked operation gives"},
	"evalCheckedConversion": {2, "the library's types Result and Overflow, by their own names, for the value a checked conversion gives"},
	"checkedResult":         {2, "the library's types Result and Overflow, by their own names, for the value a checked float conversion gives"},
}

// sourceCalls counts, for each function of the Go package in dir, its
// calls of the names in callees, by a method or by a function.
func sourceCalls(t *testing.T, dir string, callees map[string]bool) (counts map[string]int, callers map[string][]string) {
	t.Helper()
	files, err := filepath.Glob(filepath.Join(dir, "*.go"))
	if err != nil {
		t.Fatal(err)
	}
	counts, callers = map[string]int{}, map[string][]string{}
	fset := gotoken.NewFileSet()
	for _, path := range files {
		if strings.HasSuffix(path, "_test.go") {
			continue
		}
		source, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		file, err := goparser.ParseFile(fset, path, source, 0)
		if err != nil {
			t.Fatal(err)
		}
		for _, decl := range file.Decls {
			fn, isFunction := decl.(*goast.FuncDecl)
			if !isFunction || fn.Body == nil {
				continue
			}
			goast.Inspect(fn.Body, func(n goast.Node) bool {
				call, isCall := n.(*goast.CallExpr)
				if !isCall {
					return true
				}
				callee := ""
				switch f := call.Fun.(type) {
				case *goast.SelectorExpr:
					callee = f.Sel.Name
				case *goast.Ident:
					callee = f.Name
				}
				if callees[callee] {
					counts[fn.Name.Name]++
					callers[callee] = append(callers[callee], fn.Name.Name)
				}
				return true
			})
		}
	}
	return counts, callers
}

// This test reads the package's source and builds nothing. A function
// that begins to read a table of declared types, or reads one in another
// number of places, is to be recorded above with what it reads the table
// for: a reading that tells a value from a type belongs in indexReading,
// which asks the checker's record first.
func TestTheTablesOfTypesAreReadWhereRecorded(t *testing.T) {
	counts, callers := sourceCalls(t, ".", typeTableReaders)
	for name, count := range counts {
		recorded, known := typeTableReads[name]
		switch {
		case !known:
			t.Errorf("%s reads a table of declared types in %d places and is not recorded (typeTableReads)", name, count)
		case recorded.places != count:
			t.Errorf("%s reads a table of declared types in %d places, and %d are recorded", name, count, recorded.places)
		}
	}
	for name, recorded := range typeTableReads {
		if counts[name] == 0 {
			t.Errorf("%s is recorded to read a table of declared types (%s) and reads none", name, recorded.what)
		}
		if recorded.what == "" {
			t.Errorf("%s is recorded without what it reads the table for", name)
		}
	}
	// Whether a name is the name of a type is asked for two things: what
	// an index expression without a record is, and what a name that no
	// binding holds evaluates to.
	askers := callers["notTypeCached"]
	sort.Strings(askers)
	if strings.Join(askers, ",") != "evalIdentifier,indexReading" {
		t.Errorf("whether a name is a type's is asked by %v, want evalIdentifier and indexReading", askers)
	}
	// What an index expression is, is asked of the one function, by the
	// evaluation of the expression and by the reading of a name in its
	// brackets, which the callee of a call written with brackets reads
	// through as well (eval).
	readings, _ := sourceCalls(t, ".", map[string]bool{"indexReading": true, "indexedByName": true})
	for name, want := range map[string]int{"evalIndexExpression": 1, "evalIndexOf": 1, "indexedByName": 1} {
		if readings[name] != want {
			t.Errorf("%s asks what an index expression is in %d places, want %d", name, readings[name], want)
		}
	}
	if len(readings) != 3 {
		t.Errorf("what an index expression is, is asked by %v, want evalIndexExpression, evalIndexOf and indexedByName", readings)
	}
	// A session evaluates with this package and has no table of its own to
	// evaluate by.
	if session, _ := sourceCalls(t, filepath.Join("..", "repl"), typeTableReaders); len(session) != 0 {
		t.Errorf("the session reads the interpreter's tables of declared types: %v", session)
	}
}
