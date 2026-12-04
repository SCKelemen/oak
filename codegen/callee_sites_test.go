package codegen

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"testing"
)

// What a call is a call of is read in one place (callee.go, library
// request D58).
//
// The type checker decides whether `name(...)` is a call of a compiler
// builtin or of a declaration of the program, and writes it on the call.
// The emitter asks that in callee.go and nowhere else. It used to compare
// the callee's spelling with a builtin's name wherever it needed to know,
// in thirty-seven places, and a call whose spelling and binding differ was
// read wrong in each: under a local named `uint` that holds a function the
// conversion `uint(5)` became a call of the local, in the built program
// alone.
//
// This test reads the emitter's source and builds nothing. It holds three
// things:
//
//   - builtinCallee answers from the checker's binding. A call the checker
//     did not type has none, an arm of a match that it rules out is not
//     typed, and there alone the call's spelling is read (untypedBuiltin).
//   - No place outside callee.go reads the callee of a call as a name: the
//     field `Function` is not asserted to an identifier there. Every other
//     read of the field is recorded, by the function that makes it, with
//     what it does. The record is exact: a function it lacks fails the
//     test, and so do a count that moved and a record whose function is
//     gone. A new read is recorded with its reason, which is where a
//     reviewer reads that it does not decide what a call is by its
//     spelling.
//   - A name declaredCallee returned is asked one thing: which declaration
//     of the program it stands for. It is never compared with a builtin's
//     spelling or looked up in a table of builtins; a builtin's name comes
//     from builtinCallee alone. The same holds of a name writtenCallee
//     returned, which is declaredCallee's and, in an arm the checker does
//     not check, the name of a call that no case took.
//
// What it cannot hold: a place that is handed a name by another place
// compares it as it likes (emitLayoutBuiltin is handed the callee of a
// query by the place that asked builtinCallee, and by the layout
// agreement, which writes the query itself), and a walk that enters the
// callee as it enters any expression reads a builtin's name there as the
// name it is spelled as. The rows of TestACallMeansWhatTheCheckerBoundIt
// (compiler/callee_binding_test.go) hold what the emitter then writes.

// calleeFieldReads records every read of the field `Function` outside
// callee.go, by the function that makes it: how many, and what they do.
// None of them reads the callee as a name.
type calleeRead struct {
	sites int
	what  string
}

var calleeFieldReads = map[string]calleeRead{
	"callBehavior":             {1, "asks whether the callee is a field accessor, which is a total read"},
	"calleeOperand":            {2, "the callee that is no name: a field accessor, the receiver of a dotted call, or the expression itself, which is held in a temporary"},
	"collectEffects":           {1, "the receiver of a dotted call is an operand of the call"},
	"collectReads":             {1, "enters the callee as it enters any expression: a name there is among the names an initializer reads"},
	"collectStringLiterals":    {1, "enters the callee as it enters any expression, for the string literals in it"},
	"compareExchangeSpecsUsed": {1, "enters the callee as it enters any expression, for the calls in it"},
	"emitExpressionFragment":   {5, "the dotted callee of a method call; a field accessor; the signature of a message send; the callee of a call through a foreign function pointer and of a call through a value, which are written as the expressions they are"},
	"emitIndirectVariadicCall": {3, "the type the checker recorded for the callee, and the callee written as the expression it is"},
	"expressionChildren":       {1, "the callee is a child of the call, as its arguments are"},
	"functionValueUses":        {1, "enters a callee that is no name, for the functions it names as values"},
	"height":                   {1, "the depth of a callee that is no name"},
	"libraryCallTarget":        {1, "the dotted callee of a call the checker marked as a library's (ast.CallLibrary)"},
	"libraryFormCall":          {1, "the bracketed callee of a call the checker marked as a library's (ast.CallLibrary)"},
	"programUsesAtomics":       {1, "enters the callee as it enters any expression, for the calls in it"},
	"reaches":                  {1, "the depth of a callee that is no name"},
	"scanCalls":                {2, "the signature of a message send, and a callee that is no name, entered for the calls in it"},
	"sequence":                 {3, "the receiver of a dotted call, and the callee of the rebuilt call, which is the one it had or the temporary that holds it"},
	"shadowedParameters":       {1, "enters the callee as it enters any expression, for the parameters it reads"},
	"summarizeFlags":           {1, "the receiver of a dotted call is an operand of the call"},
	"walkTypePositions":        {1, "enters the callee as it enters any expression, for the types written in it"},
}

// declarationLookups are the questions the emitter may ask of a name
// declaredCallee returned: which declaration of the program the name
// stands for where the call is written.
var declarationLookups = map[string]bool{
	"programFunctions": true, "foreignFnLocals": true, "isLocalName": true, "variadicCallee": true, "functionSymbol": true,
}

// calleeSites is what the emitter's source holds.
type calleeSites struct {
	// asks reports that callee.go's builtinCallee reads the binding.
	asks bool
	// asserted are the places outside callee.go that read the field
	// `Function` as a name.
	asserted []string
	// reads counts the other reads of the field, by the function that
	// makes them.
	reads map[string]int
	// misused are the places that ask a name declaredCallee returned
	// anything but which declaration of the program it stands for.
	misused []string
}

// answersFromTheBinding reports that a function switches on the binding
// the checker wrote on a call and answers for two of them: the builtin's
// (ast.CallIntrinsic), and no binding at all (ast.CallUnresolved), which
// is a call the checker did not type, and there only through
// untypedBuiltin.
func answersFromTheBinding(fn *ast.FuncDecl) bool {
	found := false
	ast.Inspect(fn.Body, func(n ast.Node) bool {
		choice, isSwitch := n.(*ast.SwitchStmt)
		if !isSwitch {
			return true
		}
		tag, isSelector := choice.Tag.(*ast.SelectorExpr)
		if !isSelector || tag.Sel.Name != "CheckedBinding" {
			return true
		}
		intrinsic, unresolved, other := false, false, false
		for _, stmt := range choice.Body.List {
			clause := stmt.(*ast.CaseClause)
			for _, value := range clause.List {
				selector, named := value.(*ast.SelectorExpr)
				switch {
				case named && selector.Sel.Name == "CallIntrinsic":
					intrinsic = true
				case named && selector.Sel.Name == "CallUnresolved":
					ast.Inspect(clause, func(inner ast.Node) bool {
						if call, isCall := inner.(*ast.CallExpr); isCall && calledName(call) == "untypedBuiltin" {
							unresolved = true
						}
						return true
					})
				default:
					other = true
				}
			}
			if clause.List == nil {
				other = true
			}
		}
		found = intrinsic && unresolved && !other
		return false
	})
	return found
}

func calledName(call *ast.CallExpr) string {
	switch fun := call.Fun.(type) {
	case *ast.Ident:
		return fun.Name
	case *ast.SelectorExpr:
		return fun.Sel.Name
	}
	return ""
}

func identifierType(expr ast.Expr) bool {
	star, isStar := expr.(*ast.StarExpr)
	if !isStar {
		return false
	}
	named, isNamed := star.X.(*ast.SelectorExpr)
	return isNamed && named.Sel.Name == "Identifier"
}

func calleeField(expr ast.Expr) bool {
	selector, isSelector := expr.(*ast.SelectorExpr)
	return isSelector && selector.Sel.Name == "Function"
}

func readCalleeSites(t *testing.T, dir string) calleeSites {
	t.Helper()
	sites := calleeSites{reads: map[string]int{}}
	paths, err := filepath.Glob(filepath.Join(dir, "*.go"))
	if err != nil {
		t.Fatal(err)
	}
	set := token.NewFileSet()
	for _, path := range paths {
		if strings.HasSuffix(path, "_test.go") {
			continue
		}
		file, err := parser.ParseFile(set, path, nil, 0)
		if err != nil {
			t.Fatal(err)
		}
		own := filepath.Base(path) == "callee.go"
		for _, decl := range file.Decls {
			fn, isFunction := decl.(*ast.FuncDecl)
			if !isFunction || fn.Body == nil {
				continue
			}
			name := fn.Name.Name
			if own {
				if name == "builtinCallee" {
					sites.asks = answersFromTheBinding(fn)
				}
				continue
			}

			// The reads of the field, and the ones that read it as a name.
			ast.Inspect(fn.Body, func(n ast.Node) bool {
				switch node := n.(type) {
				case *ast.TypeAssertExpr:
					if calleeField(node.X) && node.Type != nil && identifierType(node.Type) {
						sites.asserted = append(sites.asserted, fmt.Sprintf("%s (%s)", name, set.Position(node.Pos())))
					}
				case *ast.TypeSwitchStmt:
					var subject ast.Expr
					switch assign := node.Assign.(type) {
					case *ast.AssignStmt:
						if len(assign.Rhs) == 1 {
							subject = assign.Rhs[0]
						}
					case *ast.ExprStmt:
						subject = assign.X
					}
					assertion, isAssertion := subject.(*ast.TypeAssertExpr)
					if !isAssertion || !calleeField(assertion.X) {
						return true
					}
					for _, clause := range node.Body.List {
						for _, typ := range clause.(*ast.CaseClause).List {
							if identifierType(typ) {
								sites.asserted = append(sites.asserted, fmt.Sprintf("%s (%s)", name, set.Position(node.Pos())))
							}
						}
					}
				case *ast.SelectorExpr:
					if node.Sel.Name == "Function" {
						sites.reads[name]++
					}
				}
				return true
			})

			// The names declaredCallee gave in this function, and the
			// uses of them that are lookups among the program's
			// declarations: the index of one of their tables, or the
			// argument of one of their questions.
			declared := map[*ast.Object]bool{}
			admitted := map[*ast.SelectorExpr]bool{}
			ast.Inspect(fn.Body, func(n ast.Node) bool {
				switch node := n.(type) {
				case *ast.AssignStmt:
					if len(node.Rhs) != 1 || len(node.Lhs) == 0 {
						return true
					}
					call, isCall := node.Rhs[0].(*ast.CallExpr)
					target, isIdent := node.Lhs[0].(*ast.Ident)
					if isCall && isIdent && (calledName(call) == "declaredCallee" || calledName(call) == "writtenCallee") && target.Obj != nil {
						declared[target.Obj] = true
					}
				case *ast.IndexExpr:
					table := ""
					switch x := node.X.(type) {
					case *ast.Ident:
						table = x.Name
					case *ast.SelectorExpr:
						table = x.Sel.Name
					}
					if use, isUse := node.Index.(*ast.SelectorExpr); isUse && declarationLookups[table] {
						admitted[use] = true
					}
				case *ast.CallExpr:
					if declarationLookups[calledName(node)] {
						for _, arg := range node.Args {
							if use, isUse := arg.(*ast.SelectorExpr); isUse {
								admitted[use] = true
							}
						}
					}
				}
				return true
			})
			ast.Inspect(fn.Body, func(n ast.Node) bool {
				use, isUse := n.(*ast.SelectorExpr)
				if !isUse || use.Sel.Name != "Value" {
					return true
				}
				if base, isBase := use.X.(*ast.Ident); isBase && base.Obj != nil && declared[base.Obj] && !admitted[use] {
					sites.misused = append(sites.misused, fmt.Sprintf("%s (%s)", name, set.Position(use.Pos())))
				}
				return true
			})
		}
	}
	sort.Strings(sites.asserted)
	sort.Strings(sites.misused)
	return sites
}

// TestTheCalleeIsReadInOnePlace holds the emitter's source to the record.
func TestTheCalleeIsReadInOnePlace(t *testing.T) {
	sites := readCalleeSites(t, ".")
	if !sites.asks {
		t.Error("builtinCallee no longer answers from the checker's binding: a builtin's call is the call the checker bound to the builtin (ast.CallIntrinsic), and a call that is spelled like one only where the checker typed nothing (ast.CallUnresolved, through untypedBuiltin)")
	}
	for _, place := range sites.asserted {
		t.Errorf("%s reads the callee of a call as a name: ask builtinCallee or declaredCallee (callee.go), which read what the checker bound the call to", place)
	}
	for _, place := range sites.misused {
		t.Errorf("%s asks a name that declaredCallee returned something other than which declaration of the program it stands for: such a name is looked up among the program's declarations, and a builtin's name comes from builtinCallee", place)
	}
	for function, count := range sites.reads {
		record, known := calleeFieldReads[function]
		switch {
		case !known:
			t.Errorf("%s reads the callee of a call, and is not recorded: say in calleeFieldReads what the read does", function)
		case record.sites != count:
			t.Errorf("%s reads the callee of a call at %d places, and %d are recorded", function, count, record.sites)
		}
	}
	for function, record := range calleeFieldReads {
		if _, present := sites.reads[function]; !present {
			t.Errorf("%s is recorded and no longer reads the callee of a call: take the record out", function)
		}
		if strings.TrimSpace(record.what) == "" {
			t.Errorf("%s is recorded without what its read does", function)
		}
	}
}

// TestTheCalleeRecordRefuses holds the test above to what it says it
// refuses, on a source written for it: a callee read as a name, by an
// assertion and by a type switch, and a declared name compared with a
// builtin's spelling.
func TestTheCalleeRecordRefuses(t *testing.T) {
	dir := t.TempDir()
	write := func(name, text string) {
		t.Helper()
		if err := os.WriteFile(filepath.Join(dir, name), []byte("package codegen\n\n"+text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	write("callee.go", `func builtinCallee(call *ast.InvocationExpression) (*ast.Identifier, bool) {
	callee, named := call.Function.(*ast.Identifier)
	if !named {
		return nil, false
	}
	switch call.CheckedBinding {
	case ast.CallIntrinsic:
		return callee, true
	case ast.CallUnresolved:
		if untypedBuiltin(callee.Value) {
			return callee, true
		}
	}
	return nil, false
}
`)
	write("emit.go", `func asserts(call *ast.InvocationExpression) bool {
	id, ok := call.Function.(*ast.Identifier)
	return ok && id.Value == "len"
}

func switches(call *ast.InvocationExpression) bool {
	switch call.Function.(type) {
	case *ast.Identifier:
		return true
	}
	return false
}

func compares(cg *CodeGenerator, call *ast.InvocationExpression) bool {
	id, ok := declaredCallee(call)
	return ok && (id.Value == "len" || cg.programFunctions[id.Value] != nil)
}

func writes(cg *CodeGenerator, call *ast.InvocationExpression) bool {
	id, ok := writtenCallee(call)
	return ok && (runtimeBuiltins[id.Value] != "" || cg.foreignFnLocals[id.Value] != nil)
}

func walks(call *ast.InvocationExpression) { walk(call.Function) }
`)
	sites := readCalleeSites(t, dir)
	if !sites.asks {
		t.Error("builtinCallee of the written source reads the binding, and the test says it does not")
	}
	if len(sites.asserted) != 2 || !strings.HasPrefix(sites.asserted[0], "asserts ") || !strings.HasPrefix(sites.asserted[1], "switches ") {
		t.Errorf("want the assertion and the type switch reported, got %v", sites.asserted)
	}
	if len(sites.misused) != 2 || !strings.HasPrefix(sites.misused[0], "compares ") || !strings.HasPrefix(sites.misused[1], "writes ") {
		t.Errorf("want the comparison of a declared name and the lookup of a written name among the builtins reported, and not their lookups among the declarations: got %v", sites.misused)
	}
	if want := map[string]int{"asserts": 1, "switches": 1, "walks": 1}; fmt.Sprint(sites.reads) != fmt.Sprint(want) {
		t.Errorf("reads of the field: got %v, want %v", sites.reads, want)
	}

	// An accessor that takes a spelling for a builtin whatever the checker
	// bound, or that answers for a binding of the program, is none.
	for name, text := range map[string]string{
		"by the spelling alone": `func builtinCallee(call *ast.InvocationExpression) (*ast.Identifier, bool) {
	callee, named := call.Function.(*ast.Identifier)
	return callee, named && untypedBuiltin(callee.Value)
}
`,
		"for a value of the program": `func builtinCallee(call *ast.InvocationExpression) (*ast.Identifier, bool) {
	callee, _ := call.Function.(*ast.Identifier)
	switch call.CheckedBinding {
	case ast.CallIntrinsic, ast.CallValue:
		return callee, true
	case ast.CallUnresolved:
		return callee, untypedBuiltin(callee.Value)
	}
	return nil, false
}
`,
		"for every call without a binding": `func builtinCallee(call *ast.InvocationExpression) (*ast.Identifier, bool) {
	callee, _ := call.Function.(*ast.Identifier)
	switch call.CheckedBinding {
	case ast.CallIntrinsic, ast.CallUnresolved:
		return callee, true
	}
	return nil, false
}
`,
	} {
		other := t.TempDir()
		if err := os.WriteFile(filepath.Join(other, "callee.go"), []byte("package codegen\n\n"+text), 0o644); err != nil {
			t.Fatal(err)
		}
		if readCalleeSites(t, other).asks {
			t.Errorf("an accessor that answers %s is taken for one that answers from the binding", name)
		}
	}
}
