package evaluator_test

import (
	"bytes"
	"go/ast"
	"go/parser"
	"go/printer"
	"go/token"
	"os"
	"sort"
	"strings"
	"testing"
)

// This test reads the source of this package.
//
// Storage declared without a value gets its value in one place:
// evalVariableDeclaration asks zeroValue, and where zeroValue has no zero
// value the declaration is an error (storageWithoutValue), or, for a
// global above the declaration of its type, a wait that the read of the
// name ends by asking zeroValue again (deferStorage, deferredZero). The
// interpreter once bound such a name to the unit value and went on, and
// both provers decided theorems of that value
// (docs/spec/125-verification.md section 4.4). The test holds the shape
// that keeps it from coming back: no other function asks the maker, the
// declaration binds nothing but what the maker made or what the program's
// initializer evaluated to, the maker gives the unit value to the unit
// type alone, no call in the package binds a name to the unit value, and
// a name's value is read in one function, so that nothing is handed the
// wait in place of the value.

// evaluatorSource parses the files of the package that are not tests.
func evaluatorSource(t *testing.T) (*token.FileSet, []*ast.File) {
	t.Helper()
	entries, err := os.ReadDir(".")
	if err != nil {
		t.Fatal(err)
	}
	fset := token.NewFileSet()
	var files []*ast.File
	for _, entry := range entries {
		name := entry.Name()
		if entry.IsDir() || !strings.HasSuffix(name, ".go") || strings.HasSuffix(name, "_test.go") {
			continue
		}
		file, err := parser.ParseFile(fset, name, nil, parser.SkipObjectResolution)
		if err != nil {
			t.Fatal(err)
		}
		files = append(files, file)
	}
	if len(files) < 10 {
		t.Fatalf("read %d files of the evaluator; the test is not in its directory", len(files))
	}
	return fset, files
}

// goText prints a node of the source.
func goText(fset *token.FileSet, node any) string {
	var out bytes.Buffer
	if err := printer.Fprint(&out, fset, node); err != nil {
		return err.Error()
	}
	return out.String()
}

// functionNamed finds a top-level function of the package.
func functionNamed(t *testing.T, files []*ast.File, name string) *ast.FuncDecl {
	t.Helper()
	for _, file := range files {
		for _, decl := range file.Decls {
			if fn, isFunc := decl.(*ast.FuncDecl); isFunc && fn.Recv == nil && fn.Name.Name == name {
				return fn
			}
		}
	}
	t.Fatalf("the evaluator has no function %s", name)
	return nil
}

// callsOf lists the calls of the function called name under node.
func callsOf(node ast.Node, name string) []*ast.CallExpr {
	var calls []*ast.CallExpr
	ast.Inspect(node, func(n ast.Node) bool {
		if call, isCall := n.(*ast.CallExpr); isCall {
			if callee, isIdent := call.Fun.(*ast.Ident); isIdent && callee.Name == name {
				calls = append(calls, call)
			}
		}
		return true
	})
	return calls
}

// bindersOf lists the calls under node that bind a name in an environment:
// a method called Set, Assign or AssignAt.
func bindersOf(node ast.Node) []*ast.CallExpr {
	var calls []*ast.CallExpr
	ast.Inspect(node, func(n ast.Node) bool {
		if call, isCall := n.(*ast.CallExpr); isCall {
			if method, isMethod := call.Fun.(*ast.SelectorExpr); isMethod {
				switch method.Sel.Name {
				case "Set", "Assign", "AssignAt":
					calls = append(calls, call)
				}
			}
		}
		return true
	})
	return calls
}

func TestZeroValueIsTheOneMakerOfStorageDeclaredWithoutAValue(t *testing.T) {
	fset, files := evaluatorSource(t)

	// 1. Who asks the maker: itself, for the parts of an aggregate; the
	// declaration, once; and the wait of a global above its type, once,
	// at the first read (deferredZero.value).
	askers := map[string]int{}
	for _, file := range files {
		for _, decl := range file.Decls {
			fn, isFunc := decl.(*ast.FuncDecl)
			if !isFunc || fn.Body == nil {
				continue
			}
			if n := len(callsOf(fn.Body, "zeroValue")); n != 0 {
				askers[fn.Name.Name] += n
			}
		}
	}
	names := make([]string, 0, len(askers))
	for name := range askers {
		names = append(names, name)
	}
	sort.Strings(names)
	if strings.Join(names, " ") != "evalVariableDeclaration value zeroValue" || askers["evalVariableDeclaration"] != 1 || askers["value"] != 1 {
		t.Errorf("zeroValue is called by %v (%v); want one call in evalVariableDeclaration, one in deferredZero.value and the maker's own", names, askers)
	}

	// 2. The declaration without a value: one branch, which binds what
	// the maker made and returns, or returns the error.
	declaration := functionNamed(t, files, "evalVariableDeclaration")
	var valueless *ast.IfStmt
	for _, statement := range declaration.Body.List {
		if branch, isIf := statement.(*ast.IfStmt); isIf && goText(fset, branch.Cond) == "vd.Value == nil && vd.Type != nil" {
			if valueless != nil {
				t.Fatalf("evalVariableDeclaration has two branches for a declaration without a value")
			}
			valueless = branch
		}
	}
	if valueless == nil {
		t.Fatalf("evalVariableDeclaration has no branch `vd.Value == nil && vd.Type != nil`")
	}
	if valueless.Else != nil {
		t.Errorf("the branch of a declaration without a value has an else")
	}
	last := valueless.Body.List[len(valueless.Body.List)-1]
	if result, isReturn := last.(*ast.ReturnStmt); !isReturn || goText(fset, result) != "return zero" {
		t.Errorf("the branch of a declaration without a value ends with `%s`, want `return zero`: it falls through to nothing", goText(fset, last))
	}
	made := false
	ast.Inspect(valueless.Body, func(n ast.Node) bool {
		if assign, isAssign := n.(*ast.AssignStmt); isAssign && len(assign.Lhs) == 2 && goText(fset, assign.Lhs[0]) == "zero" {
			if len(assign.Rhs) != 1 || len(callsOf(assign.Rhs[0], "zeroValue")) != 1 || !strings.HasPrefix(goText(fset, assign.Rhs[0]), "zeroValue(") {
				t.Errorf("`zero` is assigned from `%s`, want a call of zeroValue", goText(fset, assign.Rhs[0]))
			}
			made = true
		}
		return true
	})
	if !made {
		t.Errorf("the branch of a declaration without a value does not take `zero` from zeroValue")
	}
	binders := bindersOf(valueless.Body)
	if len(binders) != 1 || goText(fset, binders[0]) != "env.Set(vd.Name.Value, zero)" {
		texts := make([]string, 0, len(binders))
		for _, binder := range binders {
			texts = append(texts, goText(fset, binder))
		}
		t.Errorf("the branch of a declaration without a value binds %q, want only env.Set(vd.Name.Value, zero)", texts)
	}

	// 3. Every other binding of the declaration is the value its
	// initializer evaluated to, and each is reached only past a test that
	// the declaration has one.
	for _, binder := range bindersOf(declaration.Body) {
		if binder.Pos() >= valueless.Pos() && binder.End() <= valueless.End() {
			continue
		}
		if text := goText(fset, binder); text != "env.Set(vd.Name.Value, val)" {
			t.Errorf("evalVariableDeclaration binds `%s`, want the initializer's value `val`", text)
		}
	}
	for _, assign := range assignmentsTo(declaration.Body, "val") {
		text := goText(fset, assign.Rhs[0])
		switch {
		case text == "Eval(vd.Value, env)", text == "narrowInferredInt(val, vd, env)", text == "measuredValue(vd, val)", text == "copyValue(val)":
		default:
			t.Errorf("`val` is assigned from `%s`, which is not the initializer's value", text)
		}
	}
	guarded := false
	for _, statement := range declaration.Body.List {
		if branch, isIf := statement.(*ast.IfStmt); isIf && goText(fset, branch.Cond) == "vd.Value == nil" && branch.Pos() > valueless.End() {
			if result, isReturn := branch.Body.List[len(branch.Body.List)-1].(*ast.ReturnStmt); isReturn && strings.HasPrefix(goText(fset, result), "return newError(") {
				guarded = true
			}
		}
	}
	if !guarded {
		t.Errorf("past the branch of a declaration without a value, evalVariableDeclaration does not stop a declaration that has neither a type nor a value")
	}

	// 4. Where the storage has no value the name holds the reason, an
	// error, and only for a global.
	without := functionNamed(t, files, "storageWithoutValue")
	reasonIsAnError := false
	for _, param := range without.Type.Params.List {
		for _, name := range param.Names {
			if name.Name == "reason" && goText(fset, param.Type) == "*object.Error" {
				reasonIsAnError = true
			}
		}
	}
	if !reasonIsAnError {
		t.Errorf("storageWithoutValue has no parameter `reason *object.Error`")
	}
	for _, binder := range bindersOf(without.Body) {
		if text := goText(fset, binder); text != "env.Set(vd.Name.Value, reason)" {
			t.Errorf("storageWithoutValue binds `%s`, want only the reason", text)
		}
	}

	// A global that waits for its type is bound to the wait, and to
	// nothing else.
	for _, binder := range bindersOf(functionNamed(t, files, "deferStorage").Body) {
		if text := goText(fset, binder); text != "env.Set(vd.Name.Value, &deferredZero{typ: vd.Type, scope: env})" {
			t.Errorf("deferStorage binds `%s`, want only the wait", text)
		}
	}

	// 5. The maker gives the unit value to the unit type and to nothing
	// else, and reports no value as nil: the file that makes zero values
	// names the unit value once, where the builtin types have theirs.
	for _, file := range files {
		if fset.Position(file.Pos()).Filename != "zero.go" {
			continue
		}
		units := 0
		ast.Inspect(file, func(n ast.Node) bool {
			if name, isIdent := n.(*ast.Ident); isIdent && name.Name == "NULL" {
				units++
			}
			return true
		})
		if units != 1 {
			t.Errorf("zero.go names the unit value %d times, want once, for the unit type", units)
		}
	}
	unitCases := 0
	ast.Inspect(functionNamed(t, files, "builtinZero").Body, func(n ast.Node) bool {
		if clause, isCase := n.(*ast.CaseClause); isCase && len(clause.List) == 1 && goText(fset, clause.List[0]) == `"()"` {
			unitCases++
			if len(clause.Body) != 1 || goText(fset, clause.Body[0]) != "return NULL, true" {
				t.Errorf("the zero value of the unit type is made by `%s`, want `return NULL, true`", goText(fset, clause.Body))
			}
		}
		return true
	})
	if unitCases != 1 {
		t.Errorf("builtinZero has %d cases for the unit type, want one", unitCases)
	}
	for _, name := range []string{"zeroValue", "builtinZero", "libraryZero"} {
		ast.Inspect(functionNamed(t, files, name).Body, func(n ast.Node) bool {
			if result, isReturn := n.(*ast.ReturnStmt); isReturn && len(result.Results) == 2 && goText(fset, result.Results[1]) == "false" && goText(fset, result.Results[0]) != "nil" {
				t.Errorf("%s reports no zero value with `%s`; it returns nil with false", name, goText(fset, result))
			}
			return true
		})
	}

	// 6. No call in the package binds a name to the unit value.
	for _, file := range files {
		for _, binder := range bindersOf(file) {
			for _, argument := range binder.Args {
				if name, isIdent := argument.(*ast.Ident); isIdent && name.Name == "NULL" {
					t.Errorf("%s: `%s` binds a name to the unit value", fset.Position(binder.Pos()), goText(fset, binder))
				}
			}
		}
	}
}

// The value a name is bound to is read in one function, lookupCached,
// which every evaluated identifier goes through; what it is given by the
// lookup it passes through readBound, where a global that waits for its
// type becomes its zero value. Every other place that takes an object out
// of an environment by a name is listed here with what it takes: none of
// them is a global's value read past that function.
func TestANamesValueIsReadInOnePlace(t *testing.T) {
	fset, files := evaluatorSource(t)
	// The functions that take the object a name is bound to, by the
	// environment's accessor they call.
	takers := map[string]string{
		// The lookup: its callers are held below.
		"lookupBound": "At Locate",
		// A named cell of an atomic operation, and the local of a
		// callee's frame that the protocol explorer asks for by name
		// (ApplyNoCopyCapture): both read through readBound.
		"evalAtomicInvocation": "Get",
		"applyNoCopyCapture":   "Get",
		// A method under its receiver-qualified key, and the realization
		// of a dispatched function: functions, which a declaration with a
		// value binds.
		"callMethod":        "Get",
		"selectRealization": "Get",
	}
	found := map[string]map[string]bool{}
	for _, file := range files {
		for _, decl := range file.Decls {
			fn, isFunc := decl.(*ast.FuncDecl)
			if !isFunc || fn.Body == nil {
				continue
			}
			// A call whose first result is dropped asks whether the name
			// is bound, and takes nothing.
			asked := map[*ast.CallExpr]bool{}
			ast.Inspect(fn.Body, func(n ast.Node) bool {
				if assign, isAssign := n.(*ast.AssignStmt); isAssign && len(assign.Rhs) == 1 && len(assign.Lhs) >= 1 {
					if call, isCall := assign.Rhs[0].(*ast.CallExpr); isCall {
						if first, isIdent := assign.Lhs[0].(*ast.Ident); isIdent && first.Name == "_" {
							asked[call] = true
						}
					}
				}
				return true
			})
			ast.Inspect(fn.Body, func(n ast.Node) bool {
				call, isCall := n.(*ast.CallExpr)
				if !isCall || asked[call] {
					return true
				}
				method, isMethod := call.Fun.(*ast.SelectorExpr)
				if !isMethod {
					return true
				}
				switch method.Sel.Name {
				case "Get", "At", "Locate":
					if found[fn.Name.Name] == nil {
						found[fn.Name.Name] = map[string]bool{}
					}
					found[fn.Name.Name][method.Sel.Name] = true
				}
				return true
			})
		}
	}
	for name, accessors := range found {
		used := make([]string, 0, len(accessors))
		for accessor := range accessors {
			used = append(used, accessor)
		}
		sort.Strings(used)
		if want, listed := takers[name]; !listed || want != strings.Join(used, " ") {
			t.Errorf("%s takes what a name is bound to with %v; the functions that may are %v", name, used, takers)
		}
	}
	for name := range takers {
		if found[name] == nil {
			t.Errorf("%s no longer takes what a name is bound to: take it off the list", name)
		}
	}

	callers := func(callee string) string {
		var names []string
		for _, file := range files {
			for _, decl := range file.Decls {
				if fn, isFunc := decl.(*ast.FuncDecl); isFunc && fn.Body != nil && len(callsOf(fn.Body, callee)) != 0 {
					names = append(names, fn.Name.Name)
				}
			}
		}
		sort.Strings(names)
		return strings.Join(names, " ")
	}
	// The lookup without the read: whether a name is bound, and what a
	// store is about to replace.
	if got := callers("lookupBound"); got != "evalAssignmentStatement lookupCached lookupExists" {
		t.Errorf("lookupBound is called by %s; want the read, the test that a name is bound and the store", got)
	}
	// The read: an identifier's evaluation, the named cell and the
	// callee's local.
	if got := callers("readBound"); got != "applyNoCopyCapture evalAtomicInvocation lookupCached" {
		t.Errorf("readBound is called by %s; want lookupCached, the named cell of an atomic operation and the callee's local", got)
	}
	if got := callers("lookupCached"); got != "evalIdentifier" {
		t.Errorf("lookupCached is called by %s; want the evaluation of an identifier alone", got)
	}
	// The store does not read what it replaces: it asks only whether the
	// name holds an error or a cell, neither of which is stored to.
	store := functionNamed(t, files, "evalAssignmentStatement")
	text := goText(fset, store.Body)
	if !strings.Contains(text, "existing, ok := lookupBound(as.Name, env)") || strings.Count(text, "existing") != 3 ||
		!strings.Contains(text, "existing.(*object.Error)") || !strings.Contains(text, "existing.(*object.AtomicCell)") {
		t.Errorf("evalAssignmentStatement uses what the store replaces for more than the two tests of what it is:\n%s", text)
	}
}

// assignmentsTo lists the assignments under node whose only target is name.
func assignmentsTo(node ast.Node, name string) []*ast.AssignStmt {
	var found []*ast.AssignStmt
	ast.Inspect(node, func(n ast.Node) bool {
		if assign, isAssign := n.(*ast.AssignStmt); isAssign && len(assign.Lhs) == 1 && len(assign.Rhs) == 1 {
			if target, isIdent := assign.Lhs[0].(*ast.Ident); isIdent && target.Name == name {
				found = append(found, assign)
			}
		}
		return true
	})
	return found
}
