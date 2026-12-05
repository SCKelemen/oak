package metal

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
// request D68).
//
// The type checker decides whether `name(...)` is a call of a builtin of
// the language or of a declaration of the program, and writes it on the
// call (ast.CallBinding). The emitter asks that in callee.go and nowhere
// else. It used to compare the callee's spelling with the builtins' names
// wherever it needed to know, and a call whose spelling and binding differ
// was read wrong: a function of the program named `min` was the float
// intrinsic on the device, and the function on the host.
//
// This test reads the package's source and builds nothing. It holds four
// things:
//
//   - No file but callee.go reads the callee of a call as a name: the
//     field `Function` is asserted to an identifier nowhere else, in an
//     assertion or in a type switch.
//   - builtinCallee answers from the checker's binding, for a call bound
//     to a builtin (ast.CallIntrinsic) and for no other.
//   - The tables of the builtins that the emitter writes by name, the
//     float intrinsics and the conversions, are read in one function,
//     (*emitter).builtin.
//   - That function is called in one place, (*emitter).call, with the
//     name builtinCallee returned for the call.
//
// What it cannot hold: a place that is handed a name by another place
// compares it as it likes. The names declaredCallee returns are looked up
// among the program's functions and compared with the names the library's
// package gives its cooperative reductions, which no function of a
// program can have (docs/spec/83-modules.md section 7); and a walk that
// enters the callee as it enters any expression reads the name there as
// the identifier it is. compiler/kernel_callee_test.go holds what the
// emitter then writes, for every float intrinsic.

// calleeSources is what the package's sources hold of the four.
type calleeSources struct {
	// asserted are the places outside callee.go that read the field
	// `Function` as a name.
	asserted []string
	// answers reports that builtinCallee compares the binding with
	// ast.CallIntrinsic, and with no other binding.
	answers bool
	// tables are the places outside (*emitter).builtin that name a table
	// of the builtins.
	tables []string
	// calls are the places that call (*emitter).builtin, each with
	// whether it stands in (*emitter).call under builtinCallee's answer
	// and hands that answer on.
	calls map[string]bool
}

// builtinTables are the tables the emitter looks a builtin's name up in.
var builtinTables = map[string]bool{"floatIntrinsics": true, "conversionRow": true}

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

func methodOfEmitter(fn *ast.FuncDecl, name string) bool {
	if fn == nil || fn.Name.Name != name || fn.Recv == nil || len(fn.Recv.List) != 1 {
		return false
	}
	star, isStar := fn.Recv.List[0].Type.(*ast.StarExpr)
	if !isStar {
		return false
	}
	receiver, isIdent := star.X.(*ast.Ident)
	return isIdent && receiver.Name == "emitter"
}

func readCalleeSources(t *testing.T, dir string) calleeSources {
	t.Helper()
	sources := calleeSources{calls: map[string]bool{}}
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
		at := func(n ast.Node) string {
			p := set.Position(n.Pos())
			return fmt.Sprintf("%s:%d", filepath.Base(p.Filename), p.Line)
		}
		for _, decl := range file.Decls {
			fn, isFunction := decl.(*ast.FuncDecl)
			if !isFunction || fn.Body == nil {
				continue
			}
			inBuiltin := methodOfEmitter(fn, "builtin")
			if own && fn.Name.Name == "builtinCallee" && fn.Recv == nil {
				compared := map[string]bool{}
				ast.Inspect(fn.Body, func(n ast.Node) bool {
					binary, isBinary := n.(*ast.BinaryExpr)
					if !isBinary {
						return true
					}
					for _, pair := range [][2]ast.Expr{{binary.X, binary.Y}, {binary.Y, binary.X}} {
						field, isField := pair[0].(*ast.SelectorExpr)
						value, isValue := pair[1].(*ast.SelectorExpr)
						if isField && isValue && field.Sel.Name == "CheckedBinding" {
							compared[value.Sel.Name] = true
						}
					}
					return true
				})
				sources.answers = len(compared) == 1 && compared["CallIntrinsic"]
			}
			// The statement under which a call of (*emitter).builtin
			// stands: `if name, isBuiltin := builtinCallee(call); isBuiltin`.
			answered := map[*ast.CallExpr]bool{}
			ast.Inspect(fn.Body, func(n ast.Node) bool {
				guard, isIf := n.(*ast.IfStmt)
				if !isIf {
					return true
				}
				assign, isAssign := guard.Init.(*ast.AssignStmt)
				if !isAssign || len(assign.Lhs) != 2 || len(assign.Rhs) != 1 {
					return true
				}
				asked, isCall := assign.Rhs[0].(*ast.CallExpr)
				asker, isIdent := func() (*ast.Ident, bool) {
					if !isCall {
						return nil, false
					}
					id, ok := asked.Fun.(*ast.Ident)
					return id, ok
				}()
				name, named := assign.Lhs[0].(*ast.Ident)
				holds, held := assign.Lhs[1].(*ast.Ident)
				condition, isCondition := guard.Cond.(*ast.Ident)
				if !isIdent || asker.Name != "builtinCallee" || !named || !held || !isCondition || condition.Name != holds.Name {
					return true
				}
				ast.Inspect(guard.Body, func(inner ast.Node) bool {
					call, isCall := inner.(*ast.CallExpr)
					if !isCall || len(call.Args) < 2 {
						return true
					}
					method, isMethod := call.Fun.(*ast.SelectorExpr)
					handed, isHanded := call.Args[1].(*ast.Ident)
					if isMethod && method.Sel.Name == "builtin" && isHanded && handed.Name == name.Name {
						answered[call] = true
					}
					return true
				})
				return true
			})
			ast.Inspect(fn.Body, func(n ast.Node) bool {
				switch v := n.(type) {
				case *ast.TypeAssertExpr:
					// `x.Function.(*ast.Identifier)`, and the guard of a
					// type switch, `x.Function.(type)`, whose cases are
					// read below.
					if !own && calleeField(v.X) && v.Type != nil && identifierType(v.Type) {
						sources.asserted = append(sources.asserted, at(v))
					}
				case *ast.TypeSwitchStmt:
					var guard ast.Expr
					switch stmt := v.Assign.(type) {
					case *ast.ExprStmt:
						guard = stmt.X
					case *ast.AssignStmt:
						if len(stmt.Rhs) == 1 {
							guard = stmt.Rhs[0]
						}
					}
					asserted, isAssert := guard.(*ast.TypeAssertExpr)
					if own || !isAssert || !calleeField(asserted.X) {
						return true
					}
					for _, stmt := range v.Body.List {
						for _, kind := range stmt.(*ast.CaseClause).List {
							if identifierType(kind) {
								sources.asserted = append(sources.asserted, at(kind))
							}
						}
					}
				case *ast.Ident:
					if builtinTables[v.Name] && !inBuiltin {
						sources.tables = append(sources.tables, at(v)+" ("+fn.Name.Name+" reads "+v.Name+")")
					}
				case *ast.CallExpr:
					if method, isMethod := v.Fun.(*ast.SelectorExpr); isMethod && method.Sel.Name == "builtin" {
						sources.calls[at(v)+" in "+fn.Name.Name] = methodOfEmitter(fn, "call") && answered[v]
					}
				}
				return true
			})
		}
	}
	sort.Strings(sources.asserted)
	sort.Strings(sources.tables)
	return sources
}

func TestACalleeIsReadInOnePlace(t *testing.T) {
	sources := readCalleeSources(t, ".")
	if len(sources.asserted) != 0 {
		t.Errorf("the callee of a call is read as a name outside callee.go, at %s: ask builtinCallee, builtinCall or declaredCallee, which answer from the checker's binding", strings.Join(sources.asserted, ", "))
	}
	if !sources.answers {
		t.Error("builtinCallee does not answer from the checker's binding alone: it compares CheckedBinding with ast.CallIntrinsic, and with nothing else")
	}
	if len(sources.tables) != 0 {
		t.Errorf("a table of the builtins is read outside (*emitter).builtin, at %s: a name is looked up there only after the checker bound the call to a builtin", strings.Join(sources.tables, ", "))
	}
	if len(sources.calls) != 1 {
		t.Errorf("(*emitter).builtin is called in %d places, want one, in (*emitter).call: %v", len(sources.calls), sources.calls)
	}
	for place, answered := range sources.calls {
		if !answered {
			t.Errorf("(*emitter).builtin is called at %s, and not in (*emitter).call under `if name, isBuiltin := builtinCallee(call); isBuiltin` with that name", place)
		}
	}
}

// TestTheCalleeTestSeesWhatItHolds gives the reader sources that break
// each of the four, so that a reader that sees nothing does not pass.
func TestTheCalleeTestSeesWhatItHolds(t *testing.T) {
	dir := t.TempDir()
	write := func(name, text string) {
		t.Helper()
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	write("callee.go", `package metal

func builtinCallee(call *ast.InvocationExpression) (string, bool) {
	if call.CheckedBinding != ast.CallIntrinsic && call.CheckedBinding != ast.CallUnresolved {
		return "", false
	}
	callee, _ := call.Function.(*ast.Identifier)
	return callee.Value, true
}
`)
	write("other.go", `package metal

func (em *emitter) builtin(call *ast.InvocationExpression, name string, want oakType) (string, error) {
	return floatIntrinsics[name], nil
}

func (em *emitter) call(call *ast.InvocationExpression, want oakType) (string, error) {
	if id, ok := call.Function.(*ast.Identifier); ok && floatIntrinsics[id.Value] != "" {
		return em.builtin(call, id.Value, want)
	}
	switch f := call.Function.(type) {
	case *ast.Identifier:
		return f.Value, nil
	}
	return "", nil
}

func (em *emitter) elsewhere(call *ast.InvocationExpression, want oakType) (string, error) {
	if name, isBuiltin := builtinCallee(call); isBuiltin {
		return em.builtin(call, name, want)
	}
	return "", nil
}
`)
	sources := readCalleeSources(t, dir)
	if len(sources.asserted) != 2 {
		t.Errorf("the reader sees %d reads of a callee as a name, want the assertion and the type switch: %v", len(sources.asserted), sources.asserted)
	}
	if sources.answers {
		t.Error("the reader takes a builtinCallee that answers for a call without a binding")
	}
	if len(sources.tables) != 1 {
		t.Errorf("the reader sees %d reads of a table outside (*emitter).builtin, want one: %v", len(sources.tables), sources.tables)
	}
	answered := 0
	for _, ok := range sources.calls {
		if ok {
			answered++
		}
	}
	if len(sources.calls) != 2 || answered != 0 {
		t.Errorf("the reader sees %d calls of (*emitter).builtin, %d of them as it should be called; want two, neither: %v", len(sources.calls), answered, sources.calls)
	}
}
