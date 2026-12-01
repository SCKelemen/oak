package parser

import (
	"go/ast"
	"go/parser"
	"go/token"
	"io/fs"
	"sort"
	"strings"
	"testing"
)

// Every recursion of this package is bounded (docs/spec/10-syntax.md
// section 15; limits.go). The nesting limit holds because the four
// productions that count a level stand on every cycle of the grammar. A
// production added tomorrow that calls itself by another way would recurse
// as far as a file asks, and nothing would notice until a file asked.
//
// TestEveryRecursionIsBounded reads the package's source, finds the
// functions that can reach themselves, and requires of each such group one
// of two things:
//
//   - a function of the group counts a level, by calling descend, so the
//     group goes round at most as often as the limit allows; or
//   - the group is listed in treeWalks below, with the reason: it follows a
//     tree the parser has already bounded and builds nothing deeper.

// treeWalks names, by one function each, the recursions that follow a tree
// and are as deep as it is. The parser bounds the tree it builds (limits.go)
// and the lowering of returns bounds the one it rebuilds (return_depth.go),
// so each of these is bounded by them.
var treeWalks = map[string]string{
	"returnLowering.prepareReturnValue":       "rewrites the operands of the function body in place, as deep as the body; the continuations it starts are counted in sequenceReturnGroup",
	"returnLowering.breakReturns":             "replaces the returns of a loop body, as deep as the body",
	"returnLowering.loops":                    "finds the loops of the function body, as deep as the body",
	"returnLowering.replaceQuantifierReturns": "replaces the returns of a quantifier's body, as deep as the body",
	"returnLowering.unwindSourceReturns":      "places the deferred statements at the returns of the function body, as deep as the body",
	"returnLowering.withReturnValue":          "follows the arms and the tail of one operand, as deep as the operand",
	"returnLowering.nestInExpression":         "follows the arms of one conditional to its blocks, where nestBlock counts the continuation",
	"returnLowering.nestInStatement":          "follows the alternatives of one statement to its blocks, where nestBlock counts the continuation",
	"returnLowering.snapshotReturnValue":      "follows the payloads of one variant expression",
	"returnLowering.snapshotReturnPlace":      "follows the path of one indexed place",
	"returnBindings.block":                    "resolves the names of the function body, as deep as the body",
	"returnBindings.pattern":                  "follows the payloads of one pattern",
	"blockReturns":                            "looks for a return in the function body, as deep as the body",
	"flattenReturnTails":                      "splices the tail blocks of the lowered body, as deep as the body",
	"visitReturnBlocks":                       "visits the blocks of one expression, as deep as the expression",
	"insertBeforeBreaks":                      "places deferred statements before the breaks of one block, as deep as the block",
	"cloneValue":                              "copies one statement or expression, as deep as it is",
	"Parser.rejectStatements":                 "visits the bodies of nested modules, as deep as they are nested",
	"treeMeasure.height":                      "measures a tree down to its limit and no further",
}

func TestEveryRecursionIsBounded(t *testing.T) {
	fset := token.NewFileSet()
	packages, err := parser.ParseDir(fset, ".", func(info fs.FileInfo) bool {
		return !strings.HasSuffix(info.Name(), "_test.go")
	}, 0)
	if err != nil {
		t.Fatal(err)
	}
	// A function is named as its receiver's type and its own name. A call
	// is resolved by the name of the variable it is made through, which in
	// this package is the receiver's own (p, lr, rb, m) in every method.
	declarations := map[string]*ast.FuncDecl{}
	receivers := map[string]string{"iter": "returnLowering"}
	name := func(fn *ast.FuncDecl) string {
		if fn.Recv == nil || len(fn.Recv.List) == 0 {
			return fn.Name.Name
		}
		typ := fn.Recv.List[0].Type
		if star, pointer := typ.(*ast.StarExpr); pointer {
			typ = star.X
		}
		owner := typ.(*ast.Ident).Name
		if names := fn.Recv.List[0].Names; len(names) > 0 {
			if known, seen := receivers[names[0].Name]; seen && known != owner {
				t.Fatalf("the receiver name %s stands for %s and %s: calls through it cannot be resolved by name", names[0].Name, known, owner)
			}
			receivers[names[0].Name] = owner
		}
		return owner + "." + fn.Name.Name
	}
	for _, pkg := range packages {
		for _, file := range pkg.Files {
			for _, declaration := range file.Decls {
				if fn, isFunction := declaration.(*ast.FuncDecl); isFunction && fn.Body != nil {
					declarations[name(fn)] = fn
				}
			}
		}
	}

	// The edges: every function a body names, called or handed on as a
	// value, the ones inside its function literals included. A function
	// literal that names the variable it is assigned to calls itself, which
	// is an edge from the function around it to itself.
	edges := map[string]map[string]bool{}
	counts := map[string]bool{} // the functions that count a level
	var registered []string     // the productions the expression loop calls through its tables
	for caller, fn := range declarations {
		out := map[string]bool{}
		var visit func(node ast.Node) bool
		visit = func(node ast.Node) bool {
			switch x := node.(type) {
			case *ast.SelectorExpr:
				owner := ""
				switch base := x.X.(type) {
				case *ast.Ident:
					owner = receivers[base.Name]
				case *ast.SelectorExpr:
					if base.Sel.Name == "p" {
						owner = "Parser"
					}
				}
				if _, declared := declarations[owner+"."+x.Sel.Name]; owner != "" && declared {
					out[owner+"."+x.Sel.Name] = true
					if x.Sel.Name == "descend" {
						counts[caller] = true
					}
				}
				ast.Inspect(x.X, visit)
				return false
			case *ast.Ident:
				if _, declared := declarations[x.Name]; declared {
					out[x.Name] = true
				}
			case *ast.AssignStmt:
				for i, value := range x.Rhs {
					literal, isLiteral := value.(*ast.FuncLit)
					target, isName := x.Lhs[min(i, len(x.Lhs)-1)].(*ast.Ident)
					if !isLiteral || !isName {
						continue
					}
					ast.Inspect(literal.Body, func(inner ast.Node) bool {
						if id, isIdent := inner.(*ast.Ident); isIdent && id.Name == target.Name {
							out[caller] = true
						}
						return true
					})
				}
			case *ast.CallExpr:
				if selector, isSelector := x.Fun.(*ast.SelectorExpr); isSelector && (selector.Sel.Name == "registerPrefix" || selector.Sel.Name == "registerInfix") && len(x.Args) == 2 {
					if production, isMethod := x.Args[1].(*ast.SelectorExpr); isMethod {
						registered = append(registered, "Parser."+production.Sel.Name)
					}
				}
			}
			return true
		}
		ast.Inspect(fn.Body, visit)
		edges[caller] = out
	}
	if len(registered) == 0 || !counts["Parser.parseExpression"] || !counts["Parser.parseStatement"] || !counts["Parser.parseTypeExpression"] || !counts["Parser.parsePattern"] {
		t.Fatalf("the test no longer reads the parser: %d productions registered, levels counted in %v", len(registered), counts)
	}
	for _, production := range registered {
		edges["Parser.parseExpressionLevel"][production] = true
	}

	// The groups of functions that reach themselves, with the functions
	// that count a level taken out of the graph: what is left of a cycle
	// is a recursion nothing counts.
	var (
		order   = map[string]int{}
		low     = map[string]int{}
		onStack = map[string]bool{}
		stack   []string
		next    int
		groups  [][]string
	)
	var connect func(v string)
	connect = func(v string) {
		order[v], low[v] = next, next
		next++
		stack = append(stack, v)
		onStack[v] = true
		for w := range edges[v] {
			if counts[w] {
				continue
			}
			if _, seen := order[w]; !seen {
				connect(w)
				low[v] = min(low[v], low[w])
			} else if onStack[w] {
				low[v] = min(low[v], order[w])
			}
		}
		if low[v] != order[v] {
			return
		}
		var group []string
		for {
			w := stack[len(stack)-1]
			stack = stack[:len(stack)-1]
			onStack[w] = false
			group = append(group, w)
			if w == v {
				break
			}
		}
		if len(group) > 1 || edges[v][v] {
			sort.Strings(group)
			groups = append(groups, group)
		}
	}
	functions := make([]string, 0, len(declarations))
	for function := range declarations {
		functions = append(functions, function)
	}
	sort.Strings(functions)
	for _, function := range functions {
		if _, seen := order[function]; !seen && !counts[function] {
			connect(function)
		}
	}

	used := map[string]bool{}
	for _, group := range groups {
		listed := 0
		for _, function := range group {
			if _, isWalk := treeWalks[function]; isWalk {
				used[function] = true
				listed++
			}
		}
		if listed > 1 {
			t.Errorf("treeWalks lists one recursion %d times: %s", listed, strings.Join(group, ", "))
		}
		if listed == 0 {
			t.Errorf("these functions reach themselves and none of them counts a level of nesting: %s\n  a production passes through parseStatement, parseExpression, parseTypeExpression or parsePattern on its way back to itself (limits.go);\n  a walk of a tree the parser built is listed in treeWalks with what bounds it", strings.Join(group, ", "))
		}
	}
	for function := range treeWalks {
		if !used[function] {
			t.Errorf("treeWalks lists %s, which no longer reaches itself without counting a level: remove the entry", function)
		}
	}
}
