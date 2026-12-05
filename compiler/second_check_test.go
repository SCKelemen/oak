package compiler

import (
	"fmt"
	goast "go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
)

// A build checks a program twice where it expands a helper: as written,
// and with the helper's body where its call stood. What the program is
// told is what the first check found. The second is read for its errors,
// which are the compiler's (docs/spec/90-backend.md section 12).

// secondCheckProgram is one program in which the check of the expanded
// program finds something the check of the program as written does not,
// or finds again what it found.
type secondCheckProgram struct {
	name, source string
	// second is the code of what the second check finds beside the first
	// check's findings, or again: what a build must not list.
	second string
	// written says that the program as written carries the code: `oak
	// vet` lists it, and so does a build.
	written bool
	// keepsCall says that the helper is not copied today, so that a build
	// makes no second check of the program: the row holds the two
	// commands to one answer for the day the helper is copied.
	keepsCall bool
}

const secondCheckLight = "Light: type =\n  | Red\n  | Green\n\n"

var secondCheckPrograms = []secondCheckProgram{
	{
		name:   "an arm of a helper's match is unreachable in one copy",
		second: "OAK-T0203",
		source: secondCheckLight + `go: (l: Light): u32 = l ?
  | .Red => u32(0)
  | .Green => u32(1)

main: (): i32 {
  l: Light = .Green
  r: u32 = 41
  l ?
    | .Red => { r = u32(7) }
    | .Green => { r = r + go(l) }
  i32_bits_u32(r)
}
`,
	},
	{
		name:   "each arm of a helper's match is unreachable in one of two copies",
		second: "OAK-T0203",
		source: secondCheckLight + `go: (l: Light): u32 = l ?
  | .Red => u32(0)
  | .Green => u32(1)

main: (): i32 {
  l: Light = .Green
  r: u32 = 40
  l ?
    | .Red => { r = r + go(l) }
    | .Green => {
      r = r + go(l)
      r = r + go(l)
    }
  i32_bits_u32(r)
}
`,
	},
	{
		// Under a narrowing the arm of every other variant is unreachable
		// (above), and the arm a narrowing would leave covered is a
		// catch-all, whose helper keeps its call.
		name:      "an arm of a helper's match is covered where its call stands",
		second:    "OAK-T0202",
		keepsCall: true,
		source: secondCheckLight + `go: (l: Light): u32 = l ?
  | .Green => u32(1)
  | _ => u32(0)

main: (): i32 {
  l: Light = .Green
  r: u32 = 41
  l ?
    | .Red => { r = u32(7) }
    | .Green => { r = r + go(l) }
  i32_bits_u32(r)
}
`,
	},
	{
		name:    "the unreachable arm is written in the arm",
		second:  "OAK-T0203",
		written: true,
		source: secondCheckLight + `one: (x: u32): u32 = x + 1

main: (): i32 {
  l: Light = .Green
  r: u32 = 40
  l ?
    | .Red => { r = u32(7) }
    | .Green => {
      g: u32 = l ?
        | .Red => u32(0)
        | .Green => u32(1)
      r = one(r) + g
    }
  i32_bits_u32(r)
}
`,
	},
	{
		name:    "an assumption about a borrow written as an argument",
		second:  "OAK-B0110",
		written: true,
		source: `one: (x: u32): u32 = x + 1
pair: (a: [*]u32, b: [*]u32): u32 {
  i: u32 = 0
  while i < 1 {
    a[0] = a[0] + b[1]
    i = i + 1
  }
  a[0]
}
main: (): i32 {
  mem: [4]u32 = [4]u32{ 20, 21, 0, 0 }
  r: u32 = 0
  unsafe {
    r = pair(span(&mem), span(&mem))
  }
  i32_bits_u32(one(r))
}
`,
	},
	{
		name:    "an information at a guard of a helper",
		second:  "OAK-T0701",
		written: true,
		source: `below: (x: u32, lim: u32): Bool = x + 1 < lim
main: (): i32 {
  a: u32 = 3
  r: u32 = 40
  below(a, r) ? { r = r + 1 } | { }
  below(r, a) ? { } | { r = r + 1 }
  i32_bits_u32(r)
}
`,
	},
}

// secondCheckReading is what one check says of a program: whether it is
// accepted, and every diagnostic of the refusal or of the model, with its
// severity, its words and its place.
func secondCheckReading(t *testing.T, source, profile string, asBuilt bool) (accepted bool, said []string, expansions int) {
	t.Helper()
	comp := New().WithSource("program.oak", source).WithProfile(profile).WithCodegenChecks()
	comp.options.InlineHelpers = asBuilt
	model, err := comp.Check().Get()
	var diagnostics []*diagnostic.Diagnostic
	if err != nil {
		refusal, coded := err.(*DiagnosticError)
		if !coded {
			t.Fatalf("the check stopped on no diagnostic: %v", err)
		}
		said = append(said, "refused in "+refusal.Phase)
		diagnostics = refusal.Diagnostics
	} else {
		accepted = true
		diagnostics = model.Diagnostics
		for _, remark := range model.Optimizations.Remarks {
			if remark.Transform == OptimizationInlineLeaf {
				expansions++
			}
		}
	}
	var lines []string
	for _, d := range diagnostics {
		if d != nil {
			lines = append(lines, fmt.Sprintf("%v %s %s at %d:%d", d.Severity, d.Code, d.Message, d.Range.Start.Line+1, d.Range.Start.Character+1))
		}
	}
	sort.Strings(lines)
	return accepted, append(said, lines...), expansions
}

// TestABuildListsWhatTheWrittenProgramIsTold holds the check a build makes
// to the check `oak vet` makes, for each kind of thing the check of an
// expanded program can find beside an error: under the default and the
// strict profile the two accept the same programs and say the same lines,
// each as often.
func TestABuildListsWhatTheWrittenProgramIsTold(t *testing.T) {
	for _, program := range secondCheckPrograms {
		t.Run(program.name, func(t *testing.T) {
			for _, profile := range []string{"default", "strict"} {
				vetAccepts, vet, _ := secondCheckReading(t, program.source, profile, false)
				buildAccepts, build, expansions := secondCheckReading(t, program.source, profile, true)
				if vetAccepts != buildAccepts || strings.Join(vet, "\n") != strings.Join(build, "\n") {
					t.Errorf("under the %s profile `oak vet` and a build say two things:\n`oak vet` (accepted %t):\n  %s\na build (accepted %t):\n  %s",
						profile, vetAccepts, strings.Join(vet, "\n  "), buildAccepts, strings.Join(build, "\n  "))
				}
				carried := strings.Contains(strings.Join(vet, "\n"), " "+program.second+" ")
				if carried != program.written {
					t.Errorf("under the %s profile the program as written carries %s: %t, and the table says %t", profile, program.second, carried, program.written)
				}
				if profile == "default" {
					if !vetAccepts {
						t.Errorf("the program is refused under the default profile: %s", strings.Join(vet, "; "))
					}
					if buildAccepts && (expansions == 0) != program.keepsCall {
						t.Errorf("a build expands %d helpers of the program, and the table says that the helper keeps its call: %t", expansions, program.keepsCall)
					}
				}
				if profile == "strict" && vetAccepts == program.written && program.second != "OAK-T0701" {
					t.Errorf("under the strict profile `oak vet` accepts the program: %t, and it carries %s as written: %t", vetAccepts, program.second, program.written)
				}
			}
		})
	}
}

// TestTheSecondCheckIsReadInOnePlace reads the check stage's source: what
// the type checker and the borrow checker say of the tree the lanes read
// goes through inlineSourceCheck.ofSecondCheck and nowhere else, and that
// function returns the errors alone once a first check was made.
func TestTheSecondCheckIsReadInOnePlace(t *testing.T) {
	fset := token.NewFileSet()
	parse := func(name string) *goast.File {
		t.Helper()
		file, err := parser.ParseFile(fset, name, nil, 0)
		if err != nil {
			t.Fatal(err)
		}
		return file
	}
	method := func(file *goast.File, receiver, name string) *goast.FuncDecl {
		t.Helper()
		for _, decl := range file.Decls {
			fn, isFunction := decl.(*goast.FuncDecl)
			if !isFunction || fn.Name.Name != name || fn.Recv == nil || len(fn.Recv.List) != 1 {
				continue
			}
			if types.ExprString(fn.Recv.List[0].Type) == receiver {
				return fn
			}
		}
		t.Fatalf("no method %s of %s", name, receiver)
		return nil
	}
	// The call each expression is an argument of, by the expression.
	argumentOf := func(root goast.Node) map[goast.Expr]string {
		of := map[goast.Expr]string{}
		goast.Inspect(root, func(node goast.Node) bool {
			if call, isCall := node.(*goast.CallExpr); isCall {
				for _, argument := range call.Args {
					of[argument] = types.ExprString(call.Fun)
				}
			}
			return true
		})
		return of
	}

	check := method(parse("compilation.go"), "Compilation", "check")
	arguments := argumentOf(check)
	readers := map[string]bool{"explainUnqualifiedNames": true, "comp.names.finish": true, "sourceCheck.ofSecondCheck": true}
	// What the two checkers of the stage hand out: tc.Diagnostics() and
	// the loans checkProgramLoans returns.
	typeLists, loanLists, loans := 0, 0, 0
	goast.Inspect(check, func(node goast.Node) bool {
		switch n := node.(type) {
		case *goast.CallExpr:
			switch types.ExprString(n.Fun) {
			case "tc.Diagnostics":
				typeLists++
				if !readers[arguments[n]] {
					t.Errorf("%s: the type checker's diagnostics are read by %q", fset.Position(n.Pos()), arguments[n])
				}
			case "checkProgramLoans":
				loans++
			}
		case *goast.Ident:
			if n.Name == "loans" && n.Obj != nil && n.Obj.Pos() != n.Pos() {
				loanLists++
				if !readers[arguments[n]] {
					t.Errorf("%s: the borrow checker's diagnostics are read by %q", fset.Position(n.Pos()), arguments[n])
				}
			}
		case *goast.AssignStmt:
			for i, target := range n.Lhs {
				name := types.ExprString(target)
				if name != "typeDiagnostics" && name != "borrowDiagnostics" && name != "loans" {
					continue
				}
				if len(n.Rhs) != len(n.Lhs) {
					t.Errorf("%s: %s is assigned with others", fset.Position(n.Pos()), name)
					continue
				}
				value := types.ExprString(n.Rhs[i])
				want := map[string]string{
					"typeDiagnostics":   "sourceCheck.ofSecondCheck(tc.Diagnostics())",
					"borrowDiagnostics": "sourceCheck.ofSecondCheck(loans)",
					"loans":             "checkProgramLoans(tree.Root, tc)",
				}[name]
				if value != want {
					t.Errorf("%s: %s is %s, not %s", fset.Position(n.Pos()), name, value, want)
				}
			}
		}
		return true
	})
	if typeLists != 3 || loans != 1 || loanLists != 2 {
		t.Errorf("the stage reads the type checker's diagnostics in %d places, checks loans in %d and reads them in %d: 3, 1 and 2 are known (the names, the finishing and the second check)", typeLists, loans, loanLists)
	}

	// One function reads a second check, and the stage calls it twice.
	calls := 0
	sources, err := filepath.Glob("*.go")
	if err != nil {
		t.Fatal(err)
	}
	for _, name := range sources {
		if strings.HasSuffix(name, "_test.go") {
			continue
		}
		text, err := os.ReadFile(name)
		if err != nil {
			t.Fatal(err)
		}
		found := len(regexp.MustCompile(`\.ofSecondCheck\(`).FindAll(text, -1))
		if found != 0 && name != "compilation.go" {
			t.Errorf("%s reads a second check", name)
		}
		calls += found
	}
	if calls != 2 {
		t.Errorf("a second check is read in %d places, not 2", calls)
	}

	validation := parse("inline_validation.go")
	second := method(validation, "inlineSourceCheck", "ofSecondCheck")
	var body []string
	for _, statement := range second.Body.List {
		switch s := statement.(type) {
		case *goast.IfStmt:
			var inner []string
			for _, in := range s.Body.List {
				if ret, isReturn := in.(*goast.ReturnStmt); isReturn && len(ret.Results) == 1 {
					inner = append(inner, "return "+types.ExprString(ret.Results[0]))
				} else {
					inner = append(inner, "?")
				}
			}
			body = append(body, "if "+types.ExprString(s.Cond)+" { "+strings.Join(inner, "; ")+" }")
		case *goast.ReturnStmt:
			if len(s.Results) == 1 {
				body = append(body, "return "+types.ExprString(s.Results[0]))
			} else {
				body = append(body, "?")
			}
		default:
			body = append(body, "?")
		}
	}
	if got, want := strings.Join(body, "; "), "if !check.made { return current }; return diagnosticErrors(current)"; got != want {
		t.Errorf("ofSecondCheck is\n  %s\nand not\n  %s", got, want)
	}

	// The first check is made when both of its gates have passed, in one
	// place.
	var made []token.Pos
	var gates []token.Pos
	goast.Inspect(validation, func(node goast.Node) bool {
		switch n := node.(type) {
		case *goast.AssignStmt:
			if len(n.Lhs) == 1 && strings.HasSuffix(types.ExprString(n.Lhs[0]), ".made") {
				made = append(made, n.Pos())
				if value := types.ExprString(n.Rhs[0]); value != "true" {
					t.Errorf("%s: made is assigned %s", fset.Position(n.Pos()), value)
				}
			}
		case *goast.CallExpr:
			if name := types.ExprString(n.Fun); name == "comp.gateTypes" || name == "comp.gate" {
				gates = append(gates, n.Pos())
			}
		}
		return true
	})
	if len(made) != 1 || len(gates) != 2 {
		t.Fatalf("the first check is marked made in %d places and has %d gates: 1 and 2 are known", len(made), len(gates))
	}
	for _, gate := range gates {
		if gate > made[0] {
			t.Errorf("%s: a gate of the first check stands after the check is marked made (%s)", fset.Position(gate), fset.Position(made[0]))
		}
	}
}
