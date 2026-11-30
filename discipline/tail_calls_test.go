package discipline

import (
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

func parseForAnalysis(t *testing.T, input string) *ast.Program {
	t.Helper()
	p := parser.New(scanner.New(input))
	program := p.ParseProgram()
	if errs := p.Errors(); len(errs) > 0 {
		t.Fatalf("parser errors for %q: %v", input, errs)
	}
	return program
}

// declaration finds a function or method by its key in the call graph.
func declaration(t *testing.T, program *ast.Program, key string) *ast.FunctionStatement {
	t.Helper()
	for _, stmt := range program.Statements {
		if fn, ok := stmt.(*ast.FunctionStatement); ok && fn.Name != nil && fn.BindingName() == key {
			return fn
		}
	}
	t.Fatalf("no declaration %s", key)
	return nil
}

// tailCall is the one call in fn's result position.
func tailCall(t *testing.T, fn *ast.FunctionStatement) *ast.InvocationExpression {
	t.Helper()
	calls := lowerableTailInvocations(fn.Body)
	if len(calls) != 1 {
		t.Fatalf("%s has %d tail calls, want 1", fn.Name.Value, len(calls))
	}
	return calls[0]
}

// A package function, and a method of each receiver type, may share one
// name, and an unqualified call uses the package function
// (docs/spec/83-modules.md §2). Each declaration is its own node of the call
// graph: a method that calls the function of its name does not recurse, and
// a method declared after a function does not stand in for it.
func TestMethodAndFunctionOfOneNameAreSeparateDeclarations(t *testing.T) {
	for name, input := range map[string]string{
		"function first": "fn down(k: u32) -> u32 { k }\nfn (c: Counter) down(k: u32) -> u32 { down(k) }",
		"method first":   "fn (c: Counter) down(k: u32) -> u32 { down(k) }\nfn down(k: u32) -> u32 { k }",
		"two receivers":  "fn down(k: u32) -> u32 { k }\nfn (a: First) down(k: u32) -> u32 { down(k) }\nfn (b: Second) down(k: u32) -> u32 { down(k) }",
	} {
		t.Run(name, func(t *testing.T) {
			program := parseForAnalysis(t, input)
			result := AnalyzeProgram(program)
			if len(result.Diagnostics()) != 0 {
				t.Fatalf("a method calling the package function of its name is no recursion: %#v", result.Diagnostics())
			}
			if len(result.LoopLowered) != 0 || len(result.TrampolineGroups) != 0 {
				t.Fatalf("nothing recurses, so nothing is lowered: loops %v, groups %v", result.LoopLowered, result.TrampolineGroups)
			}
			for _, stmt := range program.Statements {
				fn := stmt.(*ast.FunctionStatement)
				if SelfTailLoop(fn) {
					t.Fatalf("%s must not be lowered to a loop", fn.BindingName())
				}
				for _, call := range lowerableTailInvocations(fn.Body) {
					if SelfCall(fn, call) {
						t.Fatalf("%s: the call of the package function was read as a self call", fn.BindingName())
					}
					if fn.Receiver != nil && Callee(call) != "down" {
						t.Fatalf("%s: callee = %q, want the package function down", fn.BindingName(), Callee(call))
					}
				}
			}
		})
	}
	// The function's own recursion is the function's, whatever a method of
	// the same name does and wherever it is declared.
	for _, method := range []string{"", "fn (c: Counter) walk(n: u32) -> u32 { n }\n"} {
		stack := AnalyzeProgram(parseForAnalysis(t, method+"fn walk(n: u32) -> u32 { 1 + walk(n) }\n"+method))
		if got := countCode(stack, CodeStackRecursion); got != 1 {
			t.Fatalf("stack recursion of the function produced %d %s records, want 1 (method %q): %#v", got, CodeStackRecursion, method, stack.Diagnostics())
		}
		tail := AnalyzeProgram(parseForAnalysis(t, method+"fn walk(n: u32) -> u32 { walk(n) }\n"+method))
		if !tail.LoopLowered["walk"] || len(tail.Diagnostics()) != 0 {
			t.Fatalf("tail recursion of the function must lower (method %q): %v %#v", method, tail.LoopLowered, tail.Diagnostics())
		}
	}
}

// The lowering reads what the checker resolved a call's callee to
// (ast.CallBinding), not the name alone. A function's own call is the one
// bound to the signature the checker binds for recursion (ast.CallSelf) or
// to a package-level declaration; a value in scope that carries the
// function's name, as the parameter of a function literal may, is no call of
// the function, and neither is an intrinsic.
func TestCalleeIsWhatTheCheckerResolved(t *testing.T) {
	for _, bound := range []struct {
		binding ast.CallBinding
		self    bool
	}{
		{ast.CallUnresolved, true}, // a tree the checker has not seen is read by the name
		{ast.CallSelf, true},
		{ast.CallPackageBinding, true},
		{ast.CallValue, false},
		{ast.CallIntrinsic, false},
		{ast.CallRefinement, false},
	} {
		program := parseForAnalysis(t, "fn f(n: u32) -> u32 { f(n) }")
		f := declaration(t, program, "f")
		call := tailCall(t, f)
		call.CheckedBinding = bound.binding
		if got := SelfCall(f, call); got != bound.self {
			t.Fatalf("binding %d: SelfCall = %v, want %v", bound.binding, got, bound.self)
		}
		if got := Callee(call) == "f"; got != bound.self {
			t.Fatalf("binding %d: Callee = %q", bound.binding, Callee(call))
		}
		if got := SelfTailLoop(f); got != bound.self {
			t.Fatalf("binding %d: SelfTailLoop = %v, want %v", bound.binding, got, bound.self)
		}
	}

	// A tail call between the members of a group is known the same way.
	const cycle = "fn ping(n: u32) -> u32 { pong(n) }\nfn pong(n: u32) -> u32 { ping(n) }"
	functions := func(program *ast.Program) map[string]*ast.FunctionStatement {
		return map[string]*ast.FunctionStatement{"ping": declaration(t, program, "ping"), "pong": declaration(t, program, "pong")}
	}
	program := parseForAnalysis(t, cycle)
	if !TrampolineLowerable([]string{"ping", "pong"}, functions(program)) {
		t.Fatal("two functions that tail-call each other share a trampoline")
	}
	tailCall(t, declaration(t, program, "ping")).CheckedBinding = ast.CallValue
	if TrampolineLowerable([]string{"ping", "pong"}, functions(program)) {
		t.Fatal("a call through a value named like a member is no call of the member")
	}

	// A method's dotted call of itself is no call of a package function.
	program = parseForAnalysis(t, "fn (c: Counter) count(n: u32) -> u32 { c.count(n) }")
	count := declaration(t, program, "Counter::count")
	call := tailCall(t, count)
	call.ResolvedMethod = "Counter::count"
	if SelfCall(count, call) || Callee(call) != "" || SelfTailLoop(count) {
		t.Fatal("a method is not lowered, and its dotted call reaches no package function")
	}
}

// What the borrow checker recorded on a call decides whether it borrows its
// caller's frame (ast.FrameBorrow), whatever the spelling suggests: the scan
// of the syntax serves only a call the borrow checker has not seen.
func TestBorrowCheckerFactDecidesTheLowering(t *testing.T) {
	program := parseForAnalysis(t, "fn walk(v: []u32, n: u32) -> u32 { next: [2]u32\nwalk(view(&next), n) }")
	walk := declaration(t, program, "walk")
	if SelfTailLoop(walk) {
		t.Fatal("unseen by the borrow checker, a view of a local keeps the call")
	}
	tailCall(t, walk).FrameBorrow = ast.FrameBorrowNone
	if result := AnalyzeProgram(program); !result.LoopLowered["walk"] || !SelfTailLoop(walk) || len(result.Diagnostics()) != 0 {
		t.Fatalf("recorded as borrowing nothing of the frame: must lower, got %v %#v", result.LoopLowered, result.Diagnostics())
	}

	program = parseForAnalysis(t, "fn walk(v: []u32, n: u32) -> u32 { walk(v, n) }")
	walk = declaration(t, program, "walk")
	if !SelfTailLoop(walk) {
		t.Fatal("unseen by the borrow checker, a view parameter passed along lowers")
	}
	tailCall(t, walk).FrameBorrow = ast.FrameBorrowLocal
	result := AnalyzeProgram(program)
	if result.LoopLowered["walk"] || SelfTailLoop(walk) {
		t.Fatal("recorded as borrowing the frame: must stay a call")
	}
	if got := countCode(result, CodeTailRecursionObligation); got != 1 {
		t.Fatalf("produced %d %s records, want exactly 1: %#v", got, CodeTailRecursionObligation, result.Diagnostics())
	}
	if got := countCode(result, CodeStackRecursion); got != 0 {
		t.Fatalf("pure tail recursion must not be a stack-recursion error, got %d", got)
	}

	// The same for a tail call between the members of a trampoline group.
	const group = "fn ping(s: [*]u32, n: u32) -> u32 { pong(s, n) }\nfn pong(s: [*]u32, n: u32) -> u32 { ping(s, n) }"
	program = parseForAnalysis(t, group)
	if passing := AnalyzeProgram(program); len(passing.TrampolineGroups) != 1 || len(passing.Diagnostics()) != 0 {
		t.Fatalf("members that pass their span parameter along share a trampoline: %v %#v", passing.TrampolineGroups, passing.Diagnostics())
	}
	tailCall(t, declaration(t, program, "ping")).FrameBorrow = ast.FrameBorrowLocal
	result = AnalyzeProgram(program)
	if len(result.TrampolineGroups) != 0 {
		t.Fatalf("a member whose tail call borrows its frame keeps the group out of a trampoline: %v", result.TrampolineGroups)
	}
	if got := countCode(result, CodeTailRecursionObligation); got != 1 {
		t.Fatalf("produced %d %s records, want exactly 1: %#v", got, CodeTailRecursionObligation, result.Diagnostics())
	}
}

// The scan of the syntax decides a call the borrow checker has not seen, on
// the side of keeping it. It follows a borrow into a field of a local record
// and into a pattern's binder, which name the borrowed storage without
// spelling it; the same forms over a parameter are the caller's storage.
func TestSyntaxScanFollowsFieldsAndBinders(t *testing.T) {
	for name, input := range map[string]string{
		"field of a local record":                "fn walk(v: []u8, n: u32) -> u32 { buf: [2]u8\nc: Cursor = open(view(&buf))\nwalk(c.data, n) }",
		"binder over a local view":               "fn walk(v: []u8, n: u32) -> u32 { buf: [2]u8\nw: []u8 = view(&buf)\nw ? | m => walk(m, n) }",
		"binder over a reborrow of a local span": "fn walk(v: []u8, n: u32) -> u32 { buf: [2]u8\ns: [*]u8 = span(&buf)\nview(s) ? | m => walk(m, n) }",
		"reborrow of a local span":               "fn walk(v: []u8, n: u32) -> u32 { buf: [2]u8\ns: [*]u8 = span(&buf)\nwalk(view(s), n) }",
	} {
		t.Run(name, func(t *testing.T) {
			program := parseForAnalysis(t, input)
			result := AnalyzeProgram(program)
			if result.LoopLowered["walk"] || SelfTailLoop(declaration(t, program, "walk")) {
				t.Fatal("a tail call that borrows the frame must not be lowered")
			}
			if got := countCode(result, CodeTailRecursionObligation); got != 1 {
				t.Fatalf("produced %d %s records, want exactly 1: %#v", got, CodeTailRecursionObligation, result.Diagnostics())
			}
		})
	}
	for name, input := range map[string]string{
		"field of a record parameter":                "fn walk(c: Cursor, v: []u8, n: u32) -> u32 { walk(c, c.data, n) }",
		"binder over a view parameter":               "fn walk(v: []u8, n: u32) -> u32 { v ? | m => walk(m, n) }",
		"binder over a reborrow of a span parameter": "fn walk(s: [*]u8, v: []u8, n: u32) -> u32 { view(s) ? | m => walk(s, m, n) }",
	} {
		t.Run(name, func(t *testing.T) {
			program := parseForAnalysis(t, input)
			result := AnalyzeProgram(program)
			if !result.LoopLowered["walk"] || !SelfTailLoop(declaration(t, program, "walk")) || len(result.Diagnostics()) != 0 {
				t.Fatalf("the caller's storage is passed on freely: %v %#v", result.LoopLowered, result.Diagnostics())
			}
		})
	}
}
