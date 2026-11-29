package discipline

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

func analyze(t *testing.T, input string) *Result {
	t.Helper()
	p := parser.New(scanner.New(input))
	program := p.ParseProgram()
	if errs := p.Errors(); len(errs) > 0 {
		t.Fatalf("parser errors for %q: %v", input, errs)
	}
	return AnalyzeProgram(program)
}

func countCode(result *Result, code diagnostic.Code) int {
	count := 0
	for _, d := range result.Diagnostics() {
		if d.Code == string(code) {
			count++
		}
	}
	return count
}

// The rank certificate must satisfy Oak.Discipline.Ranked: strict decrease on
// stack calls, no increase on tail calls.
func assertRankedCertificate(t *testing.T, program *ast.Program, result *Result) {
	t.Helper()
	functions := make(map[string]*ast.FunctionStatement)
	for _, stmt := range program.Statements {
		if fn, ok := stmt.(*ast.FunctionStatement); ok && fn.Name != nil {
			functions[fn.Name.Value] = fn
		}
	}
	for name, fn := range functions {
		for _, edge := range collectCallEdges(fn, functions) {
			callerRank, callerOK := result.Ranks[name]
			calleeRank, calleeOK := result.Ranks[edge.callee]
			if !callerOK || !calleeOK {
				t.Fatalf("missing rank for edge %s -> %s", name, edge.callee)
			}
			if edge.tail {
				if calleeRank > callerRank {
					t.Fatalf("tail edge %s -> %s increases rank (%d -> %d)", name, edge.callee, callerRank, calleeRank)
				}
			} else if calleeRank >= callerRank {
				t.Fatalf("stack edge %s -> %s does not decrease rank (%d -> %d)", name, edge.callee, callerRank, calleeRank)
			}
		}
	}
}

func TestLinearCallChainIsAcceptedWithValidRanks(t *testing.T) {
	input := "fn c(x: i32) -> i32 { x }\nfn b(x: i32) -> i32 { 1 + c(x) }\nfn a(x: i32) -> i32 { 1 + b(x) }"
	p := parser.New(scanner.New(input))
	program := p.ParseProgram()
	if errs := p.Errors(); len(errs) > 0 {
		t.Fatalf("parser errors: %v", errs)
	}
	result := AnalyzeProgram(program)
	if len(result.Diagnostics()) != 0 {
		t.Fatalf("linear chain must be clean, got %#v", result.Diagnostics())
	}
	assertRankedCertificate(t, program, result)
}

func TestDiamondCallGraphIsAccepted(t *testing.T) {
	input := "fn d(x: i32) -> i32 { x }\nfn b(x: i32) -> i32 { 1 + d(x) }\nfn c(x: i32) -> i32 { 2 + d(x) }\nfn a(x: i32) -> i32 { b(x) + c(x) }"
	result := analyze(t, input)
	if len(result.Diagnostics()) != 0 {
		t.Fatalf("diamond DAG must be clean, got %#v", result.Diagnostics())
	}
}

func TestStackRecursionIsRejected(t *testing.T) {
	// The self call feeds an addition, so it consumes a frame per iteration.
	result := analyze(t, "fn f(n: i32) -> i32 { 1 + f(n) }")
	if got := countCode(result, CodeStackRecursion); got != 1 {
		t.Fatalf("stack recursion produced %d %s diagnostics, want exactly 1: %#v",
			got, CodeStackRecursion, result.Diagnostics())
	}
}

func TestMutualStackRecursionIsRejected(t *testing.T) {
	result := analyze(t, "fn f(n: i32) -> i32 { 1 + g(n) }\nfn g(n: i32) -> i32 { 1 + f(n) }")
	if got := countCode(result, CodeStackRecursion); got != 1 {
		t.Fatalf("mutual stack recursion produced %d %s diagnostics, want exactly 1: %#v",
			got, CodeStackRecursion, result.Diagnostics())
	}
}

func TestSelfTailRecursionLowersToLoopSilently(t *testing.T) {
	result := analyze(t, "fn f(n: i32) -> i32 { f(n) }")
	if len(result.Diagnostics()) != 0 {
		t.Fatalf("loop-lowered self tail recursion must be silent, got %#v", result.Diagnostics())
	}
	if !result.LoopLowered["f"] {
		t.Fatal("self tail recursion in result position must be marked loop-lowered")
	}
}

func TestSelfTailRecursionWithBlockBodyLowers(t *testing.T) {
	result := analyze(t, "fn f(n: i32) -> i32 { x: i32 = 1\nf(x) }")
	if len(result.Diagnostics()) != 0 {
		t.Fatalf("block-body self tail recursion must be silent, got %#v", result.Diagnostics())
	}
	if !result.LoopLowered["f"] {
		t.Fatal("block-body self tail recursion must be marked loop-lowered")
	}
}

// Same-signature mutual tail recursion lowers to a trampoline: silent.
func TestMutualTailRecursionWithMatchingSignaturesLowers(t *testing.T) {
	result := analyze(t, "fn f(n: i32) -> i32 { g(n) }\nfn g(n: i32) -> i32 { f(n) }")
	if len(result.Diagnostics()) != 0 {
		t.Fatalf("trampoline-lowerable cycle must be silent, got %#v", result.Diagnostics())
	}
	if len(result.TrampolineGroups) != 1 {
		t.Fatalf("expected one trampoline group, got %#v", result.TrampolineGroups)
	}
	group := result.TrampolineGroups[0]
	if len(group) != 2 || group[0] != "f" || group[1] != "g" {
		t.Fatalf("trampoline group = %#v, want [f g]", group)
	}
}

// Mismatched signatures cannot share one engine frame: the obligation stays.
func TestMutualTailRecursionWithMismatchedSignaturesRecordsObligation(t *testing.T) {
	result := analyze(t, "fn f(n: i32) -> i32 { g(n) }\nfn g(m: i32) -> i32 { f(m) }")
	if got := countCode(result, CodeTailRecursionObligation); got != 1 {
		t.Fatalf("mismatched-signature tail cycle produced %d %s records, want exactly 1: %#v",
			got, CodeTailRecursionObligation, result.Diagnostics())
	}
	for _, d := range result.Diagnostics() {
		if d.Code == string(CodeTailRecursionObligation) && d.Severity != diagnostic.SeverityWarning {
			t.Fatalf("tail obligation must be a warning, got severity %v", d.Severity)
		}
	}
	if got := countCode(result, CodeStackRecursion); got != 0 {
		t.Fatalf("pure tail cycle must not be a stack-recursion error, got %d", got)
	}
	if len(result.TrampolineGroups) != 0 {
		t.Fatalf("mismatched signatures must not form a trampoline group: %#v", result.TrampolineGroups)
	}
}

// A variadic parameter is a view of a stack array of the calling frame
// (docs/spec/10-syntax.md §3): a loop that reuses the frame has nowhere to
// keep it, so self tail recursion through a variadic function stays a call
// and records the obligation, with the reason in a note.
func TestVariadicSelfTailRecursionRecordsObligation(t *testing.T) {
	for name, input := range map[string]string{
		"no trailing argument": "fn count(n: u32, rest: ...u32) -> u32 { count(n) }",
		"trailing arguments":   "fn count(n: u32, rest: ...u32) -> u32 { count(n, n, n) }",
		"variadic only":        "fn count(rest: ...u32) -> u32 { count() }",
	} {
		t.Run(name, func(t *testing.T) {
			result := analyze(t, input)
			if result.LoopLowered["count"] {
				t.Fatal("a variadic function must not be marked loop-lowered")
			}
			if got := countCode(result, CodeTailRecursionObligation); got != 1 {
				t.Fatalf("variadic self tail recursion produced %d %s records, want exactly 1: %#v",
					got, CodeTailRecursionObligation, result.Diagnostics())
			}
			if got := countCode(result, CodeStackRecursion); got != 0 {
				t.Fatalf("pure tail recursion must not be a stack-recursion error, got %d", got)
			}
			noted, helped := false, false
			for _, d := range result.Diagnostics() {
				for _, advice := range d.Advice {
					if advice.Kind == diagnostic.AdviceNote && strings.Contains(advice.Message, "count takes a variadic parameter") {
						noted = true
					}
					if advice.Kind == diagnostic.AdviceHelp && strings.Contains(advice.Message, "explicit loop") && !strings.Contains(advice.Message, "mutual tail-call lowering") {
						helped = true
					}
				}
			}
			if !noted || !helped {
				t.Fatalf("the obligation must say why the cycle is not lowered and what to write instead: %#v", result.Diagnostics())
			}
		})
	}
	// The same function without the variadic marker still lowers.
	if result := analyze(t, "fn count(n: u32, rest: []u32) -> u32 { count(n, rest) }"); !result.LoopLowered["count"] || len(result.Diagnostics()) != 0 {
		t.Fatalf("a view parameter must not change the lowering: lowered=%v %#v", result.LoopLowered["count"], result.Diagnostics())
	}
}

// The same holds for a trampoline group: its engine would rebind the shared
// variadic parameter in one frame.
func TestVariadicMutualTailRecursionRecordsObligation(t *testing.T) {
	result := analyze(t, "fn f(n: u32, rest: ...u32) -> u32 { g(n, n) }\nfn g(n: u32, rest: ...u32) -> u32 { f(n) }")
	if len(result.TrampolineGroups) != 0 {
		t.Fatalf("variadic functions must not form a trampoline group: %#v", result.TrampolineGroups)
	}
	if got := countCode(result, CodeTailRecursionObligation); got != 1 {
		t.Fatalf("variadic tail cycle produced %d %s records, want exactly 1: %#v",
			got, CodeTailRecursionObligation, result.Diagnostics())
	}
	if got := countCode(result, CodeStackRecursion); got != 0 {
		t.Fatalf("pure tail cycle must not be a stack-recursion error, got %d", got)
	}
}

// A self call whose arguments also self-call is not loop-lowerable: the inner
// call consumes a frame.
func TestSelfCallInArgumentIsStackRecursion(t *testing.T) {
	result := analyze(t, "fn f(n: i32) -> i32 { f(f(n)) }")
	if got := countCode(result, CodeStackRecursion); got != 1 {
		t.Fatalf("nested self call produced %d %s diagnostics, want exactly 1: %#v",
			got, CodeStackRecursion, result.Diagnostics())
	}
}

func TestBuiltinsAndUnknownCalleesAreNotEdges(t *testing.T) {
	result := analyze(t, "fn f(buf: [16]u8) -> u8 { v: []u8 = buf[0:8]\nexternal(v) }")
	if len(result.Diagnostics()) != 0 {
		t.Fatalf("builtin/unknown callees must not create edges, got %#v", result.Diagnostics())
	}
}

// Terminating recursion: a lowerable-shape match (base case + tail call)
// counts as tail position, so factorial-style functions lower to loops.
func TestFactorialShapedRecursionLowersToLoop(t *testing.T) {
	result := analyze(t, "fn fact(n: i32, acc: i32) -> i32 {\nn ?\n  | 0 -> acc\n  | _ -> fact(n - 1, acc * n)\n}")
	if len(result.Diagnostics()) != 0 {
		t.Fatalf("factorial-shaped recursion must be silent, got %#v", result.Diagnostics())
	}
	if !result.LoopLowered["fact"] {
		t.Fatal("factorial-shaped self tail recursion must be loop-lowered")
	}
}

// A self call in a catch-all binding arm is a lowerable tail site: the
// backend declares the binding inside the arm (codegen emitCatchAllBinding),
// so the recursion compiles to a loop with no recorded obligation.
func TestSelfCallInBindingArmIsLowered(t *testing.T) {
	result := analyze(t, "fn f(n: i32) -> i32 {\nn ?\n  | 0 -> 0\n  | m -> f(m - 1)\n}")
	if !result.LoopLowered["f"] {
		t.Fatal("a self call in a catch-all binding arm must be loop-lowered")
	}
	if got := countCode(result, CodeTailRecursionObligation); got != 0 {
		t.Fatalf("a lowered tail cycle recorded %d %s obligations: %#v", got, CodeTailRecursionObligation, result.Diagnostics())
	}
}

// A match over a non-identifier scrutinee is hoisted into a temporary by
// codegen, so self tail calls in its arms lower to loops cleanly.
func TestSelfCallUnderNonIdentifierScrutineeIsLowered(t *testing.T) {
	cases := map[string]string{
		"arithmetic scrutinee":     "fn f(n: i32) -> i32 {\n(n - 1) ?\n  | 0 -> 0\n  | _ -> f(n - 1)\n}",
		"bool match with wildcard": "count: (n: u32, acc: u32): u32 = n == u32(0) ? | true => acc | _ => count(n - u32(1), acc + u32(1))",
		"call ADT scrutinee":       "Step: type = | Done | More: u32\nstep: (n: u32): Step = n == u32(0) ? .Done | .More(n - u32(1))\ncount: (n: u32, acc: u32): u32 = step(n) ? | .Done => acc | .More(k) => count(k, acc + u32(1))",
	}
	for name, src := range cases {
		t.Run(name, func(t *testing.T) {
			result := analyze(t, src)
			if len(result.Diagnostics()) != 0 {
				t.Fatalf("expected clean loop-lowered recursion, got %#v", result.Diagnostics())
			}
			if len(result.LoopLowered) != 1 {
				t.Fatalf("expected one loop-lowered function, got %#v", result.LoopLowered)
			}
		})
	}
}

// A self call under a match shape the backend does not lower (a binding nested
// inside a variant payload) fails closed to the recorded obligation.
func TestSelfCallUnderNestedPayloadBindingIsNotLowered(t *testing.T) {
	src := "Res: type = | Ok: i32 | Err: i32\nOpt[T]: type = | Some: T | None\nfn f(w: Opt[Res]) -> i32 {\nw ?\n  | .Some(.Ok(v)) -> f(.None)\n  | .Some(.Err(e)) -> e\n  | .None -> 0\n}"
	result := analyze(t, src)
	if result.LoopLowered["f"] {
		t.Fatal("a match with a nested payload binding must not be loop-lowered")
	}
	if got := countCode(result, CodeTailRecursionObligation); got != 1 {
		t.Fatalf("non-lowerable tail cycle produced %d %s records, want exactly 1: %#v",
			got, CodeTailRecursionObligation, result.Diagnostics())
	}
}

// A tail call that passes a borrow of the function's own stack frame cannot
// reuse the frame in a loop (the next iteration would overwrite the borrowed
// storage before reading it), so it records OAK-D0102 and stays a call.
func TestFrameLocalBorrowInTailCallIsNotLowered(t *testing.T) {
	unlowered := map[string]string{
		"view of local array": `walk: (v: []u32, n: u32): u32 {
  local: [1]u32 = [1]u32{ n }
  n == u32(0) ? v[u32(0)] | walk(view(&local), n - u32(1))
}`,
		"span of local array": `walk: (s: [*]u32, n: u32): u32 {
  local: [1]u32 = [1]u32{ n }
  n == u32(0) ? s[u32(0)] | walk(span(&local), n - u32(1))
}`,
		"slice of local array": `walk: (v: []u32, n: u32): u32 {
  local: [2]u32 = [2]u32{ n, n }
  n == u32(0) ? v[u32(0)] | walk(local[0:1], n - u32(1))
}`,
		"indirect local view": `walk: (v: []u32, n: u32): u32 {
  local: [1]u32 = [1]u32{ n }
  w: []u32 = view(&local)
  n == u32(0) ? v[u32(0)] | walk(w, n - u32(1))
}`,
		"view compound literal": `walk: (v: []u32, n: u32): u32 {
  n == u32(0) ? v[u32(0)] | walk([]u32{ n }, n - u32(1))
}`,
	}
	for name, src := range unlowered {
		t.Run("refused/"+name, func(t *testing.T) {
			result := analyze(t, src)
			if result.LoopLowered["walk"] {
				t.Fatalf("frame-local borrow %q must not be loop-lowered", name)
			}
			if got := countCode(result, CodeTailRecursionObligation); got != 1 {
				t.Fatalf("expected 1 %s record, got %d: %#v", CodeTailRecursionObligation, got, result.Diagnostics())
			}
		})
	}

	stillLowered := map[string]string{
		"slice of caller view param": `sum_rest: (v: []u32, acc: u32): u32 {
  len(v) == u32(0) ? acc | sum_rest(v[1:len(v)], acc + v[u32(0)])
}`,
		"local borrow stays in helper": `peek: (v: []u32): u32 = v[u32(0)]
count: (n: u32, acc: u32): u32 {
  local: [1]u32 = [1]u32{ n }
  n == u32(0) ? acc | count(n - u32(1), acc + peek(view(&local)))
}`,
		"borrow of package global": `TABLE: [2]u32 = [2]u32{ u32(1), u32(2) }
walk: (v: []u32, n: u32): u32 = n == u32(0) ? v[u32(0)] | walk(view(&TABLE), n - u32(1))`,
	}
	for name, src := range stillLowered {
		t.Run("lowered/"+name, func(t *testing.T) {
			result := analyze(t, src)
			if len(result.Diagnostics()) != 0 {
				t.Fatalf("safe borrow %q should lower cleanly, got %#v", name, result.Diagnostics())
			}
			if len(result.LoopLowered) != 1 {
				t.Fatalf("safe borrow %q must be loop-lowered, got %#v", name, result.LoopLowered)
			}
		})
	}
}

// Bounded loops (docs/spec/85-discipline.md section 3, Oak.BoundedLoop): the
// canonical counter shape is recognized; everything else records OAK-D0103.
func TestBoundedLoopShapes(t *testing.T) {
	tests := []struct {
		name      string
		input     string
		wantD0103 int
	}{
		{"canonical literal bound", "i: i32 = 0\nwhile i < 10 {\ni = i + 1\n}", 0},
		{"canonical identifier bound", "n: i32 = 8\ni: i32 = 0\nwhile i < n {\ni = i + 2\n}", 0},
		{"inclusive bound", "i: i32 = 0\nwhile i <= 10 {\ni = i + 1\n}", 0},
		{"boolean condition", "i: i32 = 0\nwhile true {\ni = i + 1\n}", 1},
		{"missing advance", "i: i32 = 0\nwhile i < 10 {\nx: i32 = i\n}", 1},
		{"decrementing advance", "i: i32 = 0\nwhile i < 10 {\ni = i - 1\n}", 1},
		{"double assignment to counter", "i: i32 = 0\nwhile i < 10 {\ni = i + 1\ni = i + 1\n}", 1},
		{"bound mutated in body", "n: i32 = 8\ni: i32 = 0\nwhile i < n {\ni = i + 1\nn = n + 1\n}", 1},
		{"quotient bound", "n: u32 = 12\ni: u32 = 0\nwhile i < n / 4 {\ni = i + 1\n}", 0},
		{"literal quotient bound", "i: u32 = 0\nwhile i < 12 / 4 {\ni = i + 1\n}", 0},
		{"variable divisor", "n: u32 = 12\ng: u32 = 4\ni: u32 = 0\nwhile i < n / g {\ni = i + 1\n}", 1},
		{"zero divisor", "i: u32 = 0\nwhile i < 12 / 0 {\ni = i + 1\n}", 1},
		{"counter in quotient", "i: u32 = 0\nwhile i < i / 4 {\ni = i + 1\n}", 1},
		{"quotient numerator mutated", "n: u32 = 12\ni: u32 = 0\nwhile i < n / 4 {\nn = n + 4\ni = i + 1\n}", 1},
		{"quotient numerator conditionally mutated", "n: u32 = 12\ni: u32 = 0\nwhile i < n / 4 {\ni == 0 ? { n = n + 4 }\ni = i + 1\n}", 1},
		{"counter conditionally assigned twice", "n: u32 = 12\ni: u32 = 0\nwhile i < n / 4 {\ni == 0 ? { i = i + 1 }\ni = i + 1\n}", 1},
		// ml finding F6: `u32(1)` is the same constant as `1` (docs/spec/25-type-inference.md
		// section 3a), so a constructor-typed step or bound certifies the loop.
		{"constructor-typed step", "k: u32 = u32(0)\nwhile k < 10 {\nk = k + u32(1)\n}", 0},
		{"constructor-typed bound and step", "k: u32 = u32(0)\nwhile k < u32(10) {\nk = k + u32(1)\n}", 0},
		{"constructor-typed zero step", "k: u32 = u32(0)\nwhile k < 10 {\nk = k + u32(0)\n}", 1},
		{"constructor over a non-literal step", "s: u32 = 1\nk: u32 = u32(0)\nwhile k < 10 {\nk = k + u32(s)\n}", 1},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			result := analyze(t, tt.input)
			if got := countCode(result, CodeUnboundedLoop); got != tt.wantD0103 {
				t.Errorf("input %q: %d %s obligations, want %d: %#v",
					tt.input, got, CodeUnboundedLoop, tt.wantD0103, result.Diagnostics())
			}
		})
	}
}

// ml finding F8: an OAK-D0103 record names the enclosing function, carries
// the loop's position, and explains which part of the canonical shape the
// loop misses, so a rejected loop is found by reading rather than bisection.
func TestUnboundedLoopDiagnosticNamesFunctionAndPosition(t *testing.T) {
	result := analyze(t, "spin: (n: u32): u32 {\n  i: u32 = 0\n  while i < n {\n    i = i + 1\n    n = n - 1\n  }\n  i\n}\n")
	var found bool
	for _, d := range result.Diagnostics() {
		if string(d.Code) != string(CodeUnboundedLoop) {
			continue
		}
		found = true
		if !strings.Contains(d.Title, "spin") {
			t.Errorf("title must name the enclosing function: %q", d.Title)
		}
		if d.Range.Start.Line != 2 {
			t.Errorf("primary range must point at the while statement (line 3), got line %d", d.Range.Start.Line+1)
		}
		text := d.PlainText()
		if !strings.Contains(text, "3:3:") {
			t.Errorf("rendered diagnostic must carry the loop position even without a file:\n%s", text)
		}
		if !strings.Contains(text, "reassigned inside the loop body") {
			t.Errorf("primary label must explain the missing shape:\n%s", text)
		}
	}
	if !found {
		t.Fatalf("expected one %s record: %#v", CodeUnboundedLoop, result.Diagnostics())
	}
}

// ADT variant arms (nil or binding payload) are lowerable tail sites, so
// recursion with an ADT base case lowers to a loop.
func TestVariantArmTailRecursionLowers(t *testing.T) {
	result := analyze(t, "Count: type =\n  | More: i32\n  | Done\n\nwalk: (c: Count, acc: i32): i32 = c ?\n  | .Done -> acc\n  | .More(n) -> walk(.Done, acc + n)\n")
	if len(result.Diagnostics()) != 0 {
		t.Fatalf("variant-arm tail recursion must be silent, got %#v", result.Diagnostics())
	}
	if !result.LoopLowered["walk"] {
		t.Fatal("variant-arm self tail recursion must be loop-lowered")
	}
}
