package compiler

import (
	"fmt"
	"reflect"
	"regexp"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// The table of library request D77: a refinement of the program under the
// name of a builtin that generated text calls, beside the generator
// (docs/spec/83-modules.md section 3.4; compiler/generated_calls.go).
//
// A base is a program that asks for generated text and checks what the
// generated functions compute: its main gives 42. It imports nothing, so
// a call of a builtin in its checked tree that carries
// ast.InvocationExpression.Written is one the compiler put there, written
// by a generator or, for a literal set, read from the library's kernel;
// and the table reads the names from the tree: a
// generator that calls another builtin tomorrow has its rows without
// anyone adding them.
//
// A row is a base, such a name, and a refinement declared under it; the
// twin declares the same refinement under a name of its own. Nothing in
// either program uses the declaration, so the two are one program but for
// a name nothing reads: checked alike, with one value in the interpreter,
// and with one emitted C but for the declaration's own name. Before the
// repair the row for `u8` beside derive.reserved_zero was accepted and
// stopped on the refinement's guard, on every lane; the others were
// refused in text no reader could open.
var generatedCallBases = []struct {
	name, text string
	// calls are builtins the base's generated text is known to call: the
	// table fails if the tree does not show them, so that a base cannot
	// stop exercising its generator without a word.
	calls []string
	// otherC is set for a base whose emitted C is not held to its twin's.
	// The kernel of a literal set is inlined into the functions that call
	// it, and the source inliner reads a parameter's written type by its
	// name: beside a refinement under `u32` it binds an argument of a
	// parameter annotated `u32` to a temporary, where beside the twin it
	// puts the argument in place. The two texts compute one value and
	// differ in those temporaries, which no generated call decides; that
	// reader is of library request D70's kind and is not this table's.
	otherC bool
}{
	{"derive.reserved_zero over a scalar", `Rec: type = struct { x: i16, reserved: u8 }
clean: (v: Rec): Bool = derive.reserved_zero
main: (): i32 = (clean(Rec { x: 1, reserved: 0 }) && !clean(Rec { x: 1, reserved: 9 })) ? 42 | 7
`, []string{"u8"}, false},
	{"derive.reserved_zero over an array", `Frame: type = struct { x: i16, reserved: [3]u16 }
clean: (v: Frame): Bool = derive.reserved_zero
main: (): i32 = (clean(Frame { x: 1, reserved: [0, 0, 0] }) && !clean(Frame { x: 1, reserved: [0, 7, 0] })) ? 42 | 7
`, []string{"u16", "u32"}, false},
	{"derive.equal and derive.hash", `Inner: type = struct { a: u8, flag: Bool }
Outer: type = struct { id: u32, inner: Inner }
Kind: type = Plain | Tagged: u16
outer_eq: (a: Outer, b: Outer): Bool = derive.equal
outer_hash: (v: Outer): u64 = derive.hash
kind_eq: (a: Kind, b: Kind): Bool = derive.equal
kind_hash: (v: Kind): u64 = derive.hash
main: (): i32 = {
  x := Outer { id: 7, inner: Inner { a: 1, flag: true } }
  y := Outer { id: 7, inner: Inner { a: 1, flag: true } }
  z := Outer { id: 7, inner: Inner { a: 2, flag: true } }
  w := Outer { id: 7, inner: Inner { a: 1, flag: false } }
  same := outer_eq(x, y) && !outer_eq(x, z) && !outer_eq(x, w)
  kinds := kind_eq(Kind.Plain, Kind.Plain) && kind_eq(Kind.Tagged(3), Kind.Tagged(3)) && !kind_eq(Kind.Plain, Kind.Tagged(1))
  hashes := outer_hash(x) == outer_hash(y) && outer_hash(x) != outer_hash(z) && outer_hash(x) != outer_hash(w) && kind_hash(Kind.Plain) != kind_hash(Kind.Tagged(1))
  same && kinds && hashes ? 42 | 1
}
`, []string{"u64"}, false},
	{"derive.compare over a Bool member", `Ordering: type = Less | Equal | Greater
Flagged: type = struct { on: Bool, n: u32 }
flagged_cmp: (a: Flagged, b: Flagged): Ordering = derive.compare
is_less: (o: Ordering): Bool = o ? .Less => true | .Equal => false | .Greater => false
is_equal: (o: Ordering): Bool = o ? .Less => false | .Equal => true | .Greater => false
main: (): i32 = {
  a := Flagged { on: false, n: 9 }
  b := Flagged { on: true, n: 0 }
  c := Flagged { on: false, n: 9 }
  is_less(flagged_cmp(a, b)) && is_equal(flagged_cmp(a, c)) && !is_less(flagged_cmp(b, a)) ? 42 | 1
}
`, []string{"u64"}, false},
	{"a protocol with data", `Gate: protocol = {
  data { held: [2]u32 }
  init { held: [2]u32{ 7, 7 } }
  initial Idle
  mark: Idle -> Idle then { data.held[1] = 3 }
}
main: (): i32 {
  store: [1]GateData
  data: [*]GateData = span(&store)
  data[0] = gate_initial_data()
  s: GateState = gate_initial()
  s = gate_next(s, data, .Mark)
  data[0].held[1] == 3 ? 42 | 7
}
`, []string{"assert", "u32"}, false},
	{"a protocol driven by bytes", `Gate: protocol = {
  initial Even
  feed(b: u8): Even -> Odd when b < 128
  feed(b: u8): Even -> Even when b >= 128
  feed(b: u8): Odd -> Even when b < 128
  feed(b: u8): Odd -> Odd when b >= 128
}
main: (): i32 {
  text: [4]u8 = [1, 2, 3, 4]
  s: GateState = gate_run(gate_initial(), view(&text))
  s ? | .Even => 42 | _ => 7
}
`, []string{"assert", "len", "u32"}, false},
	// A literal set brings the library's kernel into a program that
	// imports nothing (compiler/literals.go, literalsKernel).
	{"a literal set", `Words: literals = { "alpha", "beta", "gamma" }
main: (): i32 {
  text: [16]u8 = [46, 46, 98, 101, 116, 97, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46]
  bytes: []u8 = view(&text)
  words_count(bytes) == 1 && words_find(bytes, 0) == 2 ? 42 | 7
}
`, []string{"len", "u32", "u64", "u8", "u8_trunc_u32"}, true},
}

// generatedCallRefinements are the refinements a row declares under a
// name: over a narrower and a wider base than most builtins the generators
// call, with a guard that fails on small values and one that never fails.
func generatedCallRefinements(name string) []string {
	narrow, wide := "u8", "u64"
	if name == "u8" {
		narrow = "u16"
	}
	if name == "u64" {
		wide = "u32"
	}
	return []string{
		fmt.Sprintf("type = %s where value > 5", narrow),
		fmt.Sprintf("type = %s where value == value", narrow),
		fmt.Sprintf("type = %s where value > 5", wide),
		fmt.Sprintf("type = %s where value == value", wide),
	}
}

const generatedCallOwnName = "zqownname"

// writtenBuiltinNames are the callees of the calls of a checked tree that a
// generator wrote as a builtin's, sorted.
func writtenBuiltinNames(root ast.Node) []string {
	seen := map[string]bool{}
	walkSyntax(reflect.ValueOf(root), func(node any) bool {
		if call, isCall := node.(*ast.InvocationExpression); isCall && call.Written == ast.CallIntrinsic {
			if callee, named := call.Function.(*ast.Identifier); named {
				seen[callee.Value] = true
			}
		}
		return true
	})
	names := make([]string, 0, len(seen))
	for name := range seen {
		names = append(names, name)
	}
	sort.Strings(names)
	return names
}

// mainInTheInterpreter is what main of a checked program gives in the
// interpreter, as text.
func mainInTheInterpreter(model *SemanticModel) (out string) {
	defer func() {
		if r := recover(); r != nil {
			out = fmt.Sprintf("panic: %v", r)
		}
	}()
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	if e, isErr := evaluator.Eval(model.Tree.Root, env).(*object.Error); isErr {
		return "stopped: " + e.Message
	}
	result := evaluator.Eval(parser.New(layout.New(scanner.New("main()"))).ParseProgram(), env)
	if e, isErr := result.(*object.Error); isErr {
		return "stopped: " + e.Message
	}
	if result == nil {
		return "nothing"
	}
	return result.Inspect()
}

func TestAGeneratedCallIsTheBuiltinBesideARefinementOfItsName(t *testing.T) {
	rows := 0
	for _, base := range generatedCallBases {
		t.Run(base.name, func(t *testing.T) {
			model, err := New().WithSource("generated.oak", base.text).Check().Get()
			if err != nil {
				t.Fatalf("the base is refused: %v", err)
			}
			if got := mainInTheInterpreter(model); got != "42" {
				t.Fatalf("the base gives %s, want 42", got)
			}
			names := writtenBuiltinNames(model.Tree.Root)
			for _, want := range base.calls {
				if i := sort.SearchStrings(names, want); i == len(names) || names[i] != want {
					t.Errorf("the generated text of the base calls no %s as a builtin (it calls %v): the base no longer holds that call", want, names)
				}
			}
			for _, name := range names {
				if regexp.MustCompile(`(^|[^A-Za-z0-9_.])` + regexp.QuoteMeta(name) + `\(`).MatchString(base.text) {
					// The base calls the name itself: beside a refinement
					// of the name that call is the program's, and the row
					// would not be the generated text's alone.
					continue
				}
				for _, refinement := range generatedCallRefinements(name) {
					rows++
					named := base.text + name + ": " + refinement + "\n"
					twin := base.text + generatedCallOwnName + ": " + refinement + "\n"
					row := name + ": " + refinement
					twinModel, err := New().WithSource("generated.oak", twin).Check().Get()
					if err != nil {
						t.Errorf("%s: the twin is refused: %v", row, err)
						continue
					}
					namedModel, err := New().WithSource("generated.oak", named).Check().Get()
					if err != nil {
						t.Errorf("%s: refused where the twin is accepted:\n%v", row, err)
						continue
					}
					if got, want := mainInTheInterpreter(namedModel), mainInTheInterpreter(twinModel); got != want {
						t.Errorf("%s: main gives %s in the interpreter, and %s with the refinement under a name of its own", row, got, want)
					}
					if got, want := writtenBuiltinNames(namedModel.Tree.Root), writtenBuiltinNames(twinModel.Tree.Root); !reflect.DeepEqual(got, want) {
						t.Errorf("%s: the generated text calls %v as builtins, and %v beside the twin", row, got, want)
					}
					if base.otherC {
						continue
					}
					namedC, err := New().WithSource("generated.oak", named).EmitC().Get()
					if err != nil {
						t.Errorf("%s: no C is emitted: %v", row, err)
						continue
					}
					twinC, err := New().WithSource("generated.oak", twin).EmitC().Get()
					if err != nil {
						t.Errorf("%s: no C is emitted for the twin: %v", row, err)
						continue
					}
					if where := differsButForTheName(withoutLayoutAgreements(cTokens(namedC)), withoutLayoutAgreements(cTokens(twinC)), name); where != "" {
						t.Errorf("%s: the emitted C is not the twin's but for the declaration's name: %s", row, where)
					}
				}
			}
		})
	}
	if rows < 40 {
		t.Errorf("the table has %d rows: the bases show too few generated calls", rows)
	}
}

// withoutLayoutAgreements is the C without the assertions that the C
// compiler lays a record out as the layout model does
// (`typedef char oak_layout_...[...];`, and `oak_union_layout_...` for a
// sum type). They are numbers of the model,
// and what the model gives a record whose field is written with a
// builtin's name, beside a declaration under that name, is library request
// D70's to hold (docs/spec/20-types.md section 11.0c), with a table of its
// own; a row here is about the calls of the generated text.
func withoutLayoutAgreements(tokens []string) []string {
	var out []string
	for i := 0; i < len(tokens); i++ {
		if tokens[i] == "typedef" && i+2 < len(tokens) && tokens[i+1] == "char" && (strings.HasPrefix(tokens[i+2], "oak_layout_") || strings.HasPrefix(tokens[i+2], "oak_union_layout_")) {
			for i < len(tokens) && tokens[i] != ";" {
				i++
			}
			continue
		}
		out = append(out, tokens[i])
	}
	return out
}

// differsButForTheName compares the C of a row with its twin's, token by
// token: a token that differs must be the name the C gives the twin's
// declaration, which holds the twin's own name. It says where the first
// other difference is, or nothing.
func differsButForTheName(named, twin []string, name string) string {
	if len(named) != len(twin) {
		return fmt.Sprintf("%d tokens, and %d for the twin", len(named), len(twin))
	}
	for i := range named {
		if named[i] != twin[i] && !strings.Contains(twin[i], generatedCallOwnName) {
			from := i - 6
			if from < 0 {
				from = 0
			}
			return fmt.Sprintf("%s for %s after %s", named[i], twin[i], strings.Join(named[from:i], " "))
		}
	}
	return ""
}
