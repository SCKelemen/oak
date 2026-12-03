package compiler

import (
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"sync"
	"testing"

	"github.com/SCKelemen/oak/typechecker"
)

// A declaration of a body is in scope from its statement to the end of its
// block, and not before (docs/spec/10-syntax.md section 3). A function
// declared above it in the same body therefore names what the name meant
// there: a function of the package, or a builtin, whose name needs no
// declaration.
//
// Most builtins are told from a function by the spelling of the callee,
// and a function or a function-typed binding declared under one has an
// internal name from its declaration on (compiler/builtin_shadow.go),
// which a call above it does not have. A floating-point intrinsic steps
// aside for a binding of the program at each stage that knows it
// (docs/spec/20-types.md section 11.3.5), so a declaration under its name
// kept the name. The checker and the backends asked the scope where the
// call stands. The interpreter runs a function of a body in the scope it
// was declared in and asked that scope when the call ran, by which time
// the body had bound what it declares below the function: `use`, declared
// above a `min` of the body, ran that `min` in the interpreter. `oak
// prove` refuted the theorem that every build satisfies, and decided the
// one that says what the body's `min` returns.
//
// The table: for each kind of name a call can mean without a declaration,
// a body that declares a function under it after a function that calls
// the name, and the mirror, the declaration first. Every floating-point
// intrinsic is in it, as a function of the body and as a local that holds
// a function, and one name of each other kind. Each program states the
// value the source gives in a theorem, and has a twin that states the
// other candidate's: a prover that decides the twin has decided a false
// theorem.

// laterIntrinsic is how the table calls one floating-point intrinsic:
// its operands, whether it yields a Bool, and what the body's function of
// that name returns, which the intrinsic does not yield for the operands.
type laterIntrinsic struct {
	arguments  []string
	yieldsBool bool
	other      string
}

var laterIntrinsics = map[string]laterIntrinsic{
	"fma":         {[]string{"4.5", "2.0", "1.0"}, false, "1000.0"},
	"sqrt":        {[]string{"4.5"}, false, "1000.0"},
	"abs":         {[]string{"4.5"}, false, "1000.0"},
	"copysign":    {[]string{"4.5", "2.0"}, false, "1000.0"},
	"floor":       {[]string{"4.5"}, false, "1000.0"},
	"ceil":        {[]string{"4.5"}, false, "1000.0"},
	"trunc":       {[]string{"4.5"}, false, "1000.0"},
	"round":       {[]string{"4.5"}, false, "1000.0"},
	"round_even":  {[]string{"4.5"}, false, "1000.0"},
	"min":         {[]string{"4.5", "2.0"}, false, "1000.0"},
	"max":         {[]string{"4.5", "2.0"}, false, "1000.0"},
	"min_num":     {[]string{"4.5", "2.0"}, false, "1000.0"},
	"max_num":     {[]string{"4.5", "2.0"}, false, "1000.0"},
	"is_nan":      {[]string{"4.5"}, true, "true"},
	"is_finite":   {[]string{"4.5"}, true, "false"},
	"is_infinite": {[]string{"4.5"}, true, "true"},
	"is_normal":   {[]string{"4.5"}, true, "false"},
	"total_order": {[]string{"2.0", "2.0"}, true, "false"},
}

// laterIntrinsicSignature is the parameters, their names and the result of
// a function that takes the place of an intrinsic.
func laterIntrinsicSignature(shape laterIntrinsic) (signature string, names []string) {
	parameters := make([]string, len(shape.arguments))
	names = make([]string, len(shape.arguments))
	for i := range shape.arguments {
		names[i] = string(rune('a' + i))
		parameters[i] = names[i] + ": f64"
	}
	result := "f64"
	if shape.yieldsBool {
		result = "Bool"
	}
	return "(" + strings.Join(parameters, ", ") + "): " + result, names
}

// laterIntrinsicBody is the body of `f` for one intrinsic: `use` calls the
// name, and a function of the body declared under the name returns what
// the intrinsic does not. f is 1 when `use` ran the intrinsic and 2 when
// it ran the body's function. declaredFirst puts the declaration above
// `use`.
func laterIntrinsicBody(name string, shape laterIntrinsic, declaredFirst bool) string {
	signature, names := laterIntrinsicSignature(shape)
	use := fmt.Sprintf("  use: %s = %s(%s)\n", signature, name, strings.Join(names, ", "))
	declared := fmt.Sprintf("  %s: %s = %s\n", name, signature, shape.other)
	statements := use + declared
	if declaredFirst {
		statements = declared + use
	}
	return fmt.Sprintf("f: (): u32 {\n%s  use(%s) == %s ? u32(2) | u32(1)\n}\n", statements, strings.Join(shape.arguments, ", "), shape.other)
}

// laterIntrinsicLocal is the same with a local that holds a function in
// place of the body's function: `stand_in`, a function of the package that
// returns what the intrinsic does not. Declared after `use`, the local is
// not what `use` calls. Declared first it is called where it is in scope,
// in the block: a function of the body that read it would capture it.
func laterIntrinsicLocal(name string, shape laterIntrinsic, declaredFirst bool) string {
	signature, names := laterIntrinsicSignature(shape)
	standIn := fmt.Sprintf("stand_in: %s = %s\n\n", signature, shape.other)
	arguments := strings.Join(shape.arguments, ", ")
	if declaredFirst {
		return standIn + fmt.Sprintf("f: (): u32 {\n  %s := stand_in\n  %s(%s) == %s ? u32(2) | u32(1)\n}\n", name, name, arguments, shape.other)
	}
	use := fmt.Sprintf("  use: %s = %s(%s)\n", signature, name, strings.Join(names, ", "))
	return standIn + fmt.Sprintf("f: (): u32 {\n%s  %s := stand_in\n  use(%s) == %s ? u32(2) | u32(1)\n}\n", use, name, arguments, shape.other)
}

// laterFalseTwin is a program of the table with the theorem that states
// the other candidate's value, which the source does not give.
func laterFalseTwin(cell instanceCell) string {
	source := cell.files["cell.oak"]
	stated := fmt.Sprintf("means: theorem () { f() == u32(%d) }", cell.want)
	if strings.Count(source, stated) != 1 {
		panic("the program of " + cell.name + " does not state its value once")
	}
	return strings.Replace(source, stated, fmt.Sprintf("means_the_other: theorem () { f() == u32(%d) }", cell.other), 1)
}

// laterCells is the table.
func laterCells() []instanceCell {
	cell := func(group, name string, want, other int, body string) instanceCell {
		return instanceCell{group: group, name: name, want: want, other: other, files: instanceProgram(want, body), lanes: true, built: true}
	}
	refused := func(group, name, code, body string) instanceCell {
		return instanceCell{group: group, name: name, refuses: code, files: instanceRefused(body), lanes: true, built: true}
	}
	var cells []instanceCell
	for _, name := range typechecker.FloatIntrinsicNames() {
		shape := laterIntrinsics[name]
		cells = append(cells,
			cell("float intrinsic", name+", a function declared after its use", 1, 2, laterIntrinsicBody(name, shape, false)),
			cell("float intrinsic", name+", a function declared before its use", 2, 1, laterIntrinsicBody(name, shape, true)),
			cell("float intrinsic", name+", a local that holds a function, declared after its use", 1, 2, laterIntrinsicLocal(name, shape, false)),
			cell("float intrinsic", name+", a local that holds a function, declared before its use", 2, 1, laterIntrinsicLocal(name, shape, true)),
		)
	}
	cells = append(cells,
		// The neighbors of one intrinsic: a call that stands in the block
		// itself, above the declaration; a declaration in a block inside;
		// two functions above the declaration; a local that writes its
		// function type.
		cell("float intrinsic", "min, called in the block above its declaration", 1, 2, `f: (): u32 {
  r: f64 = min(4.5, 2.0)
  min: (a: f64, b: f64): f64 = 1000.0
  r == 1000.0 ? u32(2) | u32(1)
}
`),
		cell("float intrinsic", "min, declared in a block inside", 1, 2, `f: (): u32 {
  use: (a: f64, b: f64): f64 = min(a, b)
  r: f64 = 0.0
  {
    min: (a: f64, b: f64): f64 = 1000.0
    r = use(4.5, 2.0)
  }
  r == 1000.0 ? u32(2) | u32(1)
}
`),
		cell("float intrinsic", "min, declared after two functions that call it", 1, 2, `f: (): u32 {
  low: (a: f64, b: f64): f64 = min(a, b)
  use: (a: f64, b: f64): f64 = low(a, b) + min(a, b)
  min: (a: f64, b: f64): f64 = 1000.0
  use(4.5, 2.0) == 4.0 ? u32(1) | u32(2)
}
`),
		cell("float intrinsic", "min, a local that writes its function type, declared after its use", 1, 2, `stand_in: (a: f64, b: f64): f64 = 1000.0

f: (): u32 {
  use: (a: f64, b: f64): f64 = min(a, b)
  min: (f64, f64) -> f64 = stand_in
  use(4.5, 2.0) == 1000.0 ? u32(2) | u32(1)
}
`),
		// A local of the name that holds no function takes the name from
		// its statement on too, and is not renamed. The interpreter found
		// it from the function above, where the call was then of a value
		// that is no function, and a build stopped at the inliner's
		// spelling of the local: the interpreter takes the checker's
		// reading of the call (evaluator/floats.go), and the expansion
		// keeps a use the helper does not bind (compiler/inline.go). The
		// two more shapes of it are the intrinsic called in the helper's
		// own body, and a parameter of a function declared after the use.
		cell("float intrinsic", "min, a local that holds no function, declared after its use", 1, 2, `f: (): u32 {
  use: (a: f64, b: f64): f64 = min(a, b)
  min: f64 = 5.0
  use(4.5, 2.0) + min == 7.0 ? u32(1) | u32(2)
}
`),
		cell("float intrinsic", "min, a local that holds no function, declared after a call in the same body", 1, 2, `f: (): u32 {
  a: f64 = min(4.5, 2.0)
  min: f64 = 5.0
  a + min == 7.0 ? u32(1) | u32(2)
}
`),
		cell("float intrinsic", "min, a parameter of a function declared after its use", 1, 2, `stand_in: (a: f64, b: f64): f64 = 1000.0

f: (): u32 {
  use: (a: f64, b: f64): f64 = min(a, b)
  inner: (min: (f64, f64) -> f64): u32 = use(4.5, 2.0) == 1000.0 ? u32(2) | u32(1)
  inner(stand_in)
}
`),

		// A builtin with a fixed name, a conversion and a checked
		// operation: the body's function has an internal name from its
		// declaration on, and the call above it does not.
		cell("fixed name", "len, declared after its use", 3, 99, `f: (): u32 {
  use: (x: [3]u8): u32 = len(x)
  len: (x: [3]u8): u32 = u32(99)
  a: [3]u8 = [1, 2, 3]
  use(a)
}
`),
		cell("fixed name", "len, declared before its use", 99, 3, `f: (): u32 {
  len: (x: [3]u8): u32 = u32(99)
  use: (x: [3]u8): u32 = len(x)
  a: [3]u8 = [1, 2, 3]
  use(a)
}
`),
		cell("conversion", "u8_trunc_u32, declared after its use", 44, 7, `f: (): u32 {
  use: (x: u32): u8 = u8_trunc_u32(x)
  u8_trunc_u32: (x: u32): u8 = u8(7)
  u32(use(u32(300)))
}
`),
		cell("conversion", "u8_trunc_u32, declared before its use", 7, 44, `f: (): u32 {
  u8_trunc_u32: (x: u32): u8 = u8(7)
  use: (x: u32): u8 = u8_trunc_u32(x)
  u32(use(u32(300)))
}
`),
		cell("checked operation", "u32_saturating_add, declared after its use", 3, 99, `f: (): u32 {
  use: (a: u32, b: u32): u32 = u32_saturating_add(a, b)
  u32_saturating_add: (a: u32, b: u32): u32 = u32(99)
  use(u32(1), u32(2))
}
`),
		cell("checked operation", "u32_saturating_add, declared before its use", 99, 3, `f: (): u32 {
  u32_saturating_add: (a: u32, b: u32): u32 = u32(99)
  use: (a: u32, b: u32): u32 = u32_saturating_add(a, b)
  use(u32(1), u32(2))
}
`),

		// A layout query is written with a type argument.
		cell("layout query", "size_of, declared after the query", 4, 104, `f: (): u32 {
  use: (): u32 = size_of[u32]()
  size_of: (n: u32): u32 = n + u32(100)
  use()
}
`),
		cell("layout query", "size_of, declared before its use", 103, 4, `f: (): u32 {
  size_of: (n: u32): u32 = n + u32(100)
  use: (n: u32): u32 = size_of(n)
  use(u32(3))
}
`),

		// The spelling of an instance: the body's function is not the
		// instance, wherever it is declared.
		cell("instance", "same_u32, declared after the call of the generic function", 1, 101, instanceSame+`f: (): u32 {
  use: (x: u32): u32 = same(x)
  same_u32: (x: u32): u32 = x + u32(100)
  use(u32(1))
}
`),
		cell("instance", "same_u32, declared before the call of the generic function", 102, 2, instanceSame+`f: (): u32 {
  same_u32: (x: u32): u32 = x + u32(100)
  use: (x: u32): u32 = same(x) + same_u32(x)
  use(u32(1))
}
`),

		// A name of the package, which is in scope everywhere: the control.
		cell("function of the package", "pick, declared after its use", 1, 2, `pick: (x: u32, y: u32): u32 = x

f: (): u32 {
  use: (a: u32, b: u32): u32 = pick(a, b)
  pick: (x: u32, y: u32): u32 = y
  use(u32(1), u32(2))
}
`),
		cell("function of the package", "pick, declared before its use", 2, 1, `pick: (x: u32, y: u32): u32 = x

f: (): u32 {
  pick: (x: u32, y: u32): u32 = y
  use: (a: u32, b: u32): u32 = pick(a, b)
  use(u32(1), u32(2))
}
`),

		// A type constructed by a call of its name: no function of a body
		// takes it, wherever it is declared (OAK-T1003).
		refused("primitive type", "u8, declared after its use", "OAK-T1003", `f: (): u32 {
  use: (x: u32): u8 = u8(x)
  u8: (x: u32): u8 = u8(7)
  u32(use(u32(3)))
}
`),
		refused("refinement", "Small, declared after its use", "OAK-T1003", `Small: type = u32 where value < 10

f: (): u32 {
  use: (x: u32): Small = Small(x)
  Small: (x: u32): u32 = x + u32(100)
  u32(use(u32(3)))
}
`),
	)
	return cells
}

// TestALaterFunctionOfABodyIsNotTheBuiltinAboveIt is the table. Each
// program is checked as `oak vet` checks it, run by the interpreter on the
// checked tree, which is the evaluation `oak prove` and a session make,
// and built and run on the C lane. With OAK_LATER_NAME_CELLS set to a
// directory the test writes each program there, under a first line that
// says what the source gives, and beside it the twin with the false
// theorem, for the lanes a test of this package does not drive; with
// OAK_LATER_NAME_OUTCOMES set to a file it writes what each program gave.
func TestALaterFunctionOfABodyIsNotTheBuiltinAboveIt(t *testing.T) {
	// The table names every intrinsic the checker has.
	intrinsics := typechecker.FloatIntrinsicNames()
	if len(intrinsics) != len(laterIntrinsics) {
		t.Fatalf("the checker has %d floating-point intrinsics and the table calls %d", len(intrinsics), len(laterIntrinsics))
	}
	for _, name := range intrinsics {
		if _, called := laterIntrinsics[name]; !called {
			t.Fatalf("the table does not say how to call %s", name)
		}
	}
	dump := os.Getenv("OAK_LATER_NAME_CELLS")
	outcomes := os.Getenv("OAK_LATER_NAME_OUTCOMES")
	var lock sync.Mutex
	var lines []string
	t.Run("programs", func(t *testing.T) {
		for _, cell := range laterCells() {
			t.Run(cell.group+"/"+cell.name, func(t *testing.T) {
				t.Parallel()
				source := cell.files["cell.oak"]
				header := fmt.Sprintf("// want: %d\n", cell.want)
				if cell.refuses != "" {
					header = "// want: refused\n"
				}
				if dump != "" {
					if err := os.WriteFile(filepath.Join(dump, instanceCellFile(cell)+".oak"), []byte(header+source), 0o644); err != nil {
						t.Fatal(err)
					}
					if cell.refuses == "" {
						// The twin with the false theorem, for the provers.
						if err := os.WriteFile(filepath.Join(dump, instanceCellFile(cell)+"--false.oak"), []byte(header+"// theorem: false\n"+laterFalseTwin(cell)), 0o644); err != nil {
							t.Fatal(err)
						}
					}
				}
				interpreted, compiled := instanceOutcome(t, cell.compilation(t), cell.built)
				lock.Lock()
				lines = append(lines, fmt.Sprintf("%s\t%s\t%s\t%s\t%s", cell.group, cell.name, header[len("// want: "):len(header)-1], interpreted, compiled))
				lock.Unlock()
				if cell.refuses != "" {
					if interpreted != "refused "+cell.refuses {
						t.Errorf("the program is not refused with %s: the interpreter %s, the C lane %s\n%s", cell.refuses, interpreted, compiled, source)
					}
					return
				}
				want := fmt.Sprint(cell.want)
				if cell.interpreterLeft != "" {
					// Not run yet, though the source reads as want: what the
					// interpreter says.
					if !strings.HasPrefix(interpreted, cell.interpreterLeft) {
						t.Errorf("the interpreter: %s, and it said %q when this table was made\n%s", interpreted, cell.interpreterLeft, source)
					}
				} else if interpreted != want {
					t.Errorf("the interpreter: %s, and the source gives %s\n%s", interpreted, want, source)
				}
				if cell.buildLeft != "" {
					// Not built yet, though the source reads as want: the
					// code the build stops with.
					if compiled != "refused "+cell.buildLeft {
						t.Errorf("the C lane: %s, and the build stopped with %s when this table was made\n%s", compiled, cell.buildLeft, source)
					}
					return
				}
				if compiled != want {
					t.Errorf("the C lane: %s, and the source gives %s\n%s", compiled, want, source)
				}
			})
		}
	})
	if outcomes != "" {
		sort.Strings(lines)
		if err := os.WriteFile(outcomes, []byte(strings.Join(lines, "\n")+"\n"), 0o644); err != nil {
			t.Fatal(err)
		}
	}
}
