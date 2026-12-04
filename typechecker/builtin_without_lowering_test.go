package typechecker

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// builtinWithoutLoweringCases are calls the checker types as the builtin
// constructor of a name the compiled lanes have no lowering for
// (BuiltinWithoutLowering), without a declaration of the name and under
// each binding that leaves the name the builtin's: the name of a
// primitive type is a type in every scope, so a value that holds a
// function and is named like one is not what the call calls
// (docs/spec/83-modules.md section 3.4). The call is at line:column.
var builtinWithoutLoweringCases = []struct {
	name, source string
	line, column int
	builtin      string
	help         string
}{
	{"int", "main: (): i32 {\n  y := int(5)\n  0\n}\n", 2, 8, "int", "i32 on this target"},
	{"uint", "main: (): i32 {\n  y := uint(5)\n  0\n}\n", 2, 8, "uint", "u32 on this target"},
	{"uptr", "main: (): i32 {\n  y := uptr(5)\n  0\n}\n", 2, 8, "uptr", "u64 on this target"},
	{"ptr", "main: (): i32 {\n  y := ptr(5)\n  0\n}\n", 2, 8, "ptr", "i64 on this target"},
	{"string", "main: (): i32 {\n  s := string(\"a\")\n  0\n}\n", 2, 8, "string", "write the string itself"},
	{"an operand", "main: (): i32 {\n  x: uint = 2\n  y := x + uint(5)\n  0\n}\n", 3, 12, "uint", "u32 on this target"},
	// The checker types the argument of a constructor a second time,
	// against the constructed type: the call is still refused once.
	{"an argument of a constructor", "main: (): i32 = i32(int(5))\n", 1, 21, "int", "i32 on this target"},
	{"under a local that holds a function", "main: (): i32 {\n  uint := fn(x: u32): u32 = x + 37\n  y := uint(5)\n  0\n}\n", 3, 8, "uint", "u32 on this target"},
	{"under a local that is another function", "inc: (x: u32): u32 = x + 37\nmain: (): i32 {\n  uint := inc\n  y := uint(5)\n  0\n}\n", 4, 8, "uint", "u32 on this target"},
	{"under a parameter that holds a function", "run: (int: (i32) -> i32): int = int(5)\nmain: (): i32 = 0\n", 1, 33, "int", "i32 on this target"},
	{"under a parameter that holds a scalar", "run: (uint: u32): uint = uint(5)\nmain: (): i32 = 0\n", 1, 26, "uint", "u32 on this target"},
	{"under the binder of an arm",
		"Maybe: type = Some: (u32) -> u32 | None\ninc: (x: u32): u32 = x + 37\nrun: (m: Maybe): uint = m ? .Some(uint) => uint(5) | .None => 0\nmain: (): i32 = 0\n",
		3, 44, "uint", "u32 on this target"},
}

// A builtin constructor the compiled lanes have no lowering for is
// refused for them at the call (docs/spec/90-backend.md section 5b,
// library request D58): one diagnostic, marked as the lanes' and not the
// language's, that names the builtin and says what to write. The C
// backend used to write such a call as a call of the name, which C looked
// up in whatever scope the backend had written.
func TestABuiltinWithoutLoweringIsRefusedForTheCompiledLanes(t *testing.T) {
	for _, c := range builtinWithoutLoweringCases {
		t.Run(c.name, func(t *testing.T) {
			tc := checkInferredArgumentSource(t, c.source, true)
			found := diagnosticsWithCode(tc, CodeConversion)
			if len(found) != 1 {
				t.Fatalf("want one %s, got %d among %v", CodeConversion, len(found), tc.Errors())
			}
			d := found[0]
			want := c.builtin + "(...) is the builtin constructor here, and the compiled lanes have no lowering for it"
			if !strings.Contains(d.Message, want) {
				t.Fatalf("the diagnostic says %q, want a message containing %q", d.Message, want)
			}
			if line, column := d.Range.Start.Line+1, d.Range.Start.Character+1; line != c.line || column != c.column {
				t.Fatalf("reported at %d:%d, want the call at %d:%d", line, column, c.line, c.column)
			}
			if !strings.Contains(d.PlainText(), c.help) {
				t.Fatalf("the help does not say what to write: want %q in\n%s", c.help, d.PlainText())
			}
			if !tc.CompiledLaneRefusal(d) {
				t.Fatalf("the diagnostic is not marked as a restriction of the compiled lanes: %s", d.Message)
			}
			for _, other := range tc.Diagnostics() {
				if other != d && other.Severity == diagnostic.SeverityError {
					t.Fatalf("a second error beside the restriction: %s %s", other.Code, other.Message)
				}
			}
		})
	}
}

// The same programs as `oak prove` and a session check them: the call has
// a meaning, the interpreter evaluates it, and the checker admits it
// bound to the builtin.
func TestABuiltinWithoutLoweringIsKeptWhereNothingIsGenerated(t *testing.T) {
	for _, c := range builtinWithoutLoweringCases {
		t.Run(c.name, func(t *testing.T) {
			p := parser.New(scanner.New(c.source))
			program := p.ParseProgram()
			if errors := p.Errors(); len(errors) != 0 {
				t.Fatalf("the case does not parse: %v", errors)
			}
			tc := New(object.NewEnvironment())
			tc.SetCompiledLaneChecks(false)
			tc.CheckProgram(program)
			if errors := tc.Errors(); len(errors) != 0 {
				t.Fatalf("a check that generates nothing refused the program: %v", errors)
			}
			bound := 0
			for _, stmt := range program.Statements {
				fn, isFunction := stmt.(*ast.FunctionStatement)
				if !isFunction {
					continue
				}
				for _, call := range callsWithin(fn) {
					callee, named := call.Function.(*ast.Identifier)
					if !named || callee.Value != c.builtin {
						continue
					}
					bound++
					if call.CheckedBinding != ast.CallIntrinsic {
						t.Errorf("the call of %s is bound as %d, want the builtin (%d)", c.builtin, call.CheckedBinding, ast.CallIntrinsic)
					}
				}
			}
			if bound == 0 {
				t.Fatalf("the program holds no call of %s", c.builtin)
			}
		})
	}
}

// The restriction is of the builtins named and of nothing else: a
// constructor of a stated width, a call the builtin's own rule refuses, a
// refinement the program declares under the name, and a type parameter of
// the name, which is its argument at each instance.
func TestTheRestrictionIsOfTheBuiltinsWithoutLowering(t *testing.T) {
	for _, c := range []struct {
		name, source string
		// codes are the codes of the errors expected, in order.
		codes []string
	}{
		{"a constructor of a stated width", "main: (): i32 {\n  a := u32(5)\n  b := u8(5)\n  c := byte(5)\n  d := rune(5)\n  e := i64(5)\n  0\n}\n", nil},
		// The constructor's own rule refuses the call, and the checker
		// types the initializer of an inferred binding a second time: the
		// call is told the rule's error and not the lanes' as well.
		{"a call the constructor's own rule refuses", "main: (): i32 {\n  y := uint(1.5)\n  0\n}\n", []string{CodeTypeMismatch}},
		{"a call whose argument is refused", "main: (): i32 {\n  y := uint(missing)\n  0\n}\n", []string{CodeUndefinedName}},
		{"a refinement of the name", "uint: type = u64 where value > 5\nseed: u64 = 7\nmain: (): i32 {\n  y := uint(seed)\n  0\n}\n", nil},
		{"a type parameter of the name", "same[uint]: (x: uint): uint = uint(x)\nmain: (): i32 = i32(same(u8(5)))\n", nil},
		{"an annotation", "main: (): i32 {\n  x: uint = 5\n  y: int = 5\n  0\n}\n", nil},
	} {
		t.Run(c.name, func(t *testing.T) {
			tc := checkInferredArgumentSource(t, c.source, true)
			var codes []string
			for _, d := range tc.Diagnostics() {
				if d.Severity != diagnostic.SeverityError {
					continue
				}
				codes = append(codes, d.Code)
				if tc.CompiledLaneRefusal(d) {
					t.Errorf("reported as a restriction of the compiled lanes: %s", d.Message)
				}
			}
			if strings.Join(codes, " ") != strings.Join(c.codes, " ") {
				t.Fatalf("errors %v, want %v: %v", codes, c.codes, tc.Errors())
			}
		})
	}
	// The names are the four whose width is the target's and `string`:
	// every other name the checker constructs has a lowering.
	for _, name := range []string{"u8", "u16", "u32", "u64", "u128", "i8", "i16", "i32", "i64", "byte", "rune", "f32", "f64", "Bool", "len", "size_of"} {
		if _, without := BuiltinWithoutLowering(name); without {
			t.Errorf("%s is listed as a builtin without a lowering", name)
		}
	}
	for _, name := range []string{"int", "uint", "ptr", "uptr", "string"} {
		if lacks, without := BuiltinWithoutLowering(name); !without || lacks == "" {
			t.Errorf("%s is not listed as a builtin without a lowering", name)
		}
	}
}
