package codegen

import (
	"fmt"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/lowering"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/token"
	"github.com/SCKelemen/oak/typechecker"
)

// An operator over machine integers is applied at the type the checker
// recorded for it (operator_width.go, docs/spec/90-backend.md section 7).
// The complement was C's `~` over its operand as C types it:
// `^(c ? n | m)` with n, m: u32, where a u64 is expected, was
// `~( ( ( c ) ? n : m ) )`, the complement of 32 bits widened with zeros,
// and the built program held 5 for n = 4294967290 where the interpreter,
// the native lane and both provers hold 18446744069414584325.
//
// These tests hold every operator of the language to the rule by the C
// that is written for it. An operator the parser reads and this file does
// not know fails the first of them: whoever adds one says here how it is
// written, and the second test reads the C of it.

// operatorWriting is how the emitter writes one operator.
type operatorWriting struct {
	// helper is the stem of the total helper the operator is a call of;
	// the recorded type follows it (`oak_add` gives `oak_add_u64`). C
	// converts each argument to the helper's parameter type.
	helper string
	// converted says that the operator is C's own with its operand
	// converted to the recorded type first, and the result narrowed to it.
	converted bool
	// own says why C's own operator, at the types C gives the operands,
	// has the value the operator has at the recorded type.
	own string
	// other says why the operator is applied at no integer type at all.
	other string
}

const (
	bitwiseIsWidthFree = "both operands are unsigned and of one checked type, so every bit above the narrower C type is zero in both, " +
		"and the operator gives zero there too: the value at C's type is the value at the recorded type"
	comparisonIsWidthFree = "an operand narrower than the type the comparison is recorded at is converted to it, " +
		"and the value of a comparison does not depend on a width that holds both operands"
)

var prefixWritings = map[string]operatorWriting{
	"-": {helper: "oak_neg"},
	"^": {converted: true},
	"!": {other: "its operand is a Bool"},
	"&": {other: "it takes the address of storage"},
}

var infixWritings = map[string]operatorWriting{
	"+":  {helper: "oak_add"},
	"-":  {helper: "oak_sub"},
	"*":  {helper: "oak_mul"},
	"/":  {helper: "oak_div"},
	"%":  {helper: "oak_rem"},
	"<<": {helper: "oak_shl"},
	">>": {helper: "oak_shr"},
	"&":  {own: bitwiseIsWidthFree},
	"|":  {own: bitwiseIsWidthFree},
	"^":  {own: bitwiseIsWidthFree},
	"==": {own: comparisonIsWidthFree},
	"!=": {own: comparisonIsWidthFree},
	"<":  {own: comparisonIsWidthFree},
	"<=": {own: comparisonIsWidthFree},
	">":  {own: comparisonIsWidthFree},
	">=": {own: comparisonIsWidthFree},
	"&&": {other: "its operands are Bool"},
	"||": {other: "its operands are Bool"},
}

// operatorBody is the body of the function f of a one-line program, as the
// parser reads it.
func operatorBody(source string) ast.Expression {
	p := parser.New(scanner.New(source))
	program := p.ParseProgram()
	if program == nil || len(p.Errors()) != 0 {
		return nil
	}
	for _, statement := range program.Statements {
		if fn, isFunction := statement.(*ast.FunctionStatement); isFunction && fn.Name != nil && fn.Name.Value == "f" {
			return fn.Body
		}
	}
	return nil
}

// TestEveryOperatorOfTheLanguageSaysHowItIsWritten finds the operators by
// asking the parser about every spelling the scanner has a token for, and
// requires each in the tables above, with exactly one way of writing it.
func TestEveryOperatorOfTheLanguageSaysHowItIsWritten(t *testing.T) {
	prefix, infix := map[string]bool{}, map[string]bool{}
	for kind := token.TokenKind(0); ; kind++ {
		spelling := kind.String()
		if strings.HasPrefix(spelling, "token(") {
			break // the first kind without a spelling: the keywords follow
		}
		if body, isInfix := operatorBody("f: (a: u64, b: u64): u64 = a " + spelling + " b\n").(*ast.InfixExpression); isInfix && body.Operator == spelling {
			infix[spelling] = true
		}
		if body, isPrefix := operatorBody("f: (a: u64): u64 = " + spelling + "a\n").(*ast.PrefixExpression); isPrefix && body.Operator == spelling {
			prefix[spelling] = true
		}
	}
	if len(prefix) < 4 || len(infix) < 18 {
		t.Fatalf("the parser reads %d prefix and %d infix operators, fewer than the language has: the test does not find them", len(prefix), len(infix))
	}
	for _, c := range []struct {
		position string
		found    map[string]bool
		writings map[string]operatorWriting
	}{{"prefix", prefix, prefixWritings}, {"infix", infix, infixWritings}} {
		for _, operator := range sortedKeys(c.found) {
			writing, known := c.writings[operator]
			if !known {
				t.Errorf("the %s operator %s is not in this file: say how the emitter writes it, at the type the checker records for it", c.position, operator)
				continue
			}
			ways := 0
			for _, said := range []bool{writing.helper != "", writing.converted, writing.own != "", writing.other != ""} {
				if said {
					ways++
				}
			}
			if ways != 1 {
				t.Errorf("the %s operator %s has %d ways of being written here, want one", c.position, operator, ways)
			}
		}
		for operator := range c.writings {
			if !c.found[operator] {
				t.Errorf("this file says how the %s operator %s is written, and the parser reads no such operator", c.position, operator)
			}
		}
	}
}

func sortedKeys(set map[string]bool) []string {
	keys := make([]string, 0, len(set))
	for key := range set {
		keys = append(keys, key)
	}
	sort.Strings(keys)
	return keys
}

// widenedPairs are a narrower operand type and a wider expected type, in
// each of the two signednesses the language widens within
// (docs/spec/20-types.md section 11.1).
func widenedPairs(signed bool) [][2]string {
	names := []string{"u8", "u16", "u32", "u64", "u128"}
	if signed {
		names = []string{"i8", "i16", "i32", "i64"}
	}
	var pairs [][2]string
	for i, narrow := range names {
		for _, wide := range names[i+1:] {
			pairs = append(pairs, [2]string{narrow, wide})
		}
	}
	return pairs
}

// checkedOperators generates the C of a program and returns, for each of
// its functions whose body is one prefix or infix operator, the type the
// checker recorded for that operator: for a shift the type of its width.
func checkedOperators(t *testing.T, source string) (code string, recorded map[string]string) {
	t.Helper()
	p := parser.New(scanner.New(source))
	program := p.ParseProgram()
	if len(p.Errors()) > 0 {
		t.Fatalf("parser errors: %v\n%s", p.Errors(), source)
	}
	checker := typechecker.New(object.NewEnvironment())
	checker.CheckProgram(program)
	if errs := checker.Errors(); len(errs) != 0 {
		t.Fatalf("the checker rejects the program: %v\n%s", errs, source)
	}
	recorded = map[string]string{}
	for _, statement := range program.Statements {
		fn, isFunction := statement.(*ast.FunctionStatement)
		if !isFunction || fn.Name == nil {
			continue
		}
		var operator token.Token
		switch body := fn.Body.(type) {
		case *ast.PrefixExpression:
			operator = body.Token
		case *ast.InfixExpression:
			operator = body.Token
			if width, isShift := checker.ShiftWidth(operator); isShift {
				recorded[fn.Name.Value] = fmt.Sprintf("u%d", width)
				continue
			}
		default:
			continue
		}
		if name, known := checker.ArithmeticType(operator); known {
			recorded[fn.Name.Value] = name
		}
	}
	code, err := New("main", checker).Generate(lowering.LowerProgram(program, checker), checker)
	if err != nil {
		t.Fatalf("the generator refuses the program: %v", err)
	}
	return code, recorded
}

// TestAnOperatorIsWrittenAtTheTypeTheCheckerRecorded writes every operator
// that has a width over a conditional of narrower arms where a wider type
// is expected, at every pair of types, and reads the C: a helper of the
// recorded type, or C's operator over an operand converted to it. The
// conditional is `( ( c ) ? n : m )`, which C types as its arms, so a row
// whose C applies an operator to it as it stands is at the narrower type.
func TestAnOperatorIsWrittenAtTheTypeTheCheckerRecorded(t *testing.T) {
	const operand = "( ( c ) ? n : m )"
	rows := 0
	for _, position := range []struct {
		prefix   bool
		writings map[string]operatorWriting
	}{{true, prefixWritings}, {false, infixWritings}} {
		for _, operator := range sortedKeysOf(position.writings) {
			writing := position.writings[operator]
			if writing.helper == "" && !writing.converted {
				continue
			}
			unsignedOnly := operator == "^" || operator == "<<" || operator == ">>"
			pairs := widenedPairs(false)
			if !unsignedOnly {
				pairs = append(pairs, widenedPairs(true)...)
			}
			var source strings.Builder
			for i, pair := range pairs {
				expression := fmt.Sprintf("%s(c ? n | m)", operator)
				if !position.prefix {
					peer := "m"
					if operator == "<<" || operator == ">>" {
						peer = "3" // a count is of the operand's type: a literal takes it
					}
					expression = fmt.Sprintf("(c ? n | m) %s %s", operator, peer)
				}
				fmt.Fprintf(&source, "f%d: (c: Bool, n: %s, m: %s): %s = %s\n", i, pair[0], pair[0], pair[1], expression)
			}
			code, recorded := checkedOperators(t, source.String()+"main: (): i32 = 0\n")
			for i, pair := range pairs {
				name := fmt.Sprintf("f%d", i)
				at, known := recorded[name]
				if !known || at != pair[1] {
					t.Errorf("%s over a conditional of %s arms where a %s is expected: the checker records %q for the operator, "+
						"so the row does not hold an operand that C types narrower than the record", operator, pair[0], pair[1], at)
					continue
				}
				want := fmt.Sprintf("return ((%s)~((%s)( %s ))) ;", at, at, operand)
				if writing.helper != "" {
					want = fmt.Sprintf("return %s_%s( %s", writing.helper, at, operand)
				}
				if body := functionBody(t, code, name); !strings.HasPrefix(body, want) {
					t.Errorf("%s over a conditional of %s arms where a %s is expected is written\n  %s\nwant\n  %s", operator, pair[0], pair[1], body, want)
				}
				rows++
			}
		}
	}
	// The minus and the five arithmetic operators at sixteen pairs, the
	// complement and the two shifts at ten.
	if rows != 6*16+3*10 {
		t.Fatalf("read %d bodies, want %d", rows, 6*16+3*10)
	}
}

func sortedKeysOf(writings map[string]operatorWriting) []string {
	keys := make([]string, 0, len(writings))
	for key := range writings {
		keys = append(keys, key)
	}
	sort.Strings(keys)
	return keys
}

// TestCsOwnOperatorsHaveTheValueOfTheRecordedType holds the two reasons
// above. A bitwise operator between two conditionals of narrower arms is
// C's operator at the narrower type, and whatever reads its value at a
// width converts it first: the complement over it is written over the
// converted operand, and a helper takes it as an argument. A comparison
// with a wider peer converts the narrower operand to the peer's type.
func TestCsOwnOperatorsHaveTheValueOfTheRecordedType(t *testing.T) {
	const operand = "( ( c ) ? n : m )"
	for _, operator := range []string{"&", "|", "^"} {
		if infixWritings[operator].own == "" {
			t.Fatalf("%s is no longer written as C's own operator: this test is about the ones that are", operator)
		}
		for _, pair := range widenedPairs(false) {
			source := fmt.Sprintf("f: (c: Bool, n: %[1]s, m: %[1]s): %[2]s = (c ? n | m) %[3]s (c ? n | m)\n"+
				"g: (c: Bool, n: %[1]s, m: %[1]s): %[2]s = ^((c ? n | m) %[3]s (c ? n | m))\n"+
				"h: (c: Bool, n: %[1]s, m: %[1]s, w: %[2]s): %[2]s = w + ((c ? n | m) %[3]s (c ? n | m))\n"+
				"main: (): i32 = 0\n", pair[0], pair[1], operator)
			code, recorded := checkedOperators(t, source)
			own := fmt.Sprintf("( %s %s %s )", operand, operator, operand)
			for name, want := range map[string]string{
				"f": "return " + own + " ;",
				"g": fmt.Sprintf("return ((%[1]s)~((%[1]s)( %[2]s ))) ;", pair[1], own),
				"h": fmt.Sprintf("return oak_add_%s( w, %s ) ;", pair[1], own),
			} {
				if body := functionBody(t, code, name); body != want {
					t.Errorf("%s between conditionals of %s arms where a %s is expected: %s is written\n  %s\nwant\n  %s", operator, pair[0], pair[1], name, body, want)
				}
			}
			if recorded["g"] != pair[1] || recorded["h"] != pair[1] {
				t.Errorf("%s at %s to %s: the checker records %q for the complement and %q for the sum, want %s for both", operator, pair[0], pair[1], recorded["g"], recorded["h"], pair[1])
			}
		}
	}
	// What the reason says of the three operators, on values: the operator
	// on two values of the narrower type, widened with zeros, is the
	// operator on the two widened values.
	for _, bits := range []uint{8, 16, 32} {
		mask := uint64(1)<<bits - 1
		for _, a := range []uint64{0, 1, 0x5A, mask - 5, mask} {
			for _, b := range []uint64{0, 3, 0xA5, mask} {
				a, b := a&mask, b&mask
				if (a&b)&mask != a&b || (a|b)&mask != a|b || (a^b)&mask != a^b {
					t.Fatalf("a bitwise operator on %d-bit values %d and %d sets a bit above them", bits, a, b)
				}
			}
		}
	}
	for _, operator := range []string{"==", "!=", "<", "<=", ">", ">="} {
		if infixWritings[operator].own == "" {
			t.Fatalf("%s is no longer written as C's own operator: this test is about the ones that are", operator)
		}
		for _, pair := range append(widenedPairs(false), widenedPairs(true)...) {
			source := fmt.Sprintf("f: (c: Bool, n: %[1]s, m: %[1]s, w: %[2]s): Bool = (c ? n | m) %[3]s w\n"+
				"g: (c: Bool, n: %[1]s, m: %[1]s, w: %[2]s): Bool = w %[3]s (c ? n | m)\n"+
				"main: (): i32 = 0\n", pair[0], pair[1], operator)
			code, recorded := checkedOperators(t, source)
			if recorded["f"] != pair[1] || recorded["g"] != pair[1] {
				t.Errorf("%s at %s to %s: the checker records %q and %q for the comparison, want %s", operator, pair[0], pair[1], recorded["f"], recorded["g"], pair[1])
			}
			// On the left the conditional is typed by its arms and is
			// converted; on the right the peer types it, and C converts it
			// to the peer's type as the language widens it.
			for name, want := range map[string]string{
				"f": fmt.Sprintf("return ( ((%s)( %s )) %s w ) ;", pair[1], operand, operator),
				"g": fmt.Sprintf("return ( w %s %s ) ;", operator, operand),
			} {
				if body := functionBody(t, code, name); body != want {
					t.Errorf("%s at %s to %s: %s is written\n  %s\nwant\n  %s", operator, pair[0], pair[1], name, body, want)
				}
			}
		}
	}
}

// TestAComplementCountsForTheTwoCastsItIs holds the depth of one C
// expression (docs/spec/90-backend.md section 15a) with the complement as
// it is written: `((T)~((T)( x )))` is a cast inside a cast, and counts for
// two. A run of complements is evaluated into temporaries, and no statement
// nests more of them than the bound allows at that count.
func TestAComplementCountsForTheTwoCastsItIs(t *testing.T) {
	complement, conversion := &ast.PrefixExpression{Operator: "^"}, &ast.InvocationExpression{}
	if got, want := operandLevels(complement), 2*operandLevels(conversion); got != want {
		t.Fatalf("a complement counts for %d levels, want the %d of two conversions", got, want)
	}
	most := maxOperandDepth / operandLevels(complement)
	for _, tc := range []struct {
		name, signature, operand string
		nested                   int
	}{
		{"of a u8", "f: (x: u8): u8", "x", 1001},
		{"of a conditional where a u64 is expected", "f: (c: Bool, n: u32, m: u32): u64", "(c ? n | m)", 101},
	} {
		source := tc.signature + " = " + strings.Repeat("^", tc.nested) + tc.operand + "\nmain: (): i32 = 0\n"
		code, _ := checkedOperators(t, source)
		total := 0
		for _, statement := range strings.Split(functionBody(t, code, "f"), ";") {
			nested := strings.Count(statement, "~")
			total += nested
			if nested > most {
				t.Errorf("%d complements %s: one statement nests %d of them, more than %d:\n  %s", tc.nested, tc.name, nested, most, statement)
			}
		}
		if total != tc.nested {
			t.Errorf("%d complements %s: the C holds %d", tc.nested, tc.name, total)
		}
	}
}

// TestAComplementWithoutARecordIsNotGuessed holds the other side of the
// rule: where the checker recorded no type for a complement, the emitter
// does not apply C's `~` at the type C gives the operand. The checker
// records one for every complement it accepts, so the token of a checked
// complement is moved here, where its record is not found.
func TestAComplementWithoutARecordIsNotGuessed(t *testing.T) {
	const source = "f: (c: Bool, n: u32, m: u32): u64 = ^(c ? n | m)\nmain: (): i32 = 0\n"
	p := parser.New(scanner.New(source))
	program := p.ParseProgram()
	if len(p.Errors()) > 0 {
		t.Fatalf("parser errors: %v", p.Errors())
	}
	checker := typechecker.New(object.NewEnvironment())
	checker.CheckProgram(program)
	if errs := checker.Errors(); len(errs) != 0 {
		t.Fatalf("the checker rejects the program: %v", errs)
	}
	complement, isPrefix := program.Statements[0].(*ast.FunctionStatement).Body.(*ast.PrefixExpression)
	if !isPrefix {
		t.Fatalf("the body of f is a %T, want the complement", program.Statements[0].(*ast.FunctionStatement).Body)
	}
	if _, known := checker.ArithmeticType(complement.Token); !known {
		t.Fatal("the checker recorded no type for the complement it accepted")
	}
	complement.Token.Line += 1000
	code, err := New("main", checker).Generate(lowering.LowerProgram(program, checker), checker)
	if err != nil {
		t.Fatalf("the generator refuses the program: %v", err)
	}
	body := functionBody(t, code, "f")
	if name := FailClosedName(body); name != "OAK_UNSUPPORTED_COMPLEMENT" || strings.Contains(body, "~") {
		t.Errorf("a complement without a record is written\n  %s\nwant the name the C compiler stops on, and no `~`", body)
	}
}
