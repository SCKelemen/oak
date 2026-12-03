package codegen

import (
	"fmt"
	"regexp"
	"strings"
	"testing"
)

// An operator over literals alone takes its type from where it stands and
// has the value the language gives it there (docs/spec/25-type-inference.md
// section 3a, docs/spec/20-types.md section 11.1): it wraps in that type,
// and a division or a remainder by zero traps. The emitter folded the ones
// the interpreter gives a value and left the others to the C compiler as
// they were written:
//
//   - `7 / 0`, which the checker accepts, was `( 7 / 0 )`: undefined
//     behavior in C, so the built program had no one value. The native lane
//     and the provers say the body traps.
//   - a minus over more than one literal was C's own minus over the folded
//     operand, which C computes in int: `-(3 - 2)` beside a u8 was -1 and
//     `-(-127 - 1)` beside an i8 was 128, where the language says 255 and
//     -128; at i32 and i64 the C negation of the least value overflows.
//   - a complement of a literal at u32 was C's complement of an int or a
//     long, a negative number that a comparison read as it was.
//
// These tests hold what the emitter writes for each now.

// functionBody is the C statements of the Oak function name, on one line.
func functionBody(t *testing.T, code, name string) string {
	t.Helper()
	definition := regexp.MustCompile(`(?s)\n[^\n;]*\boak_` + regexp.QuoteMeta(name) + `\([^\n;]*\) \{\n(.*?)\n\}`)
	match := definition.FindStringSubmatch(code)
	if match == nil {
		t.Fatalf("the emitted C defines no %s:\n%s", name, code)
	}
	return strings.Join(strings.Fields(match[1]), " ")
}

func TestAnOperatorOverLiteralsIsWrittenAsTheLanguageEvaluatesIt(t *testing.T) {
	for _, tc := range []struct {
		name, source, want string
	}{
		// The operator traps: the helper of its type, which traps.
		{"a division by zero", "f: (): u32 = 7 / 0\n", "return oak_div_u32( 7, 0 ) ;"},
		{"a remainder by zero", "f: (): u32 = 7 % 0\n", "return oak_rem_u32( 7, 0 ) ;"},
		{"a signed division by zero", "f: (): i64 = -7 / 0\n", "return oak_div_i64( -( 7 ), 0 ) ;"},
		{"a division by a difference that is zero", "f: (): u8 = (255 + 1) / (2 - 2)\n", "return oak_div_u8( ((u8)(0)), ((u8)(0)) ) ;"},
		{"a division by zero at u128", "f: (): u128 = 7 / 0\n", "return oak_div_u128( ((u128)7ULL), ((u128)0ULL) ) ;"},
		{"a sum over a division by zero", "f: (): u32 = (7 / 0) + 1\n", "return oak_add_u32( oak_div_u32( 7, 0 ), 1 ) ;"},
		{"a product of a division by zero and zero", "f: (): i32 = (7 / 0) * 0\n", "return oak_mul_i32( oak_div_i32( 7, 0 ), 0 ) ;"},
		{"a minus over a division by zero", "f: (): i32 = -(7 / 0)\n", "return oak_neg_i32( oak_div_i32( 7, 0 ) ) ;"},
		{"a division by zero as an argument", "g: (x: u32): u32 = x\nf: (): u32 = g(7 / 0)\n", "oak_div_u32( 7, 0 )"},
		{"a division by zero beside a typed operand", "f: (): Bool = (7 / 0) == u32(0)\n", "oak_div_u32( 7, 0 )"},
		// A minus over more than one literal: folded in the type.
		{"a minus over a difference at u8", "f: (): Bool = -(3 - 2) > u8(0)\n", "return ( ((u8)(255)) > ((u8)( 0 )) ) ;"},
		{"a minus over the least i8", "f: (): Bool = -(-127 - 1) < i8(0)\n", "return ( ((i8)(-128)) < ((i8)( 0 )) ) ;"},
		{"a minus over a negated literal", "f: (): Bool = -(-128) < i8(0)\n", "return ( ((i8)(-128)) < ((i8)( 0 )) ) ;"},
		{"a minus over the least i32", "f: (): i32 = -(-2147483647 - 1)\n", "return ((i32)(-2147483648)) ;"},
		{"a minus over the least i64", "f: (): i64 = -(-9223372036854775807 - 1)\n", "return ((i64)(-9223372036854775807LL - 1)) ;"},
		{"a minus over a sum at u64", "f: (): u64 = -(0 + 1)\n", "return ((u64)(18446744073709551615ULL)) ;"},
		{"a minus over a sum at u128", "f: (): u128 = -(0 + 1)\n", "return oak_neg_u128( oak_add_u128( ((u128)0ULL), ((u128)1ULL) ) ) ;"},
		{"a minus over a sum beside a typed operand", "f: (x: i32): i32 = x * -(2147483647 + 1)\n", "return oak_mul_i32( x, ((i32)(-2147483648)) ) ;"},
		{"a division by zero beside a typed sum", "f: (x: u8): u8 = x + (7 / 0)\n", "return oak_add_u8( x, oak_div_u8( 7, 0 ) ) ;"},
		{"a shift by a division by zero", "f: (): u8 = 1 << (7 / 0)\n", "return oak_shl_u8( 1, oak_div_u8( 7, 0 ) ) ;"},
		// One literal under a minus is the literal's sign, as before.
		{"a negated literal", "f: (): i8 = -128\n", "return -( 128 ) ;"},
		{"the least i32 as a literal", "f: (): i32 = -2147483648\n", "return -( 2147483648 ) ;"},
		{"a negated float literal", "f: (): f32 = -0.5\n", "return -( ((f32)0x1p-01f) ) ;"},
		{"a minus over a float sum", "f: (): f64 = -(1.5 + 2.5)\n", "return -( ( ((f64)0x1.8p+00) + ((f64)0x1.4p+01) ) ) ;"},
		{"a minus over a typed operand", "f: (x: i32): i32 = -x\n", "return oak_neg_i32( x ) ;"},
		// A literal no context gives a type is an int that the checker
		// holds to no range (road map decision Q4): its negation is the
		// interpreter's, in 32 bits, where C would negate a long.
		{"a negated literal past int with no context", "f: (): Bool = -4294967295 < 0\n", "return ( ((i32)(1)) < 0 ) ;"},
		{"a literal past int with no context", "f: (): Bool = 4294967295 > 0\n", "return ( 4294967295 > 0 ) ;"},
		// A complement of literals alone: narrowed to its type.
		{"a complement of a long at u32", "f: (): Bool = u32(0) == ^4294967295\n", "return ( ((u32)( 0 )) == ((u32)~( 4294967295 )) ) ;"},
		{"a complement of zero at u32", "f: (): u32 = ^0\n", "return ((u32)~( 0 )) ;"},
		{"a complement at u64", "f: (): u64 = ^5\n", "return ((u64)~( 5 )) ;"},
		{"a complement at u8", "f: (): u8 = ^5\n", "return ((u8)~( 5 )) ;"},
		{"a complement of a typed operand", "f: (x: u32): u32 = ^x\n", "return ~( x ) ;"},
		{"a complement of a complement", "f: (): u32 = ^^4294967295\n", "return ~( ((u32)~( 4294967295 )) ) ;"},
		{"a complement beside a long", "f: (): Bool = u32(4294967295) == (^0 | 4294967295)\n", "return ( ((u32)( 4294967295 )) == ( ((u32)~( 0 )) | 4294967295 ) ) ;"},
		{"a complement at u128", "f: (): u128 = ^5\n", "return ~( ((u128)5ULL) ) ;"},
		// What folded before still does.
		{"a sum past u8", "f: (): u8 = 255 + 1\n", "return ((u8)(0)) ;"},
		{"the least i8 by minus one", "f: (): i8 = (-127 - 1) / -1\n", "return ((i8)(-128)) ;"},
		{"a sum past u64 at u128", "f: (): u128 = 18446744073709551615 + 1\n", "return oak_add_u128( ((u128)18446744073709551615ULL), ((u128)1ULL) ) ;"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			code, err := foldedProgram(t, tc.source+"main: (): i32 = 0\n")
			if err != nil {
				t.Fatalf("the generator refuses the program: %v", err)
			}
			if body := functionBody(t, code, "f"); !strings.Contains(body, tc.want) {
				t.Errorf("the body of f is\n  %s\nwant it to hold\n  %s", body, tc.want)
			}
		})
	}
}

// TestNoArithmeticOverLiteralsIsLeftToTheCCompiler writes every arithmetic
// operator between two literals, and under a minus, at every integer type,
// with a zero and a nonzero right operand, and requires that the body is a
// constant of the type or a call of the type's total helper: C's own `+`,
// `-`, `*`, `/` and `%` do not stand between two integers.
func TestNoArithmeticOverLiteralsIsLeftToTheCCompiler(t *testing.T) {
	plain := regexp.MustCompile(` [-+*/%] `)
	least := "(-9223372036854775807LL - 1)"
	checked := 0
	for _, typeName := range []string{"u8", "u16", "u32", "u64", "u128", "i8", "i16", "i32", "i64"} {
		var source strings.Builder
		var names []string
		add := func(expression string) {
			name := fmt.Sprintf("f%d", len(names))
			names = append(names, name)
			fmt.Fprintf(&source, "%s: (): %s = %s\n", name, typeName, expression)
		}
		for _, operator := range []string{"+", "-", "*", "/", "%"} {
			for _, right := range []string{"0", "3"} {
				add(fmt.Sprintf("7 %s %s", operator, right))
				add(fmt.Sprintf("(7 %s %s) %s 2", operator, right, operator))
				add(fmt.Sprintf("-(7 %s %s)", operator, right))
				add(fmt.Sprintf("2 + -(7 %s %s)", operator, right))
			}
		}
		code, err := foldedProgram(t, source.String()+"main: (): i32 = 0\n")
		if err != nil {
			t.Fatalf("%s: the generator refuses the program: %v", typeName, err)
		}
		for _, name := range names {
			body := functionBody(t, code, name)
			if found := plain.FindString(strings.ReplaceAll(body, least, "")); found != "" {
				t.Errorf("%s: the body of %s leaves C's own%sto the C compiler: %s", typeName, name, found, body)
			}
			checked++
		}
	}
	if checked != 9*40 {
		t.Fatalf("checked %d bodies, want %d", checked, 9*40)
	}
}
