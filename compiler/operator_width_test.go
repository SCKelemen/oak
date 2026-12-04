package compiler

import (
	"fmt"
	"math/big"
	"strings"
	"testing"
)

// An operator has one value on every lane: the one it has at the type the
// checker recorded for it. A conditional that stands where a type is
// expected has each arm checked against that type
// (docs/spec/20-types.md section 3.1), and the checker passes the type a
// position expects of an operator down to the operator's operands, so
// `^(c ? n | m)` with n, m: u32 is the complement of a u64 where a u64 is
// expected: 2^64 - 1 - n. The C backend wrote the complement as C's `~`
// over the conditional, which C types as its arms, and the built program
// held 2^32 - 1 - n, where the interpreter and the provers hold the other
// (docs/notes/library-language-requests-2026-11.md, D62). Where a u128 is
// expected the native build held the narrow value as well, since it leaves
// u128 to the C it links.
//
// Each program of these tests holds its operators over a conditional of
// narrower arms, calls them with operands that tell the two widths apart,
// and returns 42 where every one has its value at the wider type, and the
// number of the first that has not otherwise. The value is asked through
// the helpers of the wider type: `v + n + 1 == 0` holds of the complement
// of n at that type and of no other value.

// widenedRow is one function of a program: an operator over a conditional
// of narrower arms, the operands its call takes, and the claim that holds
// of its value v at the wider type and not of its value at the narrower.
type widenedRow struct {
	name, body string
	// n and m are the two operands, of the narrower type; literal names a
	// row that takes one (its other arm is a literal).
	n, m    *big.Int
	literal bool
	// holds is the claim over v, a, b: the result and the two operands.
	holds string
	// written is what the C of the function holds for the operator, with
	// %s for the wider type; kept names a function the inliner leaves.
	written string
	kept    bool
}

func bitsOf(name string) uint {
	var bits uint
	fmt.Sscanf(name[1:], "%d", &bits)
	return bits
}

func greatest(name string) *big.Int {
	bits := bitsOf(name)
	if name[0] == 'i' {
		bits--
	}
	return new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), bits), big.NewInt(1))
}

func least(name string) *big.Int {
	if name[0] == 'u' {
		return big.NewInt(0)
	}
	return new(big.Int).Neg(new(big.Int).Lsh(big.NewInt(1), bitsOf(name)-1))
}

func minus(a *big.Int, b int64) *big.Int { return new(big.Int).Sub(a, big.NewInt(b)) }
func plus(a *big.Int, b int64) *big.Int  { return new(big.Int).Add(a, big.NewInt(b)) }

// widenedRows are the operators of one pair of types. The complement
// stands alone over four shapes of conditional and over a bitwise operator
// between conditionals, which C types as its operands; the other operators
// are calls of a helper, which converts its arguments.
func widenedRows(narrow string) []widenedRow {
	const complement, cond = "((%[1]s)~((%[1]s)( ", "(c ? n | m)"
	high, three := minus(greatest(narrow), 5), big.NewInt(3)
	if narrow[0] == 'i' {
		low := least(narrow)
		return []widenedRow{
			{name: "neg", body: "-" + cond, n: low, m: three, holds: "v + a == 0", written: "oak_neg_%[1]s( "},
			{name: "add", body: cond + " + m", n: high, m: big.NewInt(10), holds: "v - b == a", written: "oak_add_%[1]s( "},
			{name: "sub", body: cond + " - m", n: plus(low, 3), m: big.NewInt(10), holds: "v + b == a", written: "oak_sub_%[1]s( "},
			{name: "mul", body: cond + " * m", n: greatest(narrow), m: three, holds: "v - a - a == a", written: "oak_mul_%[1]s( "},
			{name: "div", body: cond + " / m", n: low, m: big.NewInt(-1), holds: "v + a == 0", written: "oak_div_%[1]s( "},
			{name: "kept", body: "-" + cond, n: low, m: three, holds: "v + a == 0", written: "oak_neg_%[1]s( ", kept: true},
		}
	}
	half := new(big.Int).Lsh(big.NewInt(1), bitsOf(narrow)-1)
	return []widenedRow{
		{name: "cpl", body: "^" + cond, n: high, m: three, holds: "v + a + 1 == 0", written: complement},
		{name: "cpl_blocks", body: "^(c ? { n } | { m })", n: high, m: three, holds: "v + a + 1 == 0", written: complement},
		{name: "cpl_nested", body: "^(c ? (c ? n | m) | m)", n: high, m: three, holds: "v + a + 1 == 0", written: complement},
		{name: "cpl_literal", body: "^(c ? n | 7)", n: high, literal: true, holds: "v + a + 1 == 0", written: complement},
		{name: "cpl_or", body: "^(" + cond + " | " + cond + ")", n: high, m: three, holds: "v + a + 1 == 0", written: complement},
		{name: "cpl_and", body: "^(" + cond + " & " + cond + ")", n: high, m: three, holds: "v + a + 1 == 0", written: complement},
		{name: "cpl_xor", body: "^(" + cond + " ^ 1)", n: high, m: three, holds: "v + (a ^ 1) + 1 == 0", written: complement},
		{name: "neg", body: "-" + cond, n: big.NewInt(6), m: three, holds: "v + a == 0", written: "oak_neg_%[1]s( "},
		{name: "add", body: cond + " + m", n: high, m: big.NewInt(10), holds: "v - b == a", written: "oak_add_%[1]s( "},
		{name: "sub", body: cond + " - m", n: three, m: big.NewInt(5), holds: "v + b == a", written: "oak_sub_%[1]s( "},
		{name: "mul", body: cond + " * m", n: half, m: three, holds: "v - a - a == a", written: "oak_mul_%[1]s( "},
		{name: "shl", body: cond + " << 4", n: high, m: three, holds: "v >> 4 == a", written: "oak_shl_%[1]s( "},
		{name: "kept", body: "^" + cond, n: high, m: three, holds: "v + a + 1 == 0", written: complement, kept: true},
	}
}

// widenedProgram is the program of the rows: each function, and a main
// that binds each result to a local of the wider type, so that the inliner
// puts a private function's body there, and returns 42 or the number of
// the first row whose claim does not hold.
func widenedProgram(narrow, wide string, rows []widenedRow) string {
	var source, locals strings.Builder
	tail := "42"
	for i := len(rows) - 1; i >= 0; i-- {
		holds := strings.NewReplacer("v", fmt.Sprintf("v%d", i), "a", fmt.Sprintf("a%d", i), "b", fmt.Sprintf("b%d", i)).Replace(rows[i].holds)
		tail = fmt.Sprintf("(%s ? %s | %d)", holds, tail, i+1)
	}
	for i, row := range rows {
		public := ""
		if row.kept {
			public = "pub "
		}
		fmt.Fprintf(&locals, "  a%d: %s = %s\n", i, narrow, row.n)
		if row.literal {
			fmt.Fprintf(&source, "%s%s: (c: Bool, n: %s): %s = %s\n", public, row.name, narrow, wide, row.body)
			fmt.Fprintf(&locals, "  v%d: %s = %s(t, a%d)\n", i, wide, row.name, i)
			continue
		}
		fmt.Fprintf(&source, "%s%s: (c: Bool, n: %s, m: %s): %s = %s\n", public, row.name, narrow, narrow, wide, row.body)
		fmt.Fprintf(&locals, "  b%d: %s = %s\n  v%d: %s = %s(t, a%d, b%d)\n", i, narrow, row.m, i, wide, row.name, i, i)
	}
	return source.String() + "main: (): i32 {\n  t: Bool = true\n" + locals.String() + "  " + tail + "\n}\n"
}

// widenedPairs are the pairs of a narrower and a wider type of one
// signedness (docs/spec/20-types.md section 11.1).
func widenedPairs() [][2]string {
	var pairs [][2]string
	for _, names := range [][]string{{"u8", "u16", "u32", "u64", "u128"}, {"i8", "i16", "i32", "i64"}} {
		for i, narrow := range names {
			for _, wide := range names[i+1:] {
				pairs = append(pairs, [2]string{narrow, wide})
			}
		}
	}
	return pairs
}

func TestAnOperatorOverAWidenedConditionalHasOneValueOnEveryLane(t *testing.T) {
	for _, pair := range widenedPairs() {
		narrow, wide := pair[0], pair[1]
		t.Run(narrow+"_to_"+wide, func(t *testing.T) {
			t.Parallel()
			rows := widenedRows(narrow)
			source := widenedProgram(narrow, wide, rows)
			comp := func() Compilation { return New().WithSource("widened.oak", source) }
			if _, err := comp().WithCodegenChecks().Check().Get(); err != nil {
				t.Fatalf("a check for vet: %v\n%s", err, source)
			}
			t.Run("written", func(t *testing.T) { requireOperatorsInTheC(t, comp(), wide, rows) })
			checkOnEveryLane(t, "widened_"+narrow+"_"+wide, comp, 42, false)
		})
	}
}

// requireOperatorsInTheC reads the C of the program and fails a row whose
// C does not hold what the row is about: the operator, written at the
// wider type, over C's `?:`. A private function's body is read where the
// inliner put it, in main; a function it leaves is read in its own body,
// and main calls it.
func requireOperatorsInTheC(t *testing.T, comp Compilation, wide string, rows []widenedRow) {
	t.Helper()
	code, err := comp.EmitC().Get()
	if err != nil {
		t.Fatalf("the C backend refuses the program: %v", err)
	}
	inMain := cFunctionBody(t, code, "oak_main")
	for i, row := range rows {
		written := fmt.Sprintf(row.written, wide)
		call := fmt.Sprintf("oak_%s( ", row.name)
		where, what := inMain, "main, where the inliner puts it"
		if strings.Contains(inMain, call) {
			if !row.kept {
				t.Logf("%s is called and not inlined", row.name)
			}
			where, what = cFunctionBody(t, code, "oak_"+row.name), "its own body"
		} else if row.kept {
			t.Errorf("%s is to be left by the inliner, and main does not call it", row.name)
		}
		line := ""
		for _, candidate := range strings.Split(where, "\n") {
			if strings.Contains(candidate, fmt.Sprintf(" v%d ", i)) || where != inMain {
				if strings.Contains(candidate, written) && strings.Contains(candidate, " ? ") {
					line = candidate
					break
				}
			}
		}
		if line == "" {
			t.Errorf("%s: the C of %s does not hold %q over a conditional, so the row does not hold what it is about:\n%s", row.name, what, written, where)
		}
	}
}

// The positions a type is expected from: a function's result, an
// annotated binding, an argument, a field, an element, either operand of a
// wider operator, the other side of a comparison, an assignment and a
// return. The complement of a conditional of narrower arms is the
// complement at the expected type in each.
func TestAComplementOfAWidenedConditionalInEveryPosition(t *testing.T) {
	for _, pair := range [][2]string{{"u8", "u16"}, {"u16", "u32"}, {"u32", "u64"}, {"u8", "u64"}, {"u32", "u128"}, {"u64", "u128"}} {
		narrow, wide := pair[0], pair[1]
		t.Run(narrow+"_to_"+wide, func(t *testing.T) {
			t.Parallel()
			const cpl = "^(c ? n | m)"
			positions := []struct{ name, signature, body string }{
				{"result", "", "= " + cpl},
				{"binding", "", "{ x: " + wide + " = " + cpl + "; x }"},
				{"argument", "", "= take(" + cpl + ")"},
				{"field", "", "{ s: Holder = Holder { f: " + cpl + " }; s.f }"},
				{"element", "", "{ ys: [1]" + wide + " = [" + cpl + "]; ys[0] }"},
				{"wider", ", w: " + wide, "= w + " + cpl},
				{"wider_left", ", w: " + wide, "= " + cpl + " + w"},
				{"compared", ", w: " + wide, "= (w + 1 == " + cpl + " ? w | 7)"},
				{"assigned", ", w: " + wide, "{ x: " + wide + " = w; x = " + cpl + "; x }"},
				{"returned", "", "{ return " + cpl + " }"},
			}
			var source, locals strings.Builder
			fmt.Fprintf(&source, "Holder: type = struct { f: %s }\npub take: (v: %s): %s = v\n", wide, wide, wide)
			fmt.Fprintf(&locals, "  t: Bool = true\n  a: %s = %s\n  b: %s = 3\n  zero: %s = 0\n", narrow, minus(greatest(narrow), 5), narrow, wide)
			// The complement of a at the wider type, less one, for the row
			// that compares: asked through the sum, as every claim is.
			fmt.Fprintf(&locals, "  under: %s = zero - a - 2\n", wide)
			tail := "42"
			for i := len(positions) - 1; i >= 0; i-- {
				tail = fmt.Sprintf("(v%d + a + 1 == 0 ? %s | %d)", i, tail, i+1)
			}
			for i, position := range positions {
				fmt.Fprintf(&source, "%s: (c: Bool, n: %s, m: %s%s): %s %s\n", position.name, narrow, narrow, position.signature, wide, position.body)
				argument := ""
				if position.signature != "" {
					argument = ", zero"
					if position.name == "compared" {
						argument = ", under"
					}
				}
				value := fmt.Sprintf("%s(t, a, b%s)", position.name, argument)
				if position.name == "compared" {
					// It answers under where under + 1 is the complement:
					// one more is the complement again.
					value += " + 1"
				}
				fmt.Fprintf(&locals, "  v%d: %s = %s\n", i, wide, value)
			}
			program := source.String() + "main: (): i32 {\n" + locals.String() + "  " + tail + "\n}\n"
			comp := func() Compilation { return New().WithSource("positions.oak", program) }
			if _, err := comp().WithCodegenChecks().Check().Get(); err != nil {
				t.Fatalf("a check for vet: %v\n%s", err, program)
			}
			t.Run("written", func(t *testing.T) {
				code, err := comp().EmitC().Get()
				if err != nil {
					t.Fatalf("the C backend refuses the program: %v", err)
				}
				// Each position's function, and main where the inliner
				// put a private one, holds the complement at the wider
				// type over the conditional.
				written := fmt.Sprintf("((%[1]s)~((%[1]s)( ( ( c ) ? n : m ) )))", wide)
				for _, position := range positions {
					if body := cFunctionBody(t, code, "oak_"+position.name); !strings.Contains(body, written) {
						t.Errorf("%s: the C does not hold %q, so the row does not hold what it is about:\n%s", position.name, written, body)
					}
				}
			})
			checkOnEveryLane(t, "positions_"+narrow+"_"+wide, comp, 42, false)
		})
	}
}
