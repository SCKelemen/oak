package regressions

import (
	"fmt"
	"strconv"
	"strings"
)

// The Oak text the lanes of the value differential are given. One row is
// one operation at one input, and every lane is asked for the same thing:
// the result as one or two 64-bit words (its bits; for a u128 its two
// halves; for a checked result the value and whether it is Err). A lane
// that compiles evaluates the rows of a part in one program and prints a
// line for each; the REPL is given one expression for each word; a prover
// is given a theorem that states the words, and its negation.

// valueResultDeclarations are the declarations a checked conversion or
// operation needs of its program (docs/spec/20-types.md section 11.1), as
// `import(std)` gives them.
const valueResultDeclarations = "Result[T, E]: type = Ok: T | Err: E\nOverflow: type = | Overflow\n"

// importsOf is the import clause of a compiled program: host, which it
// prints through, and std when an operation of it is checked.
func importsOf(ops []valueOperation) string {
	for _, op := range ops {
		if _, checked, _ := op.resultType(); checked {
			return "import(std)\nimport(\"host\")\n\n"
		}
	}
	return "import(\"host\")\n\n"
}

// literal spells a value of the type from its bit pattern. An unsigned
// integer is its literal; every other type is reinterpreted from the
// unsigned integer of its width, which is a copy of the pattern in every
// lane (section 11.3.3), so a signed minimum, an infinity and a NaN with a
// payload are spelled like any other value.
func (t valueType) literal(w word) string {
	switch {
	case t.Kind == kindBool:
		return strconv.FormatBool(w.Lo != 0)
	case t.Kind == kindUnsigned && t.Bits == 128 && w.Hi != 0:
		// No literal reaches past 64 bits.
		return fmt.Sprintf("((u128(%#x) << u128(64)) | u128(%#x))", w.Hi, w.Lo)
	case t.Kind == kindUnsigned:
		return fmt.Sprintf("%s(%#x)", t.Name, w.Lo)
	}
	return fmt.Sprintf("%s_bits_%s(%s(%#x))", t.Name, t.carrier(), t.carrier(), w.Lo)
}

// decode spells an operand of the type from the cells of an input table:
// lo, and hi for the upper half of a u128.
func (t valueType) decode(lo, hi string) string {
	narrow := lo
	if t.Bits < 64 {
		narrow = t.carrier() + "_trunc_u64(" + lo + ")"
	}
	switch {
	case t.Kind == kindBool:
		return lo + " != u64(0)"
	case t.Kind == kindUnsigned && t.Bits == 128:
		return "((u128(" + hi + ") << u128(64)) | u128(" + lo + "))"
	case t.Kind == kindUnsigned:
		return narrow
	}
	return t.Name + "_bits_" + t.carrier() + "(" + narrow + ")"
}

// words spells the 64-bit words of a value of the type that the expression
// r yields. r is an operand of each word, so it is a name or stands in
// parentheses.
func (t valueType) words(r string) []string {
	switch {
	case t.Kind == kindBool:
		return []string{"(" + r + " ? u64(1) | u64(0))"}
	case t.Kind == kindUnsigned && t.Bits == 128:
		return []string{"u64_trunc_u128(" + r + ")", "u64_trunc_u128(" + r + " >> u128(64))"}
	case t.Kind == kindUnsigned && t.Bits == 64:
		return []string{r}
	case t.Kind == kindUnsigned:
		return []string{"u64(" + r + ")"}
	case t.Bits == 64:
		return []string{"u64_bits_" + t.Name + "(" + r + ")"}
	}
	return []string{"u64(" + t.carrier() + "_bits_" + t.Name + "(" + r + "))"}
}

// observation spells the words of the operation's result, which r yields:
// for a checked result, the value (zero for Err) and whether it is Err, by
// the two functions resultHelpers declares.
func (op valueOperation) observation(r string) []string {
	t, checked, _ := op.resultType()
	if checked {
		return []string{"vd_val_" + t.Name + "(" + r + ")", "vd_err_" + t.Name + "(" + r + ")"}
	}
	return t.words(r)
}

// resultHelpers declares what the checked operations among ops need: the
// two types, and for each scalar the functions that read a Result of it.
// A program that imports a package of the standard library cannot declare
// the two types, which the library's prelude exports: it imports std
// (importStd), and types is then empty.
func resultHelpers(ops []valueOperation, types string) string {
	var text strings.Builder
	declared := map[string]bool{}
	for _, op := range ops {
		t, checked, _ := op.resultType()
		if !checked || declared[t.Name] {
			continue
		}
		if len(declared) == 0 {
			text.WriteString(types)
		}
		declared[t.Name] = true
		fmt.Fprintf(&text, "vd_val_%s: (r: Result[%s, Overflow]): u64 = r ? | .Ok(v) => %s | .Err(e) => u64(0)\n", t.Name, t.Name, t.words("v")[0])
		fmt.Fprintf(&text, "vd_err_%s: (r: Result[%s, Overflow]): u64 = r ? | .Ok(v) => u64(0) | .Err(e) => u64(1)\n", t.Name, t.Name)
	}
	return text.String()
}

// closed is the operation at the row's input as one expression, with the
// operands spelled as literals.
func (op valueOperation) closed(row valueRow) string {
	operands := make([]string, len(row.Operands))
	for i, t := range op.operandTypes() {
		operands[i] = t.literal(row.Operands[i])
	}
	return op.apply(operands)
}

// valuePart is the rows one generated program holds: some operations of a
// family, each with its rows. A row is numbered within its part.
type valuePart struct {
	Family string
	Index  int
	Ops    []valueOperation
	Rows   [][]valueRow
}

// Name names the part's subtest and its directory.
func (p valuePart) Name() string { return fmt.Sprintf("%s/%02d", p.Family, p.Index) }

// count is the number of rows of the part.
func (p valuePart) count() int {
	n := 0
	for _, rows := range p.Rows {
		n += len(rows)
	}
	return n
}

// at finds a row by its number: the operation's index and the row's
// index within it.
func (p valuePart) at(number int) (op, row int) {
	for op, rows := range p.Rows {
		if number < len(rows) {
			return op, number
		}
		number -= len(rows)
	}
	return -1, -1
}

// base is the number of the first row of an operation.
func (p valuePart) base(op int) int {
	n := 0
	for _, rows := range p.Rows[:op] {
		n += len(rows)
	}
	return n
}

// valuePartRows bounds a generated program: a family with more rows is
// split, between operations.
const valuePartRows = 2500

// valueParts splits the operations into the parts of their families.
// rowsOf gives the rows of an operation.
func valueParts(ops []valueOperation, rowsOf func(valueOperation) []valueRow) []valuePart {
	var parts []valuePart
	for _, family := range valueFamilies {
		part := valuePart{Family: family}
		for _, op := range ops {
			if op.Family != family {
				continue
			}
			rows := rowsOf(op)
			if len(rows) == 0 {
				continue
			}
			if len(part.Ops) != 0 && part.count()+len(rows) > valuePartRows {
				parts = append(parts, part)
				part = valuePart{Family: family, Index: part.Index + 1}
			}
			part.Ops = append(part.Ops, op)
			part.Rows = append(part.Rows, rows)
		}
		if len(part.Ops) != 0 {
			parts = append(parts, part)
		}
	}
	return parts
}

// valueEmit is the text every compiled program prints a row with: the
// row's number and its two words, each as sixteen hexadecimal digits. The
// write is one call of the host's write and is not buffered
// (docs/spec/90-backend.md section 2a), so a line is out before the next
// row is evaluated and a trap loses none.
const valueEmit = `vd_hex_digit: (v: u64): u8 = v < u64(10) ? u8_trunc_u64(v) + u8(48) | u8_trunc_u64(v) + u8(87)

vd_put_hex: (line: [*]u8, at: u32, v: u64): () {
  i: u32 = u32(0)
  while i < u32(16) {
    line[at + i] = vd_hex_digit((v >> u64(u32(60) - u32(4) * i)) & u64(15))
    i = i + u32(1)
  }
}

vd_emit: (row: u64, first: u64, second: u64): () effects { Host.Write } {
  line: [51]u8
  vd_put_hex(span(&line), u32(0), row)
  line[16] = u8(32)
  vd_put_hex(span(&line), u32(17), first)
  line[33] = u8(32)
  vd_put_hex(span(&line), u32(34), second)
  line[50] = u8(10)
  _ = host.host_write_all(host.host_stdout(), view(&line))
}
`

// valueStart is the text a program reads its first argument with: the
// number of the row to start at. A program that trapped at a row is run
// again from the next one, and since the number comes from outside, no
// compiler can evaluate a row before the program runs.
const valueStart = `oak_host_arg_copy: (index: c.Int64, data: c.Ptr, capacity: c.Size): c.Int64 effects { Host.Read } = c.extern("oak_host_arg_copy")

vd_arg_fill: (digits: [*]u8): i64 effects { Host.Read } = i64(oak_host_arg_copy(c.Int64(i64(1)), c.span_mut_of(digits)))

vd_arg_value: (digits: []u8, n: u32): u64 {
  value: u64 = u64(0)
  i: u32 = u32(0)
  while i < n {
    value = value * u64(10) + u64(digits[i] - u8(48))
    i = i + u32(1)
  }
  value
}

vd_start_row: (): u64 effects { Host.Read } {
  digits: [20]u8
  n: i64 = vd_arg_fill(span(&digits))
  n <= i64(0) || n > i64(20) ? u64(0) | vd_arg_value(view(&digits), u32_trunc_u64(u64_bits_i64(n)))
}
`

// runtimeProgram is the program that evaluates every row of a part with
// operands it reads at run time. Each operation is a function of its
// operands (op0, op1, ...); its inputs are a table of 64-bit cells, and
// its driver (rows0, rows1, ...) calls it on each row from the starting
// row on and prints the result. The operations in without are left out,
// and the rows keep their numbers.
//
// The compiler puts a small helper's body where it is called
// (docs/spec/90-backend.md section 9), so as written each operation is
// evaluated inside its driver, as it would be in a program that used it.
// With apart each operation declares its effects, which are none, and
// that keeps it a function: the native backend then lowers the operation
// by itself and checks the lowered body against the Oak body.
func (p valuePart) runtimeProgram(without map[int]bool, apart bool) string {
	var text strings.Builder
	var kept []valueOperation
	for k, op := range p.Ops {
		if !without[k] {
			kept = append(kept, op)
		}
	}
	text.WriteString(importsOf(kept))
	text.WriteString(resultHelpers(kept, ""))
	text.WriteString(valueEmit)
	text.WriteString(valueStart)
	for k, op := range p.Ops {
		if without[k] {
			continue
		}
		types := op.operandTypes()
		parameters := make([]string, len(types))
		arguments := make([]string, len(types))
		for i, t := range types {
			parameters[i] = probeOperands[i] + ": " + t.Name
			table := fmt.Sprintf("in%d%s", k, probeOperands[i])
			arguments[i] = t.decode(table+"[i]", table+"h[i]")
			writeTable(&text, table, p.Rows[k], func(row valueRow) uint64 { return row.Operands[i].Lo })
			if t.Bits > 64 {
				writeTable(&text, table+"h", p.Rows[k], func(row valueRow) uint64 { return row.Operands[i].Hi })
			}
		}
		effects := ""
		if apart {
			effects = " effects { }"
		}
		fmt.Fprintf(&text, "op%d: (%s): %s%s = %s\n", k, strings.Join(parameters, ", "), op.Result, effects, op.apply(probeOperands[:len(types)]))
		words := op.observation("r")
		if len(words) == 1 {
			words = append(words, "u64(0)")
		}
		number := fmt.Sprintf("u64(%d) + u64(i)", p.base(k))
		fmt.Fprintf(&text, `rows%d: (start: u64): () effects { Host.Write } {
  i: u32 = u32(0)
  while i < u32(%d) {
    %s >= start ? {
      r: %s = op%d(%s)
      vd_emit(%s, %s, %s)
    } | { }
    i = i + u32(1)
  }
}
`, k, len(p.Rows[k]), number, op.Result, k, strings.Join(arguments, ", "), number, words[0], words[1])
	}
	text.WriteString("main: (): i32 effects { Host.Read, Host.Write } {\n  start: u64 = vd_start_row()\n")
	for k := range p.Ops {
		if !without[k] {
			fmt.Fprintf(&text, "  rows%d(start)\n", k)
		}
	}
	text.WriteString("  0\n}\n")
	return text.String()
}

// writeTable declares one table of cells: a global array, constant in the
// program and read at an index the program computes.
func writeTable(text *strings.Builder, name string, rows []valueRow, cell func(valueRow) uint64) {
	fmt.Fprintf(text, "%s: [%d]u64 = [", name, len(rows))
	for i, row := range rows {
		if i != 0 {
			text.WriteString(", ")
		}
		fmt.Fprintf(text, "u64(%#x)", cell(row))
	}
	text.WriteString("]\n")
}

// probeOperands are the names a function gives its operands.
var probeOperands = []string{"a", "b", "c"}

// constantProgram is the program in which each row is the constant
// initializer of a global: the compiler evaluates the operation, and the
// program prints what the global holds. rows are the numbers of the rows
// to take; lines maps each to the line of its global.
func (p valuePart) constantProgram(rows []int) (source string, lines map[int]int) {
	var text strings.Builder
	var kept []valueOperation
	for _, number := range rows {
		if k, _ := p.at(number); len(kept) == 0 || kept[len(kept)-1].Name() != p.Ops[k].Name() {
			kept = append(kept, p.Ops[k])
		}
	}
	text.WriteString(importsOf(kept))
	text.WriteString(resultHelpers(kept, ""))
	text.WriteString(valueEmit)
	line := strings.Count(text.String(), "\n") + 1
	lines = map[int]int{}
	for _, number := range rows {
		k, i := p.at(number)
		fmt.Fprintf(&text, "g%d: %s = %s\n", number, p.Ops[k].Result, p.Ops[k].closed(p.Rows[k][i]))
		lines[line] = number
		line++
	}
	// The prints stand in functions of a bounded size.
	const perFunction = 200
	functions := 0
	for start := 0; start < len(rows); start += perFunction {
		fmt.Fprintf(&text, "out%d: (): () effects { Host.Write } {\n", functions)
		for _, number := range rows[start:min(start+perFunction, len(rows))] {
			k, _ := p.at(number)
			words := p.Ops[k].observation(fmt.Sprintf("g%d", number))
			if len(words) == 1 {
				words = append(words, "u64(0)")
			}
			fmt.Fprintf(&text, "  vd_emit(u64(%d), %s, %s)\n", number, words[0], words[1])
		}
		text.WriteString("}\n")
		functions++
	}
	text.WriteString("main: (): i32 effects { Host.Write } {\n")
	for f := range functions {
		fmt.Fprintf(&text, "  out%d()\n", f)
	}
	text.WriteString("  0\n}\n")
	return text.String(), lines
}

// sessionInput is what the REPL is given for the rows: the declarations
// the checked operations need, then one expression for each word of each
// row. expressions is the number of the row each expression belongs to.
func (p valuePart) sessionInput(rows []int) (input string, declarations int, expressions []int) {
	var text strings.Builder
	helpers := resultHelpers(p.Ops, valueResultDeclarations)
	text.WriteString(helpers)
	for _, number := range rows {
		k, i := p.at(number)
		for _, word := range p.Ops[k].observation("(" + p.Ops[k].closed(p.Rows[k][i]) + ")") {
			text.WriteString(word + "\n")
			expressions = append(expressions, number)
		}
	}
	return text.String(), strings.Count(helpers, "\n"), expressions
}

// valueOutcome is what a lane gives for a row.
type valueOutcome struct {
	Kind  outcomeKind
	Words [2]uint64
}

type outcomeKind uint8

const (
	// outcomeNone: the lane has nothing to say about the row. It does not
	// run the operation (a body the native backend leaves to C, an
	// initializer that is not a constant), or it leaves the theorem open.
	outcomeNone outcomeKind = iota
	// outcomeValue: the two words.
	outcomeValue
	// outcomeNaN: some NaN, of an operation whose NaN the specification
	// leaves open (section 11.3.3). Words[0] is zero, or says the sign of
	// a NaN whose sign a sign-bit operation set: 1 for a clear sign bit
	// and 2 for a set one.
	outcomeNaN
	// outcomeOpen: one of the results the specification allows on a row
	// whose result it leaves to the lane (valueOperation.open).
	outcomeOpen
	// outcomePattern: the words, stated to a prover on a row where the
	// specification allows other results too. It is a prover's outcome
	// only: a prover that settles which of those results a row has says
	// more than the specification does (valuePartResult.candidates).
	outcomePattern
	// outcomeTrap: the program stopped in Oak's trap, the interpreter
	// reported the error the compiled program traps on, the initializer
	// did not fold for that reason, or the prover found that the body
	// traps.
	outcomeTrap
	// outcomeOther: a prover refuted every value another lane gave and
	// settled the negation: it computes a value no lane gave.
	outcomeOther
	// outcomeInconsistent: a prover settled a claim and its negation, or
	// two claims that exclude each other.
	outcomeInconsistent
	// outcomeRefused: the compiler accepted the row and the C compiler
	// refused what was emitted for it.
	outcomeRefused
)

// canonical is the outcome of an operation that yielded the words on the
// row. A NaN that an operation computed is some NaN: which one is
// unspecified (section 11.3.3), so two lanes agree when both give one. A
// copy keeps the pattern, and the 8-bit storage formats define the NaN
// their conversions yield (section 11.3.1); those are compared bit for
// bit. Two cases lie between, both of a narrower argument that widens:
// copysign of one sets the sign of whatever NaN the widening yields, so
// its NaN is compared with its sign; and on a row whose result reads such
// a NaN (open), every result the specification allows is one outcome.
func (op valueOperation) canonical(row valueRow, words [2]uint64) valueOutcome {
	t, checked, _ := op.resultType()
	switch {
	case op.open(row) && op.allows(row, words):
		return valueOutcome{Kind: outcomeOpen}
	case checked || !t.floating() || t.Bits <= 8 || op.copies() || !t.nan(word{Lo: words[0]}):
		return valueOutcome{Kind: outcomeValue, Words: words}
	case op.callee() == "copysign":
		return valueOutcome{Kind: outcomeNaN, Words: [2]uint64{1 + words[0]>>(t.Bits-1)&1}}
	}
	return valueOutcome{Kind: outcomeNaN}
}

// text spells an outcome as the recorded files hold it: a value in the
// form of the operation's result type.
func (op valueOperation) text(outcome valueOutcome) string {
	switch outcome.Kind {
	case outcomeNone:
		return "-"
	case outcomeNaN:
		return [...]string{"NaN", "+NaN", "-NaN"}[outcome.Words[0]]
	case outcomeOpen:
		return "unspecified"
	case outcomeTrap:
		return "trap"
	case outcomeOther:
		return "another-value"
	case outcomeInconsistent:
		return "inconsistent"
	case outcomeRefused:
		return "refused-by-cc"
	}
	t, checked, _ := op.resultType()
	value := word{Lo: outcome.Words[0], Hi: outcome.Words[1]}
	switch {
	case checked && outcome.Words[1] != 0:
		return "Err"
	case checked:
		return "Ok(" + word{Lo: value.Lo}.hex(t.Bits) + ")"
	case t.Kind == kindBool && value == word{}:
		return "false"
	case t.Kind == kindBool && value == word{Lo: 1}:
		return "true"
	}
	return value.hex(max(t.Bits, 8))
}

// claim is the Boolean expression that says the operation yields the
// outcome on the row: the words one by one, or is_nan for some NaN, with
// its sign bit where a sign-bit operation set it. A row on which every
// lane trapped has no value to state, and the claim states zero: a prover
// must then settle neither it nor its negation.
func (op valueOperation) claim(row valueRow, outcome valueOutcome) string {
	closed := "(" + op.closed(row) + ")"
	t, _, _ := op.resultType()
	if outcome.Kind == outcomeNaN {
		if t.Kind == kindStorage {
			// A storage format has no intrinsics: it widens, exactly.
			return "is_nan(f32" + closed + ")"
		}
		if sign := outcome.Words[0]; sign != 0 {
			return fmt.Sprintf("is_nan%s && (%s >> u64(%d)) == u64(%d)", closed, op.observation(closed)[0], t.Bits-1, sign-1)
		}
		return "is_nan" + closed
	}
	var parts []string
	for i, word := range op.observation(closed) {
		parts = append(parts, fmt.Sprintf("%s == u64(%#x)", word, outcome.Words[i]))
	}
	return strings.Join(parts, " && ")
}

// claimsTheoremFile is the theorem file of some closed claims (the
// theorems of a finding, the open claims file): each stated as t<n> and
// denied as n<n>, numbered as theoremFile numbers its own.
func claimsTheoremFile(claims []string) string {
	var text strings.Builder
	for i, claim := range claims {
		fmt.Fprintf(&text, "t%d: theorem () { %s }\nn%d: theorem () { !(%s) }\n", 2*i, claim, 2*i+1, claim)
	}
	return text.String()
}

// valueTheorem is one theorem of a theorem file: the row and the outcome
// it states, and whether it is the negation.
type valueTheorem struct {
	Row      int
	Outcome  valueOutcome
	Negation bool
}

// theoremFile is the text of the theorems for some rows. candidates gives
// the outcomes to state for a row: the values the other lanes gave. Each
// is stated as t<n> and denied as n<n>, numbered in the order of the
// returned list.
func (p valuePart) theoremFile(rows []int, candidates func(row int) []valueOutcome) (source string, theorems []valueTheorem) {
	var text strings.Builder
	text.WriteString(resultHelpers(p.Ops, valueResultDeclarations))
	for _, number := range rows {
		k, i := p.at(number)
		for _, outcome := range candidates(number) {
			claim := p.Ops[k].claim(p.Rows[k][i], outcome)
			fmt.Fprintf(&text, "t%d: theorem () { %s }\n", len(theorems), claim)
			theorems = append(theorems, valueTheorem{Row: number, Outcome: outcome})
			fmt.Fprintf(&text, "n%d: theorem () { !(%s) }\n", len(theorems), claim)
			theorems = append(theorems, valueTheorem{Row: number, Outcome: outcome, Negation: true})
		}
	}
	return text.String(), theorems
}
