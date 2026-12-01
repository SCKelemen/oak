package regressions

import (
	"fmt"
	"math/bits"
	"regexp"
	"slices"
	"strconv"
	"strings"
)

// The value differential (values/README.md) asks one question of every
// builtin operation on scalars, at the edges of its operand types: does
// every lane give the same value, or the same trap? The corpus states what
// is right for a program and the result differential what the compiler does
// with one; this suite compares the lanes with each other, operation by
// operation and input by input, because a lane that computes a builtin
// differently at an edge is found by no test that runs one lane.
//
// The operations are the type checker's, asked of it and not listed here
// (values_operations_test.go). This file holds what needs no compiler: the
// scalar types, the classes of inputs, the rows they make, the Oak text
// each lane is given, and the formats of the recorded files.

const (
	// ValuesDir holds the suite's page and its recorded files, relative to
	// this package's directory.
	ValuesDir = "values"
	// ValueOperationsFile lists the operations the type checker accepts:
	// written by the suite, held to the checker by a test that needs no
	// compiler executable.
	ValueOperationsFile = ValuesDir + "/operations.tsv"
	// ValueLedgerFile lists the inputs on which the lanes are known to
	// disagree, with what each lane gave.
	ValueLedgerFile = ValuesDir + "/ledger.tsv"
	// ValueCoverageFile lists, for each lane, the operations it does not
	// run or does not decide.
	ValueCoverageFile = ValuesDir + "/coverage.tsv"
	// ValueFindingsFile says, by hand, what the specification says is
	// right for the lines of the ledger.
	ValueFindingsFile = ValuesDir + "/findings.txt"
	// ValueOpenClaimsFile lists, by hand, closed claims that the
	// specification leaves open: every mode of `oak prove` is held to
	// leave each of them open.
	ValueOpenClaimsFile = ValuesDir + "/open-claims.txt"
)

const (
	// envValues turns the value differential on: 1 compares what the
	// lanes give with the recorded files, update writes those files again.
	// With update the tests that need no compiler executable write what
	// they hold as well: the table of operations and the ledger's
	// judgments.
	envValues = "OAK_REGRESSIONS_VALUES"
	// envValueSeed takes the random rows from another seed.
	envValueSeed = "OAK_REGRESSIONS_VALUES_SEED"
)

// valueKind is how the bits of a scalar are read.
type valueKind uint8

const (
	kindUnsigned valueKind = iota
	kindSigned
	// kindFloat is an arithmetic floating-point type and kindStorage a
	// storage format (docs/spec/20-types.md section 11.3.1).
	kindFloat
	kindStorage
	kindBool
)

// valueType is a scalar type the suite gives operands of and reads results
// of. Bits is its width, which the type checker is asked to confirm
// (TestValueTypesAreTheCheckers). A floating-point format has Exponent and
// Fraction bits below its sign.
type valueType struct {
	Name               string
	Kind               valueKind
	Bits               int
	Exponent, Fraction int
	// NoInfinity marks the format whose largest exponent holds finite
	// values and one NaN code (f8e4m3).
	NoInfinity bool
}

// valueTypes are the scalar types of docs/spec/20-types.md section 11: the
// fixed-width integers, the two arithmetic floating-point types, the four
// storage formats, and Bool.
var valueTypes = []valueType{
	{Name: "u8", Kind: kindUnsigned, Bits: 8},
	{Name: "u16", Kind: kindUnsigned, Bits: 16},
	{Name: "u32", Kind: kindUnsigned, Bits: 32},
	{Name: "u64", Kind: kindUnsigned, Bits: 64},
	{Name: "u128", Kind: kindUnsigned, Bits: 128},
	{Name: "i8", Kind: kindSigned, Bits: 8},
	{Name: "i16", Kind: kindSigned, Bits: 16},
	{Name: "i32", Kind: kindSigned, Bits: 32},
	{Name: "i64", Kind: kindSigned, Bits: 64},
	{Name: "f32", Kind: kindFloat, Bits: 32, Exponent: 8, Fraction: 23},
	{Name: "f64", Kind: kindFloat, Bits: 64, Exponent: 11, Fraction: 52},
	{Name: "f16", Kind: kindStorage, Bits: 16, Exponent: 5, Fraction: 10},
	{Name: "bf16", Kind: kindStorage, Bits: 16, Exponent: 8, Fraction: 7},
	{Name: "f8e4m3", Kind: kindStorage, Bits: 8, Exponent: 4, Fraction: 3, NoInfinity: true},
	{Name: "f8e5m2", Kind: kindStorage, Bits: 8, Exponent: 5, Fraction: 2},
	{Name: "Bool", Kind: kindBool, Bits: 1},
}

// valueTypesLeft are the scalar type names the checker knows and the suite
// does not cover, each with the reason. A name the checker knows that is in
// neither list fails TestValueTypesAreTheCheckers.
var valueTypesLeft = map[string]string{
	"int":    "a target-width type: its width is the target's, and road map decision Q4 is open",
	"uint":   "a target-width type: its width is the target's, and road map decision Q4 is open",
	"ptr":    "a target-width type: its width is the target's, and road map decision Q4 is open",
	"uptr":   "a target-width type: its width is the target's, and road map decision Q4 is open",
	"byte":   "an alias of u8, whose operations are u8's",
	"rune":   "an alias of u32, whose operations are u32's",
	"string": "not a scalar",
}

func valueTypeNamed(name string) (valueType, bool) {
	for _, t := range valueTypes {
		if t.Name == name {
			return t, true
		}
	}
	return valueType{}, false
}

func (t valueType) integer() bool { return t.Kind == kindUnsigned || t.Kind == kindSigned }

// floating reports a type whose bits are a sign, an exponent and a
// fraction: an arithmetic type or a storage format.
func (t valueType) floating() bool { return t.Kind == kindFloat || t.Kind == kindStorage }

// carrier is the unsigned integer type of the same width, which the `bits`
// conversions reinterpret with (sections 11.1 and 11.3.4).
func (t valueType) carrier() string { return "u" + strconv.Itoa(t.Bits) }

// word is the bit pattern of an operand: the low 64 bits and, for u128, the
// high 64.
type word struct{ Lo, Hi uint64 }

func (w word) add(o word) word {
	lo, carry := bits.Add64(w.Lo, o.Lo, 0)
	hi, _ := bits.Add64(w.Hi, o.Hi, carry)
	return word{lo, hi}
}

func (w word) sub(o word) word {
	lo, borrow := bits.Sub64(w.Lo, o.Lo, 0)
	hi, _ := bits.Sub64(w.Hi, o.Hi, borrow)
	return word{lo, hi}
}

// shl is w shifted left by n, for n below 128.
func (w word) shl(n int) word {
	switch {
	case n == 0:
		return w
	case n >= 64:
		return word{0, w.Lo << (n - 64)}
	}
	return word{w.Lo << n, w.Hi<<n | w.Lo>>(64-n)}
}

// mask keeps the low n bits.
func (w word) mask(n int) word {
	switch {
	case n >= 128:
		return w
	case n > 64:
		return word{w.Lo, w.Hi & (1<<(n-64) - 1)}
	case n == 64:
		return word{w.Lo, 0}
	}
	return word{w.Lo & (1<<n - 1), 0}
}

func (w word) less(o word) bool {
	if w.Hi != o.Hi {
		return w.Hi < o.Hi
	}
	return w.Lo < o.Lo
}

// hex spells the pattern at a width: 0x and a quarter of the bits in
// digits.
func (w word) hex(width int) string {
	digits := (width + 3) / 4
	if width > 64 {
		return fmt.Sprintf("0x%0*x%016x", digits-16, w.Hi, w.Lo)
	}
	return fmt.Sprintf("0x%0*x", digits, w.Lo)
}

// parseWord reads what hex writes.
func parseWord(text string) (word, error) {
	digits, found := strings.CutPrefix(text, "0x")
	if !found || digits == "" || len(digits) > 32 {
		return word{}, fmt.Errorf("%q is not a bit pattern such as 0x00ff", text)
	}
	var w word
	var err error
	if len(digits) > 16 {
		if w.Hi, err = strconv.ParseUint(digits[:len(digits)-16], 16, 64); err != nil {
			return word{}, fmt.Errorf("%q is not a bit pattern such as 0x00ff", text)
		}
		digits = digits[len(digits)-16:]
	}
	if w.Lo, err = strconv.ParseUint(digits, 16, 64); err != nil {
		return word{}, fmt.Errorf("%q is not a bit pattern such as 0x00ff", text)
	}
	return w, nil
}

// valueOperation is one builtin operation at its operand types, as the type
// checker accepts it.
type valueOperation struct {
	// Family groups the operations that one generated program holds.
	Family string
	// Template is the Oak expression, with {0}, {1} and {2} where the
	// operands stand: "{0} + {1}", "-{0}", "f32_round_u64({0})".
	Template string
	// Operands and Result are the names of the types. A checked operation
	// has the result "Result[T, Overflow]".
	Operands []string
	Result   string
}

// Name is the template with the operands' types in place of the operands:
// "u8 + u32", "-i8", "f32_round_u64(u64)", "min(f32, f32)". It names the
// operation in the recorded files and in the names of subtests.
func (op valueOperation) Name() string { return op.apply(op.Operands) }

// apply puts one text for each operand into the template.
func (op valueOperation) apply(operands []string) string {
	text := op.Template
	for i, operand := range operands {
		text = strings.ReplaceAll(text, "{"+strconv.Itoa(i)+"}", operand)
	}
	return text
}

// checkedResult matches the result of a checked conversion or operation.
var checkedResult = regexp.MustCompile(`^Result\[([A-Za-z0-9]+), Overflow\]$`)

// resultType is the scalar the operation yields, and whether it yields it
// inside a Result (section 11.1: Ok in range, Err(Overflow) otherwise).
func (op valueOperation) resultType() (t valueType, checked, ok bool) {
	name := op.Result
	if match := checkedResult.FindStringSubmatch(name); match != nil {
		name, checked = match[1], true
	}
	t, ok = valueTypeNamed(name)
	return t, checked, ok
}

func (op valueOperation) operandTypes() []valueType {
	types := make([]valueType, len(op.Operands))
	for i, name := range op.Operands {
		types[i], _ = valueTypeNamed(name)
	}
	return types
}

// callee is the name the template calls, or "" for an operator.
func (op valueOperation) callee() string {
	open := strings.IndexByte(op.Template, '(')
	if open <= 0 || !strings.HasSuffix(op.Template, ")") {
		return ""
	}
	name := op.Template[:open]
	if !valueCallee.MatchString(name) {
		return ""
	}
	return name
}

var valueCallee = regexp.MustCompile(`^[A-Za-z_][A-Za-z0-9_.]*$`)

// conversionParts splits the callee of a conversion, {target}_{op}_{source}
// (sections 11.1 and 11.3.4).
func (op valueOperation) conversionParts() (target, how, source string, ok bool) {
	parts := strings.Split(op.callee(), "_")
	if len(parts) != 3 || len(op.Operands) != 1 || parts[2] != op.Operands[0] {
		return "", "", "", false
	}
	if _, isType := valueTypeNamed(parts[0]); !isType {
		return "", "", "", false
	}
	return parts[0], parts[1], parts[2], true
}

// copies reports an operation that moves or reinterprets a floating-point
// value without computing (section 11.3.3, "Copies and operations"): the
// `bits` conversions, the constructor at a value's own width, and the
// sign-bit operations -x, abs and copysign. A copy keeps the whole pattern
// of a NaN; the NaN an operation yields is some NaN, and the suite compares
// it as one. A copysign whose first argument is narrower than its result
// is not a copy of that argument: the argument widens first, and a
// widening is an operation.
func (op valueOperation) copies() bool {
	if _, how, _, isConversion := op.conversionParts(); isConversion {
		return how == "bits"
	}
	switch callee := op.callee(); {
	case op.Template == "-{0}":
		return true
	case callee == "abs":
		return true
	case callee == "copysign":
		return op.Operands[0] == op.Result
	case len(op.Operands) == 1 && callee == op.Operands[0]:
		return op.Result == op.Operands[0]
	}
	return false
}

// The families: each is the operations one generated program holds, split
// into parts when it has many rows.
const (
	familyBool            = "bool"
	familyInteger         = "integer-operators"
	familyIntegerMixed    = "integer-operators-mixed"
	familyFloat           = "float-operators"
	familyConstructors    = "constructors"
	familyIntegerConvert  = "integer-conversions"
	familyFloatConvert    = "float-conversions"
	familyCheckedArith    = "checked-arithmetic"
	familyFloatIntrinsics = "float-intrinsics"
	// familyFloatIntrinsicsMixed are the intrinsics called with an f32
	// beside an f64, where the narrower argument widens.
	familyFloatIntrinsicsMixed = "float-intrinsics-mixed"
	familyMachine              = "machine-intrinsics"
	// familyLiterals are not the checker's operations: each is one
	// floating-point literal, read at a type (valueLiterals).
	familyLiterals = "float-literals"
)

// valueFamilies is the order the families are listed and run in.
var valueFamilies = []string{
	familyBool, familyInteger, familyIntegerMixed, familyFloat, familyConstructors,
	familyIntegerConvert, familyFloatConvert, familyCheckedArith, familyFloatIntrinsics, familyFloatIntrinsicsMixed, familyMachine,
	familyLiterals,
}

// family places an operation by its shape and its types.
func (op valueOperation) family() string {
	types := op.operandTypes()
	anyFloat, allBool, sameType := false, true, true
	for _, t := range types {
		anyFloat = anyFloat || t.floating()
		allBool = allBool && t.Kind == kindBool
		sameType = sameType && t.Name == types[0].Name
	}
	result, _, _ := op.resultType()
	callee := op.callee()
	switch {
	case len(types) == 0:
		return familyLiterals
	case strings.Contains(callee, "."):
		return familyMachine
	case callee == "" && allBool:
		return familyBool
	case callee == "" && anyFloat:
		return familyFloat
	case callee == "" && sameType:
		return familyInteger
	case callee == "":
		return familyIntegerMixed
	}
	if _, isType := valueTypeNamed(callee); isType {
		return familyConstructors
	}
	if _, _, _, isConversion := op.conversionParts(); isConversion {
		if anyFloat || result.floating() {
			return familyFloatConvert
		}
		return familyIntegerConvert
	}
	if parts := strings.Split(callee, "_"); len(parts) == 3 {
		if _, isType := valueTypeNamed(parts[0]); isType {
			return familyCheckedArith
		}
	}
	if !sameType {
		return familyFloatIntrinsicsMixed
	}
	return familyFloatIntrinsics
}

// sortValueOperations orders operations by family and then by name.
func sortValueOperations(ops []valueOperation) {
	slices.SortFunc(ops, func(a, b valueOperation) int {
		if a.Family != b.Family {
			return slices.Index(valueFamilies, a.Family) - slices.Index(valueFamilies, b.Family)
		}
		return strings.Compare(a.Name(), b.Name())
	})
}

func errOperandCount(op valueOperation, text string) error {
	return fmt.Errorf("%s takes %d operands, and the input %q has another number", op.Name(), len(op.Operands), text)
}

func errOperandWidth(op valueOperation, text string) error {
	return fmt.Errorf("the input %q has an operand wider than its type in %s", text, op.Name())
}

// The lanes of the value differential, in the order a line lists them.
const (
	// laneBuild is `oak build` at its defaults, and the two beside it the
	// same program at the lowest optimization level and at level 2.
	laneBuild     = "build"
	laneBuildOpt0 = "build-opt0"
	laneBuildOpt2 = "build-opt2"
	// laneNative is `oak build --native`: the operations whose bodies the
	// native backend lowers.
	laneNative = "native"
	// laneWasi is `oak build --target wasip1/wasm32`: the emitted C
	// compiled for WebAssembly against wasi-libc, run under Node.
	laneWasi = "wasip1"
	// laneConstant is `oak build` of a program in which the operation is
	// the constant initializer of a global: the compiler evaluates it.
	laneConstant = "constant"
	// laneRepl is the interpreter, through the REPL.
	laneRepl = "repl"
	// The provers: `oak prove` in its default mode, with the Go ladder
	// alone, and with the decisions made in Oak.
	laneProve     = "prove"
	laneProveGo   = "prove-go"
	laneProveSelf = "prove-self"
)

var valueLanes = []string{laneBuild, laneBuildOpt0, laneBuildOpt2, laneNative, laneWasi, laneConstant, laneRepl, laneProve, laneProveGo, laneProveSelf}

// valueProverLanes are the lanes that settle a theorem about a row, where
// the others compute the row.
var valueProverLanes = []string{laneProve, laneProveGo, laneProveSelf}

// lanesText spells what the lanes gave for a row: the lanes that gave the
// same outcome together, in the order of valueLanes, as
// "build,native=0x01 repl=0x02". A lane with nothing to say is left out.
func lanesText(op valueOperation, outcomes map[string]valueOutcome) (text string, distinct int) {
	var order []string
	groups := map[string][]string{}
	for _, lane := range valueLanes {
		outcome, ran := outcomes[lane]
		if !ran || outcome.Kind == outcomeNone {
			continue
		}
		spelled := op.text(outcome)
		if _, seen := groups[spelled]; !seen {
			order = append(order, spelled)
		}
		groups[spelled] = append(groups[spelled], lane)
	}
	parts := make([]string, len(order))
	for i, spelled := range order {
		parts[i] = strings.Join(groups[spelled], ",") + "=" + spelled
	}
	return strings.Join(parts, " "), len(order)
}

// laneOutcomes reads what lanesText writes: the outcome each lane gave, as
// text.
func laneOutcomes(text string) (map[string]string, error) {
	outcomes := map[string]string{}
	for _, group := range strings.Fields(text) {
		lanes, outcome, found := strings.Cut(group, "=")
		if !found || lanes == "" || outcome == "" {
			return nil, fmt.Errorf("%q is not lanes=outcome", group)
		}
		for _, lane := range strings.Split(lanes, ",") {
			if !slices.Contains(valueLanes, lane) {
				return nil, fmt.Errorf("%q is not a lane (%s)", lane, strings.Join(valueLanes, ", "))
			}
			if _, twice := outcomes[lane]; twice {
				return nil, fmt.Errorf("the lane %s is named twice", lane)
			}
			outcomes[lane] = outcome
		}
	}
	if len(outcomes) == 0 {
		return nil, fmt.Errorf("no lane is named")
	}
	return outcomes, nil
}

// valueLine is one line of the ledger: an input of an operation on which
// the lanes disagree.
type valueLine struct {
	Operation, Input string
	// Lanes is what each lane gave (lanesText).
	Lanes string
	// Right is the outcome the specification gives, Where the section that
	// says so, Owner who the line goes to, and Finding the block of the
	// findings file that the three come from. A line no finding claims has
	// "?" in each.
	Right, Where, Owner, Finding string
}

func (l valueLine) key() string { return l.Operation + "\t" + l.Input }

// unjudged fills the four fields of a line no finding claims.
const unjudged = "?"

// valueLedger is the ledger file.
type valueLedger struct {
	// Host and Seed are the host and the seed the lines were recorded
	// with.
	Host  string
	Seed  uint64
	Lines []valueLine
}

func (l valueLedger) line(operation, input string) (valueLine, bool) {
	for _, line := range l.Lines {
		if line.Operation == operation && line.Input == input {
			return line, true
		}
	}
	return valueLine{}, false
}

const valueLedgerHeader = `# The value differential: the inputs on which the lanes disagree (README.md).
# Written by OAK_REGRESSIONS_VALUES=update and never edited by hand. What the
# specification says is right comes from findings.txt, which is.
`

// formatValueLedger renders the ledger, its lines in the order of the
// operations and then of the inputs.
func formatValueLedger(ledger valueLedger) []byte {
	lines := slices.Clone(ledger.Lines)
	slices.SortFunc(lines, func(a, b valueLine) int { return strings.Compare(a.key(), b.key()) })
	var text strings.Builder
	text.WriteString(valueLedgerHeader)
	fmt.Fprintf(&text, "# host: %s\n# seed: %d\n", ledger.Host, ledger.Seed)
	text.WriteString("# operation\tinput\tlanes\tright\twhere\towner\tfinding\n")
	for _, line := range lines {
		fmt.Fprintf(&text, "%s\t%s\t%s\t%s\t%s\t%s\t%s\n", line.Operation, line.Input, line.Lanes, line.Right, line.Where, line.Owner, line.Finding)
	}
	return []byte(text.String())
}

// parseValueLedger reads the ledger file.
func parseValueLedger(text []byte) (valueLedger, error) {
	ledger := valueLedger{Seed: DefaultValueSeed}
	seen := map[string]int{}
	for number, line := range strings.Split(strings.TrimRight(string(text), "\n"), "\n") {
		number++
		switch {
		case strings.HasPrefix(line, "# host: "):
			ledger.Host = strings.TrimPrefix(line, "# host: ")
			continue
		case strings.HasPrefix(line, "# seed: "):
			seed, err := strconv.ParseUint(strings.TrimPrefix(line, "# seed: "), 10, 64)
			if err != nil {
				return valueLedger{}, fmt.Errorf("%s:%d: the seed is not a number", ValueLedgerFile, number)
			}
			ledger.Seed = seed
			continue
		case line == "" || strings.HasPrefix(line, "#"):
			continue
		}
		fields := strings.Split(line, "\t")
		if len(fields) != 7 {
			return valueLedger{}, fmt.Errorf("%s:%d: want operation, input, lanes, right, where, owner and finding, separated by tabs", ValueLedgerFile, number)
		}
		entry := valueLine{fields[0], fields[1], fields[2], fields[3], fields[4], fields[5], fields[6]}
		if _, err := laneOutcomes(entry.Lanes); err != nil {
			return valueLedger{}, fmt.Errorf("%s:%d: %v", ValueLedgerFile, number, err)
		}
		if first, twice := seen[entry.key()]; twice {
			return valueLedger{}, fmt.Errorf("%s:%d: the same input of %s as line %d", ValueLedgerFile, number, entry.Operation, first)
		}
		seen[entry.key()] = number
		ledger.Lines = append(ledger.Lines, entry)
	}
	return ledger, nil
}

// valueFinding is one block of the findings file: what the specification
// says about some lines of the ledger. It is written by hand, as the open
// claims file is and no other part of the suite's records.
type valueFinding struct {
	// Name labels the finding in the ledger's lines.
	Name string
	// Operations are the names of the operations it is about.
	Operations []string
	// Wrong are the lanes it says are wrong. A line belongs to the finding
	// when the lanes that differ from the right outcome are among them.
	Wrong []string
	// Right says which outcome is right: the name of a lane whose outcome
	// it is on every line, "trap", or "undecided" where the specification
	// does not say, followed by what will decide it ("undecided: Q55", a
	// decision of the road map).
	Right string
	// Where is the section of the specification that says so, or the
	// sections that leave it open.
	Where string
	// Owner is who the finding goes to, and Text the account of it.
	Owner, Text string
	// Theorems are closed claims that show the finding where no line of
	// the ledger does: the specification leaves each open, every lane that
	// computes gives one result for it today, and the provers among Wrong
	// settle it all the same. TestValues holds them (openClaims). When the
	// finding is repaired they go to the open claims file.
	Theorems []string
}

// rightUndecided starts the Right of a finding the specification does not
// settle: no lane is wrong until the decision is made.
const rightUndecided = "undecided"

// undecided reports a finding that waits for a decision.
func (f valueFinding) undecided() bool {
	return f.Right == rightUndecided || strings.HasPrefix(f.Right, rightUndecided+": ")
}

// parseValueFindings reads the findings file: blocks separated by blank
// lines, each `key: value` lines and then text.
func parseValueFindings(text []byte) ([]valueFinding, error) {
	var findings []valueFinding
	var current *valueFinding
	flush := func() error {
		if current == nil {
			return nil
		}
		f := *current
		current = nil
		switch {
		case len(f.Operations) == 0:
			return fmt.Errorf("%s: the finding %s names no operation", ValueFindingsFile, f.Name)
		case f.Right == "" || f.Where == "" || f.Owner == "" || strings.TrimSpace(f.Text) == "":
			return fmt.Errorf("%s: the finding %s needs right, where, owner and a sentence that says what is wrong", ValueFindingsFile, f.Name)
		case !f.undecided() && f.Right != "trap" && !slices.Contains(valueLanes, f.Right):
			return fmt.Errorf("%s: the finding %s has right: %s, which is not a lane, trap or %s", ValueFindingsFile, f.Name, f.Right, rightUndecided)
		}
		for _, lane := range f.Wrong {
			if !slices.Contains(valueLanes, lane) {
				return fmt.Errorf("%s: the finding %s names the lane %s, which is not one", ValueFindingsFile, f.Name, lane)
			}
		}
		if len(f.Theorems) != 0 && !slices.ContainsFunc(f.Wrong, func(lane string) bool { return slices.Contains(valueProverLanes, lane) }) {
			return fmt.Errorf("%s: the finding %s has a theorem and calls no prover wrong (%s): a theorem is what a prover settles and should leave open", ValueFindingsFile, f.Name, strings.Join(valueProverLanes, ", "))
		}
		for _, other := range findings {
			if other.Name == f.Name {
				return fmt.Errorf("%s: two findings are named %s", ValueFindingsFile, f.Name)
			}
		}
		f.Text = strings.TrimSpace(f.Text)
		findings = append(findings, f)
		return nil
	}
	for number, line := range strings.Split(string(text), "\n") {
		number++
		if strings.HasPrefix(line, "#") {
			continue
		}
		if strings.TrimSpace(line) == "" {
			if err := flush(); err != nil {
				return nil, err
			}
			continue
		}
		key, value, isField := strings.Cut(line, ": ")
		if current == nil {
			if !isField || key != "finding" || strings.TrimSpace(value) == "" {
				return nil, fmt.Errorf("%s:%d: a block starts with `finding: <name>`", ValueFindingsFile, number)
			}
			current = &valueFinding{Name: strings.TrimSpace(value)}
			continue
		}
		value = strings.TrimSpace(value)
		switch {
		case isField && key == "operation":
			current.Operations = append(current.Operations, value)
		case isField && key == "wrong":
			current.Wrong = strings.Fields(value)
		case isField && key == "right":
			current.Right = value
		case isField && key == "where":
			current.Where = value
		case isField && key == "owner":
			current.Owner = value
		case isField && key == "theorem":
			current.Theorems = append(current.Theorems, value)
		default:
			current.Text += line + "\n"
		}
	}
	if err := flush(); err != nil {
		return nil, err
	}
	return findings, nil
}

// parseValueOpenClaims reads the open claims file: a claim on each line
// that is not blank and not a comment.
func parseValueOpenClaims(text []byte) ([]string, error) {
	var claims []string
	for number, line := range strings.Split(string(text), "\n") {
		line = strings.TrimSpace(line)
		if line == "" || strings.HasPrefix(line, "#") {
			continue
		}
		if slices.Contains(claims, line) {
			return nil, fmt.Errorf("%s:%d: the claim is listed twice: %s", ValueOpenClaimsFile, number+1, line)
		}
		claims = append(claims, line)
	}
	return claims, nil
}

// judgeValueLine fills the fields of a line that say what is right and who
// the line goes to, from the first finding that claims the line: one that
// names its operation and whose wrong lanes hold every lane that differs
// from the right outcome. A line no finding claims is left unjudged.
func judgeValueLine(line valueLine, findings []valueFinding) valueLine {
	line.Right, line.Where, line.Owner, line.Finding = unjudged, unjudged, unjudged, unjudged
	outcomes, err := laneOutcomes(line.Lanes)
	if err != nil {
		return line
	}
	for _, finding := range findings {
		if !slices.Contains(finding.Operations, line.Operation) {
			continue
		}
		right := finding.Right
		if lane := finding.Right; slices.Contains(valueLanes, lane) {
			outcome, gave := outcomes[lane]
			if !gave {
				continue
			}
			right = outcome
		}
		claimed := true
		if !finding.undecided() && len(finding.Wrong) != 0 {
			for lane, outcome := range outcomes {
				if outcome != right && !slices.Contains(finding.Wrong, lane) {
					claimed = false
				}
			}
		}
		if claimed {
			line.Right, line.Where, line.Owner, line.Finding = right, finding.Where, finding.Owner, finding.Name
			return line
		}
	}
	return line
}

// valueCoverage records what a lane does not give: for a lane and an
// operation, how many of the operation's rows the lane has nothing to say
// about, and why. An operation every row of which has an outcome on a lane
// has no entry there.
type valueCoverage map[string]map[string]string

// The reasons a lane has nothing to say about a row.
const (
	// coverageLeftToC: the native backend left the operation's body to
	// the C backend, so the lane would repeat the build lane.
	coverageLeftToC = "left-to-c"
	// coverageNotConstant: the compiler does not take the operation in a
	// constant initializer.
	coverageNotConstant = "not-constant"
	// coverageOpen: the prover left the theorem open.
	coverageOpen = "open"
	// coverageRefused: the native backend refused the operation's body:
	// its own check of the lowered code against the Oak body failed.
	coverageRefused = "refused"
	// coverageRefusedByCC: the compiler accepted the operation and the C
	// compiler refused what was emitted for it.
	coverageRefusedByCC = "refused-by-cc"
)

const valueCoverageHeader = `# The value differential: what each lane does not run or does not decide
# (README.md). For a lane and an operation, the reason and how many of the
# operation's rows it holds for. Written by OAK_REGRESSIONS_VALUES=update and
# never edited by hand.
# lane	operation	reason rows/of
`

func formatValueCoverage(coverage valueCoverage) []byte {
	var text strings.Builder
	text.WriteString(valueCoverageHeader)
	for _, lane := range valueLanes {
		operations := make([]string, 0, len(coverage[lane]))
		for operation := range coverage[lane] {
			operations = append(operations, operation)
		}
		slices.Sort(operations)
		for _, operation := range operations {
			fmt.Fprintf(&text, "%s\t%s\t%s\n", lane, operation, coverage[lane][operation])
		}
	}
	return []byte(text.String())
}

func parseValueCoverage(text []byte) (valueCoverage, error) {
	coverage := valueCoverage{}
	for number, line := range strings.Split(strings.TrimRight(string(text), "\n"), "\n") {
		number++
		if line == "" || strings.HasPrefix(line, "#") {
			continue
		}
		fields := strings.Split(line, "\t")
		if len(fields) != 3 || !slices.Contains(valueLanes, fields[0]) {
			return nil, fmt.Errorf("%s:%d: want a lane, an operation and what the lane does with it, separated by tabs", ValueCoverageFile, number)
		}
		if coverage[fields[0]] == nil {
			coverage[fields[0]] = map[string]string{}
		}
		if _, twice := coverage[fields[0]][fields[1]]; twice {
			return nil, fmt.Errorf("%s:%d: %s is listed twice for the lane %s", ValueCoverageFile, number, fields[1], fields[0])
		}
		coverage[fields[0]][fields[1]] = fields[2]
	}
	return coverage, nil
}

const valueOperationsHeader = `# The value differential: the builtin operations on scalars that the type
# checker accepts, as the suite asked it (README.md). Written by
# OAK_REGRESSIONS_VALUES=update go test ./regressions -run TestValueOperations
# and held to the checker by that test.
# family	operation	result
`

// formatValueOperations renders the recorded table.
func formatValueOperations(ops []valueOperation) []byte {
	var text strings.Builder
	text.WriteString(valueOperationsHeader)
	for _, op := range ops {
		fmt.Fprintf(&text, "%s\t%s\t%s\n", op.Family, op.Name(), op.Result)
	}
	return []byte(text.String())
}
