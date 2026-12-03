package regressions

import (
	"bytes"
	"errors"
	"fmt"
	"os"
	"regexp"
	"slices"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/target"
	"github.com/SCKelemen/oak/typechecker"
)

// The tests of the value differential that need no compiler executable:
// the recorded table of operations against the type checker, the classes
// and the rows they make, the texts the lanes are given, and the recorded
// files. TestValues (values_run_test.go) runs the lanes.

// TestValueOperations holds the recorded table of operations to the type
// checker, both ways. An operation the checker accepts and the table lacks
// is a builtin that was added, or a type it now takes: the suite makes its
// rows by its operand types, and has not been run on it. An operation the
// table has and the checker no longer accepts was removed. With
// OAK_REGRESSIONS_VALUES=update the table is written again.
func TestValueOperations(t *testing.T) {
	ops, outside := valueOperationsOfTheChecker(t)
	seen := map[string]bool{}
	for _, op := range ops {
		if seen[op.Name()] {
			t.Errorf("the checker's table has %s twice", op.Name())
		}
		seen[op.Name()] = true
		if !slices.Contains(valueFamilies, op.Family) {
			t.Errorf("%s is in no family", op.Name())
		}
	}
	// What the checker accepts on scalars and the suite does not run: a
	// result that is not a scalar of the suite, each kind with its reason.
	for _, op := range outside {
		if valueResultLeft(op.Result) == "" {
			t.Errorf("the checker accepts %s, which yields a %s, and the suite neither reads such a result nor says why not: add the type to valueTypes, or the reason to valueTypesLeft or valueResultLeft", op.Name(), op.Result)
		}
	}

	want := formatValueOperations(ops)
	if os.Getenv(envValues) == "update" {
		if old, err := os.ReadFile(ValueOperationsFile); err == nil && bytes.Equal(old, want) {
			t.Logf("%s is up to date: %d operations", ValueOperationsFile, len(ops))
			return
		}
		if err := os.WriteFile(ValueOperationsFile, want, 0o644); err != nil {
			t.Fatal(err)
		}
		t.Logf("wrote %s: %d operations", ValueOperationsFile, len(ops))
		return
	}
	got, err := os.ReadFile(ValueOperationsFile)
	if err != nil {
		t.Fatal(err)
	}
	if bytes.Equal(got, want) {
		counts := map[string]int{}
		for _, op := range ops {
			counts[op.Family]++
		}
		var parts []string
		for _, family := range valueFamilies {
			parts = append(parts, fmt.Sprintf("%s %d", family, counts[family]))
		}
		t.Logf("%d operations: %s; %d more are accepted and left out by their result type", len(ops), strings.Join(parts, ", "), len(outside))
		t.Logf("argument types: %d callees of two or three operands at every combination of the scalar types are %d combinations, %d of them not asked by the calls of one type; the checker accepts %d with a scalar result, %d of which those calls had found and %d of which give every argument one type",
			argumentTypes.templates, argumentTypes.tried, argumentTypes.asked, argumentTypes.accepted, argumentTypes.already, argumentTypes.oneType)
		return
	}
	recorded := map[string]bool{}
	for _, line := range strings.Split(string(got), "\n") {
		if line != "" && !strings.HasPrefix(line, "#") {
			recorded[line] = true
		}
	}
	var added, removed []string
	for _, line := range strings.Split(string(want), "\n") {
		if line == "" || strings.HasPrefix(line, "#") {
			continue
		}
		if !recorded[line] {
			added = append(added, line)
		}
		delete(recorded, line)
	}
	for line := range recorded {
		removed = append(removed, line)
	}
	slices.Sort(removed)
	t.Errorf("the type checker's builtin operations on scalars are not those of %s.\nAccepted by the checker and not recorded (%d):\n  %s\nRecorded and no longer accepted (%d):\n  %s\nThe value differential makes the rows of an operation from its operand types, so a new operation is covered once it is run: run the suite on it, record what the lanes do, and say in the pull request what was added:\n  %s=update go test ./regressions -run 'TestValueOperations|TestValues' -count=1 -timeout 90m",
		ValueOperationsFile, len(added), strings.Join(added, "\n  "), len(removed), strings.Join(removed, "\n  "), envValues)
}

// valueResultLeft says why the suite does not read a result of the type,
// or "" when it has no reason.
func valueResultLeft(result string) string {
	if reason, left := valueTypesLeft[result]; left {
		return reason
	}
	switch {
	case strings.HasPrefix(result, "c."):
		return "a type of the C boundary (docs/spec/92-ffi.md section 2.2): a family that is left"
	case strings.HasPrefix(result, "simd."):
		return "a vector or an extent, not a scalar (docs/spec/93-simd.md)"
	}
	return ""
}

// TestValueTypesAreTheCheckers holds the suite's scalar types to the type
// checker: every type name the checker's sources spell is one of the
// suite's or is left out with a reason, and the widths, the floating-point
// formats and the carriers are the checker's.
func TestValueTypesAreTheCheckers(t *testing.T) {
	names, _ := checkerSpellings(t)
	known := 0
	for _, name := range names {
		if !typechecker.ConstructorTypeName(name) && typechecker.PrimitiveBits(name) == 0 {
			continue
		}
		known++
		vt, covered := valueTypeNamed(name)
		_, left := valueTypesLeft[name]
		switch {
		case covered && left:
			t.Errorf("%s is both a type of the suite and left out", name)
		case !covered && !left:
			t.Errorf("the checker knows the scalar type %s, and the suite neither covers it nor says why not: add it to valueTypes, with its classes, or to valueTypesLeft", name)
		case covered:
			if bits := typechecker.PrimitiveBits(name); bits != vt.Bits {
				t.Errorf("%s has %d bits for the checker and %d here", name, bits, vt.Bits)
			}
			if typechecker.IsFloatName(name) != (vt.Kind == kindFloat) || typechecker.IsStorageFloatName(name) != (vt.Kind == kindStorage) {
				t.Errorf("%s is not the kind of type here that it is for the checker", name)
			}
			if carrier := typechecker.StorageCarrier(name); vt.Kind == kindStorage && carrier != vt.carrier() {
				t.Errorf("the storage format %s is carried by %s for the checker and by %s here", name, carrier, vt.carrier())
			}
		}
	}
	for _, vt := range valueTypes {
		if vt.Kind != kindBool && !slices.Contains(names, vt.Name) {
			t.Errorf("the suite has the type %s, which the checker's sources do not spell", vt.Name)
		}
		if vt.floating() && 1+vt.Exponent+vt.Fraction != vt.Bits {
			t.Errorf("%s: a sign, %d exponent bits and %d fraction bits are not %d bits", vt.Name, vt.Exponent, vt.Fraction, vt.Bits)
		}
	}
	if known < len(valueTypes)-1 {
		t.Errorf("the checker's sources spell %d scalar types; the suite has more, so the search has stopped finding them", known)
	}
}

// TestValueClasses holds the classes to what they are for: each has its
// sentence, each operand of each operation is given values, every pattern
// fits its type, and the rows of an operation are the same every time they
// are made.
func TestValueClasses(t *testing.T) {
	names := map[string]bool{}
	for _, class := range valueClasses {
		if names[class.Name] {
			t.Errorf("two classes are named %s", class.Name)
		}
		names[class.Name] = true
		if !strings.HasSuffix(class.Sentence, ".") || len(class.Sentence) < 12 {
			t.Errorf("the class %s has no sentence that says what it holds", class.Name)
		}
	}
	ops, _ := valueOperationsOfTheChecker(t)
	used := map[string]bool{}
	total := 0
	for _, op := range ops {
		for at, vt := range op.operandTypes() {
			found := false
			for _, class := range valueClasses {
				values := class.values(op, at)
				if len(values) != 0 {
					found = true
					used[class.Name] = true
				}
				for _, value := range values {
					if value != value.mask(vt.Bits) {
						t.Errorf("%s: the class %s gives operand %d the pattern %s, which is wider than %s", op.Name(), class.Name, at, value.hex(128), vt.Name)
					}
				}
			}
			if !found {
				t.Errorf("%s: no class has a value for operand %d, a %s", op.Name(), at, vt.Name)
			}
		}
		rows := valueRows(op, DefaultValueSeed)
		again := valueRows(op, DefaultValueSeed)
		if len(rows) == 0 || len(rows) != len(again) {
			t.Errorf("%s has %d rows, and %d when they are made again", op.Name(), len(rows), len(again))
			continue
		}
		seen := map[string]bool{}
		for i, row := range rows {
			key := row.key(op)
			if key != again[i].key(op) {
				t.Errorf("%s: row %d is %s, and %s when the rows are made again", op.Name(), i, key, again[i].key(op))
				break
			}
			if seen[key] {
				t.Errorf("%s has the row %s twice", op.Name(), key)
			}
			seen[key] = true
			for at, vt := range op.operandTypes() {
				if row.Operands[at] != row.Operands[at].mask(vt.Bits) {
					t.Errorf("%s: the row %s has an operand wider than %s", op.Name(), key, vt.Name)
				}
			}
			if parsed, err := parseValueInput(op, key); err != nil || parsed.key(op) != key {
				t.Errorf("%s: the input %s does not read back: %v", op.Name(), key, err)
			}
		}
		total += len(rows)
	}
	for _, class := range valueClasses {
		if !used[class.Name] {
			t.Errorf("the class %s gives no operand of any operation a value", class.Name)
		}
	}
	other := 0
	for _, op := range ops {
		rows := valueRows(op, DefaultValueSeed)
		for i, row := range valueRows(op, DefaultValueSeed+1) {
			if i >= len(rows) || row.key(op) != rows[i].key(op) {
				other++
				break
			}
		}
	}
	if other < len(ops)/2 {
		t.Errorf("another seed changes the rows of %d of %d operations: the random rows do not follow the seed", other, len(ops))
	}
	t.Logf("%d operations, %d rows with the seed %d", len(ops), total, DefaultValueSeed)

	// The suite's page lists the classes with their sentences.
	page, err := os.ReadFile(ValuesDir + "/README.md")
	if err != nil {
		t.Fatal(err)
	}
	listed := map[string]string{}
	for _, match := range regexp.MustCompile("(?m)^\\| `([a-z0-9-]+)` \\| ([^|\n]+) \\|$").FindAllStringSubmatch(string(page), -1) {
		listed[match[1]] = strings.TrimSpace(match[2])
	}
	for _, class := range valueClasses {
		if listed[class.Name] != class.Sentence {
			t.Errorf("%s/README.md lists the class %s as %q, and its sentence is %q", ValuesDir, class.Name, listed[class.Name], class.Sentence)
		}
	}
	for _, class := range valueLiterals {
		if listed[class.Name] != class.Sentence {
			t.Errorf("%s/README.md lists the class of literals %s as %q, and its sentence is %q", ValuesDir, class.Name, listed[class.Name], class.Sentence)
		}
		if len(class.Literals) == 0 || len(class.Types) == 0 {
			t.Errorf("the class of literals %s is empty", class.Name)
		}
	}
}

// TestValueTies holds the class the suite exists for to an independent
// count. An integer that lies just beside a tie of binary32, and is too
// long for binary64 to hold, is where a conversion that rounds through f64
// goes wrong: of the u64 inputs just above the first tie of a binade there
// are ten such (the binades from 2^54), and of the i64 inputs nine, and
// the class holds all nineteen.
func TestValueTies(t *testing.T) {
	ops, _ := valueOperationsOfTheChecker(t)
	for _, c := range []struct {
		operation string
		binades   []int
	}{
		{"f32_round_u64(u64)", []int{54, 55, 56, 57, 58, 59, 60, 61, 62, 63}},
		{"f32_round_i64(i64)", []int{54, 55, 56, 57, 58, 59, 60, 61, 62}},
	} {
		index := slices.IndexFunc(ops, func(op valueOperation) bool { return op.Name() == c.operation })
		if index < 0 {
			t.Errorf("the checker has no %s", c.operation)
			continue
		}
		rows := map[string]bool{}
		for _, row := range valueRows(ops[index], DefaultValueSeed) {
			rows[row.key(ops[index])] = true
		}
		for _, k := range c.binades {
			// 2^k + 2^(k-24) is the tie between 2^k and the next value of
			// binary32; one more is nearer the next value.
			input := word{Lo: 1<<k + 1<<(k-24) + 1}.hex(64)
			if !rows[input] {
				t.Errorf("%s has no row at %s, the integer just above the first tie of the binade from 2^%d", c.operation, input, k)
			}
		}
	}
}

// TestValueProgramsCheck gives the type checker the texts the lanes are
// given, for one operation of each shape: each operand type and each
// result type the table has. The texts are generated, and a text the
// checker refuses would cost a run of the lanes to find.
func TestValueProgramsCheck(t *testing.T) {
	ops, _ := valueOperationsOfTheChecker(t)
	shapes := map[string]bool{}
	part := valuePart{Family: "shapes"}
	for _, op := range ops {
		shape := strings.Join(op.Operands, ",") + "->" + op.Result
		if shapes[shape] {
			continue
		}
		shapes[shape] = true
		rows := valueRows(op, DefaultValueSeed)
		part.Ops = append(part.Ops, op)
		part.Rows = append(part.Rows, rows[:min(len(rows), 3)])
	}
	every := make([]int, part.count())
	for i := range every {
		every[i] = i
	}
	constants, _ := part.constantProgram(every)
	claims := 0
	theorems, stated := part.theoremFile(every, func(row int) []valueOutcome {
		k, _ := part.at(row)
		outcomes := []valueOutcome{{Kind: outcomeValue}}
		if vt, checked, _ := part.Ops[k].resultType(); !checked && vt.floating() && vt.Bits > 8 && row%2 == 0 {
			// Some NaN, a NaN with its sign, and one pattern of it.
			outcomes = []valueOutcome{{Kind: outcomeNaN}, {Kind: outcomeNaN, Words: [2]uint64{2}}, {Kind: outcomePattern, Words: [2]uint64{1}}}
		}
		claims += len(outcomes)
		return outcomes
	})
	if len(stated) != 2*claims {
		t.Errorf("%d claims are stated by %d theorems", claims, len(stated))
	}
	session, declarations, expressions := part.sessionInput(every)
	if lines := strings.Count(session, "\n"); lines != declarations+len(expressions) {
		t.Errorf("the session has %d lines for %d declarations and %d expressions", lines, declarations, len(expressions))
	}
	// The session's expressions are checked as the bodies of functions.
	var bodies strings.Builder
	for i, line := range strings.Split(strings.TrimRight(session, "\n"), "\n") {
		if i < declarations {
			bodies.WriteString(line + "\n")
		} else {
			fmt.Fprintf(&bodies, "s%d: (): u64 = %s\n", i, line)
		}
	}
	sources := map[string]string{
		"the program of run-time operands":      part.runtimeProgram(nil, false),
		"the program of operations kept apart":  part.runtimeProgram(nil, true),
		"the program of constant initializers":  constants,
		"the theorems":                          theorems,
		"the expressions the REPL is given":     bodies.String(),
		"the program without its first operand": part.runtimeProgram(map[int]bool{0: true}, false),
	}
	text, err := os.ReadFile(ValueFindingsFile)
	if err != nil {
		t.Fatal(err)
	}
	findings, err := parseValueFindings(text)
	if err != nil {
		t.Fatal(err)
	}
	for _, finding := range findings {
		if len(finding.Theorems) != 0 {
			sources["the theorems of the finding "+finding.Name] = claimsTheoremFile(finding.Theorems)
		}
	}
	if text, err = os.ReadFile(ValueOpenClaimsFile); err != nil {
		t.Fatal(err)
	}
	open, err := parseValueOpenClaims(text)
	if err != nil {
		t.Fatal(err)
	}
	if len(open) != 0 {
		sources["the open claims"] = claimsTheoremFile(open)
	}
	for name, source := range sources {
		// Through the module loader, as the command does it: a program
		// that imports a package of the standard library needs it.
		_, err := compiler.New().WithSessionSources(t.TempDir(), map[string]string{"main.oak": source}).WithTarget(target.Host()).Check().Get()
		var refusal *compiler.DiagnosticError
		switch {
		case errors.As(err, &refusal):
			shown := refusal.Diagnostics[:min(len(refusal.Diagnostics), 8)]
			var lines []string
			for _, d := range shown {
				lines = append(lines, d.PlainText())
			}
			t.Errorf("the checker refuses %s (%s, %d diagnostics):\n  %s", name, refusal.Phase, len(refusal.Diagnostics), strings.Join(lines, "\n  "))
		case err != nil:
			t.Errorf("%s: %v", name, err)
		}
	}
	t.Logf("%d shapes of operation, %d rows", len(part.Ops), part.count())
}

// TestValuePrograms holds the programs a reader without a compiler
// executable is given (ValuePrograms; the census of instruction forms,
// asm/census, lowers them) to the suite: the recorded table of operations
// reads back as the type checker's operations, and each program is the
// text the native lane of TestValues is given for its part, with the
// operations and the rows of that part.
func TestValuePrograms(t *testing.T) {
	ops, _ := valueOperationsOfTheChecker(t)
	text, err := os.ReadFile(ValueOperationsFile)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(text, formatValueOperations(ops)) {
		t.Fatalf("%s is not the type checker's table (TestValueOperations says what differs and how to record it), so the programs made from it are not the suite's", ValueOperationsFile)
	}
	read, err := parseValueOperations(ValueOperationsFile, text)
	if err != nil {
		t.Fatal(err)
	}
	if len(read) != len(ops) {
		t.Fatalf("%s reads back as %d operations, and the checker has %d", ValueOperationsFile, len(read), len(ops))
	}
	for i, op := range ops {
		if got := read[i]; got.Family != op.Family || got.Template != op.Template || !slices.Equal(got.Operands, op.Operands) || got.Result != op.Result {
			t.Errorf("%s reads back as the template %q over %q in %s yielding %s, and the checker's operation is %q over %q in %s yielding %s", op.Name(), got.Template, got.Operands, got.Family, got.Result, op.Template, op.Operands, op.Family, op.Result)
		}
	}
	for _, bad := range []string{
		"float-intrinsics\tmin(f32, f32)\n",                 // two fields
		"float-intrinsics\tmin(f32, f33)\tf32\n",            // not a type
		"float-intrinsics\tmin(f32,f32)\tf32\n",             // not as a name is spelled
		"integer-operators\tu8 + u8 + u8\tu8\n",             // not one operator
		"integer-operators\tu8 plus u8\tu8\n",               // not an operator
		"integer-operators\tu8 + u16\tu16\n",                // another family
		"integer-operators\tu8 + u8\tsimd.U8x16\n",          // not a scalar
		"bool\t!Bool\tBool\nbool\t!Bool\tBool\n",            // twice
		"float-intrinsics\tf32(1.5)\tf32\n",                 // a literal is of the literals
		"integer-operators\t-\tu8\n",                        // no operand
		"integer-operators\tu8\tu8\n",                       // no operator
		"machine-intrinsics\tarm64.rev32(u32) + u32\tu32\n", // a call and more
	} {
		if _, err := parseValueOperations("table", []byte(bad)); err == nil {
			t.Errorf("this table is accepted:\n%s", bad)
		}
	}

	ledgerText, err := os.ReadFile(ValueLedgerFile)
	if err != nil {
		t.Fatal(err)
	}
	ledger, err := parseValueLedger(ledgerText)
	if err != nil {
		t.Fatal(err)
	}
	coverageText, err := os.ReadFile(ValueCoverageFile)
	if err != nil {
		t.Fatal(err)
	}
	coverage, err := parseValueCoverage(coverageText)
	if err != nil {
		t.Fatal(err)
	}
	// The parts as TestValues makes them, with the recorded seed.
	parts := valueParts(ops, func(op valueOperation) []valueRow {
		rows, err := recordedValueRows(op, DefaultValueSeed, ledger)
		if err != nil {
			t.Fatal(err)
		}
		return rows
	})
	programs, err := ValuePrograms(ValuesDir)
	if err != nil {
		t.Fatal(err)
	}
	if len(programs) != len(parts) {
		t.Fatalf("ValuePrograms gives %d programs, and the suite has %d parts", len(programs), len(parts))
	}
	operations, rows, native := 0, 0, map[string]int{}
	for i, part := range parts {
		program := programs[i]
		if program.Name != part.Name() || program.Family != part.Family {
			t.Errorf("program %d is %s of the family %s, and the part is %s of %s", i, program.Name, program.Family, part.Name(), part.Family)
			continue
		}
		if program.Source != part.runtimeProgram(nil, true) {
			t.Errorf("%s: the program is not the text the native lane is given for the part", program.Name)
		}
		if len(program.Operations) != len(part.Ops) {
			t.Errorf("%s: the program has %d operations, and the part %d", program.Name, len(program.Operations), len(part.Ops))
			continue
		}
		for k, op := range part.Ops {
			operation := program.Operations[k]
			if operation.Name != op.Name() || operation.Rows != len(part.Rows[k]) || operation.Kernel != fmt.Sprintf("%s%d", ValueKernelPrefix, k) {
				t.Errorf("%s: operation %d is %s in %s with %d rows, and the part's is %s with %d", program.Name, k, operation.Name, operation.Kernel, operation.Rows, op.Name(), len(part.Rows[k]))
			}
			// The kernel is a function of the program, and it holds the
			// operation alone.
			if declared := fmt.Sprintf("\n%s: (", operation.Kernel); strings.Count(program.Source, declared) != 1 || !strings.Contains(program.Source, " effects { } = "+op.apply(probeOperands[:len(op.Operands)])+"\n") {
				t.Errorf("%s: the program does not declare %s once as %s alone", program.Name, operation.Kernel, op.Name())
			}
			entry, recorded := coverage[laneNative][op.Name()]
			switch reason, _, _ := strings.Cut(entry, " "); {
			case !recorded && operation.Native != "":
				t.Errorf("%s: %s has no entry for the native lane, and the program says %q", ValueCoverageFile, op.Name(), operation.Native)
			case recorded && (operation.Native != reason || !slices.Contains([]string{ValueNativeLeftToC, ValueNativeRefused, ValueNativeRefusedByCC}, reason)):
				t.Errorf("%s: the native lane's entry for %s is %q, and the program says %q", ValueCoverageFile, op.Name(), entry, operation.Native)
			}
			native[operation.Native]++
			operations++
			rows += operation.Rows
		}
	}
	t.Logf("%d programs of %d operations and %d rows; the native lane of the differential runs %d of the operations, leaves %d to the C backend, refuses %d and has %d left out for the C compiler",
		len(programs), operations, rows, native[""], native[ValueNativeLeftToC], native[ValueNativeRefused], native[ValueNativeRefusedByCC])
}

// TestValueOutcomeText holds the spelling of an outcome and the rule for
// a NaN.
func TestValueOutcomeText(t *testing.T) {
	add := valueOperation{Template: "{0} + {1}", Operands: []string{"f32", "f32"}, Result: "f32"}
	negate := valueOperation{Template: "-{0}", Operands: []string{"f32"}, Result: "f32"}
	bits := valueOperation{Template: "f32_bits_u32({0})", Operands: []string{"u32"}, Result: "f32"}
	narrow := valueOperation{Template: "f8e4m3_round_f32({0})", Operands: []string{"f32"}, Result: "f8e4m3"}
	checked := valueOperation{Template: "u8_checked_add({0}, {1})", Operands: []string{"u8", "u8"}, Result: "Result[u8, Overflow]"}
	wide := valueOperation{Template: "{0} * {1}", Operands: []string{"u128", "u128"}, Result: "u128"}
	less := valueOperation{Template: "{0} < {1}", Operands: []string{"i8", "i8"}, Result: "Bool"}
	// An f32 beside an f64 widens, and a widening is an operation.
	sign := valueOperation{Template: "copysign({0}, {1})", Operands: []string{"f64", "f64"}, Result: "f64"}
	widened := valueOperation{Template: "copysign({0}, {1})", Operands: []string{"f32", "f64"}, Result: "f64"}
	signOfWidened := valueOperation{Template: "copysign({0}, {1})", Operands: []string{"f64", "f32"}, Result: "f64"}
	order := valueOperation{Template: "total_order({0}, {1})", Operands: []string{"f32", "f64"}, Result: "Bool"}
	row := func(operands ...uint64) valueRow {
		var row valueRow
		for _, operand := range operands {
			row.Operands = append(row.Operands, word{Lo: operand})
		}
		return row
	}
	const one, quiet32, negativeQuiet32, quiet64 = 0x3ff0000000000000, 0x7fc00000, 0xffc00000, 0x7ff8000000000000
	for _, c := range []struct {
		op    valueOperation
		row   valueRow
		words [2]uint64
		want  string
	}{
		{add, valueRow{}, [2]uint64{0x7fc00000, 0}, "NaN"},
		{add, valueRow{}, [2]uint64{0xffa00001, 0}, "NaN"},
		{add, valueRow{}, [2]uint64{0x7f800000, 0}, "0x7f800000"},
		{negate, valueRow{}, [2]uint64{0xffa00001, 0}, "0xffa00001"},
		{bits, valueRow{}, [2]uint64{0x7fa00001, 0}, "0x7fa00001"},
		{narrow, valueRow{}, [2]uint64{0x7f, 0}, "0x7f"},
		{checked, valueRow{}, [2]uint64{0x2c, 0}, "Ok(0x2c)"},
		{checked, valueRow{}, [2]uint64{0, 1}, "Err"},
		{wide, valueRow{}, [2]uint64{5, 1}, "0x00000000000000010000000000000005"},
		{less, valueRow{}, [2]uint64{1, 0}, "true"},
		{less, valueRow{}, [2]uint64{0, 0}, "false"},
		// A copy keeps the pattern of a NaN.
		{sign, row(0x7ff4000020000000, one), [2]uint64{0x7ff4000020000000, 0}, "0x7ff4000020000000"},
		// A widened NaN is some NaN, with the sign copysign sets; a
		// widened number is exact.
		{widened, row(0x7fa00001, 0), [2]uint64{0x7ffc000020000000, 0}, "+NaN"},
		{widened, row(0x7fa00001, 0), [2]uint64{0x7ff4000020000000, 0}, "+NaN"},
		{widened, row(0x7fa00001, 0x8000000000000000), [2]uint64{0xfffc000020000000, 0}, "-NaN"},
		{widened, row(0x3f800000, 0x8000000000000000), [2]uint64{0xbff0000000000000, 0}, "0xbff0000000000000"},
		// The sign of a widened NaN is the lane's, and nothing else of
		// the result is.
		{signOfWidened, row(one, negativeQuiet32), [2]uint64{0xbff0000000000000, 0}, "unspecified"},
		{signOfWidened, row(one, negativeQuiet32), [2]uint64{one, 0}, "unspecified"},
		{signOfWidened, row(one, negativeQuiet32), [2]uint64{0x4000000000000000, 0}, "0x4000000000000000"},
		{signOfWidened, row(one, 0xbf800000), [2]uint64{0xbff0000000000000, 0}, "0xbff0000000000000"},
		// So is where total_order puts a widened NaN, and not where it
		// puts a NaN that did not widen.
		{order, row(quiet32, one), [2]uint64{0, 0}, "unspecified"},
		{order, row(quiet32, one), [2]uint64{1, 0}, "unspecified"},
		{order, row(0x3f800000, quiet64), [2]uint64{1, 0}, "true"},
	} {
		if got := c.op.text(c.op.canonical(c.row, c.words)); got != c.want {
			t.Errorf("%s at %s yielding %#x, %#x is spelled %s, want %s", c.op.Name(), c.row.key(c.op), c.words[0], c.words[1], got, c.want)
		}
	}
	if !negate.copies() || !bits.copies() || !sign.copies() || !signOfWidened.copies() || add.copies() || narrow.copies() || widened.copies() {
		t.Error("the copies are -x, abs, copysign of an argument of its own width, the bits conversions and the constructor at a value's own width (docs/spec/20-types.md section 11.3.3)")
	}
	if got, want := widened.claim(row(0x7fa00001, 0), widened.canonical(row(0x7fa00001, 0), [2]uint64{0x7ffc000020000000, 0})),
		"is_nan(copysign(f32_bits_u32(u32(0x7fa00001)), f64_bits_u64(u64(0x0)))) && (u64_bits_f64((copysign(f32_bits_u32(u32(0x7fa00001)), f64_bits_u64(u64(0x0))))) >> u64(63)) == u64(0)"; got != want {
		t.Errorf("a NaN with its sign is claimed as\n  %s\nwant\n  %s", got, want)
	}
	outcomes := map[string]valueOutcome{
		laneBuild:   add.canonical(valueRow{}, [2]uint64{0x3f800000, 0}),
		laneNative:  add.canonical(valueRow{}, [2]uint64{0x3f800000, 0}),
		laneRepl:    add.canonical(valueRow{}, [2]uint64{0x3f800001, 0}),
		laneProve:   {Kind: outcomeTrap},
		laneProveGo: {},
	}
	text, distinct := lanesText(add, outcomes)
	if want := "build,native=0x3f800000 repl=0x3f800001 prove=trap"; text != want || distinct != 3 {
		t.Errorf("the lanes are spelled %q with %d outcomes, want %q with 3", text, distinct, want)
	}
	read, err := laneOutcomes(text)
	if err != nil || read[laneNative] != "0x3f800000" || read[laneProve] != "trap" || len(read) != 4 {
		t.Errorf("%q reads back as %v: %v", text, read, err)
	}
}

// TestValueRecordFormats holds the formats of the recorded files: a file
// reads back as it was written, and a line that is not one is refused with
// its number.
func TestValueRecordFormats(t *testing.T) {
	findings, err := parseValueFindings([]byte(`# a comment
finding: rounds-twice
operation: f32_round_u64(u64)
operation: f32_round_i64(i64)
wrong: constant repl prove prove-go
right: build
where: docs/spec/20-types.md section 11.3.4
owner: the prover
An integer is rounded to f64 first.
It is then rounded again.

finding: undecided-shift
operation: u8 << u8
right: undecided: Q99
where: docs/spec/20-types.md section 11
owner: the maintainer
Nothing says.

finding: settles-a-nan
operation: copysign(f32, f64)
wrong: prove prove-go
right: build
where: docs/spec/125-verification.md
owner: the prover
theorem: is_nan(f64(x)) == true
theorem: total_order(x, y)
The claim depends on which NaN a widening yields.
`))
	if err != nil || len(findings) != 3 || len(findings[0].Operations) != 2 || findings[0].Text != "An integer is rounded to f64 first.\nIt is then rounded again." {
		t.Fatalf("the findings read as %+v: %v", findings, err)
	}
	if got, want := claimsTheoremFile(findings[2].Theorems), "t0: theorem () { is_nan(f64(x)) == true }\nn1: theorem () { !(is_nan(f64(x)) == true) }\nt2: theorem () { total_order(x, y) }\nn3: theorem () { !(total_order(x, y)) }\n"; got != want || len(findings[0].Theorems) != 0 {
		t.Errorf("the theorems of a finding are stated as\n%s\nwant\n%s", got, want)
	}
	claims, err := parseValueOpenClaims([]byte("# why they are here\n\ntotal_order(x, y)\n  is_nan(f64(x)) == true\n# another\n"))
	if err != nil || !slices.Equal(claims, []string{"total_order(x, y)", "is_nan(f64(x)) == true"}) {
		t.Errorf("the open claims read as %q: %v", claims, err)
	}
	if _, err := parseValueOpenClaims([]byte("total_order(x, y)\n\ntotal_order(x, y)\n")); err == nil {
		t.Error("a claim that is listed twice is accepted")
	}
	// A prover that settles one of two results the specification allows:
	// the lanes that compute stand together, whichever each gave.
	if settled := judgeValueLine(valueLine{Operation: "copysign(f32, f64)", Input: "0x7fa00001,0x0000000000000000", Lanes: "build,wasip1,repl=+NaN prove,prove-go=0x7ff4000020000000"}, findings); settled.Right != "+NaN" || settled.Finding != "settles-a-nan" {
		t.Errorf("a line of a prover that settles which NaN is judged %+v", settled)
	}
	judged := judgeValueLine(valueLine{Operation: "f32_round_u64(u64)", Input: "0x8000008000000001", Lanes: "build,native=0x5f000001 constant,repl=0x5f000000"}, findings)
	if judged.Right != "0x5f000001" || judged.Finding != "rounds-twice" || judged.Where != "docs/spec/20-types.md section 11.3.4" || judged.Owner != "the prover" {
		t.Errorf("the line is judged %+v", judged)
	}
	// A lane the finding does not call wrong differs: the finding does not
	// claim the line.
	if other := judgeValueLine(valueLine{Operation: "f32_round_u64(u64)", Input: "0x1", Lanes: "build=0x5f000001 native=0x5f000000"}, findings); other.Finding != unjudged {
		t.Errorf("a line with another lane wrong is judged %+v", other)
	}
	if open := judgeValueLine(valueLine{Operation: "u8 << u8", Input: "0x01,0x08", Lanes: "build=trap constant=0x00"}, findings); open.Right != "undecided: Q99" || open.Finding != "undecided-shift" || open.Owner != "the maintainer" {
		t.Errorf("a line of an undecided finding is judged %+v", open)
	}
	for _, bad := range []string{
		"finding: a\nright: build\nwhere: x\nowner: y\ntext\n",
		"finding: a\noperation: u8 + u8\nright: nowhere\nwhere: x\nowner: y\ntext\n",
		"finding: a\noperation: u8 + u8\nright: build\nwhere: x\nowner: y\n",
		"operation: u8 + u8\n",
		"finding: a\noperation: u8 + u8\nwrong: lane\nright: build\nwhere: x\nowner: y\ntext\n",
		// A theorem is what a prover settles, and no prover is called wrong.
		"finding: a\noperation: u8 + u8\nwrong: repl\nright: build\nwhere: x\nowner: y\ntheorem: true\ntext\n",
		"finding: a\noperation: u8 + u8\nright: build\nwhere: x\nowner: y\ntheorem: true\ntext\n",
	} {
		if _, err := parseValueFindings([]byte(bad)); err == nil {
			t.Errorf("these findings are accepted:\n%s", bad)
		}
	}

	ledger := valueLedger{Host: "darwin/arm64", Seed: DefaultValueSeed, Lines: []valueLine{judged, {Operation: "u8 << u8", Input: "0x01,0x08", Lanes: "build=trap constant=0x00", Right: unjudged, Where: unjudged, Owner: unjudged, Finding: unjudged}}}
	text := formatValueLedger(ledger)
	read, err := parseValueLedger(text)
	if err != nil || read.Host != ledger.Host || read.Seed != ledger.Seed || len(read.Lines) != 2 || !bytes.Equal(formatValueLedger(read), text) {
		t.Errorf("the ledger does not read back: %v\n%s", err, text)
	}
	if line, found := read.line("u8 << u8", "0x01,0x08"); !found || line.Lanes != "build=trap constant=0x00" {
		t.Errorf("the ledger does not find its line: %+v", line)
	}
	for _, bad := range []string{
		"u8 << u8\t0x01\tbuild=trap\n",
		"u8 << u8\t0x01\tbuild=trap repl=0x00\t?\t?\t?\n",
		"u8 << u8\t0x01\tbuild\t?\t?\t?\t?\n",
		"u8 << u8\t0x01\tnolane=trap\t?\t?\t?\t?\n",
		"u8 << u8\t0x01\tbuild=trap repl=0x00\t?\t?\t?\t?\nu8 << u8\t0x01\tbuild=trap repl=0x01\t?\t?\t?\t?\n",
	} {
		if _, err := parseValueLedger([]byte(bad)); err == nil {
			t.Errorf("this ledger is accepted:\n%s", bad)
		}
	}

	coverage := valueCoverage{laneNative: {"u8 / u8": "left-to-c 113/113"}, laneProveSelf: {"fma(f32, f32, f32)": "open 344/344", "abs(f32)": "open 2/88"}}
	coverageText := formatValueCoverage(coverage)
	readCoverage, err := parseValueCoverage(coverageText)
	if err != nil || !bytes.Equal(formatValueCoverage(readCoverage), coverageText) || readCoverage[laneProveSelf]["abs(f32)"] != "open 2/88" {
		t.Errorf("the coverage does not read back: %v\n%s", err, coverageText)
	}
	if _, err := parseValueCoverage([]byte("nolane\tu8 / u8\topen 1/2\n")); err == nil {
		t.Error("a coverage line of a lane that is not one is accepted")
	}
}

// TestValuesFiles holds the recorded files to each other and to the type
// checker, with no compiler executable: every line of the ledger names an
// operation the checker accepts and an input of it, says what is right as
// the findings file says it, and is claimed by a finding; every finding
// claims a line; the coverage file names lanes and operations that exist.
// With OAK_REGRESSIONS_VALUES=update the ledger's judgments are written
// again from the findings file.
func TestValuesFiles(t *testing.T) {
	read := func(name string) []byte {
		text, err := os.ReadFile(name)
		if err != nil {
			t.Fatal(err)
		}
		return text
	}
	ledger, err := parseValueLedger(read(ValueLedgerFile))
	if err != nil {
		t.Fatal(err)
	}
	coverage, err := parseValueCoverage(read(ValueCoverageFile))
	if err != nil {
		t.Fatal(err)
	}
	findings, err := parseValueFindings(read(ValueFindingsFile))
	if err != nil {
		t.Fatal(err)
	}
	if _, err := parseValueOpenClaims(read(ValueOpenClaimsFile)); err != nil {
		t.Fatal(err)
	}
	ops, _ := valueOperationsOfTheChecker(t)
	byName := map[string]valueOperation{}
	for _, op := range ops {
		byName[op.Name()] = op
	}
	if os.Getenv(envValues) == "update" {
		for i, line := range ledger.Lines {
			ledger.Lines[i] = judgeValueLine(line, findings)
		}
		if text := formatValueLedger(ledger); !bytes.Equal(text, read(ValueLedgerFile)) {
			if err := os.WriteFile(ValueLedgerFile, text, 0o644); err != nil {
				t.Fatal(err)
			}
			t.Logf("wrote %s: what is right, from %s", ValueLedgerFile, ValueFindingsFile)
		}
	}
	claimed := map[string]int{}
	for _, line := range ledger.Lines {
		op, known := byName[line.Operation]
		if !known {
			t.Errorf("%s has a line for %s, which is not an operation the checker accepts", ValueLedgerFile, line.Operation)
			continue
		}
		if _, err := parseValueInput(op, line.Input); err != nil {
			t.Errorf("%s: %v", ValueLedgerFile, err)
		}
		if outcomes, _ := laneOutcomes(line.Lanes); len(outcomes) < 2 {
			t.Errorf("%s: the line of %s at %s names fewer than two lanes: it records no disagreement", ValueLedgerFile, line.Operation, line.Input)
		}
		judged := judgeValueLine(line, findings)
		switch {
		case judged.Finding == unjudged:
			t.Errorf("%s: no finding claims the line of %s at %s (%s): say in %s what the specification gives for it", ValueLedgerFile, line.Operation, line.Input, line.Lanes, ValueFindingsFile)
		case judged != line:
			t.Errorf("%s: the line of %s at %s says right %s (%s, %s, %s), and %s gives %s (%s, %s, %s): write it again with %s=update go test ./regressions -run TestValuesFiles",
				ValueLedgerFile, line.Operation, line.Input, line.Right, line.Where, line.Owner, line.Finding, ValueFindingsFile, judged.Right, judged.Where, judged.Owner, judged.Finding, envValues)
		}
		claimed[judged.Finding]++
	}
	for _, finding := range findings {
		if claimed[finding.Name] == 0 && len(finding.Theorems) == 0 {
			t.Errorf("%s: the finding %s claims no line of %s and has no theorem: a finding that is repaired leaves with its lines", ValueFindingsFile, finding.Name, ValueLedgerFile)
		}
		for _, operation := range finding.Operations {
			if _, known := byName[operation]; !known {
				t.Errorf("%s: the finding %s names %s, which is not an operation the checker accepts", ValueFindingsFile, finding.Name, operation)
			}
		}
	}
	entries := 0
	for lane, operations := range coverage {
		for operation, entry := range operations {
			entries++
			if _, known := byName[operation]; !known {
				t.Errorf("%s: the lane %s has an entry for %s, which is not an operation the checker accepts", ValueCoverageFile, lane, operation)
			}
			if !valueCoverageEntry.MatchString(entry) {
				t.Errorf("%s: %s, %s: %q is not a reason and rows/of", ValueCoverageFile, lane, operation, entry)
			}
		}
	}
	t.Logf("%d lines of the ledger under %d findings; %d entries of coverage", len(ledger.Lines), len(findings), entries)
}

var valueCoverageEntry = regexp.MustCompile(`^(left-to-c|not-constant|open|refused|refused-by-cc) [0-9]+/[0-9]+$`)
