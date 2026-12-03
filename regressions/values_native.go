package regressions

import (
	"fmt"
	"os"
	"path/filepath"
	"strconv"
	"strings"
)

// The programs of the value differential as its native lane is given them
// (values/README.md, "The lanes"), for a reader that has no compiler
// executable: the census of instruction forms (asm/census) lowers them and
// lists the forms the builtin operations emit. Nothing is generated here
// that the suite does not generate: the operations are read from the
// recorded table, which TestValueOperations holds to the type checker, the
// rows are those of the recorded seed and of the ledger, and the text of a
// program is the one TestValues writes for the lane (runtimeProgram).
// TestValuePrograms holds the three to the suite.

// valueKernelPrefix starts the name of the function an operation of a
// value program stands alone in, its kernel: op0, op1 and so on, numbered
// as the program's operations are (runtimeProgram). The census is given
// each kernel's name with its operation, and tells by it a form the
// operation emits from a form of what drives it.
const valueKernelPrefix = "op"

// What the native lane of the differential does with an operation, as
// values/coverage.tsv records it, beyond running it: the lane left the
// operation's body to the C backend, its check of the lowered body against
// the Oak body failed, or a C compiler refused what was emitted for the
// operation and the lanes of that compiler left it out of their programs.
const (
	ValueNativeLeftToC     = coverageLeftToC
	ValueNativeRefused     = coverageRefused
	ValueNativeRefusedByCC = coverageRefusedByCC
)

// A ValueProgramOperation is one operation of a value program.
type ValueProgramOperation struct {
	// Name is the operation as the recorded files name it: its template
	// with its operands' types, `min(f32, f32)`.
	Name string
	// Kernel is the function of the program that holds the operation
	// alone.
	Kernel string
	// Rows counts the inputs the program gives the operation.
	Rows int
	// Native is "" when the native lane of the differential runs the
	// operation, which it does when the native backend lowers the
	// operation's body, and otherwise one of the three reasons above.
	Native string
}

// A ValueProgram is one generated program of the value differential: a
// part of a family, with every operation of the part kept a function, as
// the native lane is given it before any operation is left out.
type ValueProgram struct {
	// Name is the part's: its family, a slash and its number in the
	// family, "float-intrinsics/00".
	Name string
	// Family is the family of its operations.
	Family string
	// Source is the Oak text.
	Source string
	// Operations are the operations of the part, in the order of their
	// kernels.
	Operations []ValueProgramOperation
}

// ValuePrograms makes the programs of the suite in dir, the suite's
// directory, in the order TestValues runs their parts: from the recorded
// table of operations, the rows of the recorded seed and the inputs the
// ledger names.
func ValuePrograms(dir string) ([]ValueProgram, error) {
	read := func(file string) (string, []byte, error) {
		path := filepath.Join(dir, filepath.Base(file))
		text, err := os.ReadFile(path)
		return path, text, err
	}
	path, text, err := read(ValueOperationsFile)
	if err != nil {
		return nil, err
	}
	ops, err := parseValueOperations(path, text)
	if err != nil {
		return nil, err
	}
	if len(ops) == 0 {
		return nil, fmt.Errorf("%s lists no operation", path)
	}
	if _, text, err = read(ValueLedgerFile); err != nil {
		return nil, err
	}
	ledger, err := parseValueLedger(text)
	if err != nil {
		return nil, err
	}
	if _, text, err = read(ValueCoverageFile); err != nil {
		return nil, err
	}
	coverage, err := parseValueCoverage(text)
	if err != nil {
		return nil, err
	}
	var failed error
	parts := valueParts(ops, func(op valueOperation) []valueRow {
		rows, err := recordedValueRows(op, DefaultValueSeed, ledger)
		if err != nil && failed == nil {
			failed = err
		}
		return rows
	})
	if failed != nil {
		return nil, failed
	}
	programs := make([]ValueProgram, len(parts))
	for i, part := range parts {
		program := ValueProgram{Name: part.Name(), Family: part.Family, Source: part.runtimeProgram(nil, true)}
		for k, op := range part.Ops {
			// An entry of the coverage file is a reason and a count; the
			// native lane has nothing to say about an operation or runs
			// every row of it.
			reason, _, _ := strings.Cut(coverage[laneNative][op.Name()], " ")
			program.Operations = append(program.Operations, ValueProgramOperation{
				Name: op.Name(), Kernel: valueKernelPrefix + strconv.Itoa(k), Rows: len(part.Rows[k]), Native: reason,
			})
		}
		programs[i] = program
	}
	return programs, nil
}

// recordedValueRows are the rows of an operation in a run of the suite:
// those of its classes and of the seed, and after them the inputs the
// ledger names for it, so that a known disagreement is observed again
// whatever the seed.
func recordedValueRows(op valueOperation, seed uint64, ledger valueLedger) ([]valueRow, error) {
	rows := valueRows(op, seed)
	var recorded []valueRow
	for _, line := range ledger.Lines {
		if line.Operation != op.Name() {
			continue
		}
		row, err := parseValueInput(op, line.Input)
		if err != nil {
			return nil, fmt.Errorf("%s: %v", ValueLedgerFile, err)
		}
		recorded = append(recorded, row)
	}
	return addValueRows(op, rows, recorded), nil
}

// parseValueOperations reads the recorded table of operations
// (formatValueOperations): a family, an operation and its result on each
// line. It refuses a line that is not three fields, an operation whose
// name does not read back, one that is in another family than its shape
// and its types give it, one that is listed twice and a result the suite
// does not read: the table is only ever written from the type checker's
// answer.
func parseValueOperations(name string, text []byte) ([]valueOperation, error) {
	var ops []valueOperation
	listed := map[string]bool{}
	for number, row := range strings.Split(string(text), "\n") {
		if row == "" || strings.HasPrefix(row, "#") {
			continue
		}
		fields := strings.Split(row, "\t")
		if len(fields) != 3 {
			return nil, fmt.Errorf("%s:%d: want family, operation and result, separated by tabs", name, number+1)
		}
		op, err := valueOperationNamed(fields[0], fields[1], fields[2])
		if err != nil {
			return nil, fmt.Errorf("%s:%d: %v", name, number+1, err)
		}
		if listed[op.Name()] {
			return nil, fmt.Errorf("%s:%d: %s is listed twice", name, number+1, op.Name())
		}
		listed[op.Name()] = true
		ops = append(ops, op)
	}
	return ops, nil
}

// valueOperationNamed is the operation a line of the recorded table
// names. The name is the operation's template with the operands' types
// where the operands stand (valueOperation.Name), so the template and the
// types are read back from it by its shape: a call, `min(f32, f32)`; an
// operator between two operands, `u8 + u32`; an operator before one,
// `-i8`. A literal is an operation without operands, and its name is its
// template.
func valueOperationNamed(family, name, result string) (valueOperation, error) {
	op := valueOperation{Family: family, Template: name, Result: result}
	if family != familyLiterals {
		operands := func(types ...string) bool {
			for _, typeName := range types {
				if _, isType := valueTypeNamed(typeName); !isType {
					return false
				}
			}
			op.Operands = types
			return true
		}
		// The characters an operator is spelled with.
		const operator = "-+*/%&|^<>=!~?"
		open := strings.IndexByte(name, '(')
		infix := strings.Split(name, " ")
		// An operator before its operand: what follows the operator is the
		// operand's type.
		operand := strings.TrimLeft(name, operator)
		switch {
		case open > 0 && strings.HasSuffix(name, ")") && valueCallee.MatchString(name[:open]) && operands(strings.Split(name[open+1:len(name)-1], ", ")...):
			placeholders := make([]string, len(op.Operands))
			for i := range placeholders {
				placeholders[i] = "{" + strconv.Itoa(i) + "}"
			}
			op.Template = name[:open] + "(" + strings.Join(placeholders, ", ") + ")"
		case len(infix) == 3 && infix[1] != "" && strings.Trim(infix[1], operator) == "" && operands(infix[0], infix[2]):
			op.Template = "{0} " + infix[1] + " {1}"
		case operand != name && operands(operand):
			op.Template = strings.TrimSuffix(name, operand) + "{0}"
		default:
			return valueOperation{}, fmt.Errorf("%q is not an operation with the types of its operands: a call, an operator between two operands or an operator before one", name)
		}
	}
	if op.Name() != name {
		return valueOperation{}, fmt.Errorf("%q reads back as %q", name, op.Name())
	}
	if _, _, scalar := op.resultType(); !scalar {
		return valueOperation{}, fmt.Errorf("%s yields %s, which is not a scalar of the suite", name, result)
	}
	if placed := op.family(); placed != family {
		return valueOperation{}, fmt.Errorf("%s is listed in the family %s, and its shape and its types place it in %s", name, family, placed)
	}
	return op, nil
}
