package regressions

import (
	"errors"
	"fmt"
	goast "go/ast"
	goparser "go/parser"
	gotoken "go/token"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"sync"
	"testing"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/target"
	"github.com/SCKelemen/oak/typechecker"
)

// The operations of the value differential are the type checker's. The
// checker has no table of its builtin operations on scalars: the operators
// are a switch (checkInfixExpression, checkPrefixExpression), the
// conversions and the checked arithmetic a grammar of names
// (CallBuiltinName), the intrinsics two maps and the instruction functions
// a third. So the suite asks it. Every spelling the checker's own sources
// hold is tried in every place an operation can stand, at every scalar
// type, and what the checker accepts with a scalar result is an operation.
// A builtin that is added is spelled in those sources, so it is tried, and
// the recorded table (values/operations.tsv) then differs from the
// checker: TestValueOperations fails until the suite has been run on it.

// checkerSources is the type checker's directory, from this package's.
const checkerSources = "../typechecker"

var (
	oakName     = regexp.MustCompile(`^[A-Za-z_][A-Za-z0-9_]*$`)
	oakOperator = regexp.MustCompile(`^[-+*/%&|^<>=!~?]{1,3}$`)
)

// checkerSpellings collects the string literals of the type checker's
// sources that are spelled like an Oak name, and those that are spelled
// like an operator. A name or an operator the checker compares a call or
// an expression with is among them, whichever function does it.
func checkerSpellings(t testing.TB) (names, operators []string) {
	t.Helper()
	entries, err := os.ReadDir(checkerSources)
	if err != nil {
		t.Fatal(err)
	}
	files := 0
	seen := map[string]bool{}
	for _, entry := range entries {
		if entry.IsDir() || !strings.HasSuffix(entry.Name(), ".go") || strings.HasSuffix(entry.Name(), "_test.go") {
			continue
		}
		file, err := goparser.ParseFile(gotoken.NewFileSet(), filepath.Join(checkerSources, entry.Name()), nil, goparser.SkipObjectResolution)
		if err != nil {
			t.Fatal(err)
		}
		files++
		goast.Inspect(file, func(node goast.Node) bool {
			literal, isLiteral := node.(*goast.BasicLit)
			if !isLiteral || literal.Kind != gotoken.STRING {
				return true
			}
			text, err := strconv.Unquote(literal.Value)
			if err != nil || seen[text] {
				return true
			}
			seen[text] = true
			switch {
			case oakName.MatchString(text):
				names = append(names, text)
			case oakOperator.MatchString(text):
				operators = append(operators, text)
			}
			return true
		})
	}
	if files == 0 || len(names) == 0 || len(operators) == 0 {
		t.Fatalf("read %d source files of the type checker, %d names and %d operators: the test runs in its package's directory", files, len(names), len(operators))
	}
	slices.Sort(names)
	slices.Sort(operators)
	return names, operators
}

// parses reports whether a probe is syntax: an operator that cannot stand
// where the template puts it, or a name that is a keyword, is not.
func parses(template string, operands int) bool {
	var parameters []string
	for i := range operands {
		parameters = append(parameters, probeOperands[i]+": u8")
	}
	source := fmt.Sprintf("p: (%s): () { _ = %s }\n", strings.Join(parameters, ", "), valueOperation{Template: template}.apply(probeOperands[:operands]))
	_, err := compiler.New().WithSource("probe.oak", source).WithTarget(target.Host()).SyntaxTree().Get()
	return err == nil
}

// askChecker returns the probes the type checker accepts, each with the
// type it gives the expression. A probe is one function whose parameters
// have the operands' types and whose body evaluates the template; the
// checker is given the probes as programs of one function a line, and a
// probe is refused when a diagnostic names its line.
func askChecker(t testing.TB, probes []valueOperation) []valueOperation {
	t.Helper()
	// A program of every probe at once costs the checker more than a
	// gigabyte; the probes are asked a few thousand at a time.
	const batch = 4000
	var live []valueOperation
	for start := 0; start < len(probes); start += batch {
		live = append(live, acceptedProbes(t, probes[start:min(start+batch, len(probes))])...)
	}
	if len(live) == 0 {
		return nil
	}

	// The type of each accepted expression: the checker infers it for a
	// binding without an annotation, as the REPL asks for the type of an
	// input. The operands are bindings of the operands' types.
	var source strings.Builder
	source.WriteString(valueResultDeclarations)
	for _, vt := range valueTypes {
		for _, operand := range probeOperands {
			fmt.Fprintf(&source, "%s_%s: %s = %s\n", operand, vt.Name, vt.Name, zeroLiteral(vt))
		}
	}
	for i, probe := range live {
		operands := make([]string, len(probe.Operands))
		for j, operand := range probe.Operands {
			operands[j] = probeOperands[j] + "_" + operand
		}
		fmt.Fprintf(&source, "r%d := %s\n", i, probe.apply(operands))
	}
	model, err := compiler.New().WithSource("probe.oak", source.String()).WithTarget(target.Host()).Check().Get()
	if err != nil {
		t.Fatalf("the checker accepts each of %d probes in a function and refuses them as bindings: %v", len(live), err)
	}
	for i := range live {
		scheme, bound := model.TypeChecker.Env().Get("r" + strconv.Itoa(i))
		if !bound || scheme == nil || scheme.Type == nil {
			t.Fatalf("the checker gave %s no type", live[i].Name())
		}
		live[i].Result = scheme.Type.String()
	}
	return live
}

// acceptedProbes returns the probes of one program that the checker
// accepts.
func acceptedProbes(t testing.TB, probes []valueOperation) []valueOperation {
	t.Helper()
	live := slices.Clone(probes)
	for round := 0; ; round++ {
		var source strings.Builder
		source.WriteString(valueResultDeclarations)
		const first = 3 // the line of the first probe
		for i, probe := range live {
			var parameters []string
			for j, operand := range probe.Operands {
				parameters = append(parameters, probeOperands[j]+": "+operand)
			}
			fmt.Fprintf(&source, "p%d: (%s): () { _ = %s }\n", i, strings.Join(parameters, ", "), probe.apply(probeOperands[:len(probe.Operands)]))
		}
		_, err := compiler.New().WithSource("probe.oak", source.String()).WithTarget(target.Host()).Check().Get()
		if err == nil {
			break
		}
		var refusal *compiler.DiagnosticError
		if !errors.As(err, &refusal) {
			t.Fatalf("the probes could not be checked: %v", err)
		}
		refused := map[int]bool{}
		for _, d := range refusal.Diagnostics {
			if index := int(d.Range.Start.Line) + 1 - first; index >= 0 && index < len(live) {
				refused[index] = true
			}
		}
		if len(refused) == 0 || round == 8 {
			t.Fatalf("the checker refuses the probes and names none of them (phase %s, round %d):\n%v", refusal.Phase, round, err)
		}
		kept := live[:0]
		for i, probe := range live {
			if !refused[i] {
				kept = append(kept, probe)
			}
		}
		live = kept
	}
	return live
}

// zeroLiteral spells a value of the type for the binding of an operand.
func zeroLiteral(vt valueType) string {
	switch vt.Kind {
	case kindBool:
		return "false"
	case kindFloat:
		return vt.Name + "(0.0)"
	case kindStorage:
		return vt.Name + "_round_f32(f32(0.0))"
	}
	return vt.Name + "(0)"
}

// checkerOperations asks the type checker for every builtin operation on
// scalars. outside are the expressions it accepts on scalar operands whose
// result is not a scalar of the suite.
func checkerOperations(t testing.TB) (operations, outside []valueOperation) {
	t.Helper()
	names, operators := checkerSpellings(t)
	scalars := make([]string, len(valueTypes))
	for i, vt := range valueTypes {
		scalars[i] = vt.Name
	}
	var probes []valueOperation
	probe := func(template string, operands ...string) {
		probes = append(probes, valueOperation{Template: template, Operands: operands})
	}

	// The operators: before one operand, and between two of any two
	// types.
	for _, operator := range operators {
		if parses(operator+"{0}", 1) {
			for _, a := range scalars {
				probe(operator+"{0}", a)
			}
		}
		if parses("{0} "+operator+" {1}", 2) {
			for _, a := range scalars {
				for _, b := range scalars {
					probe("{0} "+operator+" {1}", a, b)
				}
			}
		}
	}

	// A call of each name: of one operand of every type, which is where a
	// constructor and a conversion stand, and of two and of three operands
	// of one type, which is where an intrinsic stands.
	callable := func(callee string) bool { return parses(callee+"({0})", 1) }
	callsAt := func(callee string, types []string) {
		for _, a := range types {
			probe(callee+"({0})", a)
			probe(callee+"({0}, {1})", a, a)
			probe(callee+"({0}, {1}, {2})", a, a, a)
		}
	}
	calls := func(callee string) { callsAt(callee, scalars) }
	for _, name := range names {
		if callable(name) {
			calls(name)
		}
	}

	// The names the checker types by their spelling, which no literal
	// holds whole: {target}_{op}_{source} and {type}_{op}_{kind}
	// (typechecker.CallBuiltinName). Every three of the checker's words
	// are tried, on operands of the types the name itself holds.
	var words []string
	for _, name := range names {
		if !strings.Contains(name, "_") {
			words = append(words, name)
		}
	}
	composed := map[string]bool{}
	for _, first := range words {
		if _, isType := valueTypeNamed(first); !isType && !typechecker.ConstructorTypeName(first) && typechecker.PrimitiveBits(first) == 0 {
			continue
		}
		for _, second := range words {
			for _, third := range words {
				name := first + "_" + second + "_" + third
				if !typechecker.CallBuiltinName(name) || composed[name] {
					continue
				}
				composed[name] = true
				var types []string
				for _, word := range []string{third, first} {
					if _, isScalar := valueTypeNamed(word); isScalar && !slices.Contains(types, word) {
						types = append(types, word)
					}
				}
				callsAt(name, types)
			}
		}
	}

	// The members of the libraries the compiler knows (arm64, simd, c):
	// a member is spelled by one literal, or by two put together.
	members := slices.Clone(names)
	for _, first := range names {
		for _, second := range names {
			members = append(members, first+second, first+"_"+second)
		}
	}
	var libraryCallees []string
	for _, library := range names {
		known := map[string]bool{}
		for _, member := range members {
			if !known[member] && typechecker.KnownLibraryMember(library, member) {
				known[member] = true
				calls(library + "." + member)
				libraryCallees = append(libraryCallees, library+"."+member)
			}
		}
	}

	accepted := askChecker(t, probes)

	// The combinations of argument types. The calls above give a callee
	// of two or three operands one type for all of them, and the checker
	// accepts more: an intrinsic takes an f32 beside an f64 and widens it.
	// Every callee that the checker accepted with two or three operands,
	// and every name it calls a builtin or knows as the member of a
	// library, is asked again with every combination of the scalar types
	// that it was not asked with above.
	several := map[string]bool{}
	for _, op := range accepted {
		if len(op.Operands) >= 2 && op.callee() != "" {
			several[op.Template] = true
		}
	}
	for _, name := range names {
		if typechecker.CallBuiltinName(name) || typechecker.FloatIntrinsicName(name) {
			several[name+"({0}, {1})"] = true
		}
	}
	for _, name := range typechecker.Arm64IntrinsicNames() {
		several["arm64."+name+"({0}, {1})"] = true
	}
	for _, callee := range libraryCallees {
		several[callee+"({0}, {1})"] = true
	}
	templates := make([]string, 0, len(several))
	for template := range several {
		templates = append(templates, template)
	}
	slices.Sort(templates)
	asked := map[string]bool{}
	for _, probe := range probes {
		asked[probe.Name()] = true
	}
	argumentTypes = argumentTypeCounts{templates: len(templates)}
	var combinations []valueOperation
	combine := func(template string, operands ...string) {
		argumentTypes.tried++
		if combination := (valueOperation{Template: template, Operands: operands}); !asked[combination.Name()] {
			combinations = append(combinations, combination)
		}
	}
	for _, template := range templates {
		for _, a := range scalars {
			for _, b := range scalars {
				if !strings.Contains(template, "{2}") {
					combine(template, a, b)
					continue
				}
				for _, c := range scalars {
					combine(template, a, b, c)
				}
			}
		}
	}
	mixed := askChecker(t, combinations)
	argumentTypes.asked = len(combinations)
	count := func(ops []valueOperation, already bool) {
		for _, op := range ops {
			if _, _, scalar := op.resultType(); !scalar || !several[op.Template] {
				continue
			}
			argumentTypes.accepted++
			if already {
				argumentTypes.already++
			}
			if !slices.ContainsFunc(op.Operands, func(operand string) bool { return operand != op.Operands[0] }) {
				argumentTypes.oneType++
			}
		}
	}
	count(accepted, true)
	count(mixed, false)

	for _, accepted := range append(accepted, mixed...) {
		if _, _, scalar := accepted.resultType(); !scalar {
			outside = append(outside, accepted)
			continue
		}
		accepted.Family = accepted.family()
		operations = append(operations, accepted)
	}
	// The literals are the suite's own list. The checker is asked to
	// read each one, at the type the list gives it.
	literals := valueLiteralOperations()
	read := map[string]string{}
	for _, accepted := range askChecker(t, literals) {
		read[accepted.Name()] = accepted.Result
	}
	for _, literal := range literals {
		if got := read[literal.Name()]; got != literal.Result {
			t.Fatalf("the checker reads the literal %s as %q, and the suite lists it as %s", literal.Name(), got, literal.Result)
		}
		operations = append(operations, literal)
	}
	sortValueOperations(operations)
	return operations, outside
}

// argumentTypeCounts counts what the checker was asked about the
// combinations of argument types: the callees of two or three operands,
// the combinations of the scalar types they were tried with, and how many
// of those the calls of one type had not asked; the combinations the
// checker accepts with a scalar result, how many of them the calls of one
// type had found already, and how many give every argument one type.
type argumentTypeCounts struct{ templates, tried, asked, accepted, already, oneType int }

var argumentTypes argumentTypeCounts

// The table is asked for once in a test binary.
var (
	checkerTable     sync.Once
	checkerTableOps  []valueOperation
	checkerTableRest []valueOperation
)

func valueOperationsOfTheChecker(t testing.TB) (operations, outside []valueOperation) {
	t.Helper()
	checkerTable.Do(func() { checkerTableOps, checkerTableRest = checkerOperations(t) })
	if len(checkerTableOps) == 0 {
		t.Fatal("the type checker accepted no operation: the probes have stopped asking")
	}
	return checkerTableOps, checkerTableRest
}
