package codegen

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strconv"
	"strings"
	"testing"
)

// The places the C stage refuses a program (road map gate G12, library
// request D50).
//
// The emitter fails closed: where it cannot emit it returns an error, or
// writes a name the generated C never declares, so that the C compiler
// stops (refusals.go). That is the backstop. It is not where a program is
// to be told about: a program `oak vet` accepts is not one a build then
// refuses, and never one that stops in the C compiler. So every such place
// is one of three things, and this test holds each to what is recorded
// here:
//
//   - refusedFirst: a check refuses every program that would reach the
//     place, before the emitter runs and for `oak vet` as for a build.
//     The record names the code.
//   - notReached: no program reaches it. The record says what stands in
//     the way: the place guards an invariant of the compiler, or a shape
//     that another change made the emitter lower.
//   - open: a program `oak vet` accepts reaches it. The record says why it
//     is left.
//
// The test reads the emitter's source and builds nothing. It fails for a
// place the record lacks, for a record whose place is gone, for a count
// that moved, and when the number of open places is not the number
// recorded: that number only falls. A new refusal of the emitter is
// recorded with the check that refuses its program first.
//
// "notReached" is by reading the guard and by probes, as it was when the
// markers were first counted; it is not a proof. The suites that emit C
// for programs of the tree (compiler/unsupported_markers_test.go) hold it
// for what they emit.

type refusalState int

const (
	refusedFirst refusalState = iota
	notReached
	open
)

// refusalPlace is the record of one name or one message: how many times
// the source writes it, its state, and the check or the reason.
type refusalPlace struct {
	sites int
	state refusalState
	why   string
}

// openRefusalPlaces is the number of sites recorded as open, over the
// names, the messages and the checks of the C stage. It only falls, but
// for one kind of check: a rule of the target or of the emitted unit,
// which `oak vet` is given neither of. The four checks of the C stage
// (cStageChecks) are that kind, and the fourth, the reading of the
// emitted unit for an export's symbol (OAK-C0602, library request D73),
// raised the number from three. They fall together the day `oak vet`
// takes a target and reads the unit. Of every other kind the number only
// falls.
const openRefusalPlaces = 4

// failClosedNames records every name the emitter writes for what it cannot
// emit (FailClosedPrefixes).
var failClosedNames = map[string]refusalPlace{
	"OAK_ATOMIC_CELL_MUST_BE_NAMED":                    {1, refusedFirst, "the checker, for every command: an atomic operation takes a named cell or a storage path to one (OAK-T0000)"},
	"OAK_ATOMIC_INITIALIZER_MUST_BE_ZERO_INIT":         {2, refusedFirst, "the checker, for every command: an atomic cell is declared without a value (OAK-T0000)"},
	"OAK_CHECKED_ARITHMETIC_NEEDS_RESULT_AND_OVERFLOW": {2, refusedFirst, "OAK-T1107"},
	"OAK_CHECKED_CONVERSION_NEEDS_RESULT_AND_OVERFLOW": {2, refusedFirst, "OAK-T1107"},
	"OAK_CONTEXTUAL_FIELD_ACCESSOR":                    {1, refusedFirst, "OAK-T1005: a field accessor that no position gives a function type (typechecker/untyped_accessors.go)"},
	"OAK_FLOAT_LITERAL_OUT_OF_RANGE":                   {1, refusedFirst, "OAK-P1006, OAK-T1501"},
	"OAK_GLOBAL_INITIALIZER_NOT_CONSTANT":              {1, refusedFirst, "OAK-T0501: a compilation held to the code generator refuses an initializer that is no constant at its last gate, by the judgment the emitter reads, with an operator the program binds among the calls (typechecker/globals.go, compiler/static_initializers.go)"},
	"OAK_GLOBAL_INITIALIZER_NOT_FOLDED":                {1, refusedFirst, "OAK-T0501: a compilation held to the code generator asks the generator's own evaluation of the constant initializers at its last gate (FoldGlobals, compiler/static_initializers.go), and refuses a binding it has no value for: a division or a remainder by a constant zero, a shift by a constant count of the width, a float truncated outside its target, a read of an earlier constant that is no scalar, and a value of uint, uptr or ptr read from an earlier binding"},
	"OAK_GLOBAL_NEEDS_TYPE_ANNOTATION":                 {1, refusedFirst, "OAK-T0501: a binding of the package that the lowering leaves without an annotation, `k := 42` of type int, is refused at the last gate (typechecker.StaticBindingsWithoutAType), and one whose initializer is no constant is refused for that"},
	"OAK_INVALID_ATOMIC_BUILTIN":                       {1, notReached, "the builtin's name selects the operation from the checker's own table"},
	"OAK_INVALID_ATOMIC_OPERATION":                     {1, notReached, "the builtin's name selects the operation from the checker's own table, and a wrong count of arguments is OAK-T1201"},
	"OAK_INVALID_ATOMIC_ORDER":                         {2, notReached, "the builtin's name selects the order from the checker's own table"},
	"OAK_INVALID_COMPARE_EXCHANGE":                     {1, notReached, "the builtin's name selects the orders from the checker's own table"},
	"OAK_INVALID_EXTERN_SYMBOL":                        {2, refusedFirst, "OAK-F0102"},
	"OAK_INVALID_TARGET_CONSTANT":                      {1, refusedFirst, "OAK-F0114"},
	"OAK_INVALID_TARGET_CONSTANT_HEADER":               {1, refusedFirst, "OAK-F0114"},
	"OAK_MONOMORPHIZATION_NAME_COLLISION":              {1, notReached, "the checker gives each instance a symbol that no declaration and no other instance has"},
	"OAK_UNCALLABLE_VARIADIC_EXTERN":                   {1, refusedFirst, "OAK-F0117"},
	"OAK_UNKNOWN_PAYLOAD":                              {2, refusedFirst, "OAK-T1402: a binder for a variant that holds no payload"},
	"OAK_UNRESOLVED_FIELD_ACCESSOR_FIELD":              {1, refusedFirst, "OAK-T1301: the record a typed accessor reads lacks the field"},
	"OAK_UNRESOLVED_FIELD_ACCESSOR_RECORD":             {1, notReached, "the checker records the record of every accessor it gives a function type"},
	"OAK_UNRESOLVED_LAYOUT_QUERY":                      {1, notReached, "the checker records every layout query it answers, and one it cannot answer is OAK-R0303"},
	"OAK_UNRESOLVED_VARIANT":                           {2, refusedFirst, "the shorthand: OAK-T1401, and the checker's refusal of a label two sum types declare where no position says which (OAK-T0000). A constructor of an indexed sum type written without its type, where no position types it (`x := .Int(5)`), reached the place in a program `oak vet` accepted: the checker records the instance its result fixes (docs/spec/30-adts-patterns.md section 9.3), and one whose result leaves an index open is refused as it was (OAK-T1101, OAK-T1005). The qualified form of a generic template without a recorded instance: reached by no program. It wrote the template's constructor, a function the generated C never declares, under no name of this record, and `x := Expr.Int(5)` reached it; the checker records that instance too, refuses a constructor whose instance nothing determines (OAK-T1101, OAK-T1005), and an instance without a symbol is OAK-R0305"},
	"OAK_UNSUPPORTED_ARITHMETIC":                       {1, notReached, "the helper's name comes from the checker's table"},
	"OAK_UNSUPPORTED_ARM64_INTRINSIC":                  {1, refusedFirst, "the checker, for every command: an unknown member of arm64 (OAK-T0000)"},
	"OAK_UNSUPPORTED_ARRAY_EQUALITY_POSITION":          {1, notReached, "a container type that only inference names is placed ahead of the bodies"},
	"OAK_UNSUPPORTED_ARRAY_TYPE_POSITION":              {1, notReached, "a container type that only inference names is placed ahead of the bodies"},
	"OAK_UNSUPPORTED_BORROW_SOURCE":                    {2, refusedFirst, "the checker and the borrow checker, for every command (OAK-T0000, OAK-B0000)"},
	"OAK_UNSUPPORTED_BUILTIN_CALL":                     {1, refusedFirst, "OAK-T1105 for the compiled lanes, where the checker types a call as a builtin they have no lowering for: the constructors of int, uint, ptr, uptr and string (typechecker.BuiltinWithoutLowering); OAK-K0101 for every command, for lane, barrier and simd_shuffle_xor in a function that is no kernel. The name stands where the emitter wrote the callee as it was spelled, for C to look up: a call the checker had bound to a builtin reached the C compiler as a call of an undeclared function, or of a local of that spelling (TestACallMeansWhatTheCheckerBoundIt)"},
	"OAK_UNSUPPORTED_COMPLEMENT":                       {1, notReached, "the checker records the type of every complement it accepts"},
	"OAK_UNSUPPORTED_CONVERSION":                       {3, notReached, "the conversion's name comes from the checker's table"},
	"OAK_UNSUPPORTED_C_CALL":                           {2, refusedFirst, "OAK-F0103, OAK-F0106, and the checker's refusal of an unknown member of c (OAK-T0000)"},
	"OAK_UNSUPPORTED_C_TYPE":                           {2, refusedFirst, "the checker, for every command: an unknown member of c (OAK-T0000)"},
	"OAK_UNSUPPORTED_EXPORT_SYMBOL":                    {1, refusedFirst, "OAK-F0109"},
	"OAK_UNSUPPORTED_FIELD":                            {3, notReached, "the parser refuses a member that is no name"},
	"OAK_UNSUPPORTED_FLOAT_INTRINSIC":                  {1, notReached, "each float intrinsic of the checker has a spelling at f32 and at f64"},
	"OAK_UNSUPPORTED_FUNCTION_TYPE_POSITION":           {2, notReached, "a container type that only inference names is placed ahead of the bodies"},
	"OAK_UNSUPPORTED_INDEX_TARGET":                     {1, refusedFirst, "OAK-T1104 for a method named in brackets; every other container is lowered by the type the checker recorded"},
	"OAK_UNSUPPORTED_INSTANTIATION":                    {1, refusedFirst, "OAK-T1004, OAK-T1005, OAK-T1006"},
	"OAK_UNSUPPORTED_LAUNCH":                           {2, refusedFirst, "OAK-T1201, and the checker's refusal of what is no kernel's name (OAK-T0000)"},
	"OAK_UNSUPPORTED_LAUNCH_ARITY_":                    {1, refusedFirst, "OAK-T1201"},
	"OAK_UNSUPPORTED_LAUNCH_NOFN":                      {1, notReached, "a kernel the checker knows is a function of the program"},
	"OAK_UNSUPPORTED_LAUNCH_NOTKERNEL":                 {1, refusedFirst, "the checker, for every command: test_launch of what is no kernel (OAK-T0000)"},
	"OAK_UNSUPPORTED_LEN_TARGET":                       {1, notReached, "a container is lowered by the type the checker recorded for it"},
	"OAK_UNSUPPORTED_LVALUE":                           {3, refusedFirst, "OAK-T1106"},
	"OAK_UNSUPPORTED_MATCH_SCRUTINEE":                  {2, notReached, "the checker records a resolution for every value a match on a sum type inspects"},
	"OAK_UNSUPPORTED_PROTOCOL_LOWERING":                {1, notReached, "the compiler writes the kinds of a projected protocol function"},
	"OAK_UNSUPPORTED_RECEIVER_TYPE":                    {1, refusedFirst, "OAK-C0304: a method whose receiver type is not the name of a declared type (typechecker/method_lowering.go)"},
	"OAK_UNSUPPORTED_RECORD_LAYOUT":                    {3, refusedFirst, "OAK-R0305"},
	"OAK_UNSUPPORTED_REINTERPRET":                      {1, notReached, "the checker records the layout of every reinterpretation it accepts"},
	"OAK_UNSUPPORTED_SHIFT":                            {1, notReached, "the checker records the width of every shift"},
	"OAK_UNSUPPORTED_SIMD_OP":                          {5, refusedFirst, "the checker, for every command: an unknown member of simd, or a wrong count of arguments (OAK-T0000, OAK-T1201)"},
	"OAK_UNSUPPORTED_SIMD_TYPE":                        {1, refusedFirst, "the checker, for every command: an unknown member of simd (OAK-T0000)"},
	"OAK_UNSUPPORTED_SLICE_SOURCE":                     {1, notReached, "a container is lowered by the type the checker recorded for it"},
	"OAK_UNSUPPORTED_SLICE_VIEW_TYPE":                  {1, notReached, "a container type that only inference names is placed ahead of the bodies"},
	"OAK_UNSUPPORTED_STORE_TARGET":                     {1, refusedFirst, "OAK-T1106"},
	"OAK_UNSUPPORTED_SUBSLICE_SOURCE":                  {1, notReached, "a container is lowered by the type the checker recorded for it"},
	"OAK_UNSUPPORTED_TARGET_WIDTH":                     {1, notReached, "an emitter that is given a checker has the widths of the target"},
	"OAK_UNSUPPORTED_UNTYPED_FUNCTION_LITERAL":         {1, notReached, "an untyped literal is lifted with the signature it was checked with"},
	"OAK_UNSUPPORTED_VOLATILE_ZERO_SOURCE":             {1, notReached, "a container is lowered by the type the checker recorded for it"},
	"OAK_UNSUPPORTED_VOLATILE_ZERO_TYPE":               {1, notReached, "a container type that only inference names is placed ahead of the bodies"},
}

// emitterErrors records every error the emitter returns for a program, by
// a part of its message: the ones it keeps until the unit is written
// (globalErrors) and the one of the header.
var emitterErrors = map[string]refusalPlace{
	"inferred callable %s has no supported C signature":             {1, refusedFirst, "OAK-T1005: a generic function named as a value where no position gives it a function type"},
	"variadic callable has no tail parameter":                       {1, notReached, "a function type is variadic as the type of a declared function, whose last parameter the checker types as a view"},
	"variadic callable tail is not a view":                          {1, notReached, "a function type is variadic as the type of a declared function, whose last parameter the checker types as a view"},
	"variadic callable element has no supported C type":             {1, notReached, "the element of a variadic parameter is written in the declaration, where the checker refuses what is no value type"},
	"is declared twice (first at":                                   {1, refusedFirst, "OAK-M0103"},
	"the pattern %s nests a pattern inside a payload":               {1, refusedFirst, "OAK-C0301"},
	"this match on a sum type nests a pattern inside a payload":     {1, refusedFirst, "OAK-C0301"},
	"this match on a sum type is the value of an expression":        {1, notReached, "a match in value position is moved into statements ahead of the expression that holds it (codegen/sequence.go)"},
	"this match's scrutinee calls a function and sits inside":       {1, notReached, "a match in value position is moved into statements ahead of the expression that holds it (codegen/sequence.go)"},
	"the catch-all arm `%s => ...` is inside a larger expression":   {1, notReached, "a match in value position is moved into statements ahead of the expression that holds it (codegen/sequence.go)"},
	"codegen: %d:%d: %s %s":                                         {1, refusedFirst, "OAK-C0302, OAK-T0901: a binding of unit or of a record shape no declaration names"},
	"error[%s]: %s%s":                                               {1, refusedFirst, "OAK-T0501, and OAK-F0114 for a target constant: the one error of every refusal of a global (refuseGlobal). The last gate comes first for an initializer that is no constant, for a binding without a type, and for a constant initializer the generator has no value for (OAK_GLOBAL_INITIALIZER_NOT_FOLDED)"},
	"internal error: the sequencing pass took the name of the form": {1, notReached, "the sequencing pass reads the names of forms from one table (TestNameOfALibraryFormIsNoOperand, TestHeldFormNameIsRefused)"},
	"the exported surface names a type without a C representation":  {1, refusedFirst, "OAK-F0109"},
	"does not return, and it stands where a value of type":          {1, refusedFirst, "OAK-T0000, OAK-T0901, OAK-F0113: a position that expects a type no annotation spells takes no expression of type never. A Buffer and an Atomic cell take their value from no expression, a c.Fn is initialized by c.fn_at alone, and a record no declaration names is no value of a compiled lane (docs/spec/90-backend.md section 5b)"},
}

// cStageChecks records what the C stage of the compilation refuses by
// itself, before and after it runs the emitter (compiler/compilation.go,
// emitC), by a part of the statement that makes the refusal.
var cStageChecks = map[string]refusalPlace{
	"requires supported explicit specialization": {1, refusedFirst, "OAK-C0304: a method that declares a type parameter is the one generic function the checker leaves in the tree (typechecker/method_lowering.go)"},
	"checkSectionSpellings(":                     {1, open, "OAK-R0401 is a rule of the target's object format, and `oak vet` is given no target"},
	"checkExportInternalNames(":                  {1, open, "OAK-F0102, OAK-F0108 and OAK-F0109 for a symbol the generated C uses: the names are the C stage's, and a build linked by the Oak assembler alone generates no C"},
	"comp.checkAtomicAdmission(":                 {1, open, "OAK-R0402 is a rule of the target's processor, and `oak vet` is given no target"},
	"checkHostExports(":                          {1, open, "OAK-C0602 for an export under a function the generated C names: which names a unit binds or calls is known once the unit is emitted, and `oak vet` generates no code and is given no target"},
}

// TestEveryEmitterRefusalIsRecorded holds the emitter's source to the
// record.
func TestEveryEmitterRefusalIsRecorded(t *testing.T) {
	files := emitterSources(t, ".")
	names, messages := refusalSites(t, files)
	for _, problem := range refusalProblems("name", names, failClosedNames) {
		t.Error(problem)
	}
	for _, problem := range refusalProblems("error", messages, emitterErrors) {
		t.Error(problem)
	}

	// The C stage of the compilation, around the emitter.
	stage := cStageSource(t)
	found := map[string]int{}
	for part := range cStageChecks {
		found[part] = strings.Count(stage, part)
	}
	for _, problem := range refusalProblems("check of the C stage", found, cStageChecks) {
		t.Error(problem)
	}
	// Every statement of the stage that ends it early is one of those
	// checks, or hands on what a step it called returned.
	early := regexp.MustCompile(`return CBuildOutput\{\}, (.*)`).FindAllStringSubmatch(stage, -1)
	if want := 8; len(early) != want {
		t.Errorf("the C stage ends early at %d statements, and %d are recorded: a refusal it makes by itself is recorded in cStageChecks, with the check that refuses the program first", len(early), want)
	}

	sites := 0
	for _, record := range []map[string]refusalPlace{failClosedNames, emitterErrors, cStageChecks} {
		for _, place := range record {
			if place.state == open {
				sites += place.sites
			}
		}
	}
	if sites != openRefusalPlaces {
		t.Errorf("%d places are recorded as open, and openRefusalPlaces is %d: the number only falls, and is lowered to the count when a place is closed", sites, openRefusalPlaces)
	}
}

// TestFailClosedNameFindsTheFirst holds the helper the sweeps of emitted C
// use to what it says.
func TestFailClosedNameFindsTheFirst(t *testing.T) {
	cases := []struct{ code, want string }{
		{"u32 x = 1;", ""},
		{"(void)( OAK_CONTEXTUAL_FIELD_ACCESSOR );", "OAK_CONTEXTUAL_FIELD_ACCESSOR"},
		{"OAK_UNSUPPORTED_RECEIVER_TYPE;\nOAK_INVALID_ATOMIC_ORDER", "OAK_UNSUPPORTED_RECEIVER_TYPE"},
		{"OAK_INVALID_ATOMIC_ORDER\nOAK_UNSUPPORTED_RECEIVER_TYPE;", "OAK_INVALID_ATOMIC_ORDER"},
		{"x = OAK_UNSUPPORTED_LAUNCH_ARITY_2_3(k);", "OAK_UNSUPPORTED_LAUNCH_ARITY_2_3"},
		{"int MY_OAK_INVALID_THING; OAK_UNKNOWN_PAYLOAD v;", "OAK_UNKNOWN_PAYLOAD"},
		{"#define OAK_INLINE static inline", ""},
	}
	for _, tt := range cases {
		if got := FailClosedName(tt.code); got != tt.want {
			t.Errorf("FailClosedName(%q) = %q, want %q", tt.code, got, tt.want)
		}
	}
}

// TestRefusalRecordRefuses holds the comparison to what it says it
// refuses: a place the record lacks, a count that moved, a record whose
// place is gone, and a record without its reason.
func TestRefusalRecordRefuses(t *testing.T) {
	record := map[string]refusalPlace{"OAK_UNSUPPORTED_X": {2, refusedFirst, "OAK-T0000"}}
	cases := []struct {
		name   string
		found  map[string]int
		record map[string]refusalPlace
		want   string // a part of the one problem; "" for a source that holds
	}{
		{"the source as it is", map[string]int{"OAK_UNSUPPORTED_X": 2}, record, ""},
		{"a new place", map[string]int{"OAK_UNSUPPORTED_X": 2, "OAK_UNSUPPORTED_Y": 1}, record, `"OAK_UNSUPPORTED_Y" is not recorded`},
		{"a count that moved", map[string]int{"OAK_UNSUPPORTED_X": 3}, record, "is written at 3 sites, and 2 are recorded"},
		{"a place that is gone", map[string]int{}, record, "the source no longer writes it"},
		{"a record without its reason", map[string]int{"OAK_UNSUPPORTED_X": 2}, map[string]refusalPlace{"OAK_UNSUPPORTED_X": {2, notReached, " "}}, "recorded without the check or the reason"},
	}
	for _, tt := range cases {
		problems := refusalProblems("name", tt.found, tt.record)
		switch {
		case tt.want == "" && len(problems) != 0:
			t.Errorf("%s: %v", tt.name, problems)
		case tt.want != "" && (len(problems) != 1 || !strings.Contains(problems[0], tt.want)):
			t.Errorf("%s: want the one problem %q, got %v", tt.name, tt.want, problems)
		}
	}
}

// refusalProblems compares what the source holds with a record.
func refusalProblems(kind string, found map[string]int, recorded map[string]refusalPlace) []string {
	var problems []string
	for key, count := range found {
		place, known := recorded[key]
		switch {
		case !known:
			problems = append(problems, fmt.Sprintf("the %s %q is not recorded: say which check refuses its program first, or why no program reaches it", kind, key))
		case place.sites != count:
			problems = append(problems, fmt.Sprintf("the %s %q is written at %d sites, and %d are recorded", kind, key, count, place.sites))
		}
	}
	for key, place := range recorded {
		if _, present := found[key]; !present {
			problems = append(problems, fmt.Sprintf("the %s %q is recorded and the source no longer writes it: take the record out", kind, key))
		}
		if strings.TrimSpace(place.why) == "" {
			problems = append(problems, fmt.Sprintf("the %s %q is recorded without the check or the reason", kind, key))
		}
	}
	sort.Strings(problems)
	return problems
}

// emitterSources parses the Go files of the emitter that are not tests.
func emitterSources(t *testing.T, dir string) []*ast.File {
	t.Helper()
	paths, err := filepath.Glob(filepath.Join(dir, "*.go"))
	if err != nil {
		t.Fatal(err)
	}
	var files []*ast.File
	set := token.NewFileSet()
	for _, path := range paths {
		if strings.HasSuffix(path, "_test.go") {
			continue
		}
		file, err := parser.ParseFile(set, path, nil, 0)
		if err != nil {
			t.Fatal(err)
		}
		files = append(files, file)
	}
	return files
}

var failClosedSpelling = regexp.MustCompile(`OAK_[A-Z][A-Z0-9_]*`)

// refusalSites reads the names and the messages off the source. A name is
// counted once for each string literal that spells it; the list of
// prefixes itself is not a site. A message is the first string literal of
// an error that is appended to globalErrors, or of an error whose message
// begins with the emitter's name.
func refusalSites(t *testing.T, files []*ast.File) (names, messages map[string]int) {
	t.Helper()
	names, messages = map[string]int{}, map[string]int{}
	isPrefix := map[string]bool{}
	for _, prefix := range FailClosedPrefixes {
		isPrefix[prefix] = true
	}
	literal := func(node ast.Node) (string, bool) {
		lit, ok := node.(*ast.BasicLit)
		if !ok || lit.Kind != token.STRING {
			return "", false
		}
		text, err := strconv.Unquote(lit.Value)
		return text, err == nil
	}
	firstLiteral := func(node ast.Node) string {
		found := ""
		ast.Inspect(node, func(n ast.Node) bool {
			if text, ok := literal(n); ok && found == "" {
				found = text
			}
			return found == ""
		})
		return found
	}
	record := func(message string) {
		for part := range emitterErrors {
			if strings.Contains(message, part) {
				messages[part]++
				return
			}
		}
		messages[message]++
	}
	for _, file := range files {
		appended := map[ast.Node]bool{}
		ast.Inspect(file, func(n ast.Node) bool {
			call, isCall := n.(*ast.CallExpr)
			if !isCall || len(call.Args) != 2 {
				return true
			}
			if fn, isName := call.Fun.(*ast.Ident); !isName || fn.Name != "append" {
				return true
			}
			if sel, isSel := call.Args[0].(*ast.SelectorExpr); !isSel || sel.Sel.Name != "globalErrors" {
				return true
			}
			appended[call.Args[1]] = true
			record(firstLiteral(call.Args[1]))
			return true
		})
		ast.Inspect(file, func(n ast.Node) bool {
			if n == nil {
				return true
			}
			if appended[n] {
				// Counted above, where it is appended.
				return false
			}
			text, ok := literal(n)
			if !ok {
				return true
			}
			if strings.HasPrefix(text, "codegen: ") {
				record(text)
			}
			for _, name := range failClosedSpelling.FindAllString(text, -1) {
				if isPrefix[name] {
					continue
				}
				for _, prefix := range FailClosedPrefixes {
					if strings.HasPrefix(name, prefix) {
						names[name]++
						break
					}
				}
			}
			return true
		})
	}
	return names, messages
}

// cStageSource returns the text of the function that runs the emitter for
// a compilation.
func cStageSource(t *testing.T) string {
	t.Helper()
	text, err := os.ReadFile(filepath.Join("..", "compiler", "compilation.go"))
	if err != nil {
		t.Fatal(err)
	}
	source := string(text)
	start := strings.Index(source, "func (comp Compilation) emitC(")
	if start < 0 {
		t.Fatal("compiler/compilation.go has no emitC: the C stage moved, and this test with it")
	}
	end := strings.Index(source[start+1:], "\nfunc ")
	if end < 0 {
		return source[start:]
	}
	return source[start : start+1+end]
}
