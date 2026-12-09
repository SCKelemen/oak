package compiler

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"testing"
)

// The payload of a variant takes the arguments of an instance in the order
// its variant's result names the parameters (docs/spec/30-adts-patterns.md
// section 9.4, typechecker/payload_arguments.go). Every reader that paired
// a declaration's parameters with an instance's arguments by their places
// was wrong for a result that moves a parameter: the layout, the zero
// value, the domain a theorem decider quantifies over, the value types,
// what a value borrows, which type contains itself by value. Each was
// found one at a time, by a program.
//
// This register is the list they are on. A function that reads the
// parameters of a sum type's declaration together with its variants or its
// payloads is a reader, in whichever directory of the repository it is
// written. Each one is named here with how it comes to the payload of an
// instance:
//
//   - rule: it asks the rule for the order (ResultArgumentPlaces and what
//     is built on it);
//   - equations: it asks the checker's equations of the variant's result
//     (variantIndexBindings), which the rule agrees with for every variant
//     an instance has (typechecker.TestPayloadArgumentsAreTheEquations);
//   - none: it reads the declaration and pairs no parameter with an
//     argument, for the reason given.
//
// The test reads the sources of every directory. What builds a declaration
// from its text and what prints one for a person are readers of the kind
// `none`, each with its reason, and not directories left unread: a
// function that pairs can be written wherever a declaration can be seen,
// in a hover of the language server as in a judgment of the checker. A
// reader that is not named fails the test, and so does one named `rule` or
// `equations` that no longer asks. The test does not decide whether a
// function pairs by place: a new reader is read by the one who adds it,
// and named with what it does.

// payloadReaderKind is how a reader comes to the payload of an instance.
type payloadReaderKind int

const (
	readerAsksTheRule payloadReaderKind = iota
	readerAsksTheEquations
	readerPairsNothing
)

// asksTheRule and asksTheEquations are the calls that make a reader one of
// the kind.
var (
	asksTheRule      = []string{"ResultArgumentPlaces", "VariantArgumentPlaces", "payloadBindings", "payloadArguments", "payloadArgumentPlaces", "MovedPayloadArguments", "MovedPayloadArgumentSyntax", "firstVariantBindings"}
	asksTheEquations = []string{"variantIndexBindings", "variantPayloadType"}
)

// payloadReaders is the register: "<directory>: <receiver>.<function>".
var payloadReaders = map[string]struct {
	kind payloadReaderKind
	why  string
}{
	// The checker.
	"typechecker: TypeChecker.ADTVariants":                   {readerAsksTheEquations, "the payload types an equality compares"},
	"typechecker: TypeChecker.ADTVariantsOf":                 {readerAsksTheEquations, "the payload types an equality compares, at an instance"},
	"typechecker: TypeChecker.QuantifierDomainReason":        {readerAsksTheEquations, "a quantifier's domain; a declaration with parameters is none"},
	"typechecker: TypeChecker.checkVariantExpression":        {readerAsksTheEquations, "the type of a construction"},
	"typechecker: TypeChecker.zeroExcludedVariant":           {readerAsksTheEquations, "the zero value of an instance that excludes its first variant (OAK-T0303)"},
	"typechecker: TypeChecker.checkIndexedPayloads":          {readerAsksTheRule, "the payload by the equations against the payload in the layout (OAK-T0304)"},
	"typechecker: TypeChecker.checkRecursiveValueTypes":      {readerAsksTheRule, "which arguments a declaration stores by value (OAK-T0902)"},
	"typechecker: TypeChecker.heldTypeParameters":            {readerAsksTheRule, "which arguments must be value types (OAK-T0901)"},
	"typechecker: TypeChecker.zeroContainsCallable":          {readerAsksTheRule, "a function in the zero value (OAK-T0801)"},
	"typechecker: TypeChecker.zeroOutsideRefinement":         {readerAsksTheRule, "a refinement the zero value is outside (OAK-T0602)"},
	"typechecker: TypeEnvironment.BorrowPaths":               {readerAsksTheRule, "the views and spans a value carries"},
	"typechecker: TypeEnvironment.containsBorrowStorage":     {readerAsksTheRule, "whether a value holds a borrow"},
	"typechecker: TypeChecker.CheckProgram":                  {readerPairsNothing, "declares each declaration's parameters and variants"},
	"typechecker: TypeChecker.checkADTType":                  {readerPairsNothing, "checks a declaration and records each variant's result"},
	"typechecker: TypeChecker.collectIndexedDeclarations":    {readerPairsNothing, "which declarations state a constructor result"},
	"typechecker: TypeChecker.checkedResultLacks":            {readerPairsNothing, "the shape of the declaration a program calls Result, which states no result"},
	"typechecker: TypeChecker.boundaryTaggedUnion":           {readerPairsNothing, "a declaration with parameters is no boundary type"},
	"typechecker: TypeChecker.checkRefinementType":           {readerPairsNothing, "a refinement's declaration: one variant, its base"},
	"typechecker: TypeChecker.refinementApplication":         {readerPairsNothing, "a refinement template: one variant, its base, and no result"},
	"typechecker: TypeChecker.specializeRefinementTemplates": {readerPairsNothing, "a refinement template: one variant, its base, and no result"},
	"typechecker: TypeChecker.eraseRegions":                  {readerPairsNothing, "the region parameters of a record template"},
	"typechecker: TypeChecker.instancePayload":               {readerPairsNothing, "looks an instance up by the arguments its caller's bindings name; the bindings are the equations'"},
	"typechecker: constParameterOfSum":                       {readerPairsNothing, "looks for a const parameter of a declaration"},
	"typechecker: findByValueCycle":                          {readerPairsNothing, "follows the arguments checkRecursiveValueTypes found stored, which asks the rule"},
	"typechecker: orderTypeDeclarations":                     {readerPairsNothing, "the order of declarations: every argument of an application counts as named"},

	// The compiler.
	"compiler: specializedInstantiationDeclarations":      {readerAsksTheRule, "the declaration of an instance every stage is handed"},
	"compiler: deriver.instantiate":                       {readerAsksTheRule, "the declaration derive writes its functions from"},
	"compiler: apiLayoutResolver.placeGenericApplication": {readerAsksTheRule, "the layout an API snapshot records"},
	"compiler: newLayoutModel":                            {readerPairsNothing, "collects declarations; an instance comes from specializedInstantiationDeclarations"},
	"compiler: newAPILayoutResolver":                      {readerPairsNothing, "collects templates, refinements and aliases"},
	"compiler: resolvePublicStructLayoutsWithModel":       {readerPairsNothing, "records without parameters"},
	"compiler: resolveGenericStructApplication":           {readerPairsNothing, "a record template's fields, which state no result"},
	"compiler: canonicalGenericStructABI":                 {readerPairsNothing, "a record template's fields, which state no result"},
	"compiler: canonicalADTDeclaration":                   {readerPairsNothing, "the canonical text of a declaration"},
	"compiler: buildADTDefinition":                        {readerPairsNothing, "the semantic definition of a declaration as it is written"},
	"compiler: checkGenericSumInstantiations":             {readerPairsNothing, "asks whether an instance was recorded (OAK-R0305)"},
	"compiler: checkLayoutClaims":                         {readerPairsNothing, "the layout claims of records"},
	"compiler: lawDeciderDeclarations":                    {readerPairsNothing, "passes declarations to the decider; it handles payload arguments for instances"},
	"compiler: codecDeriver.fields":                       {readerPairsNothing, "a record's fields"},
	"compiler: deriver.commandVariants":                   {readerPairsNothing, "the commands of a derived test: a payload with parameters is refused"},
	"compiler: RecordDeclarations":                        {readerPairsNothing, "records without parameters"},
	"compiler: recordTemplates":                           {readerPairsNothing, "counts the parameters of a record template"},

	// The backends that build a declaration for themselves.
	"codegen: CodeGenerator.specializeADT":          {readerAsksTheRule, "the C backend's declaration of an instance"},
	"codegen: CodeGenerator.emitADTType":            {readerPairsNothing, "emits an instance; a declaration with parameters is skipped"},
	"codegen: CodeGenerator.emitADTMatch":           {readerPairsNothing, "finds the instance a match is over; a declaration with parameters is skipped"},
	"codegen: CodeGenerator.emitExpressionFragment": {readerPairsNothing, "finds the instance a constructor is of; a declaration with parameters is skipped"},
	"codegen/lean: specializeADT":                   {readerAsksTheRule, "the Lean extraction's declaration of an instance"},
	"codegen/lean: emitter.orderedTypes":            {readerPairsNothing, "the order types are emitted in; a declaration with parameters is skipped"},

	// The interpreter.
	"evaluator: zeroValue":   {readerAsksTheRule, "the value storage declared without one holds"},
	"evaluator: zeroLeaves":  {readerAsksTheRule, "the size of that value"},
	"evaluator: evalADTType": {readerPairsNothing, "builds a declaration's definition, with each variant's result"},

	// What is handed the declaration of an instance and reads no other.
	"nativegen: generator.adtLayoutOf": {readerPairsNothing, "refuses a declaration with parameters"},
	"asm: oakLowering.unitGuard":       {readerPairsNothing, "a refinement's base and predicate in a unit; a declaration with parameters has no guard there"},
	"prove: declarationsOf":            {readerPairsNothing, "skips a declaration with parameters; instances are ProofSpecializations'"},
	"prove: enumDomains":               {readerPairsNothing, "skips a declaration with parameters"},

	// What builds a declaration from its text, what prints one for a
	// person, and what refuses one.
	"parser: Parser.parseADTType":                   {readerPairsNothing, "builds a declaration from its text"},
	"parser: Parser.parseADTTypeFromName":           {readerPairsNothing, "builds a declaration from its text"},
	"lsp/server: formatADTHeader":                   {readerPairsNothing, "prints a declaration for a person as it is written, each variant with its result"},
	"internal/doccmd: formatADTSignature":           {readerPairsNothing, "prints a standard library declaration for a person as it is written, but for a variant's result, which it leaves out"},
	"experiments/verification-poc/frontend: Export": {readerPairsNothing, "refuses a declaration with parameters"},
}

// payloadReaderDirectories are the directories read: every directory of
// the repository, to any depth, but those the Go tool builds nothing from
// (one named testdata, or whose name begins with a dot or an underscore).
// They are named from the root of the repository, with a slash.
func payloadReaderDirectories(t *testing.T, root string) map[string]string {
	t.Helper()
	directories := map[string]string{}
	err := filepath.WalkDir(root, func(path string, entry os.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if !entry.IsDir() {
			return nil
		}
		if name := entry.Name(); path != root && (name == "testdata" || strings.HasPrefix(name, ".") || strings.HasPrefix(name, "_")) {
			return filepath.SkipDir
		}
		relative, err := filepath.Rel(root, path)
		if err != nil {
			return err
		}
		directories[filepath.ToSlash(relative)] = path
		return nil
	})
	if err != nil {
		t.Fatal(err)
	}
	return directories
}

func TestReadersOfAPayloadAreRegistered(t *testing.T) {
	found := map[string][]string{}
	fset := token.NewFileSet()
	read := 0
	for directory, path := range payloadReaderDirectories(t, "..") {
		entries, err := os.ReadDir(path)
		if err != nil {
			t.Fatal(err)
		}
		sources := 0
		for _, entry := range entries {
			name := entry.Name()
			if entry.IsDir() || !strings.HasSuffix(name, ".go") || strings.HasSuffix(name, "_test.go") {
				continue
			}
			sources++
			file, err := parser.ParseFile(fset, filepath.Join(path, name), nil, 0)
			if err != nil {
				t.Fatal(err)
			}
			for _, declaration := range file.Decls {
				function, isFunction := declaration.(*ast.FuncDecl)
				if !isFunction || function.Body == nil {
					continue
				}
				reads := map[string]bool{}
				var calls []string
				ast.Inspect(function.Body, func(node ast.Node) bool {
					switch n := node.(type) {
					case *ast.SelectorExpr:
						reads[n.Sel.Name] = true
					case *ast.CallExpr:
						switch callee := n.Fun.(type) {
						case *ast.Ident:
							calls = append(calls, callee.Name)
						case *ast.SelectorExpr:
							calls = append(calls, callee.Sel.Name)
						}
					}
					return true
				})
				if !reads["TypeParams"] || !(reads["Variants"] || reads["payloads"]) {
					continue
				}
				key := function.Name.Name
				if function.Recv != nil && len(function.Recv.List) == 1 {
					receiver := function.Recv.List[0].Type
					if pointer, isPointer := receiver.(*ast.StarExpr); isPointer {
						receiver = pointer.X
					}
					if named, isNamed := receiver.(*ast.Ident); isNamed {
						key = named.Name + "." + key
					}
				}
				key = directory + ": " + key
				if _, twice := found[key]; twice {
					t.Errorf("%s is the name of two readers: the register cannot tell them apart", key)
				}
				found[key] = calls
			}
		}
		if sources != 0 {
			read++
		}
	}

	var unregistered []string
	for key, calls := range found {
		entry, registered := payloadReaders[key]
		if !registered {
			unregistered = append(unregistered, key)
			continue
		}
		var asks []string
		switch entry.kind {
		case readerAsksTheRule:
			asks = asksTheRule
		case readerAsksTheEquations:
			asks = asksTheEquations
		default:
			continue
		}
		asked := false
		for _, call := range calls {
			for _, name := range asks {
				asked = asked || call == name
			}
		}
		if !asked {
			t.Errorf("%s is registered as asking %v for the payload of an instance (%s) and calls none of them", key, asks, entry.why)
		}
	}
	sort.Strings(unregistered)
	for _, key := range unregistered {
		t.Errorf("%s reads the parameters of a sum type's declaration with its variants or payloads and is not in payloadReaders: say there how it comes to the payload of an instance. A parameter takes the argument at the place its variant's result names it (typechecker.ResultArgumentPlaces), which is not always its own", key)
	}
	var stale []string
	for key := range payloadReaders {
		if _, is := found[key]; !is {
			stale = append(stale, key)
		}
	}
	sort.Strings(stale)
	for _, key := range stale {
		t.Errorf("%s is in payloadReaders and is no reader any more: take it out", key)
	}
	if t.Failed() {
		return
	}
	counts := map[payloadReaderKind]int{}
	for _, entry := range payloadReaders {
		counts[entry.kind]++
	}
	t.Log(fmt.Sprintf("%d readers in %d directories with Go sources: %d ask the rule, %d the equations, %d pair nothing", len(payloadReaders), read, counts[readerAsksTheRule], counts[readerAsksTheEquations], counts[readerPairsNothing]))
}
