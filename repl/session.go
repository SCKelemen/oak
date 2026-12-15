package repl

// Module-aware REPL sessions (docs/spec/83-modules.md section 10). A session
// is an in-memory root package compiled through the same pipeline as a
// build: imports resolve through the module enclosing the working directory
// (`oak.mod`), every input is checked by the type, borrow, and discipline
// gates, and expressions are evaluated by the tree-walking evaluator over the
// elaborated program. The REPL therefore sees packages, `pub`, sealed
// imports, and derived declarations exactly as the compiler does; it never
// invents a second module system.

import (
	"fmt"
	"sort"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/target"
	"github.com/SCKelemen/oak/typechecker"
)

// The session wraps an expression in a top-level binding so the checker
// types it and the evaluator produces it. The wrapper is text, and text can
// spell only a name that an input can spell too, so sessionValueText is the
// name in the text alone: the session says where it wrote it
// (compiler.WithSessionValue), and the compilation declares the binding as
// compiler.SessionValueName, which no input can hold. A session that
// declares `oak_repl_value` itself is then a session like any other, and
// an expression reads what the session declared (library request D83).
const (
	sessionValueText = "oak_repl_value"
	sessionFile      = "repl.oak"
)

// Session accumulates imports and declarations and evaluates expressions
// against them.
type Session struct {
	// ModuleDir is the directory whose enclosing oak.mod resolves imports
	// (the working directory by default).
	ModuleDir string
	IntSize   int
	PtrSize   int
	// Strict checks the session under the strict discipline profile, where
	// every recorded assumption is a rejection (docs/spec/85-discipline.md).
	Strict bool

	imports      []string
	declarations []string
	// control is what the session holds over the evaluation in progress:
	// it can be asked to stop, and its calls nest only so deep.
	control object.Control
}

// maxCallDepth bounds the calls in progress in a session's evaluation: the
// calls that have not returned and were not made in tail position. The
// interpreter runs such a call on its own stack, about 8 KB of it for a
// function of one conditional, and the process ends with Go's `fatal
// error: stack overflow` when a gigabyte is spent. The bound keeps the
// stack under a tenth of that. A call in tail position takes no stack and
// is not counted, so a tail recursion of any length runs
// (docs/spec/85-discipline.md section 2).
//
// The bound is a backstop. The discipline gate, which every input passes,
// admits no recursion outside tail position (OAK-D0101), so the calls in
// progress of a checked session are no more than its functions; only a
// recursion that gate did not see would reach the bound, and it is then an
// error and not the end of the session.
const maxCallDepth = 10_000

// Interrupt asks the evaluation in progress to stop: Submit then returns
// ErrInterrupted. A loop without an end stops at its next iteration and a
// recursion at its next call, a tail call too (object.Control). It may be
// called from any goroutine. The Submit it stops takes it, and the next
// one starts without it; with no Submit in progress it stops the next.
func (s *Session) Interrupt() {
	s.control.Interrupt()
}

// NewSession starts an empty session rooted at moduleDir. Its machine-sized
// types take the host target's data model (docs/spec/90-backend.md §2a), so
// an expression evaluates to what `oak build` and `oak prove` give the same
// text; `:intsize` and `:ptrsize` override it for the session.
func NewSession(moduleDir string) *Session {
	intBits, ptrBits := target.Host().DataModel()
	return &Session{ModuleDir: moduleDir, IntSize: intBits, PtrSize: ptrBits}
}

// Reset forgets every import and declaration.
func (s *Session) Reset() {
	s.imports, s.declarations = nil, nil
}

// Outcome is what one input produced.
type Outcome struct {
	// Value is the evaluated expression, nil for declarations and imports.
	Value object.Object
	// Type is the checked type of the expression (or of the declaration's
	// binding when it has one).
	Type typechecker.Type
	// Committed reports whether the input was added to the session.
	Committed bool
	// Text is Value as the session prints it: read at its checked type, so
	// that an unsigned integer is unsigned wherever it stands in the value
	// (display.go).
	Text string
}

// Submit checks one input against the session. An input is import
// statements, declarations, or declarations followed by one trailing
// expression (or a lone expression). Imports and declarations that pass every
// gate join the session; the expression is checked, evaluated, and reported
// without being kept.
func (s *Session) Submit(input string) (Outcome, error) {
	program, err := parseSource(input)
	if err != nil {
		return Outcome{}, err
	}
	if len(program.Statements) == 0 {
		return Outcome{}, nil
	}
	var imports, declarations []string
	expression := ""
	last := program.Statements[len(program.Statements)-1]
	prefix := input
	if exprStmt, isExpr := last.(*ast.ExpressionStatement); isExpr {
		start := exprStmt.Token.ByteStart
		if start < 0 || start > len(input) {
			return Outcome{}, fmt.Errorf("cannot locate the expression in the input")
		}
		expression = strings.TrimSpace(input[start:])
		prefix = input[:start]
	}
	importCount, declarationCount := 0, 0
	for _, stmt := range program.Statements {
		switch stmt.(type) {
		case *ast.ImportStatement:
			importCount++
		case *ast.ExpressionStatement:
		default:
			declarationCount++
		}
	}
	if importCount != 0 && declarationCount != 0 {
		return Outcome{}, fmt.Errorf("submit imports and declarations as separate inputs")
	}
	if text := strings.TrimSpace(prefix); text != "" {
		if importCount != 0 {
			imports = append(imports, text)
		} else {
			declarations = append(declarations, text)
		}
	}
	source, valueAt := s.compose(imports, declarations, expression)
	// The strict profile judges declarations; an expression's wrapper
	// binding is runtime-initialized by construction and is checked in the
	// default profile.
	model, err := s.compileWith(source, valueAt, s.Strict && expression == "")
	if err != nil {
		return Outcome{}, err
	}
	outcome := Outcome{}
	if expression == "" {
		s.imports = append(s.imports, imports...)
		s.declarations = append(s.declarations, declarations...)
		outcome.Committed = true
		if name := declarationBinding(last); name != "" {
			if scheme, ok := model.TypeChecker.Env().Get(name); ok && scheme != nil {
				outcome.Type = scheme.Type
			}
		}
		return outcome, nil
	}
	if scheme, ok := model.TypeChecker.Env().Get(compiler.SessionValueName()); ok && scheme != nil {
		outcome.Type = scheme.Type
	}
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	s.control.MaxDepth = maxCallDepth
	env.SetControl(&s.control)
	result := evaluator.Eval(model.Tree.Root, env)
	if s.control.Interrupted() {
		// The interrupt was for this input.
		s.control.Begin()
		return outcome, ErrInterrupted
	}
	if result != nil && result.Type() == object.ERROR_OBJ {
		return outcome, fmt.Errorf("%s", result.Inspect())
	}
	if value, ok := env.Get(compiler.SessionValueName()); ok {
		outcome.Value = value
		outcome.Text = display(value, outcome.Type, model.TypeChecker, s.IntSize, s.PtrSize)
	}
	return outcome, nil
}

// TypeOf checks an expression or type expression against the session.
func (s *Session) TypeOf(text string) (typechecker.Type, error) {
	source, valueAt := s.compose(nil, nil, text)
	model, err := s.compileWith(source, valueAt, false)
	if err != nil {
		return nil, err
	}
	if scheme, ok := model.TypeChecker.Env().Get(compiler.SessionValueName()); ok && scheme != nil {
		return scheme.Type, nil
	}
	return nil, fmt.Errorf("unknown type")
}

// Source is the session as a package file: imports first, then declarations.
func (s *Session) Source() string {
	source, _ := s.compose(nil, nil, "")
	return source
}

// compose writes the session's source with the inputs given, and the
// expression, if there is one, as the initial value of a binding at its
// end. valueAt is the byte offset of that binding's name, or -1.
func (s *Session) compose(imports, declarations []string, expression string) (source string, valueAt int) {
	var out strings.Builder
	all := append(append([]string(nil), s.imports...), imports...)
	for _, imp := range all {
		out.WriteString(imp)
		out.WriteString("\n")
	}
	for _, decl := range s.declarations {
		out.WriteString(decl)
		out.WriteString("\n\n")
	}
	for _, decl := range declarations {
		out.WriteString(decl)
		out.WriteString("\n\n")
	}
	valueAt = -1
	if expression != "" {
		valueAt = out.Len()
		fmt.Fprintf(&out, "%s := %s\n", sessionValueText, expression)
	}
	return out.String(), valueAt
}

// parseSource parses an input as Oak source: a directive is not source.
func parseSource(input string) (*ast.Program, error) {
	p := parser.New(scanner.New(input))
	program := p.ParseProgram()
	var errs []*diagnostic.Diagnostic
	for _, d := range p.Diagnostics() {
		if d.Severity == diagnostic.SeverityError {
			errs = append(errs, d)
		}
	}
	if len(errs) != 0 {
		return nil, syntaxErrors(errs)
	}
	return program, nil
}

func declarationBinding(stmt ast.Statement) string {
	switch node := stmt.(type) {
	case *ast.FunctionStatement:
		if node.Name != nil {
			return node.Name.Value
		}
	case *ast.VariableDeclaration:
		if node.Name != nil {
			return node.Name.Value
		}
	}
	return ""
}

// compilation is the session's source as an in-memory root package. A
// session keeps the statements it was given, an assignment or a loop, among
// its declarations, and the evaluator runs them in order each time an
// expression is evaluated, so the compilation admits statements at the top
// level, which a source file may not hold (docs/spec/83-modules.md sections
// 2 and 10). And a session imports a package in one input and uses it in a
// later one, so the compilation waives the unused-import rule for the
// session's own source (sections 3.3 and 10).
func (s *Session) compilation(source string) compiler.Compilation {
	return compiler.New().
		WithSessionSources(s.ModuleDir, map[string]string{sessionFile: source}).
		WithTopLevelStatements().
		WithImportsBeforeUse().
		WithPlatformSizes(s.IntSize, s.PtrSize)
}

// compileWith compiles the session's source. valueAt is where compose
// wrote the binding of an expression, or -1.
func (s *Session) compileWith(source string, valueAt int, strict bool) (*compiler.SemanticModel, error) {
	comp := s.compilation(source)
	if valueAt >= 0 {
		comp = comp.WithSessionValue(sessionFile, valueAt)
	}
	if strict {
		comp = comp.WithProfile("strict")
	}
	return comp.SemanticModel().Get()
}

// Obligations lists what the checker could not discharge for the session
// program: the recorded assumptions and warnings every phase left standing
// (unsafe admissions, unbounded loops, unlowered tail cycles, runtime-
// initialized globals, ...). These are the inputs a proof-aware step would
// hand to Lean; the REPL surfaces them, it does not prove them.
func (s *Session) Obligations() ([]*diagnostic.Diagnostic, error) {
	if len(s.imports) == 0 && len(s.declarations) == 0 {
		return nil, nil
	}
	model, err := s.compilation(s.Source()).SemanticModel().Get()
	if err != nil {
		return nil, err
	}
	var open []*diagnostic.Diagnostic
	for _, d := range model.Diagnostics {
		if d != nil && d.Severity != diagnostic.SeverityError {
			open = append(open, d)
		}
	}
	sort.SliceStable(open, func(i, j int) bool {
		if open[i].Code != open[j].Code {
			return open[i].Code < open[j].Code
		}
		return open[i].Range.Start.Line < open[j].Range.Start.Line
	})
	return open, nil
}

// Law describes where a recorded obligation is modeled and what discharges
// it: the REPL's `:lean` hands the reader to the governing Lean module.
type Law struct {
	Module    string
	Statement string
	Discharge string
}

// laws maps recorded-assumption codes to their governing formal law.
var laws = map[string]Law{
	"OAK-D0103": {"Oak.BoundedLoop", "the canonical counter loop has a static iteration bound", "rewrite the loop in the canonical counter shape, or prove a ranking function for it"},
	"OAK-D0102": {"Oak.Discipline", "a rank certificate bounds stack depth and forces cycles to be tail-only", "make the cycle same-signature tail calls so the backend lowers it to a trampoline"},
	"OAK-B0110": {"Oak.Unsafe", "an unsafe assumption discharges exactly its own writable-disjointness obligation", "prove the regions disjoint statically, or keep the unsafe block and audit the recorded admission"},
	"OAK-B0109": {"Oak.Escape", "an escaping borrow of a scope-local owner dangles", "return an owned value; region-indexed signatures are the recorded headroom"},
	"OAK-T0501": {"Oak constitution (no hidden work)", "static storage is initialized before any code runs", "initialize at the top of main, or make the initializer a compile-time constant"},
	"OAK-T0202": {"Oak.PatternAnalysis", "a redundant arm is subsumed by earlier arms", "remove the arm"},
	"OAK-T0203": {"Oak.PatternAnalysis", "an impossible arm has no reachable case", "remove the arm"},
}

// LawFor returns the governing law of an obligation code, if modeled.
func LawFor(code string) (Law, bool) {
	law, ok := laws[code]
	return law, ok
}
