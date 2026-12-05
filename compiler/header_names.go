package compiler

// A name of the program that a header of the unit defines as a macro
// (docs/spec/90-backend.md, "C identifier mangling"; library request D73).
//
// The C backend writes a value's name as the program spelled it, and the
// unit asks its own C compiler, with one line for each such name, whether
// a header it includes defines the name as an object-like macro
// (codegen/name_stops.go). Which names those are is a fact of the target's
// headers: no stage before the C compiler knows it, so `oak vet` accepts
// the program, and the refusal is the C stage's. The C stage reads the
// name out of the C compiler's words, asks the preprocessor for the
// definition, and reports the diagnostic of this file in place of those
// words: where the program declares the name, what the name is there, and
// what the header makes of it.
//
// The condition is one of the compiled C lane and of one target. `oak
// prove`, the REPL and a link by the Oak assembler alone write no C and
// are not held to it, and a body the native backend lowers is not written
// in C, so its names have no line.

import (
	"bufio"
	"bytes"
	"fmt"
	"io"
	"sort"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/codegen"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/lsp"
	"github.com/SCKelemen/oak/modules"
)

// CodeHeaderName reports a name of the program that the unit writes as
// the program spelled it and that a header of the unit defines as an
// object-like macro (docs/spec/90-backend.md, "C identifier mangling").
const CodeHeaderName = "OAK-C0601"

// headerNamesPhase is the phase of a refusal that consists of such names.
const headerNamesPhase = "names"

// HeaderMacro is what the preprocessor of a unit says of one name: its
// definition as the header writes it, and where the definition stands.
type HeaderMacro struct {
	// Name is the name as the unit spells it.
	Name string
	// Definition is the replacement text; Defined says that the
	// preprocessor listed a definition at all.
	Defined    bool
	Definition string
	// File is the file the preprocessor names for the definition:
	// a header's path, "<built-in>" for a macro the C compiler
	// predefines, "<command line>" for one its arguments define. Line is
	// the line in it, 0 when it is not known.
	File string
	Line int
}

// ReadHeaderMacros reads a unit as its preprocessor writes it with the
// macro definitions kept in place (`-E -dD`), and returns, for each of
// names, the definition in effect where the stop lines of the unit begin.
// The preprocessor's output holds a line marker, `# <line> "<file>"`,
// wherever the file or the line changes, and a `#define` or an `#undef`
// where the unit or a header has one.
func ReadHeaderMacros(preprocessed io.Reader, names []string) map[string]HeaderMacro {
	wanted := make(map[string]bool, len(names))
	for _, name := range names {
		wanted[name] = true
	}
	found := make(map[string]HeaderMacro)
	file, line := "", 0
	scanner := bufio.NewScanner(preprocessed)
	scanner.Buffer(make([]byte, 0, 64*1024), 16*1024*1024)
	for scanner.Scan() {
		text := scanner.Text()
		if codegen.NameStopsBegin(text) {
			break
		}
		if markedFile, markedLine, isMarker := lineMarker(text); isMarker {
			file, line = markedFile, markedLine
			continue
		}
		at := line
		line++
		if rest, isDefine := strings.CutPrefix(text, "#define "); isDefine {
			name, definition := rest, ""
			if end := strings.IndexAny(rest, " \t("); end >= 0 {
				name, definition = rest[:end], strings.TrimSpace(rest[end:])
			}
			if wanted[name] {
				found[name] = HeaderMacro{Name: name, Defined: true, Definition: definition, File: file, Line: at}
			}
			continue
		}
		if rest, isUndef := strings.CutPrefix(text, "#undef "); isUndef {
			delete(found, strings.TrimSpace(rest))
		}
	}
	return found
}

// lineMarker reads `# <line> "<file>" <flags>`, the preprocessor's line
// marker, and the `#line <line> "<file>"` a compiler may write instead.
func lineMarker(text string) (file string, line int, isMarker bool) {
	rest, marked := strings.CutPrefix(text, "# ")
	if !marked {
		if rest, marked = strings.CutPrefix(text, "#line "); !marked {
			return "", 0, false
		}
	}
	digits := 0
	for digits < len(rest) && rest[digits] >= '0' && rest[digits] <= '9' {
		line = line*10 + int(rest[digits]-'0')
		digits++
	}
	if digits == 0 {
		return "", 0, false
	}
	rest = strings.TrimSpace(rest[digits:])
	if !strings.HasPrefix(rest, `"`) {
		return "", 0, false
	}
	end := strings.LastIndex(rest, `"`)
	if end <= 0 {
		return "", 0, false
	}
	return rest[1:end], line, true
}

// HeaderNames is the C stage's finding before it is placed in the
// program: the names the C compiler stopped at, each with what the
// preprocessor says of it. It is an error by itself, for a caller that has
// only the emitted text; CBuildOutput.RefuseHeaderNames makes it the
// diagnostics of the program.
type HeaderNames struct {
	// Target is the target of the build, as os/arch.
	Target string
	// Macros are the names, in the order of the names.
	Macros []HeaderMacro
}

func (e *HeaderNames) Error() string {
	return (&DiagnosticError{Phase: headerNamesPhase, Diagnostics: headerNameDiagnostics(nil, e)}).Error()
}

// StoppedAtHeaderNames reads the words of a C compiler that stopped at a
// file which holds a unit, for the names of the program it stopped at
// (codegen.StoppedNames), and asks the preprocessor, once, what each of
// them is defined as and where. file is the C file's name as the compiler
// prints it, text what the file holds, and preprocess runs the same
// compiler over the file with `-E -dD`, which writes it with every
// `#define` in its place under the line marker of the header that has it.
// The result is nil when the compiler stopped at no name of the program:
// the failure is then its own to explain. A preprocessor that does not
// answer leaves the names without their definitions.
//
// Every command that compiles a unit by itself reads the C compiler's
// words through this function: the C stage of `oak build`, `oak run` and
// `oak install` (cbuild.go), and the runner of `oak test`, whose file holds
// the unit inside its harness (testrunner/native.go).
func StoppedAtHeaderNames(words, file, text, target string, preprocess func() ([]byte, error)) *HeaderNames {
	names := codegen.StoppedNames(words, file, text)
	if len(names) == 0 {
		return nil
	}
	macros := map[string]HeaderMacro{}
	if listed, err := preprocess(); err == nil {
		macros = ReadHeaderMacros(bytes.NewReader(listed), names)
	}
	return &HeaderNames{Target: target, Macros: SortedHeaderMacros(macros, names)}
}

// RefuseHeaderNames places the names a C compiler stopped at in the
// program of this compilation, for a command that compiled the unit
// without the output of the stage that emitted it (the runner of
// `oak test` takes the unit's text alone). The program is lowered again
// for its declarations; where that fails the names are reported without a
// place.
func (comp Compilation) RefuseHeaderNames(names *HeaderNames) error {
	var root *ast.Program
	if lowered, err := comp.Lower().Get(); err == nil && lowered != nil {
		root = lowered.Root
	}
	return &DiagnosticError{Phase: headerNamesPhase, Diagnostics: headerNameDiagnostics(root, names)}
}

// RefuseHeaderNames gives the error of a C stage its place in the
// program. An error that holds the names a C compiler stopped at
// (HeaderNames) becomes one diagnostic for each name, at the first
// declaration of the name in the program this output was emitted from;
// any other error is returned as it is.
func (out CBuildOutput) RefuseHeaderNames(err error) error {
	names, isNames := err.(*HeaderNames)
	if !isNames {
		return err
	}
	return &DiagnosticError{Phase: headerNamesPhase, Diagnostics: headerNameDiagnostics(out.root, names)}
}

// headerNameDiagnostics makes the diagnostics of a finding. root is the
// program the unit was emitted from, nil when the caller has none: a name
// is then reported without a place.
func headerNameDiagnostics(root *ast.Program, names *HeaderNames) []*diagnostic.Diagnostic {
	wanted := make(map[string]bool, len(names.Macros))
	for _, macro := range names.Macros {
		wanted[macro.Name] = true
	}
	sites := declarationsOfNames(root, wanted)
	diagnostics := make([]*diagnostic.Diagnostic, 0, len(names.Macros))
	for _, macro := range names.Macros {
		site, declared := sites[macro.Name]
		what := "the name " + macro.Name
		if declared {
			what = site.what
		}
		title := what + " is a macro of a header of this unit"
		if macro.Defined {
			title += ": #define " + macro.Name
			if macro.Definition != "" {
				title += " " + macro.Definition
			}
		}
		var d *diagnostic.Diagnostic
		switch {
		case declared && site.node != nil:
			d = diagnostic.NewDiagnosticFromNodeWithCode(site.node, "compiler", CodeHeaderName, title)
		case declared:
			d = diagnostic.NewDiagnosticFromTokenWithCode(&site.field.Token, "compiler", CodeHeaderName, title)
			d.Package, d.File = diagnostic.TokenOrigin(&site.field.Token)
		default:
			d = diagnostic.NewDiagnosticWithCode(lsp.Range{}, "compiler", CodeHeaderName, title)
		}
		// The name, the definition and the header's path are written as
		// the program and the header write them.
		d.AsWritten = true
		target := ""
		if names.Target != "" {
			target = " for " + names.Target
		}
		switch {
		case !macro.Defined:
			d.AddNote("the C compiler" + target + " replaces the name with a macro's text; the preprocessor did not list its definition")
		case macro.File == "<built-in>":
			d.AddNote("the C compiler" + target + " defines the macro itself")
		case macro.File == "<command line>":
			d.AddNote("the arguments of the C compiler" + target + " define the macro")
		case macro.File != "" && macro.Line > 0:
			d.AddNote(fmt.Sprintf("the macro is defined at %s:%d, which the generated C includes%s", macro.File, macro.Line, target))
		case macro.File != "":
			d.AddNote(fmt.Sprintf("the macro is defined in %s, which the generated C includes%s", macro.File, target))
		}
		d.AddNote("the C backend writes a value's name as the program spells it, and the C preprocessor replaces a macro's name wherever it stands; which names the headers define is a fact of the target")
		d.AddHelp("spell the name another way")
		diagnostics = append(diagnostics, d)
	}
	return diagnostics
}

// nameSite is the first declaration of a name in a program: the node that
// declares it, or the field for a field of a record, and what the name is
// there, in the words of a diagnostic.
type nameSite struct {
	node  ast.Node
	field *ast.RecordField
	what  string
	rank  int
}

// declarationsOfNames finds, for each name of wanted, the declaration of a
// value under that spelling that a reader of the program should be shown:
// one of the root package before one of a package it imports, and the
// first in the order of the program among those. The names are those the C
// emitter wrote as the program spelled them (codegen.CSpelling of the
// program's name), so a declaration is matched by its spelling in C.
func declarationsOfNames(root *ast.Program, wanted map[string]bool) map[string]nameSite {
	sites := make(map[string]nameSite)
	if root == nil || len(wanted) == 0 {
		return sites
	}
	order := 0
	// library says that the declarations now walked are those of an
	// imported package or of the library: they are shown only for a name
	// the root package does not declare.
	library := false
	record := func(name string, node ast.Node, field *ast.RecordField, what string) {
		spelled := codegen.CSpelling(ast.SourceSpelling(name))
		if !wanted[spelled] {
			return
		}
		order++
		rank := order
		if library {
			rank += 1 << 30
		}
		if seen, isSeen := sites[spelled]; isSeen && seen.rank <= rank {
			return
		}
		sites[spelled] = nameSite{node: node, field: field, what: fmt.Sprintf(what, ast.SourceSpelling(name)), rank: rank}
	}
	parameters := func(owner string, list []*ast.FunctionParameter, what string) {
		for _, parameter := range list {
			if parameter != nil && parameter.Name != nil {
				record(parameter.Name.Value, parameter.Name, nil, what+owner)
			}
		}
	}
	for _, statement := range root.Statements {
		switch declaration := statement.(type) {
		case *ast.VariableDeclaration:
			if declaration.Name != nil {
				library = !declaredByRoot(declaration.Name)
				record(declaration.Name.Value, declaration.Name, nil, "the top-level binding %s")
			}
		case *ast.ADTType:
			if declaration.Name == nil {
				continue
			}
			library = !declaredByRoot(declaration.Name)
			typeName := sourceName(declaration.Name.Value)
			if shape, isRecord := recordShape(declaration); isRecord {
				for i := range shape.FieldOrder {
					record(shape.FieldOrder[i].Name, nil, &shape.FieldOrder[i], "the field %s of "+typeName)
				}
				continue
			}
			if declaration.Refinement != nil {
				continue
			}
			for _, variant := range declaration.Variants {
				if variant != nil && variant.Name != nil && variant.Payload != nil {
					record(variant.Name.Value, variant.Name, nil, "the variant %s of "+typeName+", whose name the C backend gives its payload,")
				}
			}
		}
	}
	for _, statement := range root.Statements {
		function, isFunction := statement.(*ast.FunctionStatement)
		if !isFunction || function.Name == nil {
			continue
		}
		library = !declaredByRoot(function.Name)
		owner := " of " + sourceName(function.Name.Value)
		if function.Receiver != nil && function.Receiver.Name != nil {
			record(function.Receiver.Name.Value, function.Receiver.Name, nil, "the receiver %s"+owner)
		}
		parameters(owner, function.Parameters, "the parameter %s")
		if function.Body == nil {
			continue
		}
		walkLoweredNodes(function.Body, func(node ast.Node) {
			switch inner := node.(type) {
			case *ast.VariableDeclaration:
				if inner.Name != nil {
					record(inner.Name.Value, inner.Name, nil, "the local %s"+owner)
				}
			case *ast.BindingPattern:
				if inner.Name != nil {
					record(inner.Name.Value, inner.Name, nil, "the binder %s of a match arm"+owner)
				}
			case *ast.QuantifierExpression:
				parameters(owner, inner.Binders, "the binder %s of a quantifier")
			case *ast.FunctionLiteral:
				parameters(owner, inner.Parameters, "the parameter %s of a function literal")
			case *ast.FunctionStatement:
				if inner.Name != nil {
					parameters(" of "+sourceName(inner.Name.Value), inner.Parameters, "the parameter %s")
				}
			}
		})
	}
	return sites
}

// declaredByRoot reports a top-level declaration of the root package: not
// one of an imported package, whose name the elaborator qualified, and not
// one of the library's prelude, whose tokens carry the prelude's package
// (compiler/stdlib.go).
func declaredByRoot(name *ast.Identifier) bool {
	if _, _, qualified := modules.Demangle(name.Value); qualified {
		return false
	}
	return !strings.HasPrefix(name.Token.SemanticContext, "std#")
}

// sourceName is a declaration's name as the program wrote it: without the
// package the elaborator qualified it with, and without the internal
// spelling of a builtin's name or of an instance.
func sourceName(name string) string {
	if _, declared, qualified := modules.Demangle(name); qualified {
		name = declared
	}
	return ast.SourceSpelling(name)
}

// SortedHeaderMacros puts the macros of a finding in the order of their
// names, the order a refusal lists them in.
func SortedHeaderMacros(macros map[string]HeaderMacro, names []string) []HeaderMacro {
	sorted := make([]HeaderMacro, 0, len(names))
	for _, name := range names {
		macro, listed := macros[name]
		if !listed {
			macro = HeaderMacro{Name: name}
		}
		sorted = append(sorted, macro)
	}
	sort.Slice(sorted, func(i, j int) bool { return sorted[i].Name < sorted[j].Name })
	return sorted
}
