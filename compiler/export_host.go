package compiler

// An export under a symbol the generated C names as the host's
// (docs/spec/92-ffi.md section 2.9.3; library request D73).
//
// An export defines its symbol in the program, and the linker has one
// namespace. A unit that itself names a function of that symbol, meaning
// the host's, is then given the export. Three programs showed it, each
// accepted by `oak vet` and built by every command, each with another
// value than under a symbol nobody else names:
//
//   - `export("write")`, in a program that writes through the host
//     boundary, wrote nothing: the boundary binds the host's `write` by an
//     assembler label, and the label was the program's function;
//   - `export("getentropy")` with the library's types, in a program that
//     fills a buffer from the host's entropy, left the buffer as it was: the
//     unit's text calls `getentropy`;
//   - `export("bzero")` with the library's types, in a program that
//     declares a large array, left the array unfilled: no text of the unit
//     names `bzero`, the C compiler calls it where the unit clears storage.
//
// So the C stage refuses such an export, with OAK-C0602, once the unit is
// emitted. Which symbols a unit names is read off the unit
// (codegen.HostReferences): no list of the host's functions is kept, and
// the names differ from program to program, since a unit holds the host
// sections its program uses. Beside the unit's text there are two sources
// the text does not show: an extern binding that a package of the standard
// library declares, which names a function of the host by the program's
// own form, and the five functions a C compiler may call where a unit
// copies, fills or compares storage (codegen.CCompilerCalls), in a hosted
// unit. A freestanding program is expected to provide those.
//
// An extern binding of the program's own packages is not the host's: it
// names the export, by the export's label (codegen, emitExternPrototype).
//
// A test build has one more text. The harness of `oak test` stands before
// and after the unit in one C file and calls the host by name: fork, poll,
// waitpid. `export("fork")` with the library's types, in a package whose
// one test passes, had the test reported as failing
// (harness:missing-result): the harness's fork was the program's function.
// The unit does not hold that text, so the runner hands it over
// (WithHarness), and it is read as the unit is.
//
// `oak vet` generates no code and has no target, so it does not say this;
// neither does it say the C stage's half of OAK-F0108
// (checkExportInternalNames).

import (
	"fmt"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/codegen"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/target"
)

// CodeHostExport is the diagnostic of an export whose symbol the generated
// C names as a function of the host (docs/spec/15-diagnostics.md).
const CodeHostExport = "OAK-C0602"

// hostExportLine is how much of a line of the generated C a diagnostic
// quotes.
const hostExportLine = 140

// WithHarness returns a compilation whose unit a runner wraps in C text of
// its own: the harness of `oak test`, or of its fuzzing export, which
// shares the unit's file and calls the host by name. An export may not
// define a function that text calls either (OAK-C0602). text is the file
// the runner writes, without the unit.
func (comp Compilation) WithHarness(text string) Compilation {
	comp.harness = text
	return comp
}

func checkHostExports(root *ast.Program, unit, harness string, tgt target.Target) error {
	if root == nil {
		return nil
	}
	var exports []*ast.FunctionStatement
	var symbols []string
	// The extern bindings a package of the standard library declares, by
	// their symbols: the first of each, in the program's order.
	library := map[string]*ast.FunctionStatement{}
	for _, statement := range root.Statements {
		fn, ok := statement.(*ast.FunctionStatement)
		if !ok || fn.Name == nil {
			continue
		}
		switch {
		case fn.ExportSymbol != "":
			exports = append(exports, fn)
			symbols = append(symbols, fn.ExportSymbol)
		case fn.ExternSymbol != "" && declaredByLibrary(fn.Name):
			if _, seen := library[fn.ExternSymbol]; !seen {
				library[fn.ExternSymbol] = fn
			}
		}
	}
	if len(exports) == 0 {
		return nil
	}
	references := codegen.HostReferences(unit, symbols...)
	var wrapped map[string]codegen.HostReference
	if harness != "" {
		wrapped = codegen.HostReferences(harness, symbols...)
	}
	var diags []*diagnostic.Diagnostic
	for _, fn := range exports {
		symbol, name := fn.ExportSymbol, sourceName(fn.Name.Value)
		reference, named := references[symbol]
		binding, bound := library[symbol]
		call, harnessed := wrapped[symbol]
		var d *diagnostic.Diagnostic
		switch {
		case named:
			d = diagnostic.NewDiagnosticFromNodeWithCode(fn.Name, "compiler", CodeHostExport,
				fmt.Sprintf("export symbol %q is a function of the host that the generated C calls", symbol))
			more := ""
			if reference.More != 0 {
				more = fmt.Sprintf(" (and at %d more)", reference.More)
			}
			if reference.Label {
				d.AddNote(fmt.Sprintf("the generated C binds it at its line %d%s: %s", reference.Line, more, quotedLine(reference.Text)))
				d.AddNote(fmt.Sprintf("an export defines its symbol in the program, so a call through that binding would reach %s and not the host's %s", name, symbol))
			} else {
				d.AddNote(fmt.Sprintf("the generated C calls it at its line %d%s: %s", reference.Line, more, quotedLine(reference.Text)))
				d.AddNote(fmt.Sprintf("an export defines its symbol in the program, so that call would reach %s and not the host's %s", name, symbol))
			}
			d.AddHelp("export the function under a symbol the generated C does not call")
		case bound:
			d = diagnostic.NewDiagnosticFromNodeWithCode(fn.Name, "compiler", CodeHostExport,
				fmt.Sprintf("export symbol %q is a function of the host that the generated C calls", symbol))
			d.AddNote(fmt.Sprintf("%s binds it for %s", libraryPackage(binding.Name), sourceName(binding.Name.Value)))
			d.AddNote(fmt.Sprintf("an export defines its symbol in the program, so a call through that binding would reach %s and not the host's %s", name, symbol))
			d.AddHelp("export the function under a symbol the generated C does not call")
		case harnessed:
			d = diagnostic.NewDiagnosticFromNodeWithCode(fn.Name, "compiler", CodeHostExport,
				fmt.Sprintf("export symbol %q is a function of the host that the test harness calls", symbol))
			more := ""
			if call.More != 0 {
				more = fmt.Sprintf(" (and at %d more)", call.More)
			}
			d.AddNote(fmt.Sprintf("the test harness, which shares the C file of a test build with the program, calls it%s: %s", more, quotedLine(call.Text)))
			d.AddNote(fmt.Sprintf("an export defines its symbol in the program, so that call would reach %s and not the host's %s", name, symbol))
			d.AddHelp("export the function under a symbol the test harness does not call")
		case !tgt.Freestanding() && codegen.CCompilerCalls(symbol):
			d = diagnostic.NewDiagnosticFromNodeWithCode(fn.Name, "compiler", CodeHostExport,
				fmt.Sprintf("export symbol %q is a function the C compiler may call on its own", symbol))
			d.AddNote("the C compiler may call it where the unit copies, fills or compares storage")
			d.AddNote(fmt.Sprintf("an export defines its symbol in the program, so such a call would reach %s and not the host's %s", name, symbol))
			d.AddHelp("export the function under another symbol")
		default:
			continue
		}
		diags = append(diags, d)
	}
	if len(diags) == 0 {
		return nil
	}
	return &DiagnosticError{Phase: "exports", Diagnostics: diags}
}

// declaredByLibrary reports a top-level declaration of the standard
// library: one of a package of the library, whose name the elaborator
// qualified with the package's path, or one of the library's prelude,
// whose tokens carry the prelude's package (compiler/stdlib.go). A package
// of the program's module or of a module it requires is not the library.
func declaredByLibrary(name *ast.Identifier) bool {
	if path, _, qualified := modules.Demangle(name.Value); qualified {
		return modules.IsStandardLibraryPath(path)
	}
	return strings.HasPrefix(name.Token.SemanticContext, "std#")
}

// libraryPackage names the package of the standard library that declares
// name, for a diagnostic.
func libraryPackage(name *ast.Identifier) string {
	if path, _, qualified := modules.Demangle(name.Value); qualified {
		return "the standard library's package " + path
	}
	return "the standard library's prelude"
}

// quotedLine is a line of the generated C as a diagnostic shows it.
func quotedLine(text string) string {
	if len(text) > hostExportLine {
		return text[:hostExportLine] + " ..."
	}
	return text
}
