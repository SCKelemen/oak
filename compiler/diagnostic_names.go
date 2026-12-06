package compiler

import (
	"errors"
	"reflect"
	"sort"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/lsp"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/stdlib"
	"github.com/SCKelemen/oak/typechecker"
)

// How a diagnostic names an instance of a generic declaration, and where it
// places a cause inside the standard library (docs/spec/15-diagnostics.md
// sections 4 and 10).
//
// The phases after the type checker read a program in which every instance
// has become a declaration under the symbol the checker chose for it:
// `sort.sort_span` at `u64` is the function `sort__sort_uspan_u64`, and
// `Box[u8]` the record `Box_u8`. A message that names what it found there
// printed the symbol. The source writes neither, and the first of them
// decodes as the member `sort_span_64` of `sort`, a function that does not
// exist. Only the checker's record of its instances says which name is an
// instance, so the names are put right in one place, with that record, for
// every phase.
//
// The bootstrap library that `import(std)` splices in is parsed as one text
// (compiler/stdlib.go). A cause inside it had a line of that text, under the
// name `stdlib.oak`, a file nobody has, or under no name at all. The splice
// knows the library file each line came from, so the cause is placed there.

// diagnosticNames finishes the diagnostics of one check. Every diagnostic of
// the check passes through finish: at the gate that sees it, so a sink
// reads it finished, and once more when the check returns, so a phase that
// returns its diagnostics by another way is finished as well. finish does
// nothing to a diagnostic it has finished.
type diagnosticNames struct {
	// library is the spliced bootstrap library, when the program has one.
	library *stdlib.Splice
	// written are the names the program spells that an instance's symbol
	// could be mistaken for, read before the first checker runs.
	written map[string]bool
	// checkers are the type checkers of the check, each with the symbols
	// it chose.
	checkers []*typechecker.TypeChecker
	// generated are the functions of generated syntax that only the
	// compiler can name, each with what it was generated for
	// (compiler/generated.go).
	generated map[string]string
}

// libraryFilePrefix begins the name of a standard library file in a
// diagnostic, `<stdlib>/sort.oak`, as the module loader names the file of a
// library package (compiler/modules.go).
const libraryFilePrefix = "<stdlib>/"

func (n *diagnosticNames) observe(tc *typechecker.TypeChecker) {
	if n != nil && tc != nil {
		n.checkers = append(n.checkers, tc)
	}
}

// finishResult finishes what a check returns: the diagnostics of the model,
// or of the rejection.
func (n *diagnosticNames) finishResult(model *SemanticModel, err error) {
	if n == nil {
		return
	}
	var rejected *DiagnosticError
	if errors.As(err, &rejected) && rejected != nil {
		n.finish(rejected.Diagnostics)
	}
	if model != nil {
		n.finish(model.Diagnostics)
	}
}

// finish places each diagnostic and spells the instances it names.
func (n *diagnosticNames) finish(diagnostics []*diagnostic.Diagnostic) {
	if n == nil || len(diagnostics) == 0 {
		return
	}
	names := n.instanceNames()
	for _, d := range diagnostics {
		if d == nil {
			continue
		}
		n.place(d)
		// The assembler stitcher and the native backend report on the units
		// they emit, and name each by the symbol the object file has.
		if !names.empty() && d.Source != "asm" && d.Source != "native" {
			d.MapText(names.spell)
		}
		// A copy of a helper in its caller holds names of the expansion's
		// (compiler/inline.go).
		if strings.Contains(d.Title, inlinePrefix) || holdsInlinedName(d) {
			d.MapText(spellInlinedNames)
		}
	}
}

// holdsInlinedName reports whether a label or a line of advice of d holds a
// name an expansion made.
func holdsInlinedName(d *diagnostic.Diagnostic) bool {
	for _, label := range d.Labels {
		if strings.Contains(label.Message, inlinePrefix) {
			return true
		}
	}
	for _, advice := range d.Advice {
		if strings.Contains(advice.Message, inlinePrefix) {
			return true
		}
	}
	return false
}

// place moves a diagnostic whose cause is in the spliced library from its
// line of the spliced text to the library file that line came from. A
// diagnostic it has placed names that file, and is left alone.
func (n *diagnosticNames) place(d *diagnostic.Diagnostic) {
	if n.library == nil || !d.HasPosition() || (d.File != "" && d.File != splicedLibraryFile) {
		return
	}
	// The spliced text is one package; its host bindings carry the name
	// of theirs (compiler/stdlib.go).
	if d.Package != splicedLibraryPackage && d.Package != "testing-host" {
		return
	}
	file, _, _, placed := n.library.Origin(d.Range.Start.Line+1, d.Range.Start.Character+1)
	if !placed {
		return
	}
	position := func(at lsp.Position) (lsp.Position, bool) {
		in, line, column, ok := n.library.Origin(at.Line+1, at.Character+1)
		return lsp.Position{Line: line - 1, Character: column - 1}, ok && in == file
	}
	d.File = libraryFilePrefix + file
	d.MapRanges(func(r lsp.Range) lsp.Range {
		if r == (lsp.Range{}) {
			return r
		}
		start, ok := position(r.Start)
		if !ok {
			return r
		}
		end, ok := position(r.End)
		if !ok || end.Line < start.Line || (end.Line == start.Line && end.Character < start.Character) {
			// The end of a range is the position after its last token,
			// which may be the first of the next file's text.
			end = start
		}
		return lsp.Range{Start: start, End: end}
	})
}

// instanceNames are the symbols of the instances of one check, each with
// the application the source writes for it.
type instanceNames struct {
	// symbols are found as whole names: `Box_u8`, `sort__sort_uspan_u64`.
	symbols map[string]string
	// decoded are the symbols a message already shows decoded as the
	// member of a package they are not: `sort.sort_span_64`.
	decoded []decodedSymbol
}

type decodedSymbol struct{ text, application string }

func (names instanceNames) empty() bool {
	return len(names.symbols) == 0 && len(names.decoded) == 0
}

// instanceNames reads the symbols the checkers chose. A symbol that the
// program also spells is left out: no text tells the two uses of the name
// apart, and a message about the program's own name must not be rewritten
// into an instance. An instance whose customary symbol a declaration holds
// has a symbol nobody can spell, and modules.DemangleText decodes that one
// without a table (docs/spec/20-types.md section 11.2).
func (n *diagnosticNames) instanceNames() instanceNames {
	names := instanceNames{}
	for name, what := range n.generated {
		if names.symbols == nil {
			names.symbols = map[string]string{}
		}
		names.symbols[name] = what
	}
	for _, tc := range n.checkers {
		for symbol, application := range tc.InstanceSymbols() {
			if n.written[symbol] || symbol == application {
				continue
			}
			if names.symbols == nil {
				names.symbols = map[string]string{}
			}
			if _, known := names.symbols[symbol]; known {
				continue
			}
			// The application is written as the program writes it: its
			// declaration or an argument may be a type the root holds
			// under an internal spelling (ast.GivenUpName), and the text
			// is put into a message that was spelled already.
			application = ast.SourceSpelling(application)
			names.symbols[symbol] = application
			// A diagnostic is built with the compiler's prefixes of a name
			// taken away (diagnostic.newDiagnostic, ast.SourceSpelling),
			// and the symbol of an instance of a generic function declared
			// in a body is made of one: `0in1_pick_u32` stands in a text
			// as `pick_u32`, which is the instance `pick[u32]` there too.
			if spelled := ast.SourceSpelling(symbol); spelled != symbol && !n.written[spelled] {
				written := ast.SourceSpelling(application)
				if _, known := names.symbols[spelled]; !known && spelled != written {
					names.symbols[spelled] = written
				}
			}
			// The symbol of an instance of another package's declaration
			// is the declaration's internal name and the argument, and may
			// read as an internal name itself: `sort__sort_uspan_u64` is
			// also what `sort_span_64` of `sort` would be called.
			if text := modules.DemangleText(symbol); text != symbol {
				names.decoded = append(names.decoded, decodedSymbol{text: text, application: application})
			}
		}
	}
	// The longest first, so that no decoded name is replaced inside a
	// longer one, and the same way on every run.
	sort.Slice(names.decoded, func(i, j int) bool {
		if len(names.decoded[i].text) != len(names.decoded[j].text) {
			return len(names.decoded[i].text) > len(names.decoded[j].text)
		}
		return names.decoded[i].text < names.decoded[j].text
	})
	return names
}

// nameByte reports whether b can be part of a name: a symbol is replaced
// only where it is the whole name, so `oak_Box_u8` and `Box_u8_copy` are
// other names.
func nameByte(b byte) bool {
	return b == '_' || b >= '0' && b <= '9' || b >= 'a' && b <= 'z' || b >= 'A' && b <= 'Z' || b >= 0x80
}

// spell writes the application the source writes in place of each symbol
// of an instance in text.
func (names instanceNames) spell(text string) string {
	if text == "" {
		return text
	}
	if len(names.symbols) != 0 {
		var out strings.Builder
		changed := false
		for i := 0; i < len(text); {
			if !nameByte(text[i]) {
				out.WriteByte(text[i])
				i++
				continue
			}
			end := i
			for end < len(text) && nameByte(text[end]) {
				end++
			}
			word := text[i:end]
			if application, isInstance := names.symbols[word]; isInstance {
				out.WriteString(application)
				changed = true
			} else {
				out.WriteString(word)
			}
			i = end
		}
		if changed {
			text = out.String()
		}
	}
	for _, symbol := range names.decoded {
		text = replaceName(text, symbol.text, symbol.application)
	}
	return text
}

// replaceName replaces name by replacement wherever name stands in text as
// a whole name.
func replaceName(text, name, replacement string) string {
	if name == "" || !strings.Contains(text, name) {
		return text
	}
	var out strings.Builder
	for {
		at := strings.Index(text, name)
		if at < 0 {
			break
		}
		end := at + len(name)
		if (at == 0 || !nameByte(text[at-1])) && (end == len(text) || !nameByte(text[end])) {
			out.WriteString(text[:at])
			out.WriteString(replacement)
		} else {
			out.WriteString(text[:end])
		}
		text = text[end:]
	}
	out.WriteString(text)
	return out.String()
}

// writtenNames collects the names a program spells that could be taken for
// the symbol of an instance: every identifier with an underscore in it, the
// labels of fields and variants included. It reads the tree before the
// checker has put an instance's symbol anywhere in it.
func writtenNames(root *ast.Program) map[string]bool {
	written := map[string]bool{}
	(&syntaxVisitor{ident: func(id *ast.Identifier, label bool) {
		if id != nil && strings.Contains(id.Value, "_") {
			written[id.Value] = true
		}
	}}).walk(reflect.ValueOf(root), false)
	return written
}
