package compiler

// Section spellings (docs/spec/65-machine-memory.md, "Placement of
// statics"): a static's section name is passed to the C compiler as
// written, and the object format decides its shape. Mach-O names a segment
// and a section, `__DATA,grant`; an ELF spelling such as `.shared` reaches
// clang as "mach-o section specifier requires a segment and section
// separated by a comma". The C stage reports it against the declaration
// instead, for a darwin target.

import (
	"fmt"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/target"
)

// CodeSectionSpelling reports a static whose section name is not spelled
// for the target's object format.
const CodeSectionSpelling = "OAK-R0401"

// checkSectionSpellings rejects a Mach-O target's statics whose section
// names lack the segment.
func checkSectionSpellings(root *ast.Program, t target.Target) error {
	if root == nil || !t.MachO() {
		return nil
	}
	var diags []*diagnostic.Diagnostic
	for _, statement := range root.Statements {
		declaration, ok := statement.(*ast.VariableDeclaration)
		if !ok || declaration.Name == nil || declaration.Section == "" || strings.Contains(declaration.Section, ",") {
			continue
		}
		diags = append(diags, diagnostic.NewDiagnosticFromNodeWithCode(declaration.Name, "compiler", CodeSectionSpelling, fmt.Sprintf(
			"static %s is placed in section %q, which Mach-O cannot name: a %s section names its segment and section, as in \"__DATA,%s\" (docs/spec/65-machine-memory.md, Placement of statics)",
			declaration.Name.Value, declaration.Section, t, strings.TrimLeft(declaration.Section, "."))))
	}
	if len(diags) == 0 {
		return nil
	}
	return &DiagnosticError{Phase: "section", Diagnostics: diags}
}
