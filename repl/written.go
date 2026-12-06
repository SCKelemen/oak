package repl

import (
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/modules"
)

// writtenName is a name or a type of the checked program as a session
// prints it: a member of a package by its path, and a declaration the
// compiler holds under a spelling of its own by the name the program
// wrote (ast.SourceSpelling). The type of a binding of a session that
// declares `len: type = struct { v: u32 }` was printed `0own_len`.
func writtenName(text string) string {
	return ast.SourceSpelling(modules.DemangleText(text))
}
