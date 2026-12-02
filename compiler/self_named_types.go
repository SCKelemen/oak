package compiler

// A type declared as its own name (docs/spec/90-backend.md section 5).
//
// `X: type = X` is one variant named X whose payload is the type X. The
// checker's rule against a type that stores itself lets exactly this
// spelling through (typechecker.DeclaredAsItself), and what the form is
// has not been settled: the type with the one value X, which is written
// `X: type = | X`, or a type that holds itself. What the lanes do with it
// says where it is refused:
//
//   - No lane can write a value of it: `.X` asks for a payload of the type
//     (OAK-T1402).
//   - The interpreter holds the declaration, and a checked form makes an
//     `Err` of it without naming the variant, so `oak prove` decides
//     theorems of a program that declares `Overflow: type = Overflow` and
//     the REPL runs it.
//   - The C backend wrote the declaration as a typedef of the type to
//     itself, which the C compiler refused (`must use 'struct' tag to refer
//     to type 'oak_Overflow'`) after `oak vet` had accepted the program
//     (library request D43).
//
// So the declaration is refused for the compiled lanes alone, with the
// other types they cannot lay out: the check belongs to code generation
// (Compilation.codegenChecks: Lower, and `oak vet`), and the checker's
// verdict is what it was for every command. It is reported as the type
// that stores itself, which it is for those lanes
// (docs/spec/40-records.md section 13a).

import (
	"fmt"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/typechecker"
)

// checkSelfNamedTypes returns one diagnostic for each type of the program
// that is declared as its own name.
func checkSelfNamedTypes(root *ast.Program) []*diagnostic.Diagnostic {
	if root == nil {
		return nil
	}
	var diagnostics []*diagnostic.Diagnostic
	for _, stmt := range root.Statements {
		decl, ok := stmt.(*ast.ADTType)
		if !ok || !typechecker.DeclaredAsItself(decl) {
			continue
		}
		name := decl.Name.Value
		diag := diagnostic.NewDiagnosticFromNodeWithCode(decl.Name, "compiler", typechecker.CodeRecursiveValueType,
			fmt.Sprintf("type %s is declared as itself: its one variant holds a value of %s, so the type has no finite size and no compiled lane lays it out", name, name))
		// The declaration is spelled as its file writes it: a member of a
		// package that is not the root has an internal name here.
		written := name
		if _, member, mangled := modules.Demangle(name); mangled {
			written = member
		}
		diag.AddNote(fmt.Sprintf("a command that generates no code keeps the declaration; whether the form is the type with the one value %s is not settled (docs/spec/40-records.md section 13a, docs/spec/90-backend.md section 5)", written))
		diag.AddHelp(fmt.Sprintf("the type whose one value is %s is written with a bar: `%s: type = | %s`", written, written, written))
		diagnostics = append(diagnostics, diag)
	}
	return diagnostics
}
