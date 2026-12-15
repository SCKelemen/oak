package compiler

import (
	"github.com/SCKelemen/oak/ast"
)

// The binding a session wraps an expression in (docs/spec/83-modules.md
// sections 7 and 10; library request D83).
//
// A session checks and evaluates an expression as the initial value of a
// binding at the end of its source, which it writes as text. Text can
// spell only what a program can spell, so the binding had a name of the
// session's own text, and a session that had declared that name itself was
// refused for a second declaration it never wrote: the binding met it as
// a parameter of generated text meets a global (compiler/own_binders.go).
// The rule is the one of every binder the compiler declares: it takes a
// spelling no input can hold (ast.CompilerBinder), and here nothing reads
// it but the session that asked for it.
//
// The text cannot hold that spelling, so the session says where it wrote
// the binding and the loader gives it the spelling when the file is
// parsed, before any stage reads a name of it. The place is a byte offset
// of the file, which no declaration of the session can share.

// sessionValue is where a session wrote the binding of its expression.
type sessionValue struct {
	file   string
	offset int
}

// WithSessionValue says that the top-level binding whose name starts at
// byte offset of the session source file is the session's own: the
// binding it wraps an expression in. The compilation declares it as
// SessionValueName. An offset where no binding's name starts names
// nothing.
func (comp Compilation) WithSessionValue(file string, offset int) Compilation {
	comp.sessionValue = &sessionValue{file: file, offset: offset}
	return comp
}

// SessionValueName is the name under which a compilation declares the
// binding a session says is its own (WithSessionValue). No source can
// spell it.
func SessionValueName() string {
	return ast.CompilerBinder(ast.BinderOfASession, "value")
}

// ownSessionValue gives the session's binding in a parsed session file its
// spelling. Only the binding is respelled: an identifier of the expression
// is the session's text, and reads what the session declared.
func (comp Compilation) ownSessionValue(path string, program *ast.Program) {
	if comp.sessionValue == nil || comp.sessionValue.file != path || program == nil {
		return
	}
	for _, statement := range program.Statements {
		binding, isBinding := statement.(*ast.VariableDeclaration)
		if !isBinding || binding.Name == nil || binding.Name.Token.ByteStart != comp.sessionValue.offset {
			continue
		}
		if binding.Name.Origin == ast.OriginalIdentifier {
			binding.Name.Token.Literal = binding.Name.Value
			binding.Name.Origin = ast.RenamedSourceIdentifier
		}
		binding.Name.Value = SessionValueName()
		return
	}
}
