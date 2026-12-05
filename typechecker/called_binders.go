package typechecker

import (
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/modules"
)

// Binders of function type spelled like a compiler builtin, where the
// checker is the stage that knows the type (docs/spec/83-modules.md
// section 3.4).
//
// A parameter or a local of function type is called by its name like a
// function, and is what a call of the name means in its scope. Every stage
// tells a builtin from a function by the spelling of the callee, so the
// elaborator gives such a binder the internal name of a function declared
// under a builtin's name before the program is checked
// (compiler/builtin_shadow.go). The elaborator reads the syntax: it knows
// a binder that writes a function type, or is initialized with a literal.
// A local whose type is inferred (`len := other`), a local of an instance
// whose annotation is a type parameter that the instance gives a function
// type, and the binder of an arm whose payload is a function are functions
// only to the checker. A local or such a binder under the name of a
// floating-point intrinsic is the checker's too, however its type is
// written: the elaborator leaves the intrinsics' names alone.
// Each kept its name, and the checker and every stage after it took a call
// of the name for the builtin: after `len := other`, `len(a)` was the
// length of `a` on every lane.
//
// So the checker gives the binder the internal name where it learns the
// type, and with it every use of the name in the binder's scope: the
// statements after a local in its block, and the body of an arm for the
// arm's binder (ast.RenameUses). It does so before it reads any of that
// scope, which is then checked, lowered and run under the internal name,
// like the scope of a binder the elaborator renamed. Before the
// declaration, and in the local's own initializer, the name is the
// builtin's.

// calledBinder is a binder the checker has given its internal name, whose
// scope is still to be renamed: the spelling the program wrote and the
// internal name.
type calledBinder struct {
	name, internal string
}

// noteCalledBinder gives name, a binder of the type given that is about to
// enter the scope, the internal name of a function declared under a
// builtin's name when it is of function type and spelled like a builtin,
// and reports whether it did. The uses in the binder's scope are renamed
// by renameCalledBinders, which the caller that knows the scope calls.
func (tc *TypeChecker) noteCalledBinder(name *ast.Identifier, typ Type) bool {
	if name == nil || typ == nil || tc.env == nil || tc.env == tc.globalEnv {
		return false
	}
	// The type first: few binders hold a function, and every binder has
	// a name to read.
	if _, isFunction := typ.(*FunctionType); !isFunction {
		return false
	}
	// The name the program wrote. The elaborator has given some binders
	// another spelling before the checker reads them, and the uses that
	// call the builtin's name in their scope keep that name, which is what
	// the elaborator takes a plain call of it for: a binder of the root
	// spelled like a declaration the root gave up carries that
	// declaration's spelling (ast.GivenUpName, compiler/builtin_shadow.go),
	// and a binder of another package spelled like a member of the root
	// carries the internal name already (compiler/modules.go, elaborate).
	// A binder of a package that is not the root, spelled like a
	// declaration of its own package, carries that declaration's internal
	// name (modules.Mangle): the package's own text is read as one file
	// reads it (compiler/builtin_shadow.go, ownReading).
	// Read by the spelling it carried, such a binder was no builtin's
	// name: after `len := other` in a package, beside a binding `len` of
	// the root, `len(a)` was the length of `a`.
	written := name.Value
	if user, givenUp := ast.GivenUp(written); givenUp {
		written = user
	} else if user, shadowed := ast.BuiltinShadowed(written); shadowed {
		written = user
	} else if _, user, mangled := modules.Demangle(written); mangled {
		written = user
	}
	// A floating-point intrinsic steps aside for a binding of the program,
	// and the interpreter asks the scope a call runs in, which holds what
	// the body declared below the function the call stands in. Under the
	// internal name the binding is not there to be found from above
	// (compiler/builtin_shadow.go, shadowFunctionsDeclaredInBodies).
	if !CallBuiltinName(written) && !LayoutQueryName(written) && !FloatIntrinsicName(written) {
		return false
	}
	internal := ast.BuiltinShadowName(written)
	if name.Value != written && name.Value != internal {
		tc.calledBinders = append(tc.calledBinders, calledBinder{name: name.Value, internal: internal})
	}
	tc.calledBinders = append(tc.calledBinders, calledBinder{name: written, internal: internal})
	name.Value = internal
	return true
}

// checkStatementOfBlock checks statement i of a block, and gives the
// statements after it the internal name of a local it declares for a
// function under a builtin's name, before they are read. Every walk of a
// block's statements checks them through here.
func (tc *TypeChecker) checkStatementOfBlock(block *ast.BlockStatement, i int) {
	stmt := block.Statements[i]
	outer, noted := tc.statementInBlock, len(tc.calledBinders)
	tc.statementInBlock = stmt
	tc.checkStatement(stmt)
	tc.statementInBlock = outer
	tc.renameCalledBinders(noted, block.Statements[i+1:])
}

// noteCalledLocal is noteCalledBinder for a local declaration. A local is
// renamed only where the block that holds it is the one being read
// (checkStatementOfBlock), which renames the statements after it.
func (tc *TypeChecker) noteCalledLocal(stmt *ast.VariableDeclaration, typ Type) {
	if stmt == nil || tc.statementInBlock != ast.Statement(stmt) {
		return
	}
	tc.noteCalledBinder(stmt.Name, typ)
}

// renameCalledBinders renames, in the scope given, the uses of the binders
// noted since the list was from entries long, and forgets them.
func (tc *TypeChecker) renameCalledBinders(from int, scope any) {
	if len(tc.calledBinders) <= from {
		return
	}
	for _, binder := range tc.calledBinders[from:] {
		ast.RenameUses(scope, binder.name, binder.internal)
	}
	tc.calledBinders = tc.calledBinders[:from]
}
