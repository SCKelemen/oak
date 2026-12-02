package borrowchecker

// Functions declared inside a body (docs/spec/10-syntax.md section 3).
//
// A function declared inside a body is a declared function: it has one
// signature, the one the type checker gave it, and a region contract,
// written or elided, as a function of the package has
// (docs/spec/50-borrowing.md section 8c gives a region to a function). The
// checker knew the functions of the package, by name, and read a function
// of a body by the same name. Where the package had no function of that
// name the body's had no signature here: one that returns a borrow of its
// parameter was refused where it is declared (OAK-B0109), with a region
// parameter and without. Where the package had one, the parameters of the
// body's function took the types of the package's, and its result the
// package's result type.
//
// While the name of such a function is in scope it stands for that
// declaration here as it does for the type checker: from the declaration
// to the end of the block that holds it, and in the function's own body.
// A call of the name is a call of a declared function, with the contract
// of its signature, and the function's body is held to that contract.

import (
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/typechecker"
)

// localFunction is a function declared inside a body, while its name is in
// scope.
type localFunction struct {
	declaration *ast.FunctionStatement
	signature   *typechecker.FunctionType
}

// enterLocalFunction puts a function declared inside a body in scope, and
// reports whether it did: the type checker gave the declaration a
// signature. A template, generic or of an extensible record, has none, and
// neither has an extern binding; a name they declare is no declared
// function here.
func (bc *BorrowChecker) enterLocalFunction(stmt ast.Statement, env *typechecker.TypeEnvironment) (string, bool) {
	fn, isFunction := stmt.(*ast.FunctionStatement)
	if !isFunction || fn.Name == nil || fn.Receiver != nil {
		return "", false
	}
	signature := env.CheckedLocalFunction(fn)
	if signature == nil {
		return "", false
	}
	if bc.localFunctions == nil {
		bc.localFunctions = make(map[string][]localFunction)
	}
	name := fn.Name.Value
	bc.localFunctions[name] = append(bc.localFunctions[name], localFunction{declaration: fn, signature: signature})
	return name, true
}

// leaveLocalFunction ends the scope of the innermost function declared
// inside a body under the name.
func (bc *BorrowChecker) leaveLocalFunction(name string) {
	declared := bc.localFunctions[name]
	if len(declared) <= 1 {
		delete(bc.localFunctions, name)
		return
	}
	bc.localFunctions[name] = declared[:len(declared)-1]
}

// localFunction is the function declared inside a body that a name stands
// for where the checker is, innermost first, and nil when the name is no
// such function. It hides a function of the package with the same name.
func (bc *BorrowChecker) localFunction(name string) *localFunction {
	declared := bc.localFunctions[name]
	if len(declared) == 0 {
		return nil
	}
	return &declared[len(declared)-1]
}

// signatureOf is the checked type of a declared function: the one the
// type checker recorded for a function declared inside a body, and the
// package's binding of the name for a function of the package.
func (bc *BorrowChecker) signatureOf(stmt *ast.FunctionStatement, env *typechecker.TypeEnvironment) *typechecker.FunctionType {
	if signature := env.CheckedLocalFunction(stmt); signature != nil {
		return signature
	}
	return functionType(typechecker.CallableBindingName(stmt), env)
}

// calledFunctionType is the signature of the declared function a name
// stands for where the checker is.
func (bc *BorrowChecker) calledFunctionType(name string, env *typechecker.TypeEnvironment) *typechecker.FunctionType {
	if local := bc.localFunction(name); local != nil {
		return local.signature
	}
	return functionType(name, env)
}
