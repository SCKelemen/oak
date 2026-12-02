package borrowchecker

import (
	"fmt"
	"sort"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/typechecker"
)

// The value of a block may not borrow what the block declares.
//
// Implementation of docs/spec/50-borrowing.md section 5, "A borrowed value
// may not outlive its owner", for the way out of a scope that an arm of a
// conditional or of a match is: a block there has a value, its locals end
// with it (section 4), and the value is used after it. Finding F11 of
// docs/notes/v1-review-2026-11/borrowing-ownership.md:
//
//	x: u8 = (flag ? {
//	  a: [4]u8 = [4]u8{ 1, 2, 3, 4 }
//	  view(&a)
//	} | { ... })[0]
//
// was accepted, and read `a` after its block had ended. A binding, an
// argument and a scrutinee of such a value were refused already, because
// the loan they take could not be traced through the block; a read, a field,
// a store or a length taken on the value where it stands takes no loan and
// was not looked at. The rule is therefore decided where the value leaves,
// at the end of the block and while its locals and borrows are live, and
// not by what is done with the value afterwards.

// blockValueState is what the rule keeps between blocks.
type blockValueState struct {
	// aside holds the expressions whose value this rule does not decide. A
	// statement has a value something uses only where it is the last of a
	// block that stands where an expression does: not before another
	// statement, and not at the end of a loop's body. The value of a
	// function's body is its result, which the return rules decide (section
	// 5 for a signature without a region, section 8c for a region-indexed
	// one).
	aside map[ast.Expression]bool
	// owners holds, for a block that has ended, what its value may borrow.
	// The bindings the block made are gone by then, so an enclosing block
	// reads the answer here and does not trace the block again.
	owners map[*ast.BlockStatement]map[string]bool
	// arms holds the same for the body of a match arm that binds a part of
	// what the match inspects: the binder's loans end with the arm.
	arms map[ast.Expression]map[string]bool
}

// untracedOwner stands in a set of owners for "something the checker could
// not name": the value may borrow any local of any enclosing block.
const untracedOwner = "$untraced"

// literalStoragePrefix and foreignStoragePrefix start the owners that stand
// for storage a binding of the block introduces without a name of its own:
// the array behind a literal (completeDirectBorrow) and a foreign buffer
// borrowed until the block ends (docs/spec/92-ffi.md section 2.7). The
// first alone stands for a literal that no binding names.
const (
	literalStoragePrefix = "$storage:"
	foreignStoragePrefix = "$foreign:"
)

func (bc *BorrowChecker) setValueAside(expr ast.Expression) {
	if expr == nil {
		return
	}
	if bc.blockValues.aside == nil {
		bc.blockValues.aside = make(map[ast.Expression]bool)
	}
	bc.blockValues.aside[expr] = true
}

func (bc *BorrowChecker) valueSetAside(expr ast.Expression) bool {
	return bc.blockValues.aside[expr]
}

// recordArmValue notes what the value of an arm's body may borrow, while
// the loans of the arm's binder are live. A body that is a block has
// recorded its own answer.
func (bc *BorrowChecker) recordArmValue(body ast.Expression, env *typechecker.TypeEnvironment) {
	if body == nil || bc.valueSetAside(body) {
		return
	}
	if _, block := body.(*ast.BlockExpression); block {
		return
	}
	if typ := temporaryType(body, env); typ == nil || !env.ContainsBorrowStorage(typ) {
		return
	}
	if bc.blockValues.arms == nil {
		bc.blockValues.arms = make(map[ast.Expression]map[string]bool)
	}
	bc.blockValues.arms[body] = bc.valueOwners(body, env)
}

// checkBlockValue refuses a block whose value borrows a local the block
// declares. It runs at the end of the block, before its borrows are dropped.
func (bc *BorrowChecker) checkBlockValue(block *ast.BlockStatement, declared []string, env *typechecker.TypeEnvironment) {
	if bc.blockValues.owners == nil {
		bc.blockValues.owners = make(map[*ast.BlockStatement]map[string]bool)
	}
	bc.blockValues.owners[block] = nil
	result := (&ast.BlockExpression{Block: block}).Result()
	if result == nil {
		return
	}
	if typ := temporaryType(result, env); typ == nil || !env.ContainsBorrowStorage(typ) {
		return
	}
	owners := bc.valueOwners(result, env)
	bc.blockValues.owners[block] = owners

	locals := make(map[string]bool, len(declared))
	for _, name := range declared {
		locals[name] = true
	}
	var escaping []string
	for owner := range owners {
		if title, local := localStorage(owner, locals); local {
			escaping = append(escaping, title)
		}
	}
	// An array literal is storage of the innermost block around it only.
	delete(owners, literalStoragePrefix)
	sort.Strings(escaping)
	for _, title := range escaping {
		d := bc.reportBorrow(result, CodeBorrowEscape, title)
		d.AddNote("a block's locals end with the block, and its value is used after it: the borrow would outlive what it borrows")
		d.AddHelp("declare the storage before the block, or let the block yield a copy")
	}
	if len(escaping) > 0 || !owners[untracedOwner] {
		return
	}
	// The value could not be traced: it is refused when the block declares
	// storage it could borrow.
	var storage []string
	for _, name := range declared {
		if bc.declaresStorage(name) {
			storage = append(storage, fmt.Sprintf("%q", name))
		}
	}
	if len(storage) == 0 {
		return
	}
	d := bc.reportBorrow(result, CodeBorrowEscape, fmt.Sprintf("cannot establish that the value of this block does not borrow %s, which the block declares", strings.Join(storage, ", ")))
	d.AddNote("a block's locals end with the block, and its value is used after it; the checker could not trace what this expression borrows")
	d.AddHelp("declare the storage before the block, or bind the borrow to a name in the block and yield the name")
}

// localStorage reports whether an owner is storage that the block
// introduces, by one of its declarations or by a literal in its value, and
// says so for a diagnostic.
func localStorage(owner string, locals map[string]bool) (string, bool) {
	if locals[owner] {
		return fmt.Sprintf("the value of this block borrows %q, which the block declares", owner), true
	}
	if owner == literalStoragePrefix {
		return "the value of this block borrows an array literal, which is storage of the block", true
	}
	if binding, literal := strings.CutPrefix(owner, literalStoragePrefix); literal && locals[bindingRoot(binding)] {
		return fmt.Sprintf("the value of this block borrows the array literal behind %q, which the block declares", bindingRoot(binding)), true
	}
	if binding, foreign := strings.CutPrefix(owner, foreignStoragePrefix); foreign && locals[bindingRoot(binding)] {
		return fmt.Sprintf("the value of this block borrows the foreign buffer behind %q, which is lent until the block ends", bindingRoot(binding)), true
	}
	return "", false
}

// bindingRoot is the binding a borrow path starts at (`cursor` of
// `cursor.data`).
func bindingRoot(path string) string {
	root, _, _ := strings.Cut(path, ".")
	return root
}

// declaresStorage reports whether a local of the block is, or carries a
// borrow of, storage that ends with the block.
func (bc *BorrowChecker) declaresStorage(name string) bool {
	if _, owner := bc.ownerStates[name]; owner || bc.bufferOwners[name] {
		return true
	}
	local := map[string]bool{name: true}
	names := bc.aggregateBorrowNames(name)
	if _, tracked := bc.activeBorrows[name]; tracked {
		names = append(names, name)
	}
	for _, loan := range names {
		for owner := range bc.activeBorrows[loan].originOwners() {
			if _, storage := localStorage(owner, local); storage {
				return true
			}
		}
	}
	return false
}

// valueOwners is every owner the value of an expression may borrow, for
// the rule above. It follows the value: through the arms of a conditional
// or a match, into a block that has ended by what was recorded when it
// ended, and otherwise by the provenance the return rule uses
// (provenanceOwners). Where that has no answer the value is taken to
// borrow whatever the expression names (namedOwners), so the set is never
// too small; untracedOwner is in it when not even that could be said.
func (bc *BorrowChecker) valueOwners(expr ast.Expression, env *typechecker.TypeEnvironment) map[string]bool {
	owners := make(map[string]bool)
	bc.addValueOwners(expr, env, owners)
	return owners
}

func (bc *BorrowChecker) addValueOwners(expr ast.Expression, env *typechecker.TypeEnvironment, owners map[string]bool) {
	if expr == nil {
		return
	}
	if typ := temporaryType(expr, env); typ != nil && !env.ContainsBorrowStorage(typ) {
		return
	}
	if recorded, ended := bc.blockValues.arms[expr]; ended {
		for owner := range recorded {
			owners[owner] = true
		}
		return
	}
	switch e := expr.(type) {
	case *ast.StringLiteral:
		// Static storage.
		return
	case *ast.BlockExpression:
		if e.Block == nil {
			return
		}
		if recorded, ended := bc.blockValues.owners[e.Block]; ended {
			for owner := range recorded {
				owners[owner] = true
			}
			return
		}
		if bc.valueSetAside(e) || e.Result() == nil {
			return
		}
		// A block this rule did not see end.
		owners[untracedOwner] = true
		return
	case *ast.MatchExpression:
		for _, arm := range e.Arms {
			bc.addValueOwners(arm.Body, env, owners)
		}
		return
	case *ast.InvocationExpression:
		// A declared function whose signature names no region returns no
		// borrow of an argument: a view, a span or a record of them would
		// be refused at its declaration, and a string it returns is a
		// literal (section 5, checkBorrowEscape).
		if name, direct := bc.isDirectDeclaredCall(e); direct {
			if _, _, regions := bc.declaredRegionSignatureFor(name, env); !regions {
				return
			}
		}
	}
	if traced, ok := bc.provenanceOwners(expr, env); ok {
		for owner := range traced {
			owners[owner] = true
		}
		return
	}
	bc.addNamedOwners(expr, env, owners)
}

// addNamedOwners is the answer for an expression provenanceOwners does not
// follow: more than its value can borrow, and never less. Where the form
// says which of its parts the value is made of (a record's fields, a
// variant's payload, the source of a slice or of a derivation, the region
// arguments of a declared function), those parts are followed as values, so
// a scalar copied out of a local is not a borrow of it. Anywhere else every
// owner the expression names counts, and the owners of every borrow it
// names.
func (bc *BorrowChecker) addNamedOwners(expr ast.Expression, env *typechecker.TypeEnvironment, owners map[string]bool) {
	switch e := expr.(type) {
	case nil:
	case *ast.Identifier:
		if _, owner := bc.ownerStates[e.Value]; owner {
			owners[e.Value] = true
		}
		names := bc.aggregateBorrowNames(e.Value)
		if _, tracked := bc.activeBorrows[e.Value]; tracked {
			names = append(names, e.Value)
		}
		for _, loan := range names {
			bc.activeBorrows[loan].addOrigins(owners)
		}
	case *ast.IntegerLiteral, *ast.FloatLiteral, *ast.StringLiteral, *ast.Boolean,
		*ast.FieldAccessorExpression, *ast.FunctionTypeExpression, *ast.ImportExpression:
	case *ast.ArrayLiteral:
		// The array behind a literal in a borrow position is storage of the
		// block the literal is written in.
		owners[literalStoragePrefix] = true
		for _, element := range e.Elements {
			bc.addValueOwners(element, env, owners)
		}
	case *ast.RecordLiteral:
		for _, field := range e.FieldOrder {
			bc.addValueOwners(field.Value, env, owners)
		}
		if len(e.FieldOrder) == 0 {
			for _, field := range e.Fields {
				bc.addValueOwners(field, env, owners)
			}
		}
	case *ast.VariantExpression:
		bc.addValueOwners(e.Payload, env, owners)
	case *ast.TryExpression:
		bc.addValueOwners(e.Operand, env, owners)
	case *ast.PrefixExpression:
		// `&place`: the place is what is borrowed.
		bc.addNamedOwners(e.Right, env, owners)
	case *ast.InfixExpression:
		bc.addNamedOwners(e.Left, env, owners)
		bc.addNamedOwners(e.Right, env, owners)
	case *ast.IndexExpression:
		// A field or an element of a place or of a value: what is to the
		// left is what is borrowed. An index is read, not lent.
		bc.addNamedOwners(e.Left, env, owners)
	case *ast.SliceExpression:
		// A slice of a view or span is that borrow narrowed; a slice of an
		// owned array borrows the array. The bounds are read, not lent.
		if array, ok := temporaryType(e.Seq, env).(*typechecker.ArrayType); ok && (array.IsSlice || array.IsSpan) {
			bc.addValueOwners(e.Seq, env, owners)
		} else {
			bc.addNamedOwners(e.Seq, env, owners)
		}
	case *ast.InvocationExpression:
		bc.addCallOwners(e, env, owners)
	case *ast.MatchExpression, *ast.BlockExpression:
		bc.addValueOwners(e, env, owners)
	default:
		owners[untracedOwner] = true
	}
}

// addCallOwners follows a call's result to the arguments it can borrow.
func (bc *BorrowChecker) addCallOwners(call *ast.InvocationExpression, env *typechecker.TypeEnvironment, owners map[string]bool) {
	callee, named := call.Function.(*ast.Identifier)
	if !named {
		bc.addNamedOwners(call.Function, env, owners)
	}
	if named && len(call.Arguments) > 0 {
		switch callee.Value {
		case "subslice", "view_as", "span_as", "str_bytes", "str_from_utf8":
			// The result is the first argument's borrow, derived.
			bc.addValueOwners(call.Arguments[0], env, owners)
			return
		}
	}
	// A declared function's result borrows what its region parameters
	// lend, and nothing else (section 8c, the callee's obligation).
	if _, _, sig, declared := bc.callRegionSignature(call, env); declared {
		for i, argument := range call.Arguments {
			if i < len(sig.Params) && sig.Params[i] != "" {
				bc.addValueOwners(argument, env, owners)
			}
		}
		return
	}
	for _, argument := range call.Arguments {
		bc.addNamedOwners(argument, env, owners)
	}
}
