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
	// aside holds the expressions whose value this rule does not decide: a
	// statement that is not its block's last has a value nothing uses, and
	// the value of a function's body is its result, which the return rules
	// decide (section 5 for a signature without a region, section 8c for a
	// region-indexed one).
	aside map[ast.Expression]bool
	// owners holds, for a block that has ended, what its value may borrow.
	// The bindings the block made are gone by then, so an enclosing block
	// reads the answer here and does not trace the block again.
	owners map[*ast.BlockStatement]map[string]bool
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
			if _, _, regions := declaredRegionSignatureFor(name, env); !regions {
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

// addNamedOwners adds every owner an expression names, and the owners of
// every borrow it names: more than its value can borrow, and never less. It
// is the answer for an expression provenanceOwners does not follow.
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
			bc.addNamedOwners(element, env, owners)
		}
	case *ast.RecordLiteral:
		for _, field := range e.FieldOrder {
			bc.addNamedOwners(field.Value, env, owners)
		}
		if len(e.FieldOrder) == 0 {
			for _, field := range e.Fields {
				bc.addNamedOwners(field, env, owners)
			}
		}
	case *ast.PrefixExpression:
		bc.addNamedOwners(e.Right, env, owners)
	case *ast.InfixExpression:
		bc.addNamedOwners(e.Left, env, owners)
		bc.addNamedOwners(e.Right, env, owners)
	case *ast.IndexExpression:
		bc.addNamedOwners(e.Left, env, owners)
		if !e.Dot {
			bc.addNamedOwners(e.Index, env, owners)
		}
	case *ast.SliceExpression:
		bc.addNamedOwners(e.Seq, env, owners)
		bc.addNamedOwners(e.Low, env, owners)
		bc.addNamedOwners(e.High, env, owners)
	case *ast.InvocationExpression:
		if _, named := e.Function.(*ast.Identifier); !named {
			bc.addNamedOwners(e.Function, env, owners)
		}
		for _, argument := range e.Arguments {
			bc.addNamedOwners(argument, env, owners)
		}
	case *ast.VariantExpression:
		bc.addNamedOwners(e.Payload, env, owners)
	case *ast.TryExpression:
		bc.addNamedOwners(e.Operand, env, owners)
	case *ast.MatchExpression:
		// A binder of an arm holds a part of what the match inspects.
		bc.addNamedOwners(e.Scrutinee, env, owners)
		for _, arm := range e.Arms {
			bc.addValueOwners(arm.Body, env, owners)
		}
	case *ast.BlockExpression:
		bc.addValueOwners(e, env, owners)
	default:
		owners[untracedOwner] = true
	}
}
