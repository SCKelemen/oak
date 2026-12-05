package borrowchecker

import "github.com/SCKelemen/oak/ast"

// What the construction of a refinement reaches (docs/spec/20-types.md
// section 12, docs/spec/50-borrowing.md).
//
// `Name(v)` returns v where the predicate of Name holds of it and traps
// otherwise. It runs the predicate and nothing else, so for the loans a
// caller holds it is an access of exactly the owners the predicate names,
// and a call of what the predicate calls.
//
// The summary of what a call reaches (global_effects.go) looked the callee
// up by its name, among the functions of the program and then in a table
// of builtins that reach nothing. A refinement is neither. Under a name of
// its own its construction was a call of something unknown, which may
// write every owner of the package: `y: u16 = u16(Above(x))` was refused
// while a view of a package array was live, "owner table cannot be written
// while read-only views are active", for a statement that writes nothing.
// Under the name of a builtin, `u8: type = u16 where value > 5`, the table
// took the same construction for the builtin and accepted it.
//
// So the summary asks what the predicate reaches. Today that is no owner:
// the checker types a predicate with `value` and the refinement's const
// parameters in scope and nothing else of the package, so a function, a
// binding, an array, an atomic cell or a method of the package named in a
// predicate is an unbound name (OAK-T1001), and a base that is not a
// machine integer is refused (OAK-T0602). The chapter does not say that
// rule, and the summary does not rest on it: a name of a package owner in
// a predicate is a read of that owner, and a call the summary cannot
// follow makes the construction the call of something unknown that it
// was. What it follows: a builtin the checker bound the call to that the
// table of builtins knows to reach nothing, and the construction of
// another refinement, by that one's predicate.
type predicateReach struct {
	// reads are the owners of the package the predicate names, each with
	// false: a predicate reads and does not write (the summary's maps
	// hold true for a write).
	reads map[string]bool
	// unknown says the predicate holds a call the summary cannot follow.
	unknown bool
}

// reachOfRefinement returns what the predicate of the refinement declared
// under name reaches. A refinement the program does not declare under that
// name, the instance of a generic one, is unknown.
func (bc *BorrowChecker) reachOfRefinement(name string) *predicateReach {
	if reach, known := bc.refinementReaches[name]; known {
		return reach
	}
	reach := &predicateReach{reads: map[string]bool{}}
	if bc.refinementReaches == nil {
		bc.refinementReaches = make(map[string]*predicateReach)
	}
	// A predicate that constructs its own refinement is unknown to
	// itself: the entry is there before the predicate is read.
	bc.refinementReaches[name] = &predicateReach{unknown: true}
	declared := bc.refinements[name]
	if declared == nil || len(declared.TypeParams) != 0 {
		reach.unknown = true
	} else {
		bc.predicateReaches(declared.Refinement, reach)
	}
	bc.refinementReaches[name] = reach
	return reach
}

// predicateReaches adds what an expression of a predicate reaches.
func (bc *BorrowChecker) predicateReaches(expr ast.Expression, reach *predicateReach) {
	switch e := expr.(type) {
	case nil:
	case *ast.IntegerLiteral, *ast.FloatLiteral, *ast.Boolean, *ast.StringLiteral:
	case *ast.Identifier:
		// `value` is the candidate, whatever the package declares under
		// that spelling.
		if e.Value != "value" && bc.globalOwners[e.Value] {
			reach.reads[e.Value] = false
		}
	case *ast.PrefixExpression:
		bc.predicateReaches(e.Right, reach)
	case *ast.InfixExpression:
		bc.predicateReaches(e.Left, reach)
		bc.predicateReaches(e.Right, reach)
	case *ast.InvocationExpression:
		for _, argument := range e.Arguments {
			bc.predicateReaches(argument, reach)
		}
		if callee, named := e.Function.(*ast.Identifier); named && e.CheckedBinding == ast.CallRefinement {
			inner := bc.reachOfRefinement(callee.Value)
			reach.unknown = reach.unknown || inner.unknown
			for owner := range inner.reads {
				reach.reads[owner] = false
			}
			return
		}
		if builtin, isBuiltin := builtinCallee(e); !isBuiltin || e.CheckedBinding != ast.CallIntrinsic || !pureBorrowBuiltin(builtin) {
			reach.unknown = true
		}
	default:
		// A conditional, a block, an index, a literal of an aggregate, a
		// function literal: nothing the summary reads a predicate for.
		reach.unknown = true
	}
}
