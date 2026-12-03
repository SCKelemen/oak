package typechecker

import "github.com/SCKelemen/oak/internal/stats"

// What a name costs to find (TypeEnvironment.Get). A name is bound in the
// nearest scope that binds it, and a lookup walks the scopes from the one
// the checker is in. A body is as deep in scopes as it has early returns
// in a row: each puts what follows it into the arm that goes on
// (docs/spec/10-syntax.md sections 2e and 15), and an arm is a scope. The
// parameters of the function, its cell and its flag are bound at the top,
// so every read of one of them from the n-th return walked n scopes: the
// square of the row for the body, which was two fifths of the time
// `oak vet` took for 20,000 guard clauses on a sum and 45 percent of what
// it took for 32,766 conditionals joined through the flag.
//
// A walk that passes more than farScope scopes leaves what it found in the
// scope it started from, and a walk that comes to a scope that holds the
// name's answer ends there. The next statement of the row starts a few
// scopes further down and walks to that one. The answer is left in a
// second scope as well, nearScope scopes up the walk: a name read only
// inside the conditionals of a row, as the cell is that a return assigns,
// is read from scopes that end with their conditional, and the next
// conditional's walk passes none of them. The scope further up is around
// both. What a walk found from the scope it started in is what it found
// from every scope it passed before the one that binds the name, so the
// answer is that scope's too.
//
// What is kept is the binding of the nearest scope at the time, so it
// holds until a binding is made under the same name: in a scope between
// the two it would be the nearer one, and in the scope that was found it
// replaces the scheme. Set is the one place a binding is made and counts
// it for the name (bindingCounts), and what was kept under an earlier
// count is not used.
//
// Nothing else changes a walk's answer: a scope's outer scope is given
// when it is made and a binding is never removed.

// farScope is the number of scopes a lookup passes before what it finds
// is kept. A function nests fewer in all but generated code, and keeps
// nothing. nearScope is how far up the walk the second scope stands that
// the answer is left in.
const (
	farScope  = 32
	nearScope = farScope / 2
)

// scopeSteps counts the scopes passed by the lookups that passed more
// than countedScope of them: the walks of a body that is deep in scopes,
// and few of any other.
var scopeSteps = &stats.ScopeSteps

const countedScope = 8

// bindingCounts is the record of the bindings made in the scopes of one
// checker: for each name, how many. It is counted from the first time a
// lookup keeps what it found, since nothing reads a count before that.
type bindingCounts struct {
	made map[string]uint64
}

// bound counts a binding made under name.
func (n *bindingCounts) bound(name string) {
	if n != nil && n.made != nil {
		n.made[name]++
	}
}

// foundAbove is what a walk from a scope found for a name: the scheme of
// the nearest scope that binds it, or that none does, and the count of the
// bindings made under the name by then.
type foundAbove struct {
	scheme *TypeScheme
	bound  bool
	made   uint64
}

// keepFound records what a walk of steps scopes from e found for name, in
// e and in near, the scope nearScope scopes up the walk.
func (e *TypeEnvironment) keepFound(near *TypeEnvironment, name string, scheme *TypeScheme, bound bool, steps int) {
	if steps <= countedScope {
		return
	}
	scopeSteps.Add(uint64(steps))
	if steps <= farScope || e.names == nil {
		return
	}
	if e.names.made == nil {
		e.names.made = make(map[string]uint64)
	}
	found := foundAbove{scheme: scheme, bound: bound, made: e.names.made[name]}
	for _, scope := range [...]*TypeEnvironment{e, near} {
		// An answer is read against the record of the scope that holds it.
		if scope.names != e.names {
			continue
		}
		if scope.found == nil {
			scope.found = make(map[string]foundAbove)
		}
		scope.found[name] = found
	}
}
