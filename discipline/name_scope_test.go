package discipline

import (
	"fmt"
	"testing"

	"github.com/SCKelemen/oak/internal/stats"
)

// What a lookup of a bound name keeps (nameScope.lookup). A walk of more
// than farScope bindings leaves its answer in the binding it started from,
// and a walk that reaches such a binding ends there. The answer must be
// the one a walk of every binding gives.

// walkedBinding is the nearest binding of name from s outward, by a walk
// of every binding.
func walkedBinding(s *nameScope, name string) *nameScope {
	for cur := s; cur != nil; cur = cur.outer {
		if cur.name == name {
			return cur
		}
	}
	return nil
}

// TestALookupOfANameFindsWhatAWalkFinds builds a tree of bindings, a long
// spine with branches off it, under names that repeat and names that do
// not, and reads every name from bindings all along it, twice: the second
// reading meets what the first kept.
func TestALookupOfANameFindsWhatAWalkFinds(t *testing.T) {
	names := []string{"a", "b", "c", "d", "once", "never"}
	var scopes []*nameScope
	var spine *nameScope
	for i := 0; i < 900; i++ {
		name := names[(i*7+i/5)%4]
		if i == 3 {
			name = "once"
		}
		if i%11 == 0 {
			name = fmt.Sprintf("v%d", i)
		}
		spine = &nameScope{name: name, outer: spine}
		scopes = append(scopes, spine)
		if i%3 == 0 {
			branch := &nameScope{name: names[i%4], outer: &nameScope{name: fmt.Sprintf("w%d", i), outer: spine}}
			scopes = append(scopes, branch.outer, branch)
		}
	}
	before := stats.ScopeSteps.Load()
	for pass := 0; pass < 2; pass++ {
		for i, scope := range scopes {
			for _, name := range append(names, fmt.Sprintf("v%d", (i/11)*11), "w3") {
				got, bound := scope.lookup(name)
				if want := walkedBinding(scope, name); got != want || bound != (want != nil) {
					t.Fatalf("pass %d: %s read from binding %d is %p (bound: %v), and a walk finds %p", pass, name, i, got, bound, want)
				}
			}
		}
	}
	if got, bound := (*nameScope)(nil).lookup("a"); got != nil || bound {
		t.Error("a name is bound where nothing is")
	}
	kept := 0
	for _, scope := range scopes {
		kept += len(scope.far)
	}
	if kept == 0 {
		t.Fatal("no walk kept what it found")
	}
	// 1,500 bindings read for eight names twice: a walk of every binding
	// for each is over ten million bindings passed.
	if passed := stats.ScopeSteps.Load() - before; passed > 2*uint64(len(scopes))*8*3*farScope {
		t.Errorf("%d bindings passed by %d lookups: more than %d each", passed, 2*len(scopes)*8, 3*farScope)
	}
}
