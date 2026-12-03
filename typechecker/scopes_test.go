package typechecker

import (
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/internal/stats"
)

// What a lookup keeps (scopes.go). A walk of more than farScope scopes
// leaves its answer in the scope it started from and in one on its way,
// and a later walk that reaches either ends there. The answer must be the
// one a walk of every scope gives, whatever was bound since and wherever.

// walked is the binding a walk of every scope from e finds: what Get was
// before anything was kept.
func walked(e *TypeEnvironment, name string) (*TypeScheme, bool) {
	for env := e; env != nil; env = env.outer {
		if scheme, ok := env.store[name]; ok {
			return scheme, true
		}
	}
	return nil, false
}

// TestALookupFindsWhatAWalkFinds builds a tree of scopes as a checker
// does, a long spine with short branches off it, and binds and reads
// names in it in an order no row of a program would: in the scope a kept
// answer was found in, between it and the scope that keeps it, above
// both, in a branch beside them. After every binding, every name is read
// from scopes all along the tree and compared with a walk.
func TestALookupFindsWhatAWalkFinds(t *testing.T) {
	names := []string{"a", "b", "c", "d", "e", "f", "g", "h"}
	root := NewTypeEnvironment()
	scopes := []*TypeEnvironment{root}
	spine := root
	// A fixed sequence stands in for chance, so a failure is the same
	// failure on every run.
	state := uint64(0x9e3779b97f4a7c15)
	next := func(n int) int {
		state ^= state << 13
		state ^= state >> 7
		state ^= state << 17
		return int(state % uint64(n))
	}
	check := func(when string) {
		t.Helper()
		for i := 0; i < 64; i++ {
			scope := scopes[next(len(scopes))]
			for _, name := range names {
				got, bound := scope.Get(name)
				want, wantBound := walked(scope, name)
				if got != want || bound != wantBound {
					t.Fatalf("%s: %s read from a scope %d deep is %p (bound: %v), and a walk finds %p (bound: %v)",
						when, name, depthOf(scope), got, bound, want, wantBound)
				}
			}
		}
	}
	for round := 0; round < 600; round++ {
		// The spine grows by a few scopes, and a branch of a few stands
		// off it, as the arms of a conditional stand beside what follows.
		for i := 0; i < 1+next(4); i++ {
			spine = NewEnclosedTypeEnvironment(spine)
			scopes = append(scopes, spine)
		}
		branch := spine
		for i := 0; i < next(6); i++ {
			branch = NewEnclosedTypeEnvironment(branch)
			scopes = append(scopes, branch)
		}
		check(fmt.Sprintf("round %d, before a binding", round))
		// A binding: in a scope anywhere in the tree, of a name that is
		// read from below it, beside it and above it.
		scope := scopes[next(len(scopes))]
		if next(4) == 0 {
			scope = root
		}
		name := names[next(len(names))]
		if next(3) == 0 {
			scope.Set(name, nil)
		} else {
			scope.SetType(name, &TypeVar{Name: fmt.Sprintf("%s%d", name, round)})
		}
		check(fmt.Sprintf("round %d, after %s was bound %d deep", round, name, depthOf(scope)))
	}
	kept := 0
	for _, scope := range scopes {
		kept += len(scope.found)
	}
	if kept == 0 {
		t.Fatal("no walk kept what it found: the test read nothing from far enough")
	}
}

// depthOf is the number of scopes around a scope.
func depthOf(e *TypeEnvironment) int {
	depth := 0
	for env := e.outer; env != nil; env = env.outer {
		depth++
	}
	return depth
}

// TestALongWalkIsNotRepeated: names bound at the top of a body are read
// from every scope of a spine and from a branch off each, and a name that
// nothing binds is asked for at each. The scopes passed are counted
// (internal/stats: scope-steps). For a spine four times as long they are
// at most four and a half times as many; walked from each scope to the
// top they were sixteen times as many.
func TestALongWalkIsNotRepeated(t *testing.T) {
	steps := func(depth int) uint64 {
		top := NewTypeEnvironment()
		for _, name := range []string{"x", "has", "cell", "flag"} {
			top.SetType(name, &TypeVar{Name: name})
		}
		before := stats.ScopeSteps.Load()
		spine := top
		for i := 0; i < depth; i++ {
			spine = NewEnclosedTypeEnvironment(spine)
			if _, bound := spine.Get("has"); !bound {
				t.Fatal("has is not found from the spine")
			}
			if _, bound := spine.Get("flag"); !bound {
				t.Fatal("flag is not found from the spine")
			}
			// Read in a branch alone, as the cell a return assigns.
			branch := NewEnclosedTypeEnvironment(NewEnclosedTypeEnvironment(NewEnclosedTypeEnvironment(spine)))
			if _, bound := branch.Get("x"); !bound {
				t.Fatal("x is not found from a branch")
			}
			if _, bound := branch.Get("cell"); !bound {
				t.Fatal("cell is not found from a branch")
			}
			if _, bound := branch.Get("nothing"); bound {
				t.Fatal("a name nothing binds is found")
			}
		}
		return stats.ScopeSteps.Load() - before
	}
	few, many := steps(1000), steps(4000)
	if few == 0 {
		t.Fatal("no scope counted for a spine of 1000")
	}
	if 10*many > 45*few {
		t.Errorf("%d scopes passed for a spine of 1000 and %d for one of 4000: more than 4.5 times as many", few, many)
	}
	if most := uint64(5 * 4000 * 3 * farScope); many > most {
		t.Errorf("%d scopes passed by 20000 reads: more than %d each", many, 3*farScope)
	}
}

// TestBindingsAreMadeBySet: what a walk kept is good until a binding is
// made under its name, and Set is where that is counted. A binding
// written into a scope's table anywhere else would leave a kept answer
// standing that a walk no longer gives, so the package's sources are read
// for one.
func TestBindingsAreMadeBySet(t *testing.T) {
	files, err := filepath.Glob("*.go")
	if err != nil {
		t.Fatal(err)
	}
	assigned := regexp.MustCompile(`\.store\[[^\]]*\]\s*(=[^=]|\+\+|--|[-+*/|&^]=)|delete\([^,()]*\.store\b|\.store\s*=[^=]`)
	var sites []string
	for _, file := range files {
		if strings.HasSuffix(file, "_test.go") {
			continue
		}
		source, err := os.ReadFile(file)
		if err != nil {
			t.Fatal(err)
		}
		for number, line := range strings.Split(string(source), "\n") {
			if assigned.MatchString(line) {
				sites = append(sites, fmt.Sprintf("%s:%d: %s", file, number+1, strings.TrimSpace(line)))
			}
		}
	}
	if len(sites) != 1 || !strings.HasPrefix(sites[0], "typechecker.go:") || !strings.Contains(sites[0], "e.store[name] = scheme") {
		t.Errorf("a scope's table is written in %d places, want the one in Set:\n%s", len(sites), strings.Join(sites, "\n"))
	}
}
