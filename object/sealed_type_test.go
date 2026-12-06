package object_test

import (
	"testing"

	"github.com/SCKelemen/oak/object"
)

// sealingChecker is a checker of a program with sealed imports: it says
// which type each fresh type seals, by the names of the elaborated
// program.
type sealingChecker struct {
	plainChecker
	sealed map[string]string
	asked  *int
}

func (c sealingChecker) SealedTypeUnderlying(fresh string) (string, bool) {
	*c.asked++
	underlying, sealed := c.sealed[fresh]
	return underlying, sealed
}

// The type a sealed import's fresh type seals is one of the answers
// SetCheckedTypes installs, read through the scope chain from wherever an
// evaluation stands (docs/spec/83-modules.md section 6.3). The fresh type
// has no declaration the interpreter is told, so the zero value of storage
// declared at it is made from the declaration this names
// (evaluator/zero.go), and the interpreter keeps no table of its own.
func TestSealedTypeUnderlyingIsTheCheckersAnswer(t *testing.T) {
	const fresh, underlying = "main_suser_x000040h__Key", "main_sfnv__Key"
	asked := 0
	checker := sealingChecker{sealed: map[string]string{fresh: underlying}, asked: &asked}

	root := object.NewEnvironment()
	if got, sealed := root.SealedTypeUnderlying(fresh); sealed || got != "" {
		t.Errorf("without a checker the type seals %q (%v)", got, sealed)
	}

	root.SetCheckedTypes(checker)
	inner := object.NewEnclosedEnvironment(object.NewEnclosedEnvironment(root))
	for name, scope := range map[string]*object.Environment{"the scope it was installed on": root, "a scope two calls in": inner} {
		if got, sealed := scope.SealedTypeUnderlying(fresh); !sealed || got != underlying {
			t.Errorf("from %s the type seals %q (%v), want %s", name, got, sealed, underlying)
		}
	}
	if asked != 2 {
		t.Errorf("the checker was asked %d times for two questions", asked)
	}

	// A name that is no fresh type of a sealed import seals nothing: the
	// sealed type itself, a type of the program, a builtin.
	for _, name := range []string{underlying, "Pair", "u64", ""} {
		if got, sealed := inner.SealedTypeUnderlying(name); sealed || got != "" {
			t.Errorf("%q seals %q (%v)", name, got, sealed)
		}
	}

	// A checker that knows no sealed import installs no answer, and
	// installing it takes away the one that was there.
	root.SetCheckedTypes(plainChecker{})
	if got, sealed := inner.SealedTypeUnderlying(fresh); sealed || got != "" {
		t.Errorf("after a checker without the answer was installed the type seals %q (%v)", got, sealed)
	}
}
