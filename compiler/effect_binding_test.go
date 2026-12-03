package compiler

import (
	"fmt"
	"testing"

	"github.com/SCKelemen/oak/internal/stats"
)

// What a lookup of a function value's binding keeps (effectBinding.lookup).
// A name that no binding has is bound nowhere, without a walk. A walk of
// more than farEffectBinding bindings leaves its answer in the binding it
// started from, and a walk that reaches such a binding ends there. The
// answer must be the one a walk of every binding gives.

// walkedEffectBinding is the nearest binding of name from b outward, by a
// walk of every binding.
func walkedEffectBinding(b *effectBinding, name string) *effectBinding {
	for cur := b; cur != nil; cur = cur.outer {
		if cur.name == name {
			return cur
		}
	}
	return nil
}

// TestALookupOfAnEffectBindingFindsWhatAWalkFinds builds a tree of
// bindings, a long spine with branches off it, under names that repeat and
// names that do not, and reads every name from bindings all along it,
// twice: the second reading meets what the first kept.
func TestALookupOfAnEffectBindingFindsWhatAWalkFinds(t *testing.T) {
	names := []string{"a", "b", "c", "d", "once", "never"}
	var bindings []*effectBinding
	var spine *effectBinding
	for i := 0; i < 900; i++ {
		name := names[(i*7+i/5)%4]
		if i == 3 {
			name = "once"
		}
		if i%11 == 0 {
			name = fmt.Sprintf("v%d", i)
		}
		spine = spine.bind(name, nil, i%2 == 0)
		bindings = append(bindings, spine)
		if i%3 == 0 {
			branch := spine.bind(fmt.Sprintf("w%d", i), nil, false).bind(names[i%4], nil, false)
			bindings = append(bindings, branch.outer, branch)
		}
	}
	before := stats.ScopeSteps.Load()
	for pass := 0; pass < 2; pass++ {
		for i, binding := range bindings {
			for _, name := range append(names, fmt.Sprintf("v%d", (i/11)*11), "w3") {
				if got, want := binding.lookup(name), walkedEffectBinding(binding, name); got != want {
					t.Fatalf("pass %d: %s read from binding %d is %p, and a walk finds %p", pass, name, i, got, want)
				}
			}
		}
	}
	if got := (*effectBinding)(nil).lookup("a"); got != nil {
		t.Error("a name is bound where nothing is")
	}
	kept := 0
	for _, binding := range bindings {
		kept += len(binding.far)
	}
	if kept == 0 {
		t.Fatal("no walk kept what it found")
	}
	if passed := stats.ScopeSteps.Load() - before; passed > 2*uint64(len(bindings))*8*3*farEffectBinding {
		t.Errorf("%d bindings passed by %d lookups: more than %d each", passed, 2*len(bindings)*8, 3*farEffectBinding)
	}
}
