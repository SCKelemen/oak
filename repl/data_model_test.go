package repl

import (
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/target"
)

// A session evaluates at the host target's data model, the one `oak build`
// and `oak prove` use (docs/spec/90-backend.md §2a). It started at a 64-bit
// `int`, so `x + 1 > x` at the largest `int` was true in the REPL and false
// in the built program.
func TestSessionEvaluatesAtTheHostDataModel(t *testing.T) {
	intBits, ptrBits := target.Host().DataModel()
	session := NewSession(t.TempDir())
	if session.IntSize != intBits || session.PtrSize != ptrBits {
		t.Fatalf("a new session has int %d and ptr %d bits; the host target has %d and %d", session.IntSize, session.PtrSize, intBits, ptrBits)
	}
	last := int64(1)<<(intBits-1) - 1
	if _, err := session.Submit(fmt.Sprintf("x := %d", last)); err != nil {
		t.Fatal(err)
	}
	// The sum wraps to the least int, as the compiled `int` addition does.
	outcome, err := session.Submit("x + 1")
	if err != nil || outcome.Value == nil || outcome.Value.Inspect() != fmt.Sprint(-last-1) {
		t.Fatalf("x + 1 at the largest %d-bit int: %+v %v, want %d", intBits, outcome, err, -last-1)
	}
	outcome, err = session.Submit("x + 1 > x")
	if err != nil || outcome.Value == nil || outcome.Value.Inspect() != "false" {
		t.Fatalf("x + 1 > x at the largest %d-bit int: %+v %v, want false", intBits, outcome, err)
	}
	// A binding inferred from a literal past the range is refused: a literal
	// with no context at all is an int, and the checker reports an error at
	// the literal when the value does not fit its type
	// (docs/spec/25-type-inference.md section 3a, OAK-T1501). The checker
	// did not ask that of a literal it typed int for want of a context; #904
	// made the session store such a binding wrapped, as the built program
	// did, and this test held it to that
	// (docs/notes/library-language-requests-2026-11.md, D53).
	if _, err := session.Submit(fmt.Sprintf("past := %d", uint64(last)+1)); err == nil || !strings.Contains(err.Error(), "does not fit in type int") {
		t.Fatalf("past, a binding of %d, must not fit a %d-bit int, got %v", uint64(last)+1, intBits, err)
	}
	if _, err := session.Submit("past"); err == nil {
		t.Fatal("the refused binding left a name behind")
	}
	// The literal range is the build's too.
	if _, err := session.Submit(fmt.Sprintf("fits: int = %d", last)); err != nil {
		t.Fatalf("the largest %d-bit int was rejected: %v", intBits, err)
	}
	if intBits < 64 {
		_, err = session.Submit(fmt.Sprintf("over: int = %d", last+1))
		if err == nil || !strings.Contains(err.Error(), "does not fit in type int") {
			t.Fatalf("%d must not fit a %d-bit int, got %v", last+1, intBits, err)
		}
		// `:intsize(64)` still widens the session on request.
		session.IntSize = 64
		outcome, err = session.Submit("x + 1")
		if err != nil || outcome.Value == nil || outcome.Value.Inspect() != fmt.Sprint(last+1) {
			t.Fatalf("x + 1 with a 64-bit int: %+v %v, want %d", outcome, err, last+1)
		}
	}
}
