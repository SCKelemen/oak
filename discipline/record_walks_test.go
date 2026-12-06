package discipline

import (
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/internal/nestedrecord"
)

// The walk of the syntax the analyses share is at the value of a record
// literal's field once, in the order the fields are written: it reads the
// values of a literal by itself (syntaxWalk.value), where a walk by
// reflection alone goes through both views of the literal. It visits a
// value nested seventeen deep once, and ends on a literal nested forty
// deep (library request D109, docs/spec/90-backend.md section 17a).
func TestTheWalkOfSyntaxIsAtARecordFieldOnce(t *testing.T) {
	program, innermost := nestedrecord.Program(16)
	visits := 0
	walkSyntaxAll(program, func(node ast.Node) {
		if name, isName := node.(*ast.Identifier); isName && name == innermost {
			visits++
		}
	})
	if visits != 1 {
		t.Fatalf("the walk visited the value of a field nested 17 deep %d times, want once", visits)
	}
	program, _ = nestedrecord.Program(40)
	if !nestedrecord.Ends(func() { walkSyntaxAll(program, func(ast.Node) {}) }) {
		t.Fatalf("the walk of a literal nested 41 deep has not ended after %s: it goes through both views of a record literal", nestedrecord.Deadline)
	}
}
