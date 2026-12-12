package codegen

import (
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/internal/nestedrecord"
)

// The walks of a program that this package makes by reflection are at the
// value of a record literal's field once: each ends on a literal nested
// forty deep, where a walk through both views of a literal does not
// (library request D109, docs/spec/90-backend.md section 17a).
func TestAWalkOfTheProgramIsAtARecordFieldOnce(t *testing.T) {
	for name, walk := range map[string]func(*ast.Program){
		"functionValueUses":   func(program *ast.Program) { functionValueUses(program) },
		"programUsesFloats":   func(program *ast.Program) { programUsesFloats(program) },
		"assignedOrAddressed": func(program *ast.Program) { assignedOrAddressed(program, false) },
	} {
		t.Run(name, func(t *testing.T) {
			program, _ := nestedrecord.Program(40)
			if !nestedrecord.Ends(func() { walk(program) }) {
				t.Fatalf("the walk of a literal nested 41 deep has not ended after %s: it goes through both views of a record literal", nestedrecord.Deadline)
			}
		})
	}
}
