package typechecker

import (
	"reflect"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/internal/nestedrecord"
	"github.com/SCKelemen/oak/object"
)

// The walks of syntax that the checker makes by reflection are at the
// value of a record literal's field once: each ends on a literal nested
// forty deep, where a walk through both views of a literal does not, and
// the one with a callback is handed a value nested seventeen deep once
// (library request D109, docs/spec/90-backend.md section 17a).
func TestAWalkOfSyntaxIsAtARecordFieldOnce(t *testing.T) {
	program, innermost := nestedrecord.Program(16)
	visits := 0
	walkTemplateSyntax(reflect.ValueOf(program), func(node any) {
		if name, isName := node.(*ast.Identifier); isName && name == innermost {
			visits++
		}
	})
	if visits != 1 {
		t.Errorf("walkTemplateSyntax was at the value of a field nested 17 deep %d times, want once", visits)
	}
	for name, walk := range map[string]func(*ast.Program){
		"walkTemplateSyntax": func(program *ast.Program) {
			walkTemplateSyntax(reflect.ValueOf(program), func(any) {})
		},
		"stampSemanticContext": func(program *ast.Program) {
			stampSemanticContext(reflect.ValueOf(program), "a context")
		},
		"mutatedGlobalBindings": func(program *ast.Program) { mutatedGlobalBindings(program) },
		"eraseRegionsInDeclarations": func(program *ast.Program) {
			eraseRegionsInDeclarations(reflect.ValueOf(program), map[string]bool{}, map[string]RegionRecord{})
		},
		"rewriteRefinementApplications": func(program *ast.Program) {
			(&TypeChecker{}).rewriteRefinementApplications(reflect.ValueOf(program), &refinementTemplateSet{})
		},
		"checkSealedResourceConstruction": func(program *ast.Program) {
			model := ResourceModel{SealedInitialConstructors: map[string]string{"Handle": "open"}}
			New(object.NewEnvironment()).checkSealedResourceConstruction(program, model)
		},
	} {
		t.Run(name, func(t *testing.T) {
			program, _ := nestedrecord.Program(40)
			if !nestedrecord.Ends(func() { walk(program) }) {
				t.Fatalf("the walk of a literal nested 41 deep has not ended after %s: it goes through both views of a record literal", nestedrecord.Deadline)
			}
		})
	}
}
