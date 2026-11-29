package typechecker

import (
	"fmt"
	"testing"

	"github.com/SCKelemen/oak/ast"
)

// layoutCallees collects the callee of every rewritten layout builtin call
// under a checked function's body, in source order.
func layoutCallees(expr ast.Expression, out *[]*ast.Identifier) {
	switch e := expr.(type) {
	case *ast.BlockExpression:
		if e.Block == nil {
			return
		}
		for _, statement := range e.Block.Statements {
			switch s := statement.(type) {
			case *ast.ExpressionStatement:
				layoutCallees(s.Expression, out)
			case *ast.VariableDeclaration:
				layoutCallees(s.Value, out)
			}
		}
	case *ast.InfixExpression:
		layoutCallees(e.Left, out)
		layoutCallees(e.Right, out)
	case *ast.InvocationExpression:
		if callee, isName := e.Function.(*ast.Identifier); isName && layoutBuiltinNames[callee.Value] {
			*out = append(*out, callee)
		}
	}
}

// The checker records each layout query by position; the layout model's
// answers are stored with the records (docs/spec/40-records.md section 6b).
// A query the model cannot answer stays unanswered, a query asked in
// several places is listed once, and the list has a fixed order.
func TestLayoutQueriesTakeTheModelsAnswers(t *testing.T) {
	input := `Ring: type = struct { head: u32, tail: u32 }
Named: type = struct { name: string }
ask: (): u32 = size_of[Ring]() + offset_of[Ring](tail) + size_of[Ring]() + align_of[u64]() + size_of[Named]()
`
	tc := setupTypeChecker(input)
	program := parseProgram(input)
	tc.CheckProgram(program)
	if len(tc.Errors()) > 0 {
		t.Fatalf("unexpected errors: %v", tc.Errors())
	}
	var callees []*ast.Identifier
	for _, statement := range program.Statements {
		if function, isFunction := statement.(*ast.FunctionStatement); isFunction && function.Name.Value == "ask" {
			layoutCallees(function.Body, &callees)
		}
	}
	if len(callees) != 5 {
		t.Fatalf("found %d rewritten layout calls, want 5", len(callees))
	}
	for _, callee := range callees {
		if value, answered := tc.LayoutValue(callee.Token); answered {
			t.Fatalf("%s is answered (%d) before the layout model ran", callee.Value, value)
		}
	}
	if answered := tc.AnsweredLayoutQueries(); len(answered) != 0 {
		t.Fatalf("answered queries before the layout model ran: %v", answered)
	}

	tc.AnswerLayoutQueries(func(query LayoutQuery) (uint32, bool) {
		if query.Answered || query.Value != 0 {
			t.Errorf("the model was handed an earlier answer: %+v", query)
		}
		switch {
		case query.TypeName == "Named":
			return 0, false // no placement: a string field
		case query.Kind == "size_of":
			return 8, true
		case query.Kind == "offset_of":
			return 4, true
		}
		return 8, true
	})

	want := []uint32{8, 4, 8, 8}
	for i, callee := range callees[:4] {
		if value, answered := tc.LayoutValue(callee.Token); !answered || value != want[i] {
			t.Fatalf("call %d (%s): LayoutValue = (%d, %v), want (%d, true)", i, callee.Value, value, answered, want[i])
		}
	}
	if value, answered := tc.LayoutValue(callees[4].Token); answered {
		t.Fatalf("size_of[Named]() is answered (%d); the model has no placement for it", value)
	}

	var listed []string
	for _, entry := range tc.AnsweredLayoutQueries() {
		query, recorded := tc.LayoutQueryAt(entry.Token)
		if !recorded || query != entry.Query {
			t.Fatalf("the token of %+v does not name its query: %+v", entry.Query, query)
		}
		listed = append(listed, fmt.Sprintf("%s[%s](%s)=%d", query.Kind, query.TypeName, query.Field, query.Value))
	}
	if got, want := fmt.Sprint(listed), "[offset_of[Ring](tail)=4 size_of[Ring]()=8 align_of[u64]()=8]"; got != want {
		t.Fatalf("answered queries:\n got %s\nwant %s", got, want)
	}

	// A checker validating the same tree adopts the answers with the records.
	validating := setupTypeChecker(input)
	validating.AdoptLayoutQueries(tc)
	if value, answered := validating.LayoutValue(callees[1].Token); !answered || value != 4 {
		t.Fatalf("adopted LayoutValue = (%d, %v), want (4, true)", value, answered)
	}

	// Answering again replaces every answer; none survives a model that
	// declines.
	tc.AnswerLayoutQueries(func(LayoutQuery) (uint32, bool) { return 0, false })
	if answered := tc.AnsweredLayoutQueries(); len(answered) != 0 {
		t.Fatalf("answers survived a model that declined them: %v", answered)
	}
}
