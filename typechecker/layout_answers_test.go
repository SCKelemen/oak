package typechecker

import (
	"fmt"
	"strings"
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

// A layout builtin asks about any type (docs/spec/40-records.md section
// 6b). A type with a name is recorded under it, an instance of a generic
// record or sum under the symbol of its specialization; any other type is
// recorded under a spelling over those names and travels as the type
// expression the backends read, so that one type is one query however the
// source writes it. Beside the name, the query keeps the type as the source
// writes it, which is what a diagnostic prints
// (docs/spec/15-diagnostics.md section 4): the application for an
// instance, and the refinement's own name where the query is its base's.
func TestLayoutQueriesNameEveryKindOfType(t *testing.T) {
	input := `Box[A]: type = struct { a: A }
Opt[T]: type = Some: T | None
Slot: type = u16 where value < u16(4)
ask: (): u32 = size_of[Opt[u8]]() + offset_of[Opt[u64]](payload) + size_of[[4]Opt[u8]]() + align_of[[]Box[u8]]() + size_of[[*]u8]() + size_of[Bool]() + size_of[Atomic[u32]]() + size_of[[2]Slot]() + size_of[string]() + size_of[[2][3]Box[Opt[u8]]]()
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
	want := []struct {
		name, field, expression, spelling string
		record                            bool
	}{
		{"Opt_u8", "", "", "Opt[u8]", true},
		{"Opt_u64", "payload", "", "Opt[u64]", true},
		{"[4]Opt_u8", "", "[4]Opt_u8", "[4]Opt[u8]", false},
		{"[]Box_u8", "", "[]Box_u8", "[]Box[u8]", false},
		{"[*]u8", "", "[*]u8", "[*]u8", false},
		{"Bool", "", "", "Bool", false},
		{"Atomic[u32]", "", "(Atomic[u32])", "Atomic[u32]", false},
		{"[2]u16", "", "[2]u16", "[2]Slot", false},
		// A string has no expression the backends read, and so no layout.
		{"string", "", "", "string", false},
		{"[2][3]Box_Opt_u8", "", "[2][3]Box_Opt_u8", "[2][3]Box[Opt[u8]]", false},
	}
	if len(callees) != len(want) {
		t.Fatalf("found %d rewritten layout calls, want %d", len(callees), len(want))
	}
	for i, callee := range callees {
		query, recorded := tc.LayoutQueryAt(callee.Token)
		if !recorded {
			t.Fatalf("call %d: no query recorded", i)
		}
		expression := ""
		if query.Type != nil {
			expression = query.Type.String()
		}
		if query.TypeName != want[i].name || query.Field != want[i].field || query.Record != want[i].record || expression != want[i].expression {
			t.Errorf("call %d: recorded %s[%s](%s) record=%v as %q, want %+v", i, query.Kind, query.TypeName, query.Field, query.Record, expression, want[i])
		}
		if query.Spelling != want[i].spelling {
			t.Errorf("call %d: %s[%s](%s) is spelled %q for a diagnostic, want %q", i, query.Kind, query.TypeName, query.Field, query.Spelling, want[i].spelling)
		}
	}
	// offset_of asks about a field: an array has none, and a tagged
	// union's are tag and payload. Each refusal names the type as the
	// source wrote it.
	const generics = "Opt[T]: type = Some: T | None\nBox[A]: type = struct { a: A }\nSlot: type = u16 where value < u16(4)\n"
	for source, message := range map[string]string{
		"ask: (): u32 = offset_of[[4]u8](x)\n":                                     "offset_of requires a record or tagged union, declared or an instance of a generic one, and [4]u8 is neither",
		"Opt[T]: type = Some: T | None\nask: (): u32 = offset_of[Opt[u8]](Some)\n": "offset_of: tagged union Opt[u8] has the fields tag and payload (docs/spec/92-ffi.md section 2.6), not Some",
		generics + "ask: (): u32 = offset_of[Box[Opt[u8]]](b)\n":                   "offset_of: Box[Opt[u8]] has no field b",
		generics + "ask: (): u32 = offset_of[[4]Opt[u8]](x)\n":                     "offset_of requires a record or tagged union, declared or an instance of a generic one, and [4]Opt[u8] is neither",
		generics + "ask: (): u32 = offset_of[Slot](x)\n":                           "offset_of requires a record or tagged union, declared or an instance of a generic one, and Slot is neither",
	} {
		refusing := setupTypeChecker(source)
		refusing.CheckProgram(parseProgram(source))
		if errors := fmt.Sprint(refusing.Errors()); !strings.Contains(errors, message) {
			t.Errorf("%q: want an error containing %q, got %s", source, message, errors)
		}
	}
}
