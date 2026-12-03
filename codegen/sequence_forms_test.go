package codegen

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/typechecker"
)

// A form the emitter lowers by its spelling has a name where a call has a
// callee, and the sequencing pass (docs/spec/90-backend.md section 15,
// codegen/sequence.go) leaves the name at the call: only the arguments are
// operands. Each shape of that is pinned here so the emitted text changes
// only on purpose; compiler/e2e_foreign_arguments_test.go builds and runs
// the forms with every shape of argument.
func TestLibraryFormsKeepTheirNameAndTheirTurn(t *testing.T) {
	const prelude = `package main

calloc: (n: c.Size, width: c.Size): c.Ptr = c.extern("calloc")

next: (log: [*]u32): u32 {
  log[0] = log[0] + 1
  log[0]
}

grab: (log: [*]u32): c.Ptr {
  log[0] = log[0] + 1
  calloc(c.Size(u32(64)), c.Size(u32(1)))
}

pub three: (a: u32, b: c.UInt32, d: u32): u32 = a + u32(b) + d
pub plain: (a: u32, b: u32, d: u32): u32 = a + b + d

main: (): u32 {
  s: [1]u32
  p: c.Ptr = grab(span(&s))
  n: u32 = 4
`
	const next = "oak_next( (oak_span_u32){ s.v, 1 } )"
	const grab = "oak_grab( (oak_span_u32){ s.v, 1 } )"
	for _, tt := range []struct {
		name string
		body string
		want []string
		// calls is how often the body's `grab` is written in main, beyond
		// the one that initializes p.
		calls int
	}{
		{"both arguments of c.own are calls", "  unsafe {\n    doc: Buffer[u8] = c.own[u8](grab(span(&s)), next(span(&s)))\n  }\n  n", []string{
			"void * oak__seq_0 = " + grab + ";\n",
			"u32 oak__seq_1 = " + next + ";\n",
			"oak_span_u8 doc     = (oak_span_u8){ (u8 *)( oak__seq_0 ), (u32)( oak__seq_1 ) }",
		}, 1},
		{"one call stays inline", "  unsafe {\n    seen: []u8 = c.borrow[u8](p, next(span(&s)))\n  }\n  n", []string{
			"oak_view_u8 seen     = (oak_view_u8){ (const u8 *)( p ), (u32)( " + next + " ) }",
		}, 0},
		{"the pointer of c.borrow_mut is a call", "  unsafe {\n    held: [*]u8 = c.borrow_mut[u8](grab(span(&s)), n)\n  }\n  n", []string{
			"oak_span_u8 held     = (oak_span_u8){ (u8 *)( " + grab + " ), (u32)( n ) }",
		}, 1},
		{"c.borrow_string writes its operand once", "  unsafe {\n    text: []u8 = c.borrow_string(grab(span(&s)))\n  }\n  n", []string{
			"static inline oak_view_u8 oak_borrow_string(const void *p) {\n  oak_view_u8 result = { (const u8 *)p, oak_cstr_len( p ) };\n  return result;\n}\n",
			"oak_view_u8 text     = oak_borrow_string( " + grab + " )",
		}, 1},
		{"receiver and selector of a send are calls", "  unsafe {\n    sent: c.Ptr = c.msg_send[() -> c.Ptr](grab(span(&s)), grab(span(&s)))\n  }\n  n", []string{
			"void * oak__seq_0 = " + grab + ";\n",
			"void * oak__seq_1 = " + grab + ";\n",
			"void * sent     = (( void * (*)( void *, void * ) )( objc_msgSend ))( oak__seq_0, oak__seq_1 )",
		}, 2},
		{"a conversion between calls is held like a cast", "  three(next(span(&s)), c.UInt32(next(span(&s))), next(span(&s)))", []string{
			"u32 oak__seq_0 = " + next + ";\n",
			"uint32_t oak__seq_1 = ((uint32_t)( " + next + " ));\n",
			"u32 oak__seq_2 = " + next + ";\n",
			"oak_three( oak__seq_0, oak__seq_1, oak__seq_2 )",
		}, 0},
		{"two conversions of calls", "  q: c.Ptr = calloc(c.Size(next(span(&s))), c.Size(next(span(&s))))\n  n", []string{
			"size_t oak__seq_0 = ((size_t)( " + next + " ));\n",
			"size_t oak__seq_1 = ((size_t)( " + next + " ));\n",
			"oak_extern_calloc( oak__seq_0, oak__seq_1 )",
		}, 0},
		{"the operand of an instruction function between calls", "  plain(next(span(&s)), arm64.clz32(next(span(&s))), next(span(&s)))", []string{
			"u32 oak__seq_0 = " + next + ";\n",
			"u32 oak__seq_1 = " + next + ";\n",
			"u32 oak__seq_2 = " + next + ";\n",
			"oak_plain( oak__seq_0, oak_arm64_clz32( oak__seq_1 ), oak__seq_2 )",
		}, 0},
		{"conversions of names stay inline", "  q: c.Ptr = calloc(c.Size(n), c.Size(u32(1)))\n  n", []string{
			"oak_extern_calloc( ((size_t)( n )), ((size_t)( ((u32)( 1 )) )) )",
		}, 0},
	} {
		t.Run(tt.name, func(t *testing.T) {
			output := generateC(t, prelude+tt.body+"\n}\n")
			for _, want := range tt.want {
				if !strings.Contains(output, want) {
					t.Fatalf("emitted C lacks\n%s\n— output:\n%s", want, output)
				}
			}
			_, body, found := strings.Cut(output, "u32 oak_main(  ) {")
			if !found {
				t.Fatalf("no main in the emitted C:\n%s", output)
			}
			// The name of a form is no expression of C: nothing of it may
			// reach the C compiler, as a temporary or anywhere else.
			for _, leak := range []string{"__typeof__", "c.own", "c.borrow", "c.msg_send", "c.UInt32", "c.Size", "arm64."} {
				if strings.Contains(body, leak) {
					t.Fatalf("%q reached the emitted C:\n%s", leak, body)
				}
			}
			if got := strings.Count(body, grab) - 1; got != tt.calls {
				t.Fatalf("grab is written %d time(s), want %d:\n%s", got, tt.calls, body)
			}
			if !strings.Contains(strings.Join(tt.want, ""), "oak__seq_") && strings.Contains(body, "oak__seq_") {
				t.Fatalf("an operand nothing can reorder was held:\n%s", body)
			}
		})
	}
}

// libraryName writes `library.member` and `library.member[argument]` as the
// parser does.
func libraryName(library, member string, bracketed bool) ast.Expression {
	var name ast.Expression = &ast.IndexExpression{Dot: true, Left: &ast.Identifier{Value: library}, Index: &ast.Identifier{Value: member}}
	if bracketed {
		name = &ast.IndexExpression{Left: name, Index: &ast.Identifier{Value: "u8"}}
	}
	return name
}

// The callee of a library form is a name, with its bracket or without, for
// every member of every compiler-known library: the pass asks for the
// shape, not for a list, so a member that gains a bracket is covered the
// day it is written. The form is the library's where the type checker
// marked the call as one (ast.CallLibrary): a call of the same shape
// without the mark goes through a binding of the program named like the
// library, and its receiver, or the element it reads, is an operand. A
// callee that is a value stays an operand.
func TestNameOfALibraryFormIsNoOperand(t *testing.T) {
	cg := New("main", typechecker.New(object.NewEnvironment()))
	arguments := []ast.Expression{&ast.Identifier{Value: "p"}, &ast.Identifier{Value: "n"}}
	for _, library := range []string{"c", "arm64", "simd"} {
		if !typechecker.CompilerKnownLibrary(library) {
			t.Fatalf("%s is no compiler-known library: the test names the wrong ones", library)
		}
		for _, member := range []string{"own", "borrow", "borrow_mut", "msg_send", "disown", "Size", "clz32", "a_member_to_come"} {
			for _, bracketed := range []bool{false, true} {
				call := &ast.InvocationExpression{Function: libraryName(library, member, bracketed), Arguments: arguments, CheckedBinding: ast.CallLibrary}
				if operand := cg.calleeOperand(call); operand != nil {
					t.Errorf("the callee %s is taken for an operand: %s", call.Function.String(), operand.String())
				}
				if members := cg.groupOf(call); len(members) != 3 || members[0] != nil || members[1] != arguments[0] || members[2] != arguments[1] {
					t.Errorf("the group of %s is not its arguments", call.String())
				}
				// The same callee where the checker found a binding of the
				// library's name: the receiver of a method, or the element
				// of a field, is evaluated.
				own := &ast.InvocationExpression{Function: libraryName(library, member, bracketed), Arguments: arguments}
				want := own.Function
				if !bracketed {
					want = own.Function.(*ast.IndexExpression).Left
				}
				if operand := cg.calleeOperand(own); operand != want {
					t.Errorf("without the checker's mark the callee %s is a value of the program's, and its operand is %v, want %s", own.Function.String(), operand, want.String())
				}
			}
		}
	}
	table := &ast.IndexExpression{Left: &ast.Identifier{Value: "table"}, Index: &ast.Identifier{Value: "i"}}
	if operand := cg.calleeOperand(&ast.InvocationExpression{Function: table, Arguments: arguments}); operand != table {
		t.Errorf("a callee read from a table is evaluated and is an operand, got %v", operand)
	}
	receiver := &ast.Identifier{Value: "queue"}
	method := &ast.IndexExpression{Dot: true, Left: receiver, Index: &ast.Identifier{Value: "push"}}
	if operand := cg.calleeOperand(&ast.InvocationExpression{Function: method, Arguments: arguments}); operand != receiver {
		t.Errorf("the receiver of a method call is its operand, got %v", operand)
	}
	field := &ast.IndexExpression{Left: libraryName("handlers", "own", false), Index: &ast.Identifier{Value: "i"}}
	if operand := cg.calleeOperand(&ast.InvocationExpression{Function: field, Arguments: arguments}); operand != field {
		t.Errorf("a callee read from a record's table is an operand, got %v", operand)
	}
}

// The pass guards its own groups: a name of a form that reaches a
// temporary stops the build with the form's place instead of handing the
// C compiler `__typeof__( c.own[ u8 ] ) oak__seq_0 = c.own[ u8 ];`.
func TestHeldFormNameIsRefused(t *testing.T) {
	for _, bracketed := range []bool{false, true} {
		tc := typechecker.New(object.NewEnvironment())
		cg := New("main", tc)
		name := libraryName("c", "own", bracketed)
		if got := cg.hoist(name, name, tc); got != name {
			t.Fatalf("the name %s was replaced by %s", name.String(), got.String())
		}
		if cg.output.Len() != 0 || cg.seqCounter != 0 {
			t.Fatalf("a temporary was written for %s: %q", name.String(), cg.output.String())
		}
		if len(cg.globalErrors) != 1 || !strings.Contains(cg.globalErrors[0].Error(), "internal error") || !strings.Contains(cg.globalErrors[0].Error(), "own") {
			t.Fatalf("refusals for %s: %v", name.String(), cg.globalErrors)
		}
	}
	// A local named like a library is a value: its field is read and held
	// like any other.
	tc := typechecker.New(object.NewEnvironment())
	cg := New("main", tc)
	cg.localTypes = map[string]localContainer{"c": {}}
	if cg.refuseHeldFormName(libraryName("c", "own", false), tc) || len(cg.globalErrors) != 0 {
		t.Fatalf("a field of a local named c was refused: %v", cg.globalErrors)
	}
	indexed := &ast.IndexExpression{Left: &ast.Identifier{Value: "c"}, Index: &ast.Identifier{Value: "i"}}
	plain := New("main", tc)
	if plain.refuseHeldFormName(indexed, tc) || len(plain.globalErrors) != 0 {
		t.Fatalf("an element of an array named c was refused: %v", plain.globalErrors)
	}
}
