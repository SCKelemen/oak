package compiler

import (
	"fmt"
	"path/filepath"
	"reflect"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
)

// A record literal holds each field's value in two views: FieldOrder, the
// fields as written, and Fields, the map a lookup by name reads. The
// parser gives both the node it parsed, and every copy or rewrite must
// leave one node in both views (ast.RecordLiteral.SplitFields).
// These tests hold the copier, the replacing walks, and the programs the
// split was found by.

// splitFieldsUnder calls found for each record literal under root that
// holds a field as two nodes.
func splitFieldsUnder(root any, found func(literal *ast.RecordLiteral, split []ast.SplitField)) {
	seen := map[*ast.RecordLiteral]bool{}
	walkSyntax(reflect.ValueOf(root), func(node any) bool {
		literal, isLiteral := node.(*ast.RecordLiteral)
		if !isLiteral || seen[literal] {
			return true
		}
		seen[literal] = true
		if split := literal.SplitFields(); len(split) != 0 {
			found(literal, split)
		}
		return true
	})
}

// recordLiteralsOf returns the record literals under root that are values
// written with their type's name, in the order a walk meets them, each
// once: the shape of a record type is a record literal too, and is not
// among them.
func recordLiteralsOf(root any) []*ast.RecordLiteral {
	var literals []*ast.RecordLiteral
	seen := map[*ast.RecordLiteral]bool{}
	walkSyntax(reflect.ValueOf(root), func(node any) bool {
		if literal, isLiteral := node.(*ast.RecordLiteral); isLiteral && literal.TypeName != nil && !seen[literal] {
			seen[literal] = true
			literals = append(literals, literal)
		}
		return true
	})
	return literals
}

func recordFieldFormCompilations(t *testing.T, source string) map[string]Compilation {
	t.Helper()
	dir := t.TempDir()
	return map[string]Compilation{
		"a bare source": New().WithSource("main.oak", source),
		"a file":        New().WithFile(filepath.Join(dir, "main.oak"), source),
	}
}

// TestTheRuleOfOneNodeSeesASplitField holds the check itself: a literal
// whose two views hold two nodes for a field, a field only one view has,
// and a literal inside either node of a split field are each reported,
// and a literal as parsed is not.
func TestTheRuleOfOneNodeSeesASplitField(t *testing.T) {
	tree, err := New().WithSource("main.oak", "Slot: type = struct { x: u32, y: u32 }\nPair: type = struct { a: Slot, b: u32 }\nmain: (): i32 {\n  p: Pair = Pair{ a: Slot{ x: 1, y: 2 }, b: 3 }\n  42\n}\n").Parse().Get()
	if err != nil {
		t.Fatal(err)
	}
	count := func() (literals, fields int) {
		splitFieldsUnder(tree.Root, func(_ *ast.RecordLiteral, split []ast.SplitField) {
			literals++
			fields += len(split)
		})
		return literals, fields
	}
	if literals, fields := count(); literals != 0 || fields != 0 {
		t.Fatalf("the tree as parsed holds %d split fields in %d literals", fields, literals)
	}
	var pair *ast.RecordLiteral
	walkSyntax(reflect.ValueOf(tree.Root), func(node any) bool {
		if literal, isLiteral := node.(*ast.RecordLiteral); isLiteral && literal.TypeName != nil && literal.TypeName.Value == "Pair" {
			pair = literal
		}
		return true
	})
	if pair == nil {
		t.Fatal("no literal of Pair in the tree")
	}
	// A copy of the inner literal in the map: two nodes for `a`, and the
	// copy is a literal of its own that the walk reaches through the map.
	inner := *pair.Fields["a"].(*ast.RecordLiteral)
	inner.Fields = map[string]ast.Expression{"x": inner.Fields["x"], "y": &ast.IntegerLiteral{Value: 2}}
	pair.Fields["a"] = &inner
	if literals, fields := count(); literals != 2 || fields != 2 {
		t.Errorf("a field held as two nodes, with a split field inside the map's node: %d fields in %d literals, want 2 in 2", fields, literals)
	}
	delete(pair.Fields, "b")
	pair.Fields["c"] = &ast.IntegerLiteral{Value: 4}
	split := pair.SplitFields()
	var kinds []string
	for _, field := range split {
		kind := "two nodes"
		switch {
		case field.Mapped == nil:
			kind = "the order alone holds it"
		case field.Ordered == nil:
			kind = "the map alone holds it"
		}
		kinds = append(kinds, field.Name+": "+kind)
	}
	if got, want := strings.Join(kinds, "; "), "a: two nodes; b: the order alone holds it; c: the map alone holds it"; got != want {
		t.Errorf("the fields of the literal that are split: %s, want %s", got, want)
	}
	// A literal built with the map alone has one view.
	if split := (&ast.RecordLiteral{Fields: map[string]ast.Expression{"x": &ast.IntegerLiteral{Value: 1}}}).SplitFields(); len(split) != 0 {
		t.Errorf("a literal with no order reports %d split fields", len(split))
	}
}

const nestedLiteralProgram = "Slot: type = struct { x: u32, y: u32 }\nPair: type = struct { a: Slot, b: u32 }\nmain: (): i32 {\n  p: Pair = Pair{ a: Slot{ x: 1, y: 2 }, b: 3 }\n  42\n}\n"

// TestACopyOfSyntaxHoldsARecordFieldOnce holds the compiler's copier: a
// copy has one node for each field, as many nodes as its source and none
// of the source's, with a table of copies and without one; and a copy of
// a literal that is split takes the node its map holds.
func TestACopyOfSyntaxHoldsARecordFieldOnce(t *testing.T) {
	tree, err := New().WithSource("main.oak", nestedLiteralProgram).Parse().Get()
	if err != nil {
		t.Fatal(err)
	}
	nodes := func(root any) (count int, set map[any]bool) {
		set = map[any]bool{}
		walkSyntax(reflect.ValueOf(root), func(node any) bool {
			if set[node] {
				return false
			}
			set[node] = true
			return true
		})
		return len(set), set
	}
	// The function alone: a declaration of a record type holds its name
	// twice (ast.ADTType.Name is the name of its one variant), which a copy
	// without a table of copies makes two nodes of.
	body := tree.Root.Statements[len(tree.Root.Statements)-1]
	written, originals := nodes(body)
	for name, copied := range map[string]ast.Statement{
		"cloneSyntax":      cloneSyntax(reflect.ValueOf(body)).Interface().(ast.Statement),
		"cloneSyntaxGraph": cloneSyntaxGraph(reflect.ValueOf(body), map[any]reflect.Value{}).Interface().(ast.Statement),
	} {
		splitFieldsUnder(copied, func(literal *ast.RecordLiteral, split []ast.SplitField) {
			t.Errorf("%s: the copy holds %d fields of %s as two nodes", name, len(split), literal.String())
		})
		count, set := nodes(copied)
		if count != written {
			t.Errorf("%s: the copy holds %d nodes, its source %d", name, count, written)
		}
		for node := range set {
			if originals[node] {
				t.Errorf("%s: the copy holds a node of its source: %T", name, node)
			}
		}
		if got := len(recordLiteralsOf(copied)); got != 2 {
			t.Errorf("%s: the copy holds %d record literals with a field, want 2", name, got)
		}
	}
	// A literal that is split, as a pass outside this package may leave
	// one: the copy has one node, the copy of the one the map holds.
	pair := recordLiteralsOf(tree.Root)[0]
	pair.Fields["b"] = &ast.IntegerLiteral{Value: 30}
	copied := cloneSyntax(reflect.ValueOf(pair)).Interface().(*ast.RecordLiteral)
	if split := copied.SplitFields(); len(split) != 0 {
		t.Errorf("the copy of a split literal holds %d split fields", len(split))
	}
	if value, isInteger := copied.Fields["b"].(*ast.IntegerLiteral); !isInteger || value.Value != 30 || value == pair.Fields["b"] {
		t.Errorf("the copy of a split literal holds %v for the field, want a copy of the node its map holds", copied.Fields["b"])
	}
}

// TestAReplacementOfARecordFieldIsMadeOnce holds the walks that put
// another value in a place: where the place is a field of a record
// literal the callback is handed the field once and its replacement stands
// in both views; a field it leaves is handed to it through both views, as
// it was, and stays one node.
func TestAReplacementOfARecordFieldIsMadeOnce(t *testing.T) {
	walks := map[string]func(root *ast.Program, replace func(ast.Expression) ast.Expression){
		"transformSyntax": func(root *ast.Program, replace func(ast.Expression) ast.Expression) {
			_ = transformSyntax(reflect.ValueOf(root), func(e ast.Expression) (ast.Expression, error) {
				if replaced := replace(e); replaced != nil {
					return replaced, nil
				}
				return e, nil
			})
		},
		"syntaxVisitor.walk": func(root *ast.Program, replace func(ast.Expression) ast.Expression) {
			visitor := &syntaxVisitor{expr: func(slot reflect.Value) {
				if replaced := replace(slot.Interface().(ast.Expression)); replaced != nil {
					slot.Set(reflect.ValueOf(replaced))
				}
			}}
			visitor.walk(reflect.ValueOf(root), false)
		},
		"rewriteValue": func(root *ast.Program, replace func(ast.Expression) ast.Expression) {
			rewriteExpressions(root, replace)
		},
	}
	for name, walk := range walks {
		t.Run(name, func(t *testing.T) {
			tree, err := New().WithSource("main.oak", nestedLiteralProgram).Parse().Get()
			if err != nil {
				t.Fatal(err)
			}
			replaced, kept := 0, 0
			var made []ast.Expression
			walk(tree.Root, func(e ast.Expression) ast.Expression {
				literal, isInteger := e.(*ast.IntegerLiteral)
				if !isInteger {
					return nil
				}
				switch literal.Value {
				case 1:
					replaced++
					made = append(made, &ast.IntegerLiteral{Token: literal.Token, Value: 100})
					return made[len(made)-1]
				case 3:
					kept++
				}
				return nil
			})
			if replaced != 1 {
				t.Errorf("the callback was handed the field it replaces %d times, want once", replaced)
			}
			if kept != 2 {
				t.Errorf("the callback was handed the field it leaves %d times, want twice: once for each view, as before", kept)
			}
			splitFieldsUnder(tree.Root, func(literal *ast.RecordLiteral, split []ast.SplitField) {
				t.Errorf("the walk leaves %d fields of %s as two nodes", len(split), literal.String())
			})
			inner := recordLiteralsOf(tree.Root)[1]
			if len(made) == 0 || inner.Fields["x"] != made[0] || inner.FieldOrder[0].Value != made[0] {
				t.Errorf("the two views of the field hold %v and %v, want the first replacement in both", inner.Fields["x"], inner.FieldOrder[0].Value)
			}
		})
	}
}

// TestASubjectReplacedInARecordFieldStandsInBothViews holds the derive's
// substitution, which reaches a literal's fields in their written order
// alone: a subject that is a field's whole value is replaced in both
// views, and so is one inside a field's value.
func TestASubjectReplacedInARecordFieldStandsInBothViews(t *testing.T) {
	tree, err := New().WithSource("main.oak", "Slot: type = struct { x: u8, y: u8 }\nmain: (): i32 {\n  value: u8 = 1\n  s: Slot = Slot{ x: value, y: value + 1 }\n  42\n}\n").Parse().Get()
	if err != nil {
		t.Fatal(err)
	}
	literal := recordLiteralsOf(tree.Root)[0]
	made := 0
	copied := substituteIdentifier(literal, "value", func() ast.Expression {
		made++
		return &ast.Identifier{Value: "candidate"}
	})
	if made != 2 {
		t.Errorf("%d candidates made for two occurrences of the subject", made)
	}
	result, isLiteral := copied.(*ast.RecordLiteral)
	if !isLiteral {
		t.Fatalf("the substitution of a literal is %T", copied)
	}
	if split := result.SplitFields(); len(split) != 0 {
		t.Errorf("the substitution leaves %d fields as two nodes", len(split))
	}
	if got, want := result.String(), "{x: candidate, y: (candidate + 1)}"; got != want {
		t.Errorf("the ordered view of the substitution is %s, want %s", got, want)
	}
	for name, value := range result.Fields {
		if strings.Contains(value.String(), "value") {
			t.Errorf("the map's node of the field %s still names the subject: %s", name, value.String())
		}
	}
	if strings.Contains(literal.String(), "candidate") {
		t.Errorf("the substitution changed its source: %s", literal.String())
	}
}

// recordFieldFaces are the programs the rule was found by. Each has an
// early return, a cloned callee and match binder, a guard-clause borrow or
// typestate check, or an effect check that must see the field's one node.
var recordFieldFaces = []struct {
	name, source string
	exit         int
	refused      string
}{
	{name: "a builtin name shadowed in a field after an early return", exit: 42, source: `Slot: type = struct { x: u32, y: u32 }
uses: (c: Bool): u32 {
  c ? { return 1 }
  s: Slot = Slot{ x: (true ? {
    len: (v: [3]u8): u32 = u32(99)
    a: [3]u8 = [1, 2, 3]
    len(a)
  } | { u32(0) }), y: 0 }
  s.x
}
main: (): i32 = uses(false) == 99 ? 42 | 7
`},
	{name: "an arm local named like the match target in a cloned callee", exit: 42, source: `Opt: type = None | Some: u32
Slot: type = struct { x: u32, y: u32 }
apply: (g: (u32) -> u32, o: Opt): u32 {
  v: u32 = o ? | .Some(x) => {
    v: u32 = g(x)
    Slot{ x: v, y: u32(0) }.x
  } | .None => u32(0)
  v
}
f: (k: u32, o: Opt): u32 = apply(fn(w: u32): u32 = w + k, o)
main: (): i32 = f(u32(2), .Some(u32(40))) == u32(42) ? 42 | 7
`},
	{name: "a catch-all binder named like the match target in a cloned callee", exit: 42, source: `Slot: type = struct { x: u32, y: u32 }
pick: (g: (u32) -> u32, k: u32): u32 {
  n: u32 = k ? | 0 => u32(0) | n => Slot{ x: g(n), y: u32(0) }.x
  n
}
f: (j: u32, k: u32): u32 = pick(fn(w: u32): u32 = w + j, k)
main: (): i32 = f(u32(2), u32(40)) == u32(42) ? 42 | 7
`},
	{name: "a record over an array of its block after an early return", refused: "OAK-B0109", source: `Cursor[R]: type = struct { data: View[u8, R], pos: u32 }
read: (c: Bool): u8 {
  c ? { return u8(1) }
  x: u8 = (true ? {
    a: [4]u8 = [4]u8{ 41, 42, 43, 44 }
    Cursor { data: view(&a), pos: 0 }
  } | {
    b: [4]u8 = [4]u8{ 5, 6, 7, 8 }
    Cursor { data: view(&b), pos: 0 }
  }).data[1]
  x
}
main: (): i32 = i32(read(false))
`},
	{name: "a typestate handle forged in a field after an early return", refused: "OAK-B0121", source: `Segment[S]: type = struct { id: u32, generation: u32 }
Custody: protocol = {
  resource Segment
  initial Fresh
  publish: Fresh -> Published via publish(consumed s)
  offload: Published -> Offloaded via offload(consumed s)
  evict: Offloaded -> Evicted via evict(consumed s)
}
publish: (s: Segment[Fresh]): Segment[Published] = Segment { id: s.id, generation: s.generation + u32(1) }
offload: (s: Segment[Published]): Segment[Offloaded] = Segment { id: s.id, generation: s.generation + u32(1) }
evict: (s: Segment[Offloaded]): Segment[Evicted] = Segment { id: s.id, generation: s.generation + u32(1) }
Box: type = struct { seg: Segment[Evicted], n: u32 }
forge: (c: Bool): u32 {
  c ? { return u32(1) }
  b: Box = Box{ seg: Segment { id: u32(0), generation: u32(0) }, n: u32(42) }
  b.n
}
main: (): i32 = i32_bits_u32(forge(false))
`},
	{name: "a handle consumed by a method in a field after an early return", refused: "OAK-B0111", source: `Handle: type = Open: u32 | Closed
Seen: type = struct { shut: u32, n: u32 }
fn (h: Handle) peek(): u32 = u32(41)
fn (h: Handle) close(): u32 = u32(1)
Lifecycle: protocol = {
  resource Handle
  initial Open
  look: Open -> Open via Handle.peek(borrowed receiver)
  shut: Open -> Closed via Handle.close(consumed receiver)
}
f: (c: Bool, h: Handle): u32 {
  c ? { return u32(1) }
  s: Seen = Seen{ shut: h.close(), n: u32(0) }
  s.shut + h.peek()
}
main: (): i32 = i32_bits_u32(f(false, .Open(u32(7))))
`},
	{name: "a library call in a field under a forbids clause after an early return", exit: 42, source: `Slot: type = struct { x: i32, y: i32 }
hot: (stop: Bool): i32 forbids { Os.Syscall } = {
  stop ? { return 1 }
  s: Slot = Slot{ x: i32(c.Int(42)), y: 0 }
  s.x
}
main: (): i32 = hot(false) == 42 ? 42 | 7
`},
	{name: "a qualified variant over an array of its block in a field", refused: "OAK-B0109", source: `Wrap: type = | Hold: []u8
Holder: type = struct { w: Wrap, pos: u32 }
read: (): u32 {
  (true ? {
    a: [4]u8 = [4]u8{ 41, 42, 43, 44 }
    Holder{ w: Wrap.Hold(view(&a)), pos: 42 }
  } | {
    b: [4]u8 = [4]u8{ 5, 6, 7, 8 }
    Holder{ w: Wrap.Hold(view(&b)), pos: 7 }
  }).pos
}
main: (): i32 = i32_bits_u32(read())
`},
}

// TestTheFacesOfASplitRecordField builds and runs, or checks, the programs
// the rule was found by, as a bare source and as a file.
func TestTheFacesOfASplitRecordField(t *testing.T) {
	skipInShort(t)
	for i, face := range recordFieldFaces {
		t.Run(face.name, func(t *testing.T) {
			t.Parallel()
			for read, comp := range recordFieldFormCompilations(t, face.source) {
				if face.refused != "" {
					checked := comp
					checked.codegenChecks = true
					if _, err := checked.Check().Get(); err == nil || !strings.Contains(err.Error(), face.refused) {
						t.Errorf("as %s: the check says %v, want %s", read, err, face.refused)
					}
					continue
				}
				name := fmt.Sprintf("d109_face_%d_%s", i, strings.ReplaceAll(strings.TrimPrefix(read, "a "), " ", "_"))
				if _, exit, abnormal := buildAndRunFrom(t, name, comp); abnormal || exit != face.exit {
					t.Errorf("as %s: the built program returns %d (abnormal: %v), want %d", read, exit, abnormal, face.exit)
				}
			}
		})
	}
}
