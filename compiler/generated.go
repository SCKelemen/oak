package compiler

import (
	"fmt"
	"reflect"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/lsp"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/token"
)

// Syntax the compiler generates (docs/spec/15-diagnostics.md section 10).
//
// A derived body, a codec, the machine of a protocol and the tables of a
// literal set are Oak syntax that no source file holds. Every later phase
// checks it like handwritten code, and a diagnostic about it had no place a
// reader could go to: it named the generated function as its file
// (`__derive_hash_S:1:1`), or a line of the generated text, or nothing.
//
// A generator now says what it generates and which clause of the program
// asked for it (generatedFor). Every token it makes carries that record
// (newSynth, parseGeneratedOak), and the diagnostic package reads it: a
// diagnostic about generated syntax is placed at the clause and says what
// was generated (diagnostic.TokenToRange, diagnostic.TokenOrigin).

// generatedFor is the record of the syntax generated for a clause of the
// program. The text names it as the program asked for it: "derive.hash of
// S", "the JSON reader of Inner", "protocol Utf8".
//
// It is spelled as the program writes it here, where it is made: a type
// the root declares under a name it gives up stands under an internal
// spelling (ast.GivenUpName), and the text is put into a message that was
// spelled when it was made (generatedNames, diagnosticNames.finish). The
// warning of a loop in the reader of a record `len` of the root said
// "loop in the JSON reader of 0own_len".
func generatedFor(clause ast.Node, format string, args ...interface{}) *token.Generated {
	generated := &token.Generated{What: ast.SourceSpelling(fmt.Sprintf(format, args...))}
	if clause == nil || reflect.ValueOf(clause).IsNil() {
		return generated
	}
	generated.Package, generated.File = diagnostic.NodeOrigin(clause)
	if at := clauseRange(clause); at != (lsp.Range{}) {
		generated.Line, generated.Column = at.Start.Line+1, at.Start.Character+1
		generated.EndLine, generated.EndColumn = at.End.Line+1, at.End.Character+1
	}
	return generated
}

// clauseRange is the range of a clause as a reader sees it. The token of
// an access `derive.hash` is its dot and the token of a call
// `decode[T, Json](input)` its parenthesis: the clause begins at the name
// the access or the call begins with, and an access ends after its member.
func clauseRange(clause ast.Node) lsp.Range {
	at := diagnostic.NodeToRange(clause)
	if at == (lsp.Range{}) {
		return at
	}
	first := clause
	for descend := true; descend; {
		switch node := first.(type) {
		case *ast.InvocationExpression:
			if descend = node.Function != nil; descend {
				first = node.Function
			}
		case *ast.IndexExpression:
			if descend = node.Left != nil; descend {
				first = node.Left
			}
		default:
			descend = false
		}
	}
	if start := diagnostic.NodeToRange(first); start != (lsp.Range{}) && before(start.Start, at.Start) {
		at.Start = start.Start
	}
	if access, isAccess := clause.(*ast.IndexExpression); isAccess && access.Dot && access.Index != nil {
		if member := diagnostic.NodeToRange(access.Index); member != (lsp.Range{}) && before(at.End, member.End) {
			at.End = member.End
		}
	}
	return at
}

func before(a, b lsp.Position) bool {
	return a.Line < b.Line || a.Line == b.Line && a.Character < b.Character
}

// generatedNames are the functions of generated syntax that only the
// compiler can name (`__oak_json_read_Inner`, `__derive_hash_S`), each with
// what it was generated for. A message that names one says that instead
// (compiler/diagnostic_names.go): "loop in the JSON reader of Inner".
func generatedNames(root *ast.Program) map[string]string {
	var names map[string]string
	for _, stmt := range root.Statements {
		fn, isFunction := stmt.(*ast.FunctionStatement)
		if !isFunction || fn.Name == nil {
			continue
		}
		generated := fn.Name.Token.Generated
		if generated == nil || generated.What == "" || !modules.Reserved(fn.Name.Value) {
			continue
		}
		if names == nil {
			names = map[string]string{}
		}
		names[fn.Name.Value] = generated.What
	}
	return names
}

// generatedFromFile is the record of syntax that is the text of a file the
// reader can open, spliced into the package that asked for it (the literals
// kernel is stdlib/literals.oak): its tokens keep their lines, and a
// diagnostic names the file.
func generatedFromFile(owner ast.Node, file string) *token.Generated {
	generated := &token.Generated{File: file}
	if owner != nil && !reflect.ValueOf(owner).IsNil() {
		generated.Package, _ = diagnostic.NodeOrigin(owner)
	}
	return generated
}

// stampGenerated gives every token of generated syntax its record, as
// stampSemanticContext gives it its context.
func stampGenerated(value reflect.Value, generated *token.Generated) {
	switch value.Kind() {
	case reflect.Ptr, reflect.Interface:
		if value.IsNil() {
			return
		}
		stampGenerated(value.Elem(), generated)
	case reflect.Struct:
		if value.Type() == tokenStructType {
			if value.CanAddr() {
				value.Addr().Interface().(*token.Token).Generated = generated
			}
			return
		}
		for _, i := range tokenFields(value.Type()) {
			field := value.Field(i)
			if field.CanSet() || field.Kind() == reflect.Ptr || field.Kind() == reflect.Interface || field.Kind() == reflect.Slice {
				stampGenerated(field, generated)
			}
		}
	case reflect.Slice:
		for i := 0; i < value.Len(); i++ {
			stampGenerated(value.Index(i), generated)
		}
	case reflect.Map:
		iter := value.MapRange()
		for iter.Next() {
			stampGenerated(iter.Value(), generated)
		}
	}
}
