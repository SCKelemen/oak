package evaluator

import (
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/object"
)

// What an index expression is (docs/spec/83-modules.md section 3.4).
//
// `text[i]`, `p.x` and `Shape.Dot` are one node: an element of a value, a
// field of a value, a variant of a type. The names of sum types, of
// generic types and of types that are another type are not in the scope
// of values, so a parameter, a local or the binder of a pattern may carry
// one, and the binder of a pattern may carry the name of a record type or
// of a composition as well. The type checker has the scope and the
// declared types. It decides which of the three an expression is, and
// writes what it decided on the expression (ast.IndexReading,
// typechecker.checkIndexExpression).
//
// The interpreter asked its own table of declared types, and asked it
// before the scope: a name the table holds, with a name after the dot or
// in the brackets, was a variant of the type. Under
//
//	bytes: type = i64
//	first: (bytes: []u8, i: u32): u32 = (bytes[i] == u8(1) ? 1 | 0)
//
// the checker and every build read an element of the parameter, and the
// interpreter made a value of the type `bytes` with the variant `i`.
// Compared for equality or matched against a pattern with a wildcard,
// that value stopped nothing: `oak prove` refuted a theorem the built
// program satisfies, and a session printed 0 where the program gives 1.
// In any other position the evaluation stopped on the value, a session
// showed the error, and the provers decided by a rung that does not
// evaluate, or left the theorem open. Four things reached it:
//
//   - a name in brackets after a parameter, a local or the binder of a
//     pattern under the name of a declared type, of a type of the
//     standard library, or of a type a selective or an open import binds;
//   - a field read with a dot from the binder of a pattern under the name
//     of a record type or of a composition: the table holds those too,
//     and nothing in it tells a composition from a sum type;
//   - the host form of a kernel (docs/spec/56-kernels.md section 2a),
//     which the interpreter writes where it evaluates the kernel: a local
//     that lives across a barrier was `oak_priv_<name>[oak_lane]`, the
//     temporary of a shuffle `oak_sh<n>[oak_lane]`, and `lane(G)` in the
//     brackets of an array of the kernel was the name `oak_lane`, each
//     under a type of the program with the array's name (the names the
//     host form adds are spelled as no type can be since,
//     ast.CompilerBinder; an array of the kernel's own still can be);
//   - and, by a second reading of a spelling, a name in brackets spelled
//     `raw`, which was the accessor `raw` of a sum value, a member that a
//     tree no checker read may hold: `v[raw]` and `fs[raw](x)` stopped
//     the evaluation.
//
// This file is the one place the interpreter decides what an index
// expression is. It asks the record. An expression without one is read
// by its syntax, by the rule the checker applies: a variant only where a
// dot is written after the name of a declared type that is no record
// type, and a name in brackets after a value that has elements is an
// expression. An expression without a record that is evaluated as an
// index is one of a tree no checker read, which is what a test of the
// interpreter alone evaluates, or one a pass wrote after the checker ran,
// which is the host form of a kernel. A checked program holds others
// without a record, each typed by another rule than an index's and
// evaluated by it: the callee of a call, the target of a store, and what
// a template declares, which only its instances run
// (compiler.TestEveryIndexOfACheckedProgramIsRead). index_reading_test.go
// holds the interpreter's sources to this file.

// indexReading returns what ie is read as: an element of the value before
// the brackets, a field of the value before the dot, or a variant of the
// type that the name before the dot is the name of. It answers
// ast.IndexUnread where nothing says, and the value before the dot or the
// bracket then tells a field from an element, as it did (indexedByName).
func indexReading(ie *ast.IndexExpression, env *object.Environment) ast.IndexReading {
	if ie.Read != ast.IndexUnread {
		return ie.Read
	}
	// No checker read the expression. The checker reads a variant where a
	// dot is written after the name of a sum type, a generic type or a
	// type that is another type, with a name after the dot
	// (typechecker.checkIndexExpression), and nowhere else. The name of a
	// record type is in the checker's scope of values and has no variant:
	// a dot after it reads a field.
	if !ie.Dot {
		return ast.IndexUnread
	}
	name, named := ie.Left.(*ast.Identifier)
	if _, variant := ie.Index.(*ast.Identifier); !named || !variant || notTypeCached(name, env) {
		return ast.IndexUnread
	}
	if _, isRecord := env.GetRecordDecl(name.Value); isRecord {
		return ast.IndexUnread
	}
	return ast.IndexVariant
}

// indexedByName reports whether the name that stands as the index of ie
// is an expression that gives the index of an element of left, the value
// before it, and no name of a member of left. The checker's reading says
// so. Where there is none, the name is an index after a bracket when left
// has elements, whatever it is spelled like; after a dot, and after a
// value that has members and no elements, it is a member's name, as it
// was before the tree told a dot from a bracket.
func indexedByName(ie *ast.IndexExpression, left object.Object, env *object.Environment) bool {
	switch indexReading(ie, env) {
	case ast.IndexElement:
		return true
	case ast.IndexField:
		return false
	}
	if ie.Dot {
		return false
	}
	switch left.(type) {
	case *object.Array, *object.View:
		return true
	}
	return false
}
