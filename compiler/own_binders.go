package compiler

import (
	"github.com/SCKelemen/oak/ast"
)

// The binders of generated text (docs/spec/83-modules.md section 7;
// library request D83).
//
// A derive, a codec, the projections of a protocol and the functions of a
// literal set are Oak syntax that no source file holds, and they stand in
// the package of the program that asked for them. Their parameters, locals
// and arm binders were spelled as a reader of the generator spells them:
// `src`, `state`, `oak_done`, `i`. A name is looked up by its spelling, so
// such a binder met the program's own declarations: a global `src` beside
// a codec, a function `state` beside a protocol and a type `bytes` beside
// a literal set were refused in text no reader can open ("parameter 'src'
// already declared in outer scope ... in the code the compiler
// generated"), each a program that names nothing twice.
//
// So every binder the compiler declares in generated text takes a spelling
// no program can write (ast.CompilerBinder), and with it every identifier
// THE COMPILER WROTE that resolves to it. An identifier of the program is
// never respelled.
//
// The second sentence is the rule, and the reason is a row. A guard, an
// effect, an initial value and a predicate of the program are spliced
// into a projection while it is built, so by the time the function is
// made the program's identifiers stand in the scope of the generated
// binders. With every identifier that resolves to a binder respelled, a
// guard that reads a global `oak_done` of the program was respelled with
// the projection's local of that name and read it: the program was
// accepted and gave 7 where the same program with the global under a name
// of its own gives 42 (it was refused before, OAK-T1003, the local against
// the global). The builder marks every token it makes
// (token.Token.Synthetic, compiler/synth.go) and a spliced clone keeps its
// source tokens, so the two are told apart, and after the renaming a name
// of the program cannot find a binder of the compiler: the guard reads the
// global, 42.
//
// And an identifier the compiler wrote means a binder only where the
// generator meant one. Generated text also names declarations of the
// program: the type a derive is asked for, before the dot of a variant it
// constructs, `Cmd.Put(field0)`; a refinement it constructs; a function it
// calls. A program may call its type `field0`, and the checker reads a
// name before a dot as the type declared under it, so the generated text
// meant the type there and the local in the brackets. The builder says of
// such an identifier that it names a declaration (synth.name), and it is
// left as the program spells it. Respelled by its spelling, it was a
// method of the local's type that does not exist, and a program that was
// accepted before the binders had their spelling was refused in generated
// text.
//
// The binders a program is meant to read keep their names, and a
// generator says which they are where it makes them: the payload of a
// step, the element a quantifier binds, and `data`, which is the
// language's name for the record of a protocol (docs/spec/112-protocols.md
// section 2). Where a projection moves the program's `data` to a copy of
// its own, it writes the copy's spelling on those identifiers itself
// (renameIdentifier, compiler/protocols.go).
//
// Two names are left as they are, each held by a test of its own: the
// binder of the propagation form (compiler/try.go, tryName) and the names
// of the helpers (`__derive_hash_T`), which no call of a program reaches.

// ownBinders gives every parameter, local and arm binder that the
// compiler declared in fn the spelling of ast.CompilerBinder.
//
// theirs reports a binder that is the program's or the language's and
// keeps its name. written reports an identifier the compiler wrote to
// mean a binder: only those follow a binder to its new spelling.
func ownBinders(fn *ast.FunctionStatement, theirs func(binder any, name string) bool, written func(id *ast.Identifier) bool) {
	if fn == nil {
		return
	}
	var binders []any
	uses := map[any][]*ast.Identifier{}
	walk := nameWalk{
		use: func(id *ast.Identifier, scope *nameScope, _ bool) {
			if binder := scope.find(id.Value); binder != nil {
				uses[binder] = append(uses[binder], id)
			}
		},
		bound: func(binder any) { binders = append(binders, binder) },
	}
	walk.function(fn, nil)
	prefix := ast.CompilerBinder(ast.BinderOfGeneratedText, "")
	for _, binder := range binders {
		switch binder.(type) {
		case *ast.FunctionParameter, *ast.VariableDeclaration, *ast.BindingPattern:
		default:
			continue
		}
		name := binderName(binder)
		if name == nil || name.Value == "" || name.Value == "_" {
			continue
		}
		if _, made := ast.CompilerBinderNamed(name.Value); made || theirs(binder, name.Value) {
			continue
		}
		// What the program wrote is kept as it stands: its spelling, and
		// the record of where the spelling came from.
		type kept struct {
			id      *ast.Identifier
			value   string
			literal string
			origin  ast.IdentifierOrigin
		}
		var programs []kept
		for _, id := range uses[binder] {
			if !written(id) {
				programs = append(programs, kept{id, id.Value, id.Token.Literal, id.Origin})
			}
		}
		renameBinder(fn, binder, prefix)
		for _, k := range programs {
			k.id.Value, k.id.Token.Literal, k.id.Origin = k.value, k.literal, k.origin
		}
	}
}

// ownBindersOfText is ownBinders for the functions of generated text that
// was parsed, before anything of the program is spliced into it: every
// identifier of it is the compiler's. keep names the binders the program's
// text will read once it is spliced in.
func ownBindersOfText(statements []ast.Statement, keep ...string) {
	kept := map[string]bool{}
	for _, name := range keep {
		kept[name] = true
	}
	for _, statement := range statements {
		if fn, isFunction := statement.(*ast.FunctionStatement); isFunction {
			ownBinders(fn, func(_ any, name string) bool { return kept[name] }, func(*ast.Identifier) bool { return true })
		}
	}
}
