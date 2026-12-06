package compiler

import (
	"reflect"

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
// And a binder is the compiler's only when the compiler wrote the
// identifier that declares it. A clause of the program that is spliced
// into a generated function can declare binders of its own: the arm of a
// match in a guard, a local of an effect. Those are the program's, like
// the identifiers that read them, and they keep their spelling. Taken for
// the compiler's because they stand in a function the compiler made, such
// a binder got the compiler's spelling while the identifiers that read it
// kept the program's: a guard `pick(to) ? | .Got(v) => v == 3 | .Gone =>
// false` was refused for an undefined `v`, in a program that was accepted
// before the binders had their spelling, and beside a global `v` of the
// program the guard read the global, where the rule against a second
// declaration of a name refuses the arm.
//
// The binders a program is meant to read keep their names, and a
// generator says which they are where it makes them: the payload of a
// step, the element a quantifier binds, and `data`, which is the
// language's name for the record of a protocol (docs/spec/112-protocols.md
// section 2). Where a projection moves the program's `data` to a copy of
// its own, it writes the copy's spelling on the identifiers that name the
// record itself (recordAs).
//
// Two names are left as they are, each held by a test of its own: the
// binder of the propagation form (compiler/try.go, tryName) and the names
// of the helpers (`__derive_hash_T`), which no call of a program reaches.

// ownBinders gives every parameter, local and arm binder that the
// compiler declared in fn the spelling of ast.CompilerBinder.
//
// theirs reports a binder that the compiler made under a name of the
// program or of the language, which keeps its name. written reports an
// identifier the compiler wrote: a binder is the compiler's when its
// declaring identifier is one, and only identifiers the compiler wrote
// follow a binder to its new spelling.
//
// What an identifier of the compiler's means is found among the binders
// the compiler declared, and a binder that a clause of the program
// declares is not in its sight. The statements of an effect are spliced
// into the block of the projection, so a local of an effect is in scope
// for the statements the compiler wrote after it: an effect with a local
// `oak_done` stood between the projection's own `oak_done` and the
// assignment to it that the compiler wrote, and by the spelling alone the
// assignment was to the program's local.
func ownBinders(fn *ast.FunctionStatement, theirs func(binder any, name string) bool, written func(id *ast.Identifier) bool) {
	if fn == nil {
		return
	}
	// The binders of fn as they come into scope, and every identifier
	// that is read as a name with the scope at its place.
	type read struct {
		id    *ast.Identifier
		scope *nameScope
	}
	var binders []any
	var reads []read
	walk := nameWalk{
		use:   func(id *ast.Identifier, scope *nameScope, _ bool) { reads = append(reads, read{id, scope}) },
		bound: func(binder any) { binders = append(binders, binder) },
	}
	walk.function(fn, nil)

	// A binder that a clause of the program declares, spliced into the
	// function, is the program's: the compiler did not write the
	// identifier that declares it.
	compilers := func(binder any) bool {
		name := binderName(binder)
		return name != nil && written(name)
	}
	own := map[any]bool{}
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
		if _, made := ast.CompilerBinderNamed(name.Value); made || theirs(binder, name.Value) || !compilers(binder) {
			continue
		}
		own[binder] = true
	}
	uses := map[any][]*ast.Identifier{}
	for _, r := range reads {
		// What the program wrote is kept as it stands.
		if !written(r.id) {
			continue
		}
		for scope := r.scope; scope != nil; scope = scope.parent {
			if scope.name != r.id.Value || !compilers(scope.binder) {
				continue
			}
			if own[scope.binder] {
				uses[scope.binder] = append(uses[scope.binder], r.id)
			}
			break
		}
	}
	prefix := ast.CompilerBinder(ast.BinderOfGeneratedText, "")
	for _, binder := range binders {
		if own[binder] {
			respellBinder(fn, binder, uses[binder], prefix)
		}
	}
}

// respellBinder gives a binder of fn, and the identifiers that were found
// to mean it, the spelling prefix + its name. The identifiers keep the
// generator's spelling for a diagnostic (ast.Identifier.SourceSpelling).
func respellBinder(fn *ast.FunctionStatement, binder any, uses []*ast.Identifier, prefix string) {
	declared := binderName(binder)
	if declared == nil {
		return
	}
	to := prefix + declared.Value
	rename := func(id *ast.Identifier) {
		if id.Origin == ast.OriginalIdentifier {
			id.Token.Literal = id.Value
			id.Origin = ast.RenamedSourceIdentifier
		}
		id.Value = to
	}
	for _, id := range uses {
		rename(id)
	}
	if param, isParameter := binder.(*ast.FunctionParameter); isParameter {
		// A literal names a typed parameter twice (ast.FunctionLiteral).
		walkSyntax(reflect.ValueOf(fn), func(node any) bool {
			if literal, isLiteral := node.(*ast.FunctionLiteral); isLiteral {
				for i, own := range literal.Parameters {
					if own == param && i < len(literal.Arguments) && literal.Arguments[i] != nil && literal.Arguments[i] != declared {
						rename(literal.Arguments[i])
					}
				}
			}
			return true
		})
	}
	rename(declared)
}

// recordAs writes the spelling to on every identifier of a clause of the
// program (a guard, the block of an effect) that names the record of its
// protocol, which the language calls `data`: a projection works on a copy
// of the record, and the clause is made to mean the copy
// (compiler/protocols.go, name_next).
//
// It is the name that is rewritten, where it is read as a name and means
// the record. A field `data` of another record, after a dot, is a label
// and no name; a `data` that a binder of the clause's own declares is the
// clause's (an arm may bind a name that is in scope). Rewritten by its
// spelling wherever it stood, `cmd.data` in an effect was `cmd.oak_record`,
// and a program whose payload has a field `data` was refused for a field
// it never named.
//
// An identifier the compiler wrote into the clause, the argument of a
// quantifier's helper (rewriteQuantifiers), means the record whatever the
// clause binds.
func recordAs(node ast.Node, to string) ast.Node {
	const name = "data"
	record := &ast.Identifier{Value: name}
	scope := (*nameScope)(nil).bind(record, record, false)
	walk := nameWalk{use: func(id *ast.Identifier, at *nameScope, _ bool) {
		if id.Value != name {
			return
		}
		if id.Token.Synthetic || at.find(name) == any(record) {
			id.Value = to
			id.Token.Literal = to
		}
	}}
	switch n := node.(type) {
	case *ast.BlockStatement:
		walk.block(n, scope)
	case ast.Statement:
		walk.statement(n, scope)
	case ast.Expression:
		walk.expression(n, scope)
	}
	return node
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
