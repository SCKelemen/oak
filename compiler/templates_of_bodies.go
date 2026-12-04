package compiler

// Templates declared inside bodies (docs/spec/20-types.md section 11.2).
//
// A generic function, and a function with an extensible-record parameter,
// is a template: it is never checked or emitted as it is declared, and
// each instance is a function of its own that the checker makes and types.
// A template of the package is taken out of the program when the program
// is checked. One declared inside a body stays in the body's statements
// beside its instances (typechecker/local_instances.go), so every stage
// that walks a checked body meets a declaration that no checker typed and
// no lane lowers.
//
// What a stage makes of that declaration is what it makes of a template of
// the package, which it never sees: nothing. A stage asks one question of
// a function statement it meets in a body, typechecker.DeclaresTemplate,
// and where the answer is yes it reads neither the signature nor the body:
// what they hold is read in each instance, where there is one, and is no
// part of the program where there is none. A walk of this package asks it
// through templateOfBody, and a stage that only visits nodes walks with
// walkLoweredNodes.
//
// The stages of this package that read the declaration, each for a program
// that the same template at package level does not make it treat so:
//
//   - the effect analysis charged what the declaration calls to the
//     function around it (compiler/effects.go, OAK-E0107), and held a
//     function value in it to the effect row of its position (OAK-E0105);
//   - the instantiation check of generic sums took the template's own
//     `Opt[T]` for an application without an instance
//     (compiler/record_layouts.go, OAK-R0305), and so refused every
//     generic function of a body with such a parameter or local, with
//     instances and without;
//   - the size check measured the locals of the declaration
//     (compiler/type_sizes.go, OAK-R0306);
//   - the claims of the declaration were decided, where `size_of[T]()`
//     has no value (compiler/static_assert.go, OAK-R0302);
//   - a match of the declaration was held to what the code generator
//     lowers (compiler/match_lowering.go, OAK-C0301);
//   - a type that a body declares was named by the declaration alone, and
//     refused for the compiled lanes (compiler/body_types.go, OAK-C0303);
//   - a helper that a kernel reaches was held to the kernel's rules for a
//     `lane()` in the declaration (compiler/kernels.go, OAK-K0101);
//   - the canonical rewrites rewrote the declaration and counted the
//     rewrites for the function around it (compiler/canonical.go), and the
//     rewrite of operators rewrote it by the token an instance shares with
//     it (compiler/operators.go).
//
// The stages before the checker read a template as they read any
// declaration, at package level and in a body alike: there the declaration
// is all there is of the function, and an instance is a copy of what they
// leave.

import (
	"reflect"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/typechecker"
)

// templateOfBody reports the declaration of a template met in a walk of a
// checked program: a generic function, or a function with an
// extensible-record parameter, declared inside a body. It is the one
// question a stage after the checker asks of a function statement, and a
// walk that is answered yes does not descend.
func templateOfBody(node any) bool {
	fn, declared := node.(*ast.FunctionStatement)
	return declared && typechecker.DeclaresTemplate(fn)
}

// walkLoweredNodes visits each syntax node under root that some lane
// lowers, depth first: every node but the declarations of the templates
// inside bodies and what those hold. It is walkNodes for a stage that
// runs on the checked program.
func walkLoweredNodes(root ast.Node, visit func(ast.Node)) {
	walkSyntax(reflect.ValueOf(root), func(value any) bool {
		if templateOfBody(value) {
			return false
		}
		if node, ok := value.(ast.Node); ok {
			visit(node)
		}
		return true
	})
}
