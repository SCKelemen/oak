package compiler

import (
	"fmt"
	"reflect"
	"slices"
	"sort"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/internal/ice"
	"github.com/SCKelemen/oak/typechecker"
)

// A pass that writes a name, or moves syntax that holds one, must not
// change what the name means (docs/spec/90-backend.md section 17).
//
// An identifier carries no resolution: the checker, the interpreter and
// each backend look its spelling up again wherever it stands. A pass that
// puts a name in a new place has therefore changed the program unless the
// spelling finds there what it found before. Four passes of this package
// do that:
//
//   - the capturing-literal pass (closures.go) moves a literal bound to a
//     local to its one use, lifts a capturing literal to a function of the
//     package, and writes the captured names as arguments of the call;
//   - the source inliner (inline.go) splices a helper's body, with the
//     names it reads and the functions it declares, into the caller;
//   - the operator rewrite (operators.go) writes the name of the function
//     an operator is bound to where the operator stood;
//   - derivation (derive.go) writes parameters and locals of its own into
//     the bodies it generates.
//
// Each is built so that the name it lands means what it meant: it gives
// what it moves, or the binder that stands in the way, a spelling no
// program can write, or it leaves alone what it cannot move unchanged.
// This file is the check on that, and it does not rest on the passes
// being right. A pass says, for each identifier it wrote or moved, which
// binder of the body it must find where it now stands (or none: the name
// is the package's), and for each declaration it put into a body, that
// only the identifiers it moved with it may find it. When the last pass
// has run and every lane still shares one tree, the compilation resolves
// the bodies again (name_scopes.go) and holds each record to what the
// scope finds. A difference is the compiler's mistake, and the program it
// would have built computes something the source does not say: the build
// stops with an internal error at the identifier.
//
// The checker copies syntax as well. An instance of a generic function
// that reads the body it is declared in is a function of that body: a
// copy of the template, placed after it in its block once the program is
// checked (typechecker/local_instances.go, docs/spec/20-types.md section
// 11.2). The names of the copy are looked up where the instance stands,
// like any other, and no pass wrote them there. Such a name is held to the
// record of the name it is a copy of, which is the one with its spelling
// at its place in the source: it must find the binder that name must find,
// or the copy of that binder the instance holds. An instance that is a
// function of the program takes the place of its template at the top of
// the package, where nothing stands around it: its names are read like
// any function's, and held to no record.

// movedNames is the record of one compilation: what the names the passes
// wrote must mean.
type movedNames struct {
	// means maps an identifier a pass wrote or moved to the binder it must
	// resolve to in the body it stands in.
	means map[*ast.Identifier]movedName
	// owned maps a declaration a pass put into a body to the pass: only
	// the identifiers of means may resolve to it.
	owned map[any]string
	// touched are the functions of the package the capturing-literal pass
	// wrote names into. They are checked when that pass is done, before
	// the inliner runs: an expansion consumes the call it replaces, and a
	// name that found the wrong function would be gone with it.
	touched []*ast.FunctionStatement
	// unrepaired names the passes a test runs without their repair, to
	// show what the check stops (moved_names_test.go). Empty in every
	// compilation a command makes.
	unrepaired map[string]bool
	// instance reports a function the checker made of a generic one, once
	// the program is checked (instancesOf); nil before.
	instance func(*ast.FunctionStatement) bool
}

// movedName is what one written identifier must mean.
type movedName struct {
	// binder is the node that must bind the name where it stands
	// (nameScope.binder); nil for a name no body binds, the package's.
	binder any
	pass   string
	// name is the spelling the pass left the identifier with. The checker
	// respells some names after the passes have run: a call of a generic
	// function takes the name of the instance it resolved to
	// (typechecker/genericfn.go). Such a name was resolved by the checker
	// where it stands and is the checker's to answer for; the record made
	// for the earlier spelling says nothing about the new one.
	name string
}

// The passes, as the check names them.
const (
	passClosures  = "the capturing-literal pass"
	passInline    = "the source inliner"
	passOperators = "the operator rewrite"
	passDefer     = "the deferred-statement rewrite"
)

func newMovedNames() *movedNames {
	return &movedNames{means: map[*ast.Identifier]movedName{}, owned: map[any]string{}}
}

// record notes that id, written or moved by pass, must find binder.
func (m *movedNames) record(pass string, id *ast.Identifier, binder any) {
	if m != nil && id != nil {
		m.means[id] = movedName{binder: binder, pass: pass, name: id.Value}
	}
}

// own notes that pass put the declaration into a body.
func (m *movedNames) own(pass string, binder any) {
	if m != nil && binder != nil {
		m.owned[binder] = pass
	}
}

// touch notes that a pass wrote names into a function of the package.
func (m *movedNames) touch(fn *ast.FunctionStatement) {
	if m != nil && fn != nil {
		m.touched = append(m.touched, fn)
	}
}

// instancesOf tells the record which functions of a checked program are
// the checker's copies of a template.
func (m *movedNames) instancesOf(instance func(*ast.FunctionStatement) bool) {
	if m != nil {
		m.instance = instance
	}
}

// namePlace is what a copy of an identifier keeps of it: the place the
// source has it at, and its spelling.
type namePlace struct {
	pkg, file    string
	line, column int
	name         string
}

// placeOf is the place of an identifier that stands in the instances
// named, innermost last. A specialization stamps its symbol on each token
// of its copy, after the package and the file the token is of
// (token.Token.Origin), and leaves the rest. A token of the root package
// of a single source names neither, so its copy holds the symbol alone,
// where a package would stand: that copy is of the root package as well.
func placeOf(id *ast.Identifier, instances []string) namePlace {
	pkg, file := id.Token.Origin()
	if file == "" && pkg != "" && slices.Contains(instances, pkg) {
		pkg = ""
	}
	return namePlace{pkg: pkg, file: file, line: id.Token.Line, column: id.Token.Column, name: id.Value}
}

// copiedBinder reports whether found, a binder in the instances named, is
// the copy they hold of binder: a declaration of the same kind with its
// name at the same place.
func copiedBinder(found, binder any, instances []string) bool {
	if found == nil || binder == nil || reflect.TypeOf(found) != reflect.TypeOf(binder) {
		return false
	}
	copied, original := binderName(found), binderName(binder)
	return copied != nil && original != nil && placeOf(copied, instances) == placeOf(original, instances)
}

// meant returns the binder recorded for id.
func (m *movedNames) meant(id *ast.Identifier) (any, bool) {
	if m == nil {
		return nil, false
	}
	recorded, ok := m.means[id]
	return recorded.binder, ok
}

// repairs reports whether pass runs with its repair, which it does in
// every compilation but a test's.
func (m *movedNames) repairs(pass string) bool {
	return m == nil || !m.unrepaired[pass]
}

// copiesOf returns, of a map from every node of a tree to its copy, the
// part the record needs to follow the copy: the identifiers it holds and
// the binders they must find.
func (m *movedNames) copiesOf(copies map[any]reflect.Value) map[any]any {
	if m == nil || len(m.means)+len(m.owned) == 0 {
		return nil
	}
	kept := map[any]any{}
	keep := func(node any) {
		if node == nil {
			return
		}
		if copied, found := copies[node]; found && copied.IsValid() && copied.CanInterface() {
			kept[node] = copied.Interface()
		}
	}
	for id, recorded := range m.means {
		keep(id)
		keep(recorded.binder)
	}
	for binder := range m.owned {
		keep(binder)
	}
	return kept
}

// follow rekeys the record to the copy of the tree a later stage reads:
// copyOf returns the copy of a node of the tree the passes worked on
// (cloneSyntaxGraph).
func (m *movedNames) follow(copyOf func(node any) (any, bool)) {
	if m == nil || len(m.means)+len(m.owned) == 0 {
		return
	}
	binderOf := func(binder any) any {
		if binder != nil {
			if copied, isCopied := copyOf(binder); isCopied {
				return copied
			}
		}
		return binder
	}
	means := make(map[*ast.Identifier]movedName, len(m.means))
	for id, recorded := range m.means {
		if copied, isCopied := copyOf(id); isCopied {
			if ident, isIdent := copied.(*ast.Identifier); isIdent {
				id = ident
			}
		}
		recorded.binder = binderOf(recorded.binder)
		means[id] = recorded
	}
	owned := make(map[any]string, len(m.owned))
	for binder, pass := range m.owned {
		owned[binderOf(binder)] = pass
	}
	m.means, m.owned = means, owned
}

// spelledLikeBuiltin reports a callee the checker reads by its spelling
// before it asks the scope (typechecker/call_builtins.go): a binder of the
// name does not stand between such a call and what it calls.
func spelledLikeBuiltin(name string) bool {
	return typechecker.CallBuiltinName(name) || typechecker.ConstructorTypeName(name) || typechecker.LayoutQueryName(name)
}

// describeBinder says what a binder is, for the internal error.
func describeBinder(binder any) string {
	at := func(line, column int) string { return fmt.Sprintf("%d:%d", line, column) }
	switch b := binder.(type) {
	case nil:
		return "no binder of the body (the package's name)"
	case *ast.FunctionParameter:
		return "the parameter or binder at " + at(b.Token.Line, b.Token.Column)
	case *ast.VariableDeclaration:
		return "the local declared at " + at(b.Token.Line, b.Token.Column)
	case *ast.BindingPattern:
		return "the arm's binder at " + at(b.Token.Line, b.Token.Column)
	case *ast.FunctionStatement:
		return "the function declared in the body at " + at(b.Token.Line, b.Token.Column)
	case *ast.Identifier:
		return "the literal's parameter at " + at(b.Token.Line, b.Token.Column)
	case *ast.TypeParameter:
		return "the type parameter at " + at(b.Token.Line, b.Token.Column)
	}
	return fmt.Sprintf("%T", binder)
}

// failures resolves the bodies of the given functions of the package and
// returns one line for each recorded identifier that finds another binder
// than the one recorded, for each copy of one in an instance that finds
// neither that binder nor its copy, and for each identifier no pass wrote
// that finds a declaration a pass put into its body.
func (m *movedNames) failures(functions []*ast.FunctionStatement) []string {
	if m == nil || len(m.means)+len(m.owned) == 0 {
		return nil
	}
	var failures []string
	var owner string
	// originals are the records by the place and the spelling of their
	// identifiers, made when the walk first stands in an instance.
	var originals map[namePlace][]movedName
	// instances are the symbols of the instances the walk stands in,
	// innermost last.
	var instances []string
	originalsOf := func(id *ast.Identifier) []movedName {
		if originals == nil {
			originals = make(map[namePlace][]movedName, len(m.means))
			for original, recorded := range m.means {
				if original.Value == recorded.name {
					place := placeOf(original, nil)
					originals[place] = append(originals[place], recorded)
				}
			}
		}
		return originals[placeOf(id, instances)]
	}
	walk := nameWalk{use: func(id *ast.Identifier, scope *nameScope, callee bool) {
		if callee && spelledLikeBuiltin(id.Value) {
			return
		}
		found := scope.find(id.Value)
		if recorded, written := m.means[id]; written {
			if found != recorded.binder && id.Value == recorded.name {
				failures = append(failures, fmt.Sprintf("%s at %d:%d in %s, written by %s, finds %s and meant %s",
					id.Value, id.Token.Line, id.Token.Column, owner, recorded.pass, describeBinder(found), describeBinder(recorded.binder)))
			}
			return
		}
		if len(instances) != 0 {
			// The checker's copy of a name a pass wrote.
			if copiedFrom := originalsOf(id); len(copiedFrom) != 0 {
				var passes, meant []string
				for _, recorded := range copiedFrom {
					if found == recorded.binder || copiedBinder(found, recorded.binder, instances) {
						return
					}
					passes = append(passes, recorded.pass)
					meant = append(meant, describeBinder(recorded.binder))
				}
				// Two expansions of one helper record a name of the
				// package at one place, each for its own copy.
				sort.Strings(passes)
				sort.Strings(meant)
				failures = append(failures, fmt.Sprintf("%s at %d:%d in %s, the copy in an instance of a name written by %s, finds %s and meant %s",
					id.Value, id.Token.Line, id.Token.Column, owner, strings.Join(slices.Compact(passes), " or "), describeBinder(found), strings.Join(slices.Compact(meant), " or ")))
				return
			}
		}
		if found == nil {
			return
		}
		if pass, put := m.owned[found]; put {
			failures = append(failures, fmt.Sprintf("%s at %d:%d in %s finds %s, which %s put there",
				id.Value, id.Token.Line, id.Token.Column, owner, describeBinder(found), pass))
		}
	}}
	if m.instance != nil {
		walk.within = func(fn *ast.FunctionStatement, body func()) {
			if !m.instance(fn) {
				body()
				return
			}
			instances = append(instances, fn.Name.Value)
			body()
			instances = instances[:len(instances)-1]
		}
	}
	for _, fn := range functions {
		if fn != nil && fn.Body != nil && fn.Name != nil {
			owner = ast.SourceSpelling(fn.Name.Value)
			walk.function(fn, nil)
		}
	}
	// A record literal holds each value twice (name_scopes.go), and a
	// function can be touched twice.
	sort.Strings(failures)
	return slices.Compact(failures)
}

// packageFunctions returns the functions a program declares at the top
// level.
func packageFunctions(program *ast.Program) []*ast.FunctionStatement {
	if program == nil {
		return nil
	}
	var functions []*ast.FunctionStatement
	for _, stmt := range program.Statements {
		if fn, isFunction := stmt.(*ast.FunctionStatement); isFunction {
			functions = append(functions, fn)
		}
	}
	return functions
}

// checkMovedNames stops the compilation when a name a pass wrote does not
// mean what the pass meant: the program the backends would read computes
// something other than the program as written, without a diagnostic. It is
// the compiler that is wrong, so the failure is an internal error
// (docs/spec/15-diagnostics.md section 13.1), never a diagnostic against
// the program. It is called twice: on the functions the capturing-literal
// pass wrote into, when that pass is done, and on the whole program after
// the last pass that writes a name.
//
// The check is no stage of the pipeline. It reads the tree the rewrites
// left and changes nothing, so it enters no phase while it reads: the
// phases a compilation enters are the ones its stages enter
// (TestPipelineEntersItsPhases). A failure is a defect of a rewrite, and
// is reported under elaboration, the rewrites between parsing and
// checking, whichever stage the pipeline has reached when the check runs:
// that is type checking for `oak vet` and optimization for a build, and
// neither of them wrote the name. The message says which rewrite did.
func checkMovedNames(functions []*ast.FunctionStatement, m *movedNames) {
	failures := m.failures(functions)
	if len(failures) == 0 {
		return
	}
	if len(failures) > 8 {
		failures = append(failures[:8], fmt.Sprintf("and %d more", len(failures)-8))
	}
	ice.Enter(ice.Elaborate)
	panic("a rewrite of the compiler changed what a name means: " + strings.Join(failures, "; "))
}

// touchedFunctions returns the functions touched since it was last asked.
func (m *movedNames) touchedFunctions() []*ast.FunctionStatement {
	if m == nil {
		return nil
	}
	touched := m.touched
	m.touched = nil
	return touched
}

// bodyNames is the names of one body as the scope finds them, in the
// order nameWalk reads them: a walk of a copy of the body reads the copies
// in the same order.
type bodyNames struct {
	uses    []*ast.Identifier
	binders []any
	// found is the binder of each use, nil for a name the body does not
	// bind, and callee whether the use is the callee of a call.
	found  []any
	callee []bool
	// inside reports the binders the body itself declares.
	inside map[any]bool
}

// namesOf resolves an expression that stands in scope.
func namesOf(expr ast.Expression, scope *nameScope) *bodyNames {
	names := &bodyNames{inside: map[any]bool{}}
	walk := nameWalk{
		use: func(id *ast.Identifier, scope *nameScope, callee bool) {
			names.uses = append(names.uses, id)
			names.found = append(names.found, scope.find(id.Value))
			names.callee = append(names.callee, callee)
		},
		bound: func(binder any) {
			names.binders = append(names.binders, binder)
			names.inside[binder] = true
		},
	}
	walk.expression(expr, scope)
	return names
}

// scopesOf resolves a function of the package and returns the scope every
// expression of its body stands in.
func scopesOf(fn *ast.FunctionStatement) map[ast.Expression]*nameScope {
	scopes := map[ast.Expression]*nameScope{}
	walk := nameWalk{
		use: func(*ast.Identifier, *nameScope, bool) {},
		at:  func(expr ast.Expression, scope *nameScope) { scopes[expr] = scope },
	}
	walk.function(fn, nil)
	return scopes
}

// binderName returns the identifier a binder declares.
func binderName(binder any) *ast.Identifier {
	switch b := binder.(type) {
	case *ast.FunctionParameter:
		return b.Name
	case *ast.VariableDeclaration:
		return b.Name
	case *ast.BindingPattern:
		return b.Name
	case *ast.FunctionStatement:
		return b.Name
	case *ast.Identifier:
		return b
	case *ast.TypeParameter:
		return b.Name
	}
	return nil
}

// renameBinder gives a binder of fn's body, and every identifier that
// resolves to it, the spelling prefix + its name, and returns it. A prefix
// holds `__` or begins with a digit, so the spelling is one no program can
// write (docs/spec/83-modules.md section 7) and nothing the program names
// can find the binder afterwards, nor the binder hide anything the program
// names. The identifiers keep the program's spelling for a diagnostic
// (ast.Identifier.SourceSpelling).
func renameBinder(fn *ast.FunctionStatement, binder any, prefix string) string {
	declared := binderName(binder)
	if declared == nil {
		return ""
	}
	to := prefix + declared.Value
	rename := func(id *ast.Identifier) {
		if id.Origin == ast.OriginalIdentifier {
			id.Token.Literal = id.Value
			id.Origin = ast.RenamedSourceIdentifier
		}
		id.Value = to
	}
	var uses []*ast.Identifier
	walk := nameWalk{use: func(id *ast.Identifier, scope *nameScope, callee bool) {
		if scope.find(id.Value) == binder {
			uses = append(uses, id)
		}
	}}
	walk.function(fn, nil)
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
	return to
}
