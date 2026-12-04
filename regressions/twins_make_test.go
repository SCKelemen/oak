package regressions

import (
	"fmt"
	"hash"
	"hash/fnv"
	"math/rand/v2"
	"reflect"
	"slices"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/token"
	"github.com/SCKelemen/oak/typechecker"
)

// The twins are made here (twins/README.md, twins.go). A twin is the source
// of a program rewritten by one transformation. The syntax tree says what
// to rewrite, and the text is what is rewritten: the tree has no printer
// that writes Oak (its String methods are a rendering, which the parser
// does not read; `oak fmt` settles white space), and it keeps no closing
// bracket, no comment and no modifier. So a twin is the original's own
// bytes with some of its tokens spelled another way, with its declarations
// in another order, or with a declaration added. Each twin is read again
// and held to the tree it was meant to have before it is used.

// twin is a program rewritten by one transformation.
type twin struct {
	Transformation string
	// Source is the twin's text and Note what was rewritten, for the
	// message of a difference.
	Source, Note string
	// Second is the text of a second file, for a twin that is two files
	// of one package.
	Second string
	// Directory says that the twin is built as the directory that holds
	// its one file, and not as the file.
	Directory bool
}

// twinRewrites are the rewrites of the transformations, by name. Each
// returns the twin's text and what it rewrote, or why the program has no
// such twin.
var twinRewrites = map[string]func(s *twinSource, draw *rand.Rand) (text, note, none string){
	TwinRenameLocals: func(s *twinSource, _ *rand.Rand) (string, string, string) {
		return s.rename(func(n *twinName) bool { return n.inPackage == 0 && n.inBodies > 0 && !n.outside })
	},
	TwinRenamePackage: func(s *twinSource, _ *rand.Rand) (string, string, string) {
		return s.rename(func(n *twinName) bool { return n.inPackage > 0 })
	},
	TwinReverse:       func(s *twinSource, _ *rand.Rand) (string, string, string) { return s.reorder(nil) },
	TwinShuffle:       func(s *twinSource, draw *rand.Rand) (string, string, string) { return s.reorder(draw) },
	TwinLocalFunction: func(s *twinSource, _ *rand.Rand) (string, string, string) { return s.unusedInBody(false) },
	TwinLocalGeneric:  func(s *twinSource, _ *rand.Rand) (string, string, string) { return s.unusedInBody(true) },
	TwinPackageUnused: func(s *twinSource, _ *rand.Rand) (string, string, string) { return s.unusedInPackage() },
	TwinHoist:         func(s *twinSource, _ *rand.Rand) (string, string, string) { return s.edited(TwinHoist) },
	TwinInline:        func(s *twinSource, _ *rand.Rand) (string, string, string) { return s.edited(TwinInline) },
	TwinAsMatch:       func(s *twinSource, _ *rand.Rand) (string, string, string) { return s.edited(TwinAsMatch) },
	TwinAsConditional: func(s *twinSource, _ *rand.Rand) (string, string, string) { return s.edited(TwinAsConditional) },
	TwinBlockTail:     func(s *twinSource, _ *rand.Rand) (string, string, string) { return s.edited(TwinBlockTail) },
	TwinWhileLayout:   func(s *twinSource, _ *rand.Rand) (string, string, string) { return s.edited(TwinWhileLayout) },
	TwinWhileBraces:   func(s *twinSource, _ *rand.Rand) (string, string, string) { return s.edited(TwinWhileBraces) },
	TwinRemoveUnused:  func(s *twinSource, _ *rand.Rand) (string, string, string) { return s.edited(TwinRemoveUnused) },
	TwinParentheses:   func(s *twinSource, _ *rand.Rand) (string, string, string) { return s.edited(TwinParentheses) },
}

// makeTwins rewrites the source of a program by each transformation that
// applies to it. program is its path in the expected file. none says, for
// each transformation that made no twin, why. The shuffles are drawn from
// the seed and the path, so a program has the same twins in every run with
// one seed.
func makeTwins(program, source string, seed uint64) (twins []twin, none map[string]string) {
	none = map[string]string{}
	s, err := readTwinSource(source)
	if err != nil {
		for _, transformation := range twinTransformations {
			none[transformation.Name] = err.Error()
		}
		return nil, none
	}
	path := fnv.New64a()
	path.Write([]byte(program))
	made := map[string]string{}
	for _, transformation := range twinTransformations {
		var text, second, note, why string
		switch steps := twinComposed[transformation.Name]; {
		case steps != nil:
			text, note, why = twinCompose(transformation.Name, source, steps, seed, path.Sum64())
		case transformation.Name == TwinSplit:
			text, second, note, why = s.split()
		case transformation.Name == TwinDirectory:
			// A file given alone is the root package of one file
			// (docs/spec/83-modules.md section 2): the twin is the file
			// as it is, given as the package it is.
			text, note = source, "the file as it is, alone in a directory, and the directory is what is built"
		default:
			text, note, why = twinRewrites[transformation.Name](s, rand.New(rand.NewPCG(seed, path.Sum64())))
		}
		switch {
		case why != "":
		case transformation.Name == TwinDirectory:
			// The same text, and another thing given to the command.
		case text == source:
			why = "the rewrite is the program as it stands"
		case twinSameTree[transformation.Name] > 1 && !twinDrawn(seed, path.Sum64(), transformation.Name):
			why = fmt.Sprintf("it has the tree of its original, and is built for one program in %d", twinSameTree[transformation.Name])
		case made[text+"\x00"+second] != "":
			why = "the same text as its twin under " + made[text+"\x00"+second]
		}
		if why != "" {
			none[transformation.Name] = why
			continue
		}
		made[text+"\x00"+second] = transformation.Name
		twins = append(twins, twin{Transformation: transformation.Name, Source: text, Note: note, Second: second, Directory: transformation.Name == TwinDirectory})
	}
	return twins, none
}

// twinDrawn reports whether the seed draws a program, by the hash of its
// path, for a transformation that is applied to a sample: one program in
// twinSampleOne, and other programs for another transformation.
func twinDrawn(seed, path uint64, transformation string) bool {
	name := fnv.New64a()
	name.Write([]byte(transformation))
	return rand.New(rand.NewPCG(seed^name.Sum64(), path)).IntN(twinSampleOne) == 0
}

// twinCompose applies transformations one after the other, each to what
// the one before made, for the programs the seed draws.
func twinCompose(name, source string, steps []string, seed, path uint64) (text, note, none string) {
	if !twinDrawn(seed, path, name) {
		return "", "", fmt.Sprintf("not among the programs the seed draws for it, one in %d", twinSampleOne)
	}
	text = source
	var notes []string
	for _, step := range steps {
		s, err := readTwinSource(text)
		if err != nil {
			return "", "", err.Error()
		}
		next, said, why := twinRewrites[step](s, rand.New(rand.NewPCG(seed, path)))
		if why != "" || next == text {
			continue
		}
		text = next
		notes = append(notes, step+": "+said)
	}
	if len(notes) < 2 {
		return "", "", "fewer than two of its transformations apply to the program"
	}
	return text, strings.Join(notes, "\n"), ""
}

// twinUnread starts the reason of a program the suite could not read at
// all: one the parser of this tree refuses, or one whose tree did not
// print. A program the expected file records as built is neither.
const twinUnread = "the program could not be read: "

// twinSource is a program as the suite reads it: its text, its tokens and
// what its tree declares.
type twinSource struct {
	text string
	// tokens are the scanner's, white space and comments left out, and at
	// the place of each by the byte it starts on.
	tokens []token.Token
	at     map[int]int
	// names holds every spelling an identifier of the program has.
	names map[string]*twinName
	// spelled holds, by the byte it starts on, every identifier the tree
	// holds as the source spells it.
	spelled map[int]string
	// statements are the declarations of the package in source order.
	statements []twinStatement
	// functions are the functions a twin may declare again.
	functions []twinFunction
	// types are the names of the package's types.
	types map[string]bool
	// imports says that the program imports a package.
	imports bool
	visited map[twinVisited]bool

	// What the transformations that rewrite bodies read (twins_body_test.go).
	// blocks, matches and whiles are the blocks, the matches and the loops
	// of the bodies, in the order of the source: they are read while the
	// tree is as it was written, and not after.
	blocks  []*ast.BlockStatement
	matches []*ast.MatchExpression
	whiles  []*ast.WhileStatement
	// bodies are the bodies of the functions of the package.
	bodies []ast.Expression
	// declared counts the functions and bindings of the package under a
	// name, of every kind, and scalars holds the result of a function of
	// the package when it is a number or a Bool.
	declared map[string]int
	scalars  map[string]string
	// plans are the edits of those transformations, by name.
	plans map[string]*twinPlan
}

// twinVisited is a node of the tree the walk has been at.
type twinVisited struct {
	at   uintptr
	kind reflect.Type
}

// twinName is one spelling and what the program does with it.
type twinName struct {
	// aside says why the spelling is never rewritten; empty when it may
	// be.
	aside string
	// inPackage counts the functions and bindings of the package declared
	// under the spelling, inBodies the bindings, parameters, binders and
	// functions that bodies declare, and bodyFunctions the functions among
	// those.
	inPackage, inBodies, bodyFunctions int
	// outside says that the spelling is used where no declaration of a
	// body is in scope: there it means something a body does not declare.
	outside bool
}

func (n *twinName) setAside(why string) {
	if n.aside == "" {
		n.aside = why
	}
}

// twinStatement is one declaration of the package.
type twinStatement struct {
	// label names it in a note, and printed is its tree as the tree prints
	// it, with what the rendering leaves out.
	label, printed string
	// shape is its tree by what the nodes are and hold, and by nothing of
	// how they were spelled (twinShape).
	shape uint64
	// line is the line of its first token, 1-based.
	line int
	// clause marks the package clause.
	clause bool
	// pinned marks a package clause and an import, which stay where they
	// are. ordered marks a declaration that keeps its place among the
	// others so marked: a binding, whose initializer may read a constant
	// declared earlier in the file and no later one
	// (docs/spec/60-effects-allocation.md section 10a), and every
	// declaration that is not a function, a type or an interface, for
	// which the suite has not read what the specification says.
	pinned, ordered bool
}

// twinFunction is a function a twin may declare again under its name.
type twinFunction struct {
	name    string
	generic bool
	// inBody says that a body declares it, and enclosed that a function
	// around that body is generic, whose type parameters its signature may
	// name.
	inBody, enclosed bool
	// statement is the place of the declaration of the package that is
	// the function or holds it.
	statement int
	// signature is the declaration up to its body, as it is written, and
	// other a body of the result's type that is not the function's own.
	signature, other string
	// scalar is the name of the result's type where other is a constant
	// the suite writes by that name (twinScalars), and empty otherwise.
	scalar string
	// typeNames are the names its signature gives types by, apart from its
	// own type parameters.
	typeNames []string
}

// twinScope is the names a body has declared so far where the walk stands,
// and the scope around it.
type twinScope struct {
	outer *twinScope
	binds map[string]bool
}

func (s *twinScope) bind(spelling string) {
	if s.binds == nil {
		s.binds = map[string]bool{}
	}
	s.binds[spelling] = true
}

func (s *twinScope) holds(spelling string) bool {
	for ; s != nil; s = s.outer {
		if s.binds[spelling] {
			return true
		}
	}
	return false
}

var (
	twinASTPackage = reflect.TypeOf(ast.BaseNode{}).PkgPath()
	twinTokenType  = reflect.TypeOf(token.Token{})
)

// twinInSource reports a token that the source spells: not one the layout
// or the compiler made.
func twinInSource(tok token.Token) bool {
	return !tok.Synthetic && tok.Generated == nil && tok.Line > 0 && tok.ByteEnd > tok.ByteStart
}

// readTwinSource reads a program. The tree is looked at before the parser
// lowers the returns of its functions, which moves and copies statements.
func readTwinSource(text string) (s *twinSource, err error) {
	defer func() {
		if failure := recover(); failure != nil {
			s, err = nil, fmt.Errorf("%sits tree: %v", twinUnread, failure)
		}
	}()
	s = &twinSource{
		text: text, at: map[int]int{}, names: map[string]*twinName{}, spelled: map[int]string{},
		types: map[string]bool{}, visited: map[twinVisited]bool{},
		declared: map[string]int{}, scalars: map[string]string{}, plans: map[string]*twinPlan{},
	}
	for tokens := scanner.New(text); ; {
		tok := tokens.NextToken()
		if tok.TokenKind == token.EOF {
			break
		}
		if tok.TokenKind == token.TRIVIA || tok.TokenKind == token.COMMENT {
			continue
		}
		s.at[tok.ByteStart] = len(s.tokens)
		s.tokens = append(s.tokens, tok)
	}
	p := parser.New(layout.New(scanner.New(text)))
	looked := false
	program := p.ParseProgramBeforeReturnLowering(func(program *ast.Program) {
		looked = true
		s.look(program)
	})
	if errors := p.Errors(); len(errors) != 0 {
		return nil, fmt.Errorf("%sthe parser of this tree says %q", twinUnread, errors[0])
	}
	if !looked {
		// The parser shows the tree only when it has returns to lower.
		s.look(program)
	}

	// What the tokens say that the tree does not.
	for i, tok := range s.tokens {
		if tok.TokenKind != token.IDENT {
			continue
		}
		name := s.name(tok.Literal)
		switch {
		case i > 0 && s.tokens[i-1].TokenKind == token.DOT:
			name.setAside("named after a dot: a field, a method, a variant or a member")
		case s.spelled[tok.ByteStart] != tok.Literal:
			name.setAside("spelled where the tree holds no identifier: a label, a marker or a clause")
		case tok.ByteEnd > len(text) || text[tok.ByteStart:tok.ByteEnd] != tok.Literal:
			name.setAside("written another way than it is read")
		}
	}
	for offset, spelling := range s.spelled {
		if index, isToken := s.at[offset]; !isToken || s.tokens[index].TokenKind != token.IDENT || s.tokens[index].Literal != spelling {
			s.name(spelling).setAside("an identifier of the tree that is no identifier of the source")
		}
	}
	for spelling, name := range s.names {
		if why := twinReserved(spelling); why != "" {
			name.setAside(why)
		}
	}
	return s, nil
}

// twinReserved says why a spelling means something without a declaration
// of the program, or is main.
func twinReserved(spelling string) string {
	switch {
	case spelling == "main":
		return "main, where a program starts (docs/spec/90-backend.md section 3a)"
	case spelling == "_":
		return "the discard"
	case typechecker.CallBuiltinName(spelling), typechecker.FloatIntrinsicName(spelling), typechecker.LayoutQueryName(spelling):
		return "the name of a builtin, which a call may mean beside a binding of the name (docs/spec/83-modules.md section 3.4)"
	case typechecker.BuiltinTypeName(spelling), typechecker.ConstructorTypeName(spelling):
		return "the name of a builtin type"
	}
	return ""
}

func (s *twinSource) name(spelling string) *twinName {
	name := s.names[spelling]
	if name == nil {
		name = &twinName{}
		s.names[spelling] = name
	}
	return name
}

// look reads the tree of the program as it was written.
func (s *twinSource) look(program *ast.Program) {
	for _, statement := range program.Statements {
		entry := twinStatement{label: twinLabel(statement), printed: twinPrinted(statement), shape: twinShape(statement)}
		if first, found := twinFirstToken(reflect.ValueOf(statement)); found {
			entry.line = first.Line
		}
		switch statement.(type) {
		case *ast.PackageStatement:
			entry.pinned, entry.clause = true, true
		case *ast.ImportStatement:
			entry.pinned = true
		case *ast.FunctionStatement, *ast.ADTType, *ast.InterfaceType:
		default:
			entry.ordered = true
		}
		s.statements = append(s.statements, entry)
	}
	root := &twinScope{}
	for i, statement := range program.Statements {
		s.visit(reflect.ValueOf(statement), nil, "", twinWalk{scope: root, statement: i})
	}
	s.plan()
}

// twinLabel names a declaration: by its name when it has one.
func twinLabel(statement ast.Statement) string {
	if node := reflect.Indirect(reflect.ValueOf(statement)); node.Kind() == reflect.Struct {
		if name := node.FieldByName("Name"); name.IsValid() && name.CanInterface() {
			if identifier, isIdentifier := name.Interface().(*ast.Identifier); isIdentifier && identifier != nil {
				return identifier.Value
			}
		}
	}
	return strings.TrimPrefix(reflect.TypeOf(statement).String(), "*ast.")
}

// twinPrinted renders a declaration for the comparison of a twin with its
// original: its kind, whether it is exported, which the rendering of some
// declarations leaves out, and the tree as it prints itself.
func twinPrinted(statement ast.Statement) string {
	printed := reflect.TypeOf(statement).String()
	if node := reflect.Indirect(reflect.ValueOf(statement)); node.Kind() == reflect.Struct {
		for _, flag := range []string{"Exported", "Opaque"} {
			if field := node.FieldByName(flag); field.IsValid() && field.Kind() == reflect.Bool && field.Bool() {
				printed += " " + flag
			}
		}
	}
	return printed + ": " + statement.String()
}

// twinShape renders a node of the tree by what its nodes are and what they
// hold: the names, the operators and the values of the literals, in the
// order of the fields, and nothing of where a node stands or which tokens
// spelled it. Two ways to write one tree have one shape: a block in braces
// and by indentation, a conditional with positional branches and with the
// patterns `true` and `false` (the tree prints those two differently, a
// Boolean by the token it was read from). The shape is given as a hash.
func twinShape(node any) uint64 {
	shape := fnv.New64a()
	twinShapeOf(reflect.ValueOf(node), shape, map[twinVisited]bool{})
	return shape.Sum64()
}

func twinShapeOf(v reflect.Value, shape hash.Hash64, visited map[twinVisited]bool) {
	switch v.Kind() {
	case reflect.Interface:
		if v.IsNil() {
			shape.Write([]byte("-"))
			return
		}
		twinShapeOf(v.Elem(), shape, visited)
	case reflect.Pointer:
		at := twinVisited{v.Pointer(), v.Type()}
		if v.IsNil() || visited[at] {
			shape.Write([]byte("-"))
			return
		}
		visited[at] = true
		twinShapeOf(v.Elem(), shape, visited)
	case reflect.Struct:
		node := v.Type()
		if node == twinTokenType || node.PkgPath() != twinASTPackage {
			return
		}
		fmt.Fprintf(shape, "%s(", node.Name())
		for i := range v.NumField() {
			field := node.Field(i)
			// Cache and NotType are the interpreter's, written while a
			// program runs.
			if !field.IsExported() || field.Name == "Cache" || field.Name == "NotType" {
				continue
			}
			fmt.Fprintf(shape, "%s:", field.Name)
			twinShapeOf(v.Field(i), shape, visited)
			shape.Write([]byte(" "))
		}
		shape.Write([]byte(")"))
	case reflect.Slice, reflect.Array:
		if v.Type().Elem() == twinTokenType {
			return
		}
		shape.Write([]byte("["))
		for i := range v.Len() {
			twinShapeOf(v.Index(i), shape, visited)
			shape.Write([]byte(","))
		}
		shape.Write([]byte("]"))
	case reflect.Map:
		for _, key := range twinKeys(v) {
			fmt.Fprintf(shape, "%v=", key)
			twinShapeOf(v.MapIndex(key), shape, visited)
		}
	case reflect.String:
		fmt.Fprintf(shape, "%q", v.String())
	case reflect.Bool:
		fmt.Fprintf(shape, "%t", v.Bool())
	case reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64:
		fmt.Fprintf(shape, "%d", v.Int())
	case reflect.Uint, reflect.Uint8, reflect.Uint16, reflect.Uint32, reflect.Uint64:
		fmt.Fprintf(shape, "%d", v.Uint())
	case reflect.Float32, reflect.Float64:
		fmt.Fprintf(shape, "%g", v.Float())
	}
}

// twinWalk is where in the tree the walk stands.
type twinWalk struct {
	// inBody: inside a function. inModule: inside a nested module, whose
	// members are named from outside it. generic: inside a generic
	// function. opaque names a construct whose names are not rewritten.
	inBody, inModule, generic bool
	opaque                    string
	// theorem: inside a theorem, whose body `oak prove` reads and the
	// transformations of bodies leave as it is written.
	theorem bool
	// scope holds what the bodies around have declared so far.
	scope *twinScope
	// statement is the place of the declaration of the package the walk
	// is in.
	statement int
}

// twinOpaque are the constructs whose names the suite leaves alone: each
// names something the program does not declare where it stands, or gives a
// name a meaning outside the program.
var twinOpaque = map[string]bool{
	"PackageStatement": true, "ImportStatement": true, "ImportExpression": true,
	"TagDeclaration": true, "FieldTag": true, "InterfaceType": true, "InterfaceMethod": true,
	"EffectName": true, "LawClause": true, "DispatchSlot": true, "MeasuredClause": true,
	"RecordLayoutSpec": true, "REPLCommand": true,
	"ProtocolDeclaration": true, "ProtocolFact": true, "ProtocolFairness": true, "ProtocolLiveness": true,
	"ProtocolTransition": true, "ProtocolParameterMode": true, "ProtocolCallableContract": true,
	"ProtocolResultClause": true, "ProtocolProofOrigin": true, "ProtocolLowering": true,
	"ConcurrentDeclaration": true, "LiteralsDeclaration": true,
}

// twinNamed are the places of the tree that hold a name the suite never
// rewrites: of a type, a variant, a field, a type parameter, a module.
var twinNamed = map[string]map[string]bool{
	"ADTType":                 {"Name": true},
	"ADTVariant":              {"Name": true},
	"VariantExpression":       {"Variant": true, "TypeName": true},
	"VariantPattern":          {"Variant": true, "TypeName": true},
	"FieldAccessorExpression": {"Field": true},
	"TypeParameter":           {"Name": true},
	"RecordLiteral":           {"TypeName": true},
	"ModuleDeclaration":       {"Name": true},
}

// twinDeclares are the places that hold the name of a declaration, which
// the walk counts where it meets the declaration: there it knows what is
// declared.
var twinDeclares = map[string]map[string]bool{
	"FunctionStatement":   {"Name": true},
	"VariableDeclaration": {"Name": true},
}

// twinBinds are the places that hold a name a body binds: a parameter, the
// argument of a function literal, the binder of a pattern.
var twinBinds = map[string]map[string]bool{
	"FunctionParameter": {"Name": true},
	"FunctionLiteral":   {"Arguments": true},
	"BindingPattern":    {"Name": true},
}

// visit walks every node under v in the order of the source. holder and
// field say where v stands: the node that holds it, and in which field.
func (s *twinSource) visit(v reflect.Value, holder reflect.Type, field string, walk twinWalk) {
	switch v.Kind() {
	case reflect.Interface:
		if !v.IsNil() {
			s.visit(v.Elem(), holder, field, walk)
		}
	case reflect.Pointer:
		at := twinVisited{v.Pointer(), v.Type()}
		if v.IsNil() || s.visited[at] || !v.CanInterface() {
			return
		}
		s.visited[at] = true
		node := v.Interface()
		if identifier, isIdentifier := node.(*ast.Identifier); isIdentifier {
			s.identifier(identifier, holder, field, walk)
			return
		}
		s.declaration(node, &walk)
		switch n := node.(type) {
		case *ast.FunctionStatement, *ast.FunctionLiteral, *ast.MatchArm, *ast.QuantifierExpression:
			walk.scope = &twinScope{outer: walk.scope}
		case *ast.BlockStatement:
			walk.scope = &twinScope{outer: walk.scope}
			if walk.inBody && !walk.theorem {
				s.blocks = append(s.blocks, n)
			}
		case *ast.MatchExpression:
			if walk.inBody && !walk.theorem {
				s.matches = append(s.matches, n)
			}
		case *ast.WhileStatement:
			if walk.inBody && !walk.theorem {
				s.whiles = append(s.whiles, n)
			}
		}
		s.visit(v.Elem(), holder, field, walk)
	case reflect.Struct:
		node := v.Type()
		if node == twinTokenType || node.PkgPath() != twinASTPackage || !v.CanInterface() {
			return
		}
		if twinOpaque[node.Name()] && walk.opaque == "" {
			walk.opaque = node.Name()
		}
		if label, isField := v.Interface().(ast.RecordField); isField {
			s.name(label.Name).setAside("the label of a field")
		}
		for i := range v.NumField() {
			if node.Field(i).IsExported() {
				s.visit(v.Field(i), node, node.Field(i).Name, walk)
			}
		}
	case reflect.Slice, reflect.Array:
		for i := range v.Len() {
			s.visit(v.Index(i), holder, field, walk)
		}
	case reflect.Map:
		for _, key := range twinKeys(v) {
			s.visit(v.MapIndex(key), holder, field, walk)
		}
	}
}

// twinKeys returns the keys of a map of the tree in an order that is the
// same in every run.
func twinKeys(v reflect.Value) []reflect.Value {
	keys := v.MapKeys()
	slices.SortFunc(keys, func(a, b reflect.Value) int { return strings.Compare(fmt.Sprint(a), fmt.Sprint(b)) })
	return keys
}

// identifier records one identifier of the tree.
func (s *twinSource) identifier(identifier *ast.Identifier, holder reflect.Type, field string, walk twinWalk) {
	tok := identifier.Token
	if identifier.Origin != ast.OriginalIdentifier || !twinInSource(tok) || tok.Literal != identifier.Value {
		// Not a name the source spells here: the parser made it, or it is
		// the unit type, which is held as an identifier.
		return
	}
	s.spelled[tok.ByteStart] = identifier.Value
	name := s.name(identifier.Value)
	held := ""
	if holder != nil {
		held = holder.Name()
	}
	switch {
	case walk.opaque != "":
		name.setAside("named in a " + walk.opaque)
	case twinNamed[held][field]:
		name.setAside("the name of a type, a variant, a field, a type parameter or a module")
	case twinBinds[held][field] && walk.scope.outer == nil:
		name.setAside("bound where the suite knows no scope")
	case twinBinds[held][field]:
		name.inBodies++
		walk.scope.bind(identifier.Value)
	case twinDeclares[held][field]:
		// Counted by declaration, which knows what is declared.
	case !walk.scope.holds(identifier.Value):
		name.outside = true
	}
}

// declaration records a node that declares something, and moves the walk
// into what it holds.
func (s *twinSource) declaration(node any, walk *twinWalk) {
	switch n := node.(type) {
	case *ast.ImportStatement, *ast.ImportExpression:
		s.imports = true
	case *ast.ModuleDeclaration:
		walk.inModule = true
	case *ast.ADTType:
		if n.Name != nil && !walk.inBody && !walk.inModule {
			s.types[n.Name.Value] = true
		}
	case *ast.InterfaceType:
		if n.Name != nil && !walk.inBody && !walk.inModule {
			s.types[n.Name.Value] = true
		}
	case *ast.FunctionLiteral:
		walk.inBody = true
	case *ast.VariableDeclaration:
		if n.Name == nil {
			return
		}
		if !walk.inBody && !walk.inModule && walk.opaque == "" {
			s.declared[n.Name.Value]++
		}
		name := s.name(n.Name.Value)
		switch {
		case walk.opaque != "":
			name.setAside("declared in a " + walk.opaque)
		case walk.inBody:
			name.inBodies++
			walk.scope.bind(n.Name.Value)
		case walk.inModule:
			name.setAside("declared in a nested module, where it is named from outside")
		case n.Exported || n.Opaque || n.NativeAddressed || n.LiteralStorage || n.Section != "" || n.Measured != nil || n.Threadgroup:
			name.setAside("a binding that is exported, placed or measured: its name is known outside the program")
		default:
			name.inPackage++
		}
	case *ast.FunctionStatement:
		if !walk.inBody && walk.opaque == "" && n.Body != nil && !n.Theorem {
			s.bodies = append(s.bodies, n.Body)
		}
		if n.Name != nil && !walk.inBody && !walk.inModule && walk.opaque == "" && n.Receiver == nil {
			s.declared[n.Name.Value]++
			if result, named := n.ReturnType.(*ast.Identifier); named && (twinNumbers[result.Value] || result.Value == "Bool") {
				s.scalars[n.Name.Value] = result.Value
			}
		}
		if n.Name != nil {
			name := s.name(n.Name.Value)
			plain := n.Receiver == nil && !n.Theorem && n.ExternSymbol == "" && !n.AsmBacked && !n.NativeBacked &&
				!n.Exported && !n.Opaque && !n.Kernel && n.Operator == "" && n.ExportSymbol == "" &&
				len(n.Dispatch) == 0 && len(n.Laws) == 0 && n.ProtocolProof == nil && n.Lowering == nil && n.Body != nil
			switch {
			case walk.opaque != "":
				name.setAside("declared in a " + walk.opaque)
			case !plain:
				name.setAside("a function that is exported, foreign, a method, an operator, a kernel or a theorem: its name is known outside the program or is a label")
			case walk.inBody:
				name.inBodies++
				name.bodyFunctions++
				walk.scope.bind(n.Name.Value)
				s.function(n, *walk)
			case walk.inModule:
				name.setAside("declared in a nested module, where it is named from outside")
			default:
				name.inPackage++
				s.function(n, *walk)
			}
		}
		if n.Body == nil {
			// The interface of a function an assembler unit realizes
			// (docs/spec/94-assembler.md): the unit is written against it.
			for _, parameter := range n.Parameters {
				if parameter != nil && parameter.Name != nil {
					s.name(parameter.Name.Value).setAside("a parameter of a function that has no body here")
				}
			}
		}
		walk.generic = walk.generic || len(n.TypeParams) > 0
		walk.theorem = walk.theorem || n.Theorem
		walk.inBody = true
	}
}

// twinScalars are the result types the suite writes a value of.
var twinScalars = map[string]string{
	"u8": "u8(93)", "u16": "u16(93)", "u32": "u32(93)", "u64": "u64(93)",
	"i8": "i8(93)", "i16": "i16(93)", "i32": "i32(93)", "i64": "i64(93)",
	"f32": "93.0", "f64": "93.0", "Bool": "false", "()": "{ }",
}

// function records a function a twin may declare again: its signature as
// it is written, and a body of its result's type that is not its own. A
// function whose result is a number, a Bool or the unit gets a constant,
// and any other its last parameter of the result's type that is not its
// whole body, when it has one.
func (s *twinSource) function(n *ast.FunctionStatement, walk twinWalk) {
	if len(n.Effects) != 0 || n.EffectsDeclared || len(n.Forbids) != 0 || n.ReturnType == nil {
		return
	}
	start := n.Name.Token
	if twinInSource(n.Token) && n.Token.ByteStart < start.ByteStart {
		start = n.Token
	}
	last, found := twinLastToken(reflect.ValueOf(n.ReturnType))
	index, known := s.at[last.ByteStart]
	if !twinInSource(start) || !found || !known {
		return
	}
	// The body begins at the first `=` or `{` after the result's type,
	// which only the brackets that close the type stand before.
	body := -1
	for i := index + 1; i < len(s.tokens) && body < 0; i++ {
		switch s.tokens[i].TokenKind {
		case token.ASSIGN, token.LBRACE:
			body = i
		case token.RBRACK, token.RPAREN, token.RBRACE:
		default:
			return
		}
	}
	if body < 0 {
		return
	}
	signature := strings.TrimRight(s.text[start.ByteStart:s.tokens[body].ByteStart], " \t\r\n")
	if signature == "" || strings.ContainsAny(signature, "\r\n") || strings.Contains(signature, "//") || strings.Contains(signature, "/*") {
		return
	}
	function := twinFunction{
		name: n.Name.Value, generic: len(n.TypeParams) > 0, inBody: walk.inBody, enclosed: walk.generic,
		statement: walk.statement, signature: signature,
	}

	result := n.ReturnType.String()
	own := strings.Trim(n.Body.String(), "{}(); \t\r\n")
	if scalar, isName := n.ReturnType.(*ast.Identifier); isName {
		function.other = twinScalars[scalar.Value]
		if function.other == own && scalar.Value == "Bool" {
			function.other = "true"
		}
		if function.other != "" {
			function.scalar = scalar.Value
		}
	}
	typeParameters := map[string]bool{}
	for _, parameter := range n.TypeParams {
		if parameter != nil && parameter.Name != nil {
			typeParameters[parameter.Name.Value] = true
		}
	}
	types := map[string]bool{}
	note := func(expression ast.Expression) {
		twinTree(reflect.ValueOf(expression), func(v reflect.Value) bool {
			if identifier, isIdentifier := v.Interface().(*ast.Identifier); isIdentifier && !typeParameters[identifier.Value] && identifier.Value != "()" {
				types[identifier.Value] = true
			}
			return true
		})
	}
	note(n.ReturnType)
	var same []string
	for _, parameter := range n.Parameters {
		if parameter == nil || parameter.Name == nil || parameter.Type == nil {
			return
		}
		note(parameter.Type)
		if !parameter.Variadic && parameter.Type.String() == result {
			same = append(same, parameter.Name.Value)
		}
	}
	for i := len(same) - 1; i >= 0 && function.other == ""; i-- {
		if same[i] != own || i == 0 {
			function.other = same[i]
		}
	}
	for name := range types {
		function.typeNames = append(function.typeNames, name)
	}
	slices.Sort(function.typeNames)
	s.functions = append(s.functions, function)
}

// twinTree walks the tree under v and calls each for every token and for
// the pointer of every node; a node for which each returns false is not
// walked into. A node that is held twice is walked once.
func twinTree(v reflect.Value, each func(reflect.Value) bool) {
	twinTreeOnce(v, each, map[twinVisited]bool{})
}

func twinTreeOnce(v reflect.Value, each func(reflect.Value) bool, visited map[twinVisited]bool) {
	switch v.Kind() {
	case reflect.Interface:
		if !v.IsNil() {
			twinTreeOnce(v.Elem(), each, visited)
		}
	case reflect.Pointer:
		at := twinVisited{v.Pointer(), v.Type()}
		if v.IsNil() || visited[at] || !v.CanInterface() {
			return
		}
		visited[at] = true
		if each(v) {
			twinTreeOnce(v.Elem(), each, visited)
		}
	case reflect.Struct:
		node := v.Type()
		switch {
		case !v.CanInterface():
		case node == twinTokenType:
			each(v)
		case node.PkgPath() == twinASTPackage:
			for i := range v.NumField() {
				if node.Field(i).IsExported() {
					twinTreeOnce(v.Field(i), each, visited)
				}
			}
		}
	case reflect.Slice, reflect.Array:
		for i := range v.Len() {
			twinTreeOnce(v.Index(i), each, visited)
		}
	case reflect.Map:
		for _, key := range twinKeys(v) {
			twinTreeOnce(v.MapIndex(key), each, visited)
		}
	}
}

// twinFirstToken returns the token of the source that stands first among
// those the tree under v holds, and twinLastToken the one that ends last.
func twinFirstToken(v reflect.Value) (first token.Token, found bool) {
	twinTree(v, func(v reflect.Value) bool {
		if tok, isToken := v.Interface().(token.Token); isToken && twinInSource(tok) && (!found || tok.ByteStart < first.ByteStart) {
			first, found = tok, true
		}
		return true
	})
	return first, found
}

func twinLastToken(v reflect.Value) (last token.Token, found bool) {
	twinTree(v, func(v reflect.Value) bool {
		if tok, isToken := v.Interface().(token.Token); isToken && twinInSource(tok) && (!found || tok.ByteEnd > last.ByteEnd) {
			last, found = tok, true
		}
		return true
	})
	return last, found
}

// twinReread reads a twin and returns each declaration of its package as
// twinPrinted renders it, or why the parser does not read the twin.
func twinReread(text string) ([]string, error) {
	s, err := readTwinSource(text)
	if err != nil {
		return nil, err
	}
	printed := make([]string, len(s.statements))
	for i, statement := range s.statements {
		printed[i] = statement.printed
	}
	return printed, nil
}

func (s *twinSource) printed() []string {
	printed := make([]string, len(s.statements))
	for i, statement := range s.statements {
		printed[i] = statement.printed
	}
	return printed
}

// taken returns every spelling the program has.
func (s *twinSource) taken() map[string]bool {
	taken := map[string]bool{}
	for _, tok := range s.tokens {
		if tok.TokenKind == token.IDENT {
			taken[tok.Literal] = true
		}
	}
	return taken
}

// twinFresh returns a spelling for a renamed name that the program does
// not have, and takes it. It keeps the old spelling in front, since the
// first letter of a name is read: the parser takes a bare name in a
// pattern for a variant when it begins with a capital and for a binder
// otherwise (parser.parsePattern), and a name after a leading dot for a
// constructor or for a field accessor the same way (docs/spec/10-syntax.md
// section 12). It has no doubled underscore, which no name of a program
// may have (docs/spec/83-modules.md section 7).
func twinFresh(spelling string, taken map[string]bool) string {
	stem := spelling + "_tw"
	if strings.HasSuffix(spelling, "_") {
		stem = spelling + "tw"
	}
	for n := 1; ; n++ {
		name := fmt.Sprintf("%s%d", stem, n)
		if !taken[name] && twinReserved(name) == "" {
			taken[name] = true
			return name
		}
	}
}

// twinUnused returns a name for a function the suite adds that the program
// does not have, and takes it.
func twinUnused(taken map[string]bool) string {
	for n := 1; ; n++ {
		name := fmt.Sprintf("twin_unused_%d", n)
		if !taken[name] {
			taken[name] = true
			return name
		}
	}
}

// renamable returns the spellings that pick chooses among those that may
// be rewritten, sorted.
func (s *twinSource) renamable(pick func(*twinName) bool) []string {
	var spellings []string
	for spelling, name := range s.names {
		if name.aside == "" && pick(name) {
			spellings = append(spellings, spelling)
		}
	}
	slices.Sort(spellings)
	return spellings
}

// rename gives each spelling that pick chooses a spelling the program does
// not have, at every token that spells it. A spelling is rewritten
// everywhere or nowhere, so the declarations that shared a name still share
// one and those that did not still do not, and each use still stands in
// the scope of the declarations it stood in: what a name means is what it
// meant (docs/spec/83-modules.md section 3.4), as when the elaborator
// renames the declarations of an imported package, binders and uses alike
// (section 7).
func (s *twinSource) rename(pick func(*twinName) bool) (text, note, none string) {
	spellings := s.renamable(pick)
	if len(spellings) == 0 {
		return "", "", "no name of that kind may be spelled another way"
	}
	taken := s.taken()
	renamed := map[string]string{}
	var pairs, back []string
	for _, spelling := range spellings {
		renamed[spelling] = twinFresh(spelling, taken)
		pairs = append(pairs, spelling+" -> "+renamed[spelling])
		back = append(back, renamed[spelling], spelling)
	}
	var twin strings.Builder
	written := 0
	for _, tok := range s.tokens {
		if name, isRenamed := renamed[tok.Literal]; isRenamed && tok.TokenKind == token.IDENT {
			twin.WriteString(s.text[written:tok.ByteStart])
			twin.WriteString(name)
			written = tok.ByteEnd
		}
	}
	twin.WriteString(s.text[written:])

	// The twin's tree is the original's with the new spellings in it.
	printed, err := twinReread(twin.String())
	if err != nil {
		return "", "", "the renamed program does not read back: " + err.Error()
	}
	was := s.printed()
	if len(printed) != len(was) {
		return "", "", "the renamed program does not read back as the same declarations"
	}
	// The tree prints some of its nodes with no space between them, so a
	// new spelling is found wherever it stands, and not as a word. Where
	// one new spelling is the end of another, the longer begins first and
	// is the one found. A name of the program that ends in a new spelling
	// is spelled back too, the comparison fails, and there is no twin.
	spelledBack := strings.NewReplacer(back...)
	for i, declaration := range printed {
		if spelledBack.Replace(declaration) != was[i] {
			return "", "", "the renamed program does not read back as the same declarations"
		}
	}
	return twin.String(), "spelled another way: " + strings.Join(pairs, ", "), ""
}

// segments cuts the program at the lines its declarations begin on: what
// stands before the first, and then each declaration with the comment
// lines that stand on it and everything up to the next.
func (s *twinSource) segments() (before string, segments []string, none string) {
	lines := strings.SplitAfter(s.text, "\n")
	if len(s.statements) == 0 {
		return s.text, nil, ""
	}
	begins := make([]int, len(s.statements)+1)
	for i, statement := range s.statements {
		floor := 1
		if i > 0 {
			floor = s.statements[i-1].line + 1
		}
		switch {
		case statement.line < 1 || statement.line > len(lines):
			return "", nil, "a declaration that has no place in the source"
		case statement.line < floor:
			return "", nil, "two declarations on one line"
		}
		begin := statement.line
		for begin > floor && strings.HasPrefix(lines[begin-2], "//") {
			begin--
		}
		begins[i] = begin
	}
	begins[len(s.statements)] = len(lines) + 1
	for i := range s.statements {
		segment := strings.Join(lines[begins[i]-1:begins[i+1]-1], "")
		if !strings.HasSuffix(segment, "\n") {
			segment += "\n"
		}
		segments = append(segments, segment)
	}
	return strings.Join(lines[:begins[0]-1], ""), segments, ""
}

// settle puts the declarations of an order that keep their place among
// themselves back in the order of the source, in the places the order
// gives such declarations.
func (s *twinSource) settle(order []int) {
	var kept []int
	for _, i := range order {
		if s.statements[i].ordered {
			kept = append(kept, i)
		}
	}
	slices.Sort(kept)
	for place, i := range order {
		if s.statements[i].ordered {
			order[place], kept = kept[0], kept[1:]
		}
	}
}

// reorder puts the declarations of the package in another order: the
// reverse of the source's, or with draw an order drawn from it that is
// neither. The package clause and the imports stay first. Every function,
// type and interface is in the one scope of the package wherever it stands,
// and nothing at the top level of a file runs (docs/spec/83-modules.md
// section 2). The other declarations keep their order among themselves
// (twinStatement.ordered).
func (s *twinSource) reorder(draw *rand.Rand) (text, note, none string) {
	before, segments, none := s.segments()
	if none != "" {
		return "", "", none
	}
	var movable []int
	for i, statement := range s.statements {
		switch {
		case !statement.pinned:
			movable = append(movable, i)
		case len(movable) != 0:
			return "", "", "an import stands after a declaration"
		}
	}
	if len(movable) < 2 {
		return "", "", "fewer than two declarations to reorder"
	}
	reverse := slices.Clone(movable)
	slices.Reverse(reverse)
	s.settle(reverse)
	order := reverse
	if draw != nil {
		order = nil
		for tries := 0; tries < 16 && order == nil; tries++ {
			drawn := slices.Clone(movable)
			draw.Shuffle(len(drawn), func(i, j int) { drawn[i], drawn[j] = drawn[j], drawn[i] })
			s.settle(drawn)
			if !slices.Equal(drawn, movable) && !slices.Equal(drawn, reverse) {
				order = drawn
			}
		}
		if order == nil {
			return "", "", "every order drawn is the source's or its reverse"
		}
	}
	if slices.Equal(order, movable) {
		return "", "", "the declarations that may move stand in that order already"
	}

	var twin strings.Builder
	twin.WriteString(before)
	for i := 0; i < movable[0]; i++ {
		twin.WriteString(segments[i])
	}
	labels := make([]string, len(order))
	for place, i := range order {
		twin.WriteString(segments[i])
		labels[place] = s.statements[i].label
	}

	// The twin's tree is the original's declarations, each as it was.
	printed, err := twinReread(twin.String())
	if err != nil {
		return "", "", "the reordered program does not read back: " + err.Error()
	}
	was := s.printed()
	slices.Sort(was)
	slices.Sort(printed)
	if !slices.Equal(was, printed) {
		return "", "", "the reordered program does not read back as the same declarations"
	}
	return twin.String(), "in the order: " + strings.Join(labels, ", "), ""
}

// declares reports a spelling that the program gives a declaration of its
// own in the package: a type, a function or a binding. A program may
// declare a refinement under the name of a builtin type (`u32: type = u64
// where value < 4`). Where a type is written the spelling is then still
// the builtin's, and a call of it is the construction of the program's
// type (docs/spec/90-backend.md section 16a; whether a declaration may
// take such a name is not settled). A function the suite adds is written
// with the name of a builtin type twice, as its result and as the
// constructor of its value, and the constant it writes for a copied
// function's body is a constructor too: in such a program that text is a
// function whose value is not of its result's type, which the checker
// refuses, so the twin would not mean what the program means. The suite
// writes neither: it takes another builtin type for the function it adds,
// and does not copy a function whose constant it would write by a name the
// program declares.
func (s *twinSource) declares(spelling string) bool {
	if spelling == "" {
		return false
	}
	if s.types[spelling] {
		return true
	}
	name, known := s.names[spelling]
	return known && name != nil && name.inPackage > 0
}

// unusedInBody adds, for each function of the package that is generic (or,
// with generic false, that is not), a function that nothing calls and
// whose body declares a function under that name: the signature of the
// package's, and another body. A function declared in a body is in scope
// from its declaration to the end of its block and hides the package's for
// as long (docs/spec/10-syntax.md section 3). No call of the program
// stands there, and nothing calls the function added, so the program means
// what it meant.
//
// The function added stands directly after the one it is named after, and
// so before the declarations that follow that one: where a declaration
// stands in a file says nothing (docs/spec/83-modules.md section 2), and a
// compiler that reads the declarations in order meets the copy before it
// meets the calls of the original that stand further down.
func (s *twinSource) unusedInBody(generic bool) (text, note, none string) {
	before, segments, none := s.segments()
	if none != "" {
		return "", "", none
	}
	// The function added is written with a builtin type the program does
	// not declare a name of (twinSource.declares).
	result := ""
	for _, scalar := range []string{"u32", "u16", "u8", "u64", "i32", "i16", "i8", "i64"} {
		if !s.declares(scalar) {
			result = scalar
			break
		}
	}
	if result == "" {
		return "", "", "the program declares a name for every type the added function could be written with"
	}
	taken := s.taken()
	added := map[int][]string{}
	var names, notes []string
	for _, function := range s.functions {
		if function.inBody || function.generic != generic || function.other == "" || slices.Contains(names, function.name) ||
			twinReserved(function.name) != "" || s.names[function.name].inPackage != 1 || s.declares(function.scalar) {
			continue
		}
		names = append(names, function.name)
		copied := fmt.Sprintf("%s: (): %s {\n  %s = %s\n  %s(0)\n}\n", twinUnused(taken), result, function.signature, function.other, result)
		added[function.statement] = append(added[function.statement], copied)
		notes = append(notes, "added after "+function.name+":\n"+copied)
	}
	if len(names) == 0 {
		return "", "", "no function of the package of that kind whose signature stands on one line and whose result the suite writes another body for"
	}
	// want holds the declarations the twin is to have: an empty string
	// where one is added.
	var want []string
	was := s.printed()
	text = before
	for i, segment := range segments {
		text += segment
		want = append(want, was[i])
		for _, copied := range added[i] {
			if !strings.HasSuffix(text, "\n\n") {
				text += "\n"
			}
			text += copied
			want = append(want, "")
		}
		if len(added[i]) != 0 && i+1 < len(segments) {
			text += "\n"
		}
	}
	printed, err := twinReread(text)
	if err != nil {
		return "", "", "the program with the declarations added does not read back: " + err.Error()
	}
	if len(printed) != len(want) {
		return "", "", "the program with the declarations added does not read back as its declarations and the new ones"
	}
	for i, declaration := range printed {
		if (want[i] != "" && declaration != want[i]) || (want[i] == "" && !strings.HasPrefix(declaration, "*ast.FunctionStatement: ")) {
			return "", "", "the program with the declarations added does not read back as its declarations and the new ones"
		}
	}
	return text, strings.Join(notes, ""), ""
}

// unusedInPackage adds, for each name under which only bodies declare
// functions, a function of the package under that name that nothing calls.
// Every use of the name stands in the scope of a body's declaration, which
// hides a function of the package (docs/spec/10-syntax.md section 3).
func (s *twinSource) unusedInPackage() (text, note, none string) {
	if s.imports {
		return "", "", "the program imports a package, which may bring the name"
	}
	var added strings.Builder
	var names []string
next:
	for _, function := range s.functions {
		name := s.names[function.name]
		if !function.inBody || function.enclosed || function.other == "" || slices.Contains(names, function.name) ||
			name.aside != "" || name.outside || name.inPackage != 0 || name.inBodies != name.bodyFunctions || s.declares(function.scalar) {
			continue
		}
		for _, typeName := range function.typeNames {
			if !s.types[typeName] && !typechecker.BuiltinTypeName(typeName) && !typechecker.ConstructorTypeName(typeName) {
				continue next
			}
		}
		names = append(names, function.name)
		fmt.Fprintf(&added, "\n%s = %s\n", function.signature, function.other)
	}
	if len(names) == 0 {
		return "", "", "no name that only bodies declare functions under, with a signature that names types of the package alone"
	}
	text, none = s.append(added.String(), len(names))
	return text, "added at the end:" + added.String(), none
}

// append adds declarations at the end of the program and holds the twin to
// the original's tree with that many declarations after it.
func (s *twinSource) append(added string, declarations int) (text, none string) {
	text = s.text
	if !strings.HasSuffix(text, "\n") {
		text += "\n"
	}
	text += added
	printed, err := twinReread(text)
	if err != nil {
		return "", "the program with the declarations added does not read back: " + err.Error()
	}
	was := s.printed()
	if len(printed) != len(was)+declarations || !slices.Equal(printed[:len(was)], was) {
		return "", "the program with the declarations added does not read back as its declarations and the new ones"
	}
	return text, ""
}

// split cuts the program in two files of one package. Files are a storage
// spelling of a package, not a semantic boundary: all package-level
// declarations of all files share one package scope
// (docs/spec/83-modules.md section 2), and an import serves every file
// (section 3.3). The second file holds the declarations from the middle
// on, in the order they had, so the two files read one after the other are
// the program as it was written. They are functions, types and interfaces:
// the cut moves down past the last declaration that keeps its place among
// the others, since what the specification says of a binding's order it
// says of one file (docs/spec/60-effects-allocation.md section 10a). Both
// files begin with the package clause: the program's own, or `package
// main`, which a file of the root package without a clause is.
func (s *twinSource) split() (first, second, note, none string) {
	before, segments, none := s.segments()
	if none != "" {
		return "", "", "", none
	}
	cut := (len(s.statements) + 1) / 2
	// A file of the root package that has no clause is `package main`
	// (section 2): the two files say so, each at its top.
	clause, written := "package main\n\n", false
	for i, statement := range s.statements {
		if (statement.pinned || statement.ordered) && i >= cut {
			cut = i + 1
		}
		if statement.clause {
			if strings.ContainsAny(statement.label, "[ ") || i != 0 {
				return "", "", "", "a package clause the suite does not copy"
			}
			clause, written = "package "+statement.label+"\n\n", true
		}
	}
	if cut < 1 || cut >= len(s.statements) {
		return "", "", "", "no cut leaves functions, types and interfaces alone for a second file"
	}
	first = before + strings.Join(segments[:cut], "")
	if !written {
		first = clause + first
	}
	second = clause + strings.Join(segments[cut:], "")

	// The two files read back as the declarations of the program, in order.
	was := s.printed()
	one, err := twinReread(first)
	if err != nil {
		return "", "", "", "the first file does not read back: " + err.Error()
	}
	two, err := twinReread(second)
	if err != nil {
		return "", "", "", "the second file does not read back: " + err.Error()
	}
	if !written && len(one) > 0 {
		one = one[1:]
	}
	if len(two) > 0 {
		two = two[1:]
	}
	if !slices.Equal(slices.Concat(one, two), was) {
		return "", "", "", "the two files do not read back as the declarations of the program"
	}
	return first, second, fmt.Sprintf("in a second file: the declarations from %s on", s.statements[cut].label), ""
}
