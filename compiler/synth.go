package compiler

import (
	"strconv"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/token"
	"github.com/SCKelemen/oak/typechecker"
)

// synth builds Oak syntax for derived declarations directly, as typed AST
// nodes, so a derivation is a structured compiler transformation rather than
// a source string that is reparsed (roadmap item 5: typed codec derivation).
// The shapes match what the parser produces for the same source — the Bool
// conditional is a match on literal true/false arms, a field store is an
// index assignment with the Dot mark, a generic application is a chain of
// index expressions — so every later phase sees ordinary syntax.
//
// Every node receives its own synthetic token: the resolution context names
// the generated function (position-keyed records must not alias across
// derivations) and the column is a per-builder counter (they must not alias
// within one). Synthetic tokens carry no source line, so #line directives
// and located asserts never point into the compiler.
type synth struct {
	context string
	next    int
	// generated says what the builder generates and for which clause of
	// the program; every token carries it, so a diagnostic about the
	// syntax is placed at that clause (compiler/generated.go).
	generated *token.Generated
	// theirs are the binders the builder made under a name of the program
	// or of the language: the payload of a protocol's step, and `data`
	// (programParam, programArm). They keep their names; every other
	// binder of a function the builder makes takes the compiler's
	// spelling (own, compiler/own_binders.go).
	theirs map[any]bool
	// declared are the identifiers the builder wrote as the name of a
	// declaration (name): the callee of a call, which is a builtin, a
	// member of a library, a helper or a refinement of the program, and the
	// type before the dot of a qualified variant. Each is held by the
	// place of its token, which a copy of the node keeps. None of them
	// names a binder, whatever the binders around it are spelled: a
	// program may declare a type, a refinement or a function under any
	// name a generator has for a local, and the generated text that names
	// the declaration still means it.
	declared map[int]bool
}

// newSynth is the builder of one generated function. The record says what
// is generated and which clause asked for it (generatedFor).
func newSynth(context string, generated *token.Generated) *synth {
	return &synth{context: context, generated: generated}
}

// tok mints a fresh token whose literal is the node's spelling.
func (s *synth) tok(kind token.TokenKind, literal string) token.Token {
	s.next++
	return token.Token{
		SemanticContext: s.context,
		TokenKind:       kind,
		Literal:         literal,
		Line:            0,
		Column:          s.next,
		ByteStart:       s.next,
		ByteEnd:         s.next + 1,
		Synthetic:       true,
		Generated:       s.generated,
	}
}

// ---- expressions

func (s *synth) id(name string) *ast.Identifier {
	return &ast.Identifier{Token: s.tok(token.IDENT, name), Value: name}
}

// name is an identifier that names a declaration and no binder: a
// function to call, or a type. It is never respelled with a binder of
// the function it stands in (own).
func (s *synth) name(name string) *ast.Identifier {
	id := s.id(name)
	if s.declared == nil {
		s.declared = map[int]bool{}
	}
	s.declared[id.Token.ByteStart] = true
	return id
}

// names reports an identifier the builder wrote with name.
func (s *synth) names(id *ast.Identifier) bool {
	return id.Token.Synthetic && id.Token.SemanticContext == s.context && s.declared[id.Token.ByteStart]
}

func (s *synth) intLit(value int64) *ast.IntegerLiteral {
	return &ast.IntegerLiteral{Token: s.tok(token.INT, strconv.FormatInt(value, 10)), Value: value}
}

func (s *synth) boolean(value bool) *ast.Boolean {
	return &ast.Boolean{Token: s.tok(token.IDENT, strconv.FormatBool(value)), Value: value}
}

func (s *synth) str(value string) *ast.StringLiteral {
	return &ast.StringLiteral{Token: s.tok(token.STRING, value), Value: value}
}

// A call a generator writes says what it is a call of (docs/spec/83-modules.md
// section 3.4). The callee of a generated call is a spelling, and a
// spelling is looked up where the call stands, among the declarations of
// the program the text is generated into. What the generator means is one
// of four things, and it says which by the function it asks:
//
//   - callOfBuiltin: a builtin of the compiler, by the name the checker
//     knows it under: a conversion (`u32(x)`), a builtin with a fixed
//     name (`len(v)`, `assert(c)`), a named conversion
//     (`u8_trunc_u32(x)`). The call carries the meaning
//     (ast.InvocationExpression.Written), and the checker does not ask
//     the program's declarations about it: beside
//     `u8: type = u16 where value > 5` a generated `u8(0)` was the
//     refinement's construction, and trapped.
//   - callOfMember: a member of the library the generated text is
//     written against (`json_token`, `test_range`, `append_text`).
//   - callOfHelper: a function the generator declares itself: a derive's
//     helper, a codec, a projection of a protocol.
//   - constructionOf: the construction of a refinement of the program,
//     where the generator means the program's declaration.
//
// The last three write the call as the program would. They are apart so
// that every site says which it is: no generator writes a call by a bare
// spelling, and callOfName is this file's alone (generated_callees_test.go).
func (s *synth) callOfBuiltin(name string, args ...ast.Expression) *ast.InvocationExpression {
	if !typechecker.WrittenBuiltinName(name) {
		// A name the checker lets a declaration of the program stand in
		// front of (a float intrinsic, a layout query), or no builtin at
		// all: a call of it cannot be promised to the builtin.
		panic("a generator wrote " + name + " as a builtin's call, and the checker has no builtin it reads before the program's declarations under that name")
	}
	call := s.callOfName(name, args...)
	call.Written = ast.CallIntrinsic
	return call
}

func (s *synth) callOfMember(name string, args ...ast.Expression) *ast.InvocationExpression {
	return s.callOfName(name, args...)
}

func (s *synth) callOfHelper(name string, args ...ast.Expression) *ast.InvocationExpression {
	return s.callOfName(name, args...)
}

func (s *synth) constructionOf(name string, value ast.Expression) *ast.InvocationExpression {
	return s.callOfName(name, value)
}

// callOfName is a call of a name with nothing said about it.
func (s *synth) callOfName(fn string, args ...ast.Expression) *ast.InvocationExpression {
	return s.callExpr(s.name(fn), args...)
}

func (s *synth) callExpr(fn ast.Expression, args ...ast.Expression) *ast.InvocationExpression {
	return &ast.InvocationExpression{Token: s.tok(token.LPAREN, "("), Function: fn, Arguments: args}
}

// qualified is a type-qualified variant reference Type.Variant, the Dot
// index the parser produces; a payload makes it the constructor call
// Type.Variant(payload).
func (s *synth) qualified(typeName, variant string, payload ast.Expression) ast.Expression {
	reference := s.field(s.name(typeName), variant)
	if payload == nil {
		return reference
	}
	return s.callExpr(reference, payload)
}

// conv is a primitive constructor call: u32(x), u64(x), i64(x). It is the
// builtin's, whatever the program declares under the type's name.
func (s *synth) conv(typ string, value ast.Expression) ast.Expression {
	return s.callOfBuiltin(typ, value)
}

// u8, u32, u64, i64 are typed integer constants: u32(7).
func (s *synth) u8(value int64) ast.Expression  { return s.conv("u8", s.intLit(value)) }
func (s *synth) u32(value int64) ast.Expression { return s.conv("u32", s.intLit(value)) }
func (s *synth) i64(value int64) ast.Expression { return s.conv("i64", s.intLit(value)) }

// u64 spells a full-range unsigned constant; above the signed literal range
// it is composed from two halves, as the decoders have always done.
func (s *synth) u64(value uint64) ast.Expression {
	if value <= 9223372036854775807 {
		return s.conv("u64", s.intLit(int64(value)))
	}
	high := s.conv("u64", s.intLit(int64(value>>32)))
	low := s.conv("u64", s.intLit(int64(value&4294967295)))
	return s.infix(s.infix(high, "*", s.conv("u64", s.intLit(4294967296))), "+", low)
}

func (s *synth) field(base ast.Expression, name string) *ast.IndexExpression {
	return &ast.IndexExpression{Token: s.tok(token.DOT, "."), Left: base, Index: s.id(name), Dot: true}
}

func (s *synth) index(base, at ast.Expression) *ast.IndexExpression {
	return &ast.IndexExpression{Token: s.tok(token.LBRACK, "["), Left: base, Index: at}
}

func (s *synth) prefix(operator string, right ast.Expression) *ast.PrefixExpression {
	return &ast.PrefixExpression{Token: s.tok(token.ILLEGAL, operator), Operator: operator, Right: right}
}

func (s *synth) not(operand ast.Expression) ast.Expression { return s.prefix("!", operand) }
func (s *synth) addressOf(name string) ast.Expression      { return s.prefix("&", s.id(name)) }

func (s *synth) infix(left ast.Expression, operator string, right ast.Expression) *ast.InfixExpression {
	return &ast.InfixExpression{Token: s.tok(token.ILLEGAL, operator), Left: left, Operator: operator, Right: right}
}

// chain folds operands left-associatively under one operator, as the parser
// does for a || b || c.
func (s *synth) chain(operator string, operands ...ast.Expression) ast.Expression {
	result := operands[0]
	for _, operand := range operands[1:] {
		result = s.infix(result, operator, operand)
	}
	return result
}

func (s *synth) eq(a, b ast.Expression) ast.Expression  { return s.infix(a, "==", b) }
func (s *synth) ne(a, b ast.Expression) ast.Expression  { return s.infix(a, "!=", b) }
func (s *synth) lt(a, b ast.Expression) ast.Expression  { return s.infix(a, "<", b) }
func (s *synth) le(a, b ast.Expression) ast.Expression  { return s.infix(a, "<=", b) }
func (s *synth) gt(a, b ast.Expression) ast.Expression  { return s.infix(a, ">", b) }
func (s *synth) ge(a, b ast.Expression) ast.Expression  { return s.infix(a, ">=", b) }
func (s *synth) add(a, b ast.Expression) ast.Expression { return s.infix(a, "+", b) }
func (s *synth) sub(a, b ast.Expression) ast.Expression { return s.infix(a, "-", b) }
func (s *synth) and(operands ...ast.Expression) ast.Expression {
	return s.chain("&&", operands...)
}
func (s *synth) or(operands ...ast.Expression) ast.Expression { return s.chain("||", operands...) }

// variant is a variant literal inferred from context: .Ok(x), .None.
func (s *synth) variant(name string, payload ast.Expression) *ast.VariantExpression {
	return &ast.VariantExpression{Token: s.tok(token.DOT, "."), Variant: s.id(name), Payload: payload}
}

// record is a typed record literal: JsonToken { kind: ..., start: ... }.
func (s *synth) record(typeName string, fields ...recordInit) *ast.RecordLiteral {
	literal := &ast.RecordLiteral{
		Token:    s.tok(token.LBRACE, "{"),
		EndToken: s.tok(token.RBRACE, "}"),
		Fields:   map[string]ast.Expression{},
		TypeName: s.name(typeName),
	}
	for _, field := range fields {
		literal.Fields[field.name] = field.value
		literal.FieldOrder = append(literal.FieldOrder, ast.RecordField{Token: s.tok(token.IDENT, field.name), Name: field.name, Value: field.value})
	}
	return literal
}

type recordInit struct {
	name  string
	value ast.Expression
}

func (s *synth) set(name string, value ast.Expression) recordInit { return recordInit{name, value} }

func (s *synth) block(statements ...ast.Statement) *ast.BlockExpression {
	return &ast.BlockExpression{Token: s.tok(token.LBRACE, "{"), Block: &ast.BlockStatement{Token: s.tok(token.LBRACE, "{"), Statements: statements}}
}

// cond is the Bool conditional cond ? then | otherwise: a match on literal
// true and false arms, exactly as the parser desugars it. A nil otherwise
// is the empty block, so a one-armed conditional stays exhaustive.
func (s *synth) cond(condition, then, otherwise ast.Expression) *ast.MatchExpression {
	if otherwise == nil {
		otherwise = s.block()
	}
	qmark := s.tok(token.ILLEGAL, "?")
	return &ast.MatchExpression{
		Token:     qmark,
		Scrutinee: condition,
		Arms: []*ast.MatchArm{
			{Token: qmark, Pattern: &ast.LiteralPattern{Token: qmark, Value: s.boolean(true)}, Body: then},
			{Token: qmark, Pattern: &ast.LiteralPattern{Token: qmark, Value: s.boolean(false)}, Body: otherwise},
		},
	}
}

// match is a variant match: scrutinee ? | .A(x) => ... | .B => ....
func (s *synth) match(scrutinee ast.Expression, arms ...*ast.MatchArm) *ast.MatchExpression {
	return &ast.MatchExpression{Token: s.tok(token.ILLEGAL, "?"), Scrutinee: scrutinee, Arms: arms}
}

// arm is one variant arm; an empty binding is a payload-less pattern.
func (s *synth) arm(variant, binding string, body ast.Expression) *ast.MatchArm {
	pattern := &ast.VariantPattern{Token: s.tok(token.DOT, "."), Variant: s.id(variant)}
	if binding != "" {
		pattern.Payload = &ast.BindingPattern{Token: s.tok(token.IDENT, binding), Name: s.id(binding)}
	}
	return &ast.MatchArm{Token: s.tok(token.PIPE, "|"), Pattern: pattern, Body: body}
}

// wildcardArm is the catch-all arm | _ => body, a binding named "_".
func (s *synth) wildcardArm(body ast.Expression) *ast.MatchArm {
	return &ast.MatchArm{Token: s.tok(token.PIPE, "|"), Pattern: &ast.BindingPattern{Token: s.tok(token.IDENT, "_"), Name: s.id("_")}, Body: body}
}

// ---- types

// app is a generic type application Name[A, B]: the index chain the parser
// builds.
func (s *synth) app(name string, args ...ast.Expression) ast.Expression {
	var result ast.Expression = s.id(name)
	for _, arg := range args {
		result = &ast.IndexExpression{TypeForm: ast.IndexGenericType, Token: s.tok(token.LBRACK, "["), Left: result, Index: arg}
	}
	return result
}

func (s *synth) view(element ast.Expression) ast.Expression {
	return &ast.IndexExpression{TypeForm: ast.IndexArrayType, Token: s.tok(token.LBRACK, "["), Left: element, Index: s.id("")}
}

func (s *synth) span(element ast.Expression) ast.Expression {
	return &ast.IndexExpression{TypeForm: ast.IndexArrayType, Token: s.tok(token.LBRACK, "["), Left: element, Index: s.id("*")}
}

func (s *synth) array(length int64, element ast.Expression) ast.Expression {
	return &ast.IndexExpression{TypeForm: ast.IndexArrayType, Token: s.tok(token.LBRACK, "["), Left: element, Index: s.intLit(length)}
}

// rebuildType copies a type expression written in the program (a name, a
// constant, a generic application, a view, span, or array) into fresh nodes
// of this builder, so no syntax is shared between declarations. Shapes the
// derivations never meet report false.
func (s *synth) rebuildType(expr ast.Expression) (ast.Expression, bool) {
	switch t := expr.(type) {
	case *ast.Identifier:
		return s.id(t.Value), true
	case *ast.IntegerLiteral:
		return s.intLit(t.Value), true
	case *ast.IndexExpression:
		if t.Dot {
			return nil, false
		}
		left, ok := s.rebuildType(t.Left)
		if !ok {
			return nil, false
		}
		index, ok := s.rebuildType(t.Index)
		if !ok {
			return nil, false
		}
		return &ast.IndexExpression{TypeForm: t.TypeForm, Align: t.Align, Token: s.tok(token.LBRACK, "["), Left: left, Index: index}, true
	}
	return nil, false
}

// ---- statements

// decl is name: typ = value; a nil value is a zero-initialized declaration.
func (s *synth) decl(name string, typ, value ast.Expression) *ast.VariableDeclaration {
	return &ast.VariableDeclaration{Token: s.tok(token.IDENT, name), Name: s.id(name), Type: typ, Value: value}
}

func (s *synth) assign(name string, value ast.Expression) *ast.AssignmentStatement {
	return &ast.AssignmentStatement{Token: s.tok(token.IDENT, name), Name: s.id(name), Value: value}
}

// store is an element or field store: target[i] = v, target.f = v.
func (s *synth) store(target *ast.IndexExpression, value ast.Expression) *ast.IndexAssignmentStatement {
	return &ast.IndexAssignmentStatement{Token: s.tok(token.ASSIGN, "="), Target: target, Value: value}
}

func (s *synth) expr(expression ast.Expression) *ast.ExpressionStatement {
	return &ast.ExpressionStatement{Token: s.tok(token.ILLEGAL, "expr"), Expression: expression}
}

func (s *synth) loop(condition ast.Expression, body ...ast.Statement) *ast.WhileStatement {
	return &ast.WhileStatement{Token: s.tok(token.IDENT, "while"), Condition: condition, Body: &ast.BlockStatement{Token: s.tok(token.LBRACE, "{"), Statements: body}}
}

func (s *synth) param(name string, typ ast.Expression) *ast.FunctionParameter {
	return &ast.FunctionParameter{Token: s.tok(token.IDENT, name), Name: s.id(name), Type: typ}
}

// programParam is a parameter under a name that text of the program
// reads: the payload of a step, which a guard and an effect name, and
// `data`, the language's name for the record of a protocol. It keeps its
// name, where a parameter the generator made up does not (own).
func (s *synth) programParam(name string, typ ast.Expression) *ast.FunctionParameter {
	param := s.param(name, typ)
	s.keep(param)
	return param
}

// programArm is an arm whose binder is a name of the program: the payload
// of a step, bound where a guard or an effect of the step reads it.
func (s *synth) programArm(variant, binding string, body ast.Expression) *ast.MatchArm {
	arm := s.arm(variant, binding, body)
	if pattern, isVariant := arm.Pattern.(*ast.VariantPattern); isVariant && pattern.Payload != nil {
		s.keep(pattern.Payload)
	}
	return arm
}

func (s *synth) keep(binder any) {
	if s.theirs == nil {
		s.theirs = map[any]bool{}
	}
	s.theirs[binder] = true
}

// own gives the binders the builder made up in fn the compiler's spelling,
// and with each the identifiers the builder wrote that mean it; what the
// program wrote, spliced into fn, is not respelled
// (compiler/own_binders.go has the rule and the row it comes from). An
// identifier is the builder's by the mark tok puts on every token it
// makes, which a clone of the program's syntax does not carry. The mark
// is the token's own and not the record of what was generated, so a
// builder that is given no record still tells the two apart. And an
// identifier the builder wrote as the name of a declaration (name) is
// not one that means a binder: `Cmd.Put(field0)` names the program's
// type and the builder's local, also where the program calls its type
// `field0`.
func (s *synth) own(fn *ast.FunctionStatement) *ast.FunctionStatement {
	ownBinders(fn,
		func(binder any, _ string) bool { return s.theirs[binder] },
		func(id *ast.Identifier) bool { return id.Token.Synthetic && !s.names(id) })
	return fn
}

// fnExpr is a declaration-form function whose definition is one expression
// (name: (params): T = body), the block form included: a block body is the
// function body itself, not a statement inside another block.
func (s *synth) fnExpr(name string, params []*ast.FunctionParameter, returns ast.Expression, body ast.Expression) *ast.FunctionStatement {
	return s.own(&ast.FunctionStatement{
		Token:      s.tok(token.IDENT, name),
		EndToken:   s.tok(token.RBRACE, "}"),
		Name:       s.id(name),
		Parameters: params,
		ReturnType: returns,
		Body:       body,
	})
}

// fn is a declaration-form function with a block body whose last statement
// is its result.
func (s *synth) fn(name string, params []*ast.FunctionParameter, returns ast.Expression, body ...ast.Statement) *ast.FunctionStatement {
	return s.own(&ast.FunctionStatement{
		Token:      s.tok(token.IDENT, name),
		EndToken:   s.tok(token.RBRACE, "}"),
		Name:       s.id(name),
		Parameters: params,
		ReturnType: returns,
		Body:       s.block(body...),
	})
}

// fnRegions is fn with region parameters (docs/spec/50-borrowing.md section
// 8c): type parameters the type checker erases once it has recorded which
// parameter and return positions carry them.
func (s *synth) fnRegions(name string, regions []string, params []*ast.FunctionParameter, returns ast.Expression, body ...ast.Statement) *ast.FunctionStatement {
	decl := s.fn(name, params, returns, body...)
	for _, region := range regions {
		decl.TypeParams = append(decl.TypeParams, &ast.TypeParameter{Token: s.tok(token.IDENT, region), Name: s.id(region)})
	}
	return decl
}

// recordType declares `Name[regions]: type = struct { fields }` — the shape
// the derived decoders use for their per-type result records.
func (s *synth) recordType(name string, regions []string, fields ...recordInit) *ast.ADTType {
	literal := &ast.RecordLiteral{
		Token:    s.tok(token.STRUCT, "struct"),
		EndToken: s.tok(token.RBRACE, "}"),
		Fields:   map[string]ast.Expression{},
	}
	for _, field := range fields {
		literal.Fields[field.name] = field.value
		literal.FieldOrder = append(literal.FieldOrder, ast.RecordField{Token: s.tok(token.IDENT, field.name), Name: field.name, Value: field.value})
	}
	decl := &ast.ADTType{
		Token:    s.tok(token.TYPE, "type"),
		EndToken: s.tok(token.RBRACE, "}"),
		Name:     s.id(name),
		Variants: []*ast.ADTVariant{{Token: s.tok(token.STRUCT, "struct"), Name: s.id(name), Literal: literal}},
	}
	for _, region := range regions {
		decl.TypeParams = append(decl.TypeParams, &ast.TypeParameter{Token: s.tok(token.IDENT, region), Name: s.id(region)})
	}
	return decl
}
