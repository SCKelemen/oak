package ast

import (
	"bytes"
	"fmt"
	"maps"
	"slices"
	"sort"
	"strings"

	"github.com/SCKelemen/oak/token"
)

// BaseNode provides default implementations for trivia methods
// AST nodes can embed this to get default behavior
type BaseNode struct {
	leadingTrivia_  []token.Token
	trailingTrivia_ []token.Token
}

func (b *BaseNode) LeadingTrivia() []token.Token           { return b.leadingTrivia_ }
func (b *BaseNode) TrailingTrivia() []token.Token          { return b.trailingTrivia_ }
func (b *BaseNode) SetLeadingTrivia(trivia []token.Token)  { b.leadingTrivia_ = trivia }
func (b *BaseNode) SetTrailingTrivia(trivia []token.Token) { b.trailingTrivia_ = trivia }

type Node interface {
	TokenLiteral() string
	String() string
	// LeadingTrivia returns trivia tokens that appear before this node
	LeadingTrivia() []token.Token
	// TrailingTrivia returns trivia tokens that appear after this node
	TrailingTrivia() []token.Token
	// SetLeadingTrivia sets the leading trivia tokens
	SetLeadingTrivia([]token.Token)
	// SetTrailingTrivia sets the trailing trivia tokens
	SetTrailingTrivia([]token.Token)
}

type Statement interface {
	Node
	statementNode()
}

type Expression interface {
	Node
	expressionNode()
}

type Program struct {
	Statements []Statement
	// Trivia tokens that appear before the first statement (e.g., leading whitespace)
	LeadingTriviaTokens []token.Token
	// Trivia tokens that appear after the last statement (e.g., trailing whitespace)
	TrailingTriviaTokens []token.Token
}

func (p *Program) String() string {
	var out bytes.Buffer

	for _, s := range p.Statements {
		out.WriteString(s.String())
	}
	return out.String()
}

func (p *Program) TokenLiteral() string {
	if len(p.Statements) > 0 {
		return p.Statements[0].TokenLiteral()
	} else {
		return ""
	}
}

func (p *Program) LeadingTrivia() []token.Token {
	return p.LeadingTriviaTokens
}

func (p *Program) TrailingTrivia() []token.Token {
	return p.TrailingTriviaTokens
}

func (p *Program) SetLeadingTrivia(trivia []token.Token) {
	p.LeadingTriviaTokens = trivia
}

func (p *Program) SetTrailingTrivia(trivia []token.Token) {
	p.TrailingTriviaTokens = trivia
}

// IdentifierOrigin records how a lowered identifier obtained its spelling.
type IdentifierOrigin uint8

const (
	OriginalIdentifier IdentifierOrigin = iota
	GeneratedIdentifier
	RenamedSourceIdentifier
	// ResolvedIdentifier is a name the module pass wrote where a
	// parameter of a generic package stood (docs/spec/83-modules.md
	// section 6.7): Value is the name, in the one program every stage
	// reads, of what the importer's scope gave the argument: a builtin
	// type, a type of the root under the name the root gave it, a type of
	// any other package under its internal name. The package's source did
	// not write it, so it has no source spelling, and no pass that
	// renames or resolves the names a package wrote reads it: it is not
	// the package's member, its alias, its binder or a name of the root
	// that the package may not see. The checker and every stage behind
	// it read Value, as they read any name.
	ResolvedIdentifier
)

type Identifier struct {
	BaseNode
	Token  token.Token // 'ident' token
	Value  string
	Origin IdentifierOrigin
	// Cache is the interpreter's resolution cache for this occurrence: the
	// scope distance and slot where the name was last found, packed as
	// hops<<16 | slot+1, zero when unknown. It is read and written with
	// sync/atomic and validated by name on every use, so it can only
	// speed a lookup up, never change what it finds (object.Environment).
	Cache uint32
	// NotType is the interpreter's record that this name was not a type
	// as of type-declaration generation NotType-1 (zero: unknown), read
	// and written with sync/atomic (object.ADTGeneration).
	NotType uint32
}

// SourceSpelling is the name subject to source-level reservations. A generated
// identifier has no source spelling, and neither has one the module pass
// resolved. A renamed binding retains its source token.
func (i *Identifier) SourceSpelling() string {
	switch i.Origin {
	case GeneratedIdentifier, ResolvedIdentifier:
		return ""
	case RenamedSourceIdentifier:
		return i.Token.Literal
	default:
		return i.Value
	}
}

// ReturnBindingPrefix begins the spelling that the lowering of early
// returns gives a binding of a body whose name has more than one binding
// there, `return__binding_<n>` (parser/return_bindings.go,
// docs/spec/10-syntax.md section 2e). It holds the reserved sequence, so
// no program writes it.
const ReturnBindingPrefix = "return__binding_"

// RespelledByReturnLowering reports an identifier of the program that the
// lowering of early returns spelled apart from the other bindings of its
// name. Other rewrites respell binders too, their own among them (a
// parameter of a helper that derivation generates), and those are not the
// program's declarations.
func (i *Identifier) RespelledByReturnLowering() bool {
	return i != nil && i.Origin == RenamedSourceIdentifier && strings.HasPrefix(i.Value, ReturnBindingPrefix)
}

func (i *Identifier) expressionNode()      {}
func (i *Identifier) TokenLiteral() string { return i.Token.Literal }
func (i *Identifier) String() string       { return i.Value }

// ExpressionStatement is required for
// side-effecting code such as
// counter++;
type ExpressionStatement struct {
	BaseNode
	Token      token.Token // the first token of the expression
	Expression Expression
	// Discard marks the explicit discard form `_ = expr`
	// (docs/spec/85-discipline.md section 6): the expression is evaluated
	// for its effects and its non-unit result is deliberately dropped.
	Discard bool
}

func (es *ExpressionStatement) statementNode()       {}
func (es *ExpressionStatement) TokenLiteral() string { return es.Token.Literal }
func (es *ExpressionStatement) String() string {
	if es.Expression != nil {
		return es.Expression.String()
	}
	return ""
}

type IntegerLiteral struct {
	BaseNode
	Token token.Token
	Value int64
	// Wide marks a literal above the signed 64-bit range (2^63 .. 2^64-1):
	// Value then holds the unsigned magnitude's two's-complement bit
	// pattern. Only unsigned contexts of at least 64 bits admit it.
	Wide bool
	// CheckedU128 requests the two-word carrier for a contextually typed
	// literal, including values whose magnitude fits in a single byte.
	CheckedU128 bool `json:"-"`
}

// Magnitude returns the literal's unsigned value (the full u64 range).
func (lit *IntegerLiteral) Magnitude() uint64 { return uint64(lit.Value) }

func (lit *IntegerLiteral) expressionNode()      {}
func (lit *IntegerLiteral) TokenLiteral() string { return lit.Token.Literal }
func (lit *IntegerLiteral) String() string       { return lit.Token.Literal }

type StringLiteral struct {
	BaseNode
	Token token.Token
	Value string
}

func (lit *StringLiteral) expressionNode()      {}
func (lit *StringLiteral) TokenLiteral() string { return lit.Token.Literal }
func (lit *StringLiteral) String() string       { return lit.Token.Literal }

// RecordField is one record member in source order. Value is either a value
// expression or a type expression depending on the record's syntactic context.
type RecordField struct {
	Token token.Token
	Name  string
	Value Expression
	// Manifest is the shared definition of a signature type member
	// (`Key: type = u64`, docs/spec/83-modules.md section 6.3); nil for an
	// abstract member or an ordinary field.
	Manifest Expression
	// Align is the field's declared alignment (head(align: 64): Atomic[u32]),
	// 0 for natural. A representation detail, never shape identity
	// (docs/spec/40-records.md §6a).
	Align uint32
	// Tags are the field's typed metadata (id(json: "user_id"): u64) —
	// each names a declared tag schema and carries a checked value
	// (docs/spec/40-records.md §12). Metadata axis only: never layout,
	// never the runtime value.
	Tags []FieldTag
}

// FieldTag is one typed metadata entry on a record field: the namespace
// (a declared tag schema) and its value — a bare literal (bound to the
// schema's first declared field) or a record literal over schema fields.
type FieldTag struct {
	Token token.Token
	Name  string
	Value Expression
}

// TagDeclaration declares a tag schema: json: tag = { name: string }.
// The schema body is ordinary record-type syntax; fields give the typed
// vocabulary a projection may read from tagged record fields.
type TagDeclaration struct {
	BaseNode
	Token    token.Token // the schema name token
	EndToken token.Token // closing brace of the schema
	Name     *Identifier
	Schema   *RecordLiteral
	// Exported marks a `pub` declaration (docs/spec/83-modules.md section
	// 6); visibility is never inferred from spelling. Opaque marks
	// `pub(opaque)`: the name is exported, the definition is not.
	Exported bool
	Opaque   bool
}

func (td *TagDeclaration) statementNode()       {}
func (td *TagDeclaration) TokenLiteral() string { return td.Token.Literal }
func (td *TagDeclaration) String() string {
	if td.Name != nil && td.Schema != nil {
		return td.Name.Value + ": tag = " + td.Schema.String()
	}
	return "tag declaration"
}

// RecordLiteral represents both record value and record type syntax. Fields is
// retained for O(1) compatibility lookup; FieldOrder is authoritative source order.
type RecordLiteral struct {
	BaseNode
	Token      token.Token // { token or struct token
	EndToken   token.Token // } token (for end position)
	Fields     map[string]Expression
	FieldOrder []RecordField
	// Extension is the row variable in { r | name: string }.
	// It is type-level metadata and has no runtime representation.
	Extension *Identifier
	TypeName  *Identifier // optional type name for type-qualified literals: TypeName{ ... }
	// CheckedTypeName retains a contextual nominal type when a later pass clones the literal.
	CheckedTypeName string            `json:"-"`
	Layout          *RecordLayoutSpec // optional declared layout: struct(packed), struct(align: 64)
}

// RecordLayoutSpec is the source-declared layout discipline of a struct type
// (docs/spec/40-records.md): Packed forbids padding between fields, Align
// raises the record's alignment (0 means natural), NoPadding claims the
// natural placement is already dense — every byte a field byte — which the
// compiler checks rather than arranges. Semantics and arithmetic live in
// semir.RecordLayoutWithSpec; this node only carries the declaration.
type RecordLayoutSpec struct {
	Packed    bool
	Align     uint32
	NoPadding bool
}

// AddField appends a uniquely named field in declaration order, rejecting
// duplicates. Maintained as the transliteration of
// Oak.SemanticRecord.addField (spec/lean/Oak/SemanticRecord.lean), which
// proves construction preserves uniqueness and declaration order and that
// lookup returns exactly the member associated with a name.
func (rl *RecordLiteral) AddField(tok token.Token, name string, value Expression) bool {
	if rl.Fields == nil {
		rl.Fields = make(map[string]Expression)
	}
	if _, exists := rl.Fields[name]; exists {
		return false
	}
	rl.Fields[name] = value
	rl.FieldOrder = append(rl.FieldOrder, RecordField{Token: tok, Name: name, Value: value})
	return true
}

// OrderedFields returns source order when it is known. It deliberately returns
// nil for legacy/manually-built map-only records rather than fabricating order.
func (rl *RecordLiteral) OrderedFields() []RecordField {
	if len(rl.FieldOrder) == 0 {
		return nil
	}
	return rl.FieldOrder
}

// FieldNames returns every field name: source order where it is known, then
// any field present only in the Fields map, sorted. A pass that checks or
// reports per field iterates these names rather than the map, so its
// diagnostics, and which field fails first, never depend on Go's map
// iteration order. Values are read from Fields, which rewrites keep current.
func (rl *RecordLiteral) FieldNames() []string {
	names := make([]string, 0, len(rl.Fields))
	for name := range rl.FieldValues {
		names = append(names, name)
	}
	return names
}

// FieldValues visits the current expressions in written order. Rewrites
// may replace the lookup-map values while preserving field names and order.
// Legacy map-only literals use a deterministic order.
func (rl *RecordLiteral) FieldValues(yield func(string, Expression) bool) {
	if len(rl.FieldOrder) == len(rl.Fields) {
		complete := true
		for _, field := range rl.FieldOrder {
			if _, present := rl.Fields[field.Name]; !present {
				complete = false
				break
			}
		}
		if complete {
			for _, field := range rl.FieldOrder {
				if !yield(field.Name, rl.Fields[field.Name]) {
					return
				}
			}
			return
		}
	}
	for _, name := range slices.Sorted(maps.Keys(rl.Fields)) {
		if !yield(name, rl.Fields[name]) {
			return
		}
	}
}

// SplitField is a field of a record literal that the literal's two views,
// FieldOrder and Fields, do not hold as one node.
type SplitField struct {
	Name string
	// Ordered is the field's value in FieldOrder and Mapped its value in
	// Fields: two nodes, or nil where that view does not have the field.
	Ordered, Mapped Expression
}

// SplitFields returns the fields of the literal that its two views do not
// hold as one node, in written order and then by name: a field whose value
// in Fields is another node than its value in FieldOrder, and a field only
// one of the two has. A literal that has no order at all, built with the
// map alone, has one view and no field of it is split.
//
// A field has one value, and the tree holds it once: the parser gives both
// views the node it parsed (AddField), and a pass that copies the literal
// or puts another value in a field leaves both views with one node. Where
// they hold two, a pass that changes one of them changes what some readers
// see and not what the others do, and the program no longer means one
// thing (SplitFields reports a tree where they do).
func (rl *RecordLiteral) SplitFields() []SplitField {
	if len(rl.FieldOrder) == 0 {
		return nil
	}
	var split []SplitField
	// both counts the fields the two views have in common, each once: where
	// that is every field of the map, the map holds none of its own.
	both, repeated := 0, false
	for i, field := range rl.FieldOrder {
		mapped, present := rl.Fields[field.Name]
		switch {
		case !present:
			split = append(split, SplitField{Name: field.Name, Ordered: field.Value})
		case mapped != field.Value:
			split = append(split, SplitField{Name: field.Name, Ordered: field.Value, Mapped: mapped})
		}
		if present {
			both++
			if i > 0 && !repeated {
				for _, earlier := range rl.FieldOrder[:i] {
					repeated = repeated || earlier.Name == field.Name
				}
			}
		}
	}
	if both != len(rl.Fields) || repeated {
		ordered := make(map[string]bool, len(rl.FieldOrder))
		for _, field := range rl.FieldOrder {
			ordered[field.Name] = true
		}
		for _, name := range slices.Sorted(maps.Keys(rl.Fields)) {
			if !ordered[name] {
				split = append(split, SplitField{Name: name, Mapped: rl.Fields[name]})
			}
		}
	}
	return split
}

func (rl *RecordLiteral) expressionNode()      {}
func (rl *RecordLiteral) TokenLiteral() string { return rl.Token.Literal }
func (rl *RecordLiteral) String() string {
	var out bytes.Buffer
	out.WriteRune('{')
	if rl.Extension != nil {
		out.WriteString(rl.Extension.String())
		out.WriteString(" | ")
	}

	if len(rl.FieldOrder) > 0 {
		for i, field := range rl.FieldOrder {
			if i > 0 {
				out.WriteString(", ")
			}
			out.WriteString(field.Name)
			out.WriteString(": ")
			out.WriteString(field.Value.String())
		}
	} else {
		// Legacy/manual ASTs have no source order. Sort only for deterministic
		// rendering; semantic/layout code must not treat this as source order.
		names := make([]string, 0, len(rl.Fields))
		for name := range rl.Fields {
			names = append(names, name)
		}
		sort.Strings(names)
		for i, name := range names {
			if i > 0 {
				out.WriteString(", ")
			}
			out.WriteString(name)
			out.WriteString(": ")
			out.WriteString(rl.Fields[name].String())
		}
	}

	out.WriteRune('}')
	return out.String()
}

type PrefixExpression struct {
	BaseNode
	Token    token.Token // prefix tokens: !, -, *
	Operator string
	Right    Expression
}

func (pe *PrefixExpression) expressionNode()      {}
func (pe *PrefixExpression) TokenLiteral() string { return pe.Token.Literal }
func (pe *PrefixExpression) String() string {
	var out bytes.Buffer

	out.WriteRune('(')
	out.WriteString(pe.Operator)
	out.WriteString(pe.Right.String())
	out.WriteRune(')')

	return out.String()
}

type InfixExpression struct {
	BaseNode
	Token    token.Token // the operator token: +, -, *, /, etc...
	Left     Expression
	Operator string
	Right    Expression
}

func (ie InfixExpression) expressionNode()      {}
func (ie InfixExpression) TokenLiteral() string { return ie.Token.Literal }
func (ie InfixExpression) String() string {
	var out bytes.Buffer

	out.WriteRune('(')
	out.WriteString(ie.Left.String())
	out.WriteRune(' ')
	out.WriteString(ie.Operator)
	out.WriteRune(' ')
	out.WriteString(ie.Right.String())
	out.WriteRune(')')

	return out.String()
}

// IndexExpression: record.field or array[index]
type IndexExpression struct {
	BaseNode
	Token token.Token // The . token or [ token
	Left  Expression
	Index Expression // For records, this is an identifier. For arrays, this is an integer expression.
	// Dot marks member access spelled with '.', so field access (p.x) is
	// never confused with element indexing (a[i]) downstream: lowering
	// rewrites only bracket indexing to bounds-checked core_index.
	Dot bool
	// TypeForm preserves source syntax where type applications and array types
	// share this node with value indexing. It does not affect type semantics.
	TypeForm IndexTypeForm
	// Align is the alignment fact a span or view type declares
	// (`[* align 4096]u8`, `[align 64]f32`; docs/spec/50-borrowing.md
	// section 2a): the base address is a multiple of Align. Zero when the
	// type states none. Set only when Index is the span or view marker.
	Align uint32
	// Read is what the type checker read the expression as, where one
	// read it (IndexReading).
	Read IndexReading `json:"-"`
}

// IndexTypeForm distinguishes type constructors from value/member indexing.
type IndexTypeForm uint8

const (
	IndexValue IndexTypeForm = iota
	IndexGenericType
	IndexArrayType
)

// IndexReading is what the type checker read an index expression as
// (docs/spec/83-modules.md section 3.4).
//
// One node holds three things: an element of a value, `text[i]`; a field
// of a value, `p.x`; and a variant of a type, `Shape.Dot`. The spelling
// does not tell them apart. A sum type, a generic type and a type that is
// another type are not in the scope of values, so a parameter, a local or
// the binder of a pattern may carry the name of one, and `bytes[i]` under
// `bytes: type = i64` is an element of the parameter `bytes`. The type
// checker has the scope and the declared types. It decides, and writes
// what it decided here (typechecker, checkIndexExpression); a stage that
// has to know asks the record and no table of names. The interpreter does
// (evaluator/index_reading.go).
type IndexReading uint8

const (
	// IndexUnread is an expression no type checker read: one of a tree
	// that was never checked, or one a pass wrote after the checker ran.
	IndexUnread IndexReading = iota
	// IndexElement is an element of the value before the brackets,
	// `text[i]`. What stands in the brackets is an expression, whatever
	// it is spelled like.
	IndexElement
	// IndexField is a field of the value before the dot, `p.x`.
	IndexField
	// IndexVariant is a variant of the type that the name before the dot
	// is the name of, `Shape.Dot`.
	IndexVariant
)

func (ie *IndexExpression) expressionNode()      {}
func (ie *IndexExpression) TokenLiteral() string { return ie.Token.Literal }
func (ie *IndexExpression) String() string {
	if ie.TypeForm == IndexArrayType {
		index := ie.Index.String()
		// Brackets already group the outer const expression. Nested grouping
		// is preserved and accepted by the ordinary length expression parser.
		if _, infix := ie.Index.(*InfixExpression); infix {
			index = strings.TrimSuffix(strings.TrimPrefix(index, "("), ")")
		}
		// Synthesized integer nodes may reuse a locating token whose literal
		// is not a number; their checked value is the array's actual length.
		if length, integer := ie.Index.(*IntegerLiteral); integer {
			index = fmt.Sprintf("%d", length.Magnitude())
		}
		if ie.Align != 0 {
			if index != "" {
				index += " "
			}
			index += fmt.Sprintf("align %d", ie.Align)
		}
		return "[" + index + "]" + ie.Left.String()
	}
	if ie.TypeForm == IndexGenericType {
		args := []string{ie.Index.String()}
		base := ie.Left
		for {
			inner, ok := base.(*IndexExpression)
			if !ok || inner.TypeForm != IndexGenericType {
				break
			}
			args = append([]string{inner.Index.String()}, args...)
			base = inner.Left
		}
		return base.String() + "[" + strings.Join(args, ", ") + "]"
	}
	if ie.Dot {
		return "(" + ie.Left.String() + "." + ie.Index.String() + ")"
	}
	return "(" + ie.Left.String() + "[" + ie.Index.String() + "])"
}

// SliceExpression: array[low:high] or array[low:] or array[:high] or array[:]
// Supports Python-style negative indices
// Step field reserved for future [low:high:step] syntax
type SliceExpression struct {
	BaseNode
	Token token.Token // The [ token
	Seq   Expression  // The array/view/span being sliced
	Low   Expression  // Low bound (nil means 0, i.e., expr[:high])
	High  Expression  // High bound (nil means len, i.e., expr[low:] or expr[:])
	// Step Expression // Reserved for future [i:j:k] syntax
}

func (se *SliceExpression) expressionNode()      {}
func (se *SliceExpression) TokenLiteral() string { return se.Token.Literal }
func (se *SliceExpression) String() string {
	var out bytes.Buffer
	out.WriteRune('(')
	out.WriteString(se.Seq.String())
	out.WriteRune('[')
	if se.Low != nil {
		out.WriteString(se.Low.String())
	}
	out.WriteRune(':')
	if se.High != nil {
		out.WriteString(se.High.String())
	}
	out.WriteRune(']')
	out.WriteRune(')')
	return out.String()
}

// ArrayLiteral: [expr1, expr2, ...] or [N]Type{ expr1, expr2, ... }
type ArrayLiteral struct {
	BaseNode
	Token    token.Token // The [ token
	Elements []Expression
	Type     Expression // Optional: array type for typed literals like [4]u8{ ... }
}

// LiteralByte reads a byte literal or a checked intrinsic u8 constructor with
// an in-range literal operand. Callers establish the checked element type.
func LiteralByte(e Expression) (byte, bool) {
	if call, ok := e.(*InvocationExpression); ok {
		id, named := call.Function.(*Identifier)
		if !named || id.Value != "u8" || call.CheckedBinding != CallIntrinsic || len(call.Arguments) != 1 {
			return 0, false
		}
		e = call.Arguments[0]
	}
	b, ok := e.(*IntegerLiteral)
	if !ok || b.Magnitude() > 255 {
		return 0, false
	}
	return byte(b.Magnitude()), true
}

// PackedByteWord reads eight consecutive byte literals in little-endian order.
// Callers must establish that the array's checked element type is u8.
func (al *ArrayLiteral) PackedByteWord(i int) (uint64, bool) {
	if i < 0 || len(al.Elements)-i < 8 {
		return 0, false
	}
	var word uint64
	for lane, e := range al.Elements[i : i+8] {
		b, ok := LiteralByte(e)
		if !ok {
			return 0, false
		}
		word |= uint64(b) << (8 * lane)
	}
	return word, true
}

func (al *ArrayLiteral) expressionNode()      {}
func (al *ArrayLiteral) TokenLiteral() string { return al.Token.Literal }
func (al *ArrayLiteral) String() string {
	var out bytes.Buffer
	out.WriteRune('[')
	for i, elem := range al.Elements {
		if i > 0 {
			out.WriteString(", ")
		}
		out.WriteString(elem.String())
	}
	out.WriteRune(']')
	return out.String()
}

type Boolean struct {
	BaseNode
	Token token.Token // true | false                   or maybe ;)
	Value bool
}

func (b *Boolean) expressionNode()      {}
func (b *Boolean) TokenLiteral() string { return b.Token.Literal }
func (b *Boolean) String() string       { return b.Token.Literal }

type BlockStatement struct {
	BaseNode
	Token      token.Token // { token
	Statements []Statement
	// Order is the reduction order the block declares once for the
	// `reduce.reduce` calls inside it (docs/spec/55-parallelism.md section
	// 4): "tree", "left", or "bounded" for `order tree { ... }`; "" for an
	// ordinary block.
	Order string
	// DeferredFrom, when positive, is the index of the first statement the
	// parser moved here from a `defer` (docs/spec/10-syntax.md section 4b):
	// Statements[DeferredFrom-1] is the block's original tail and
	// Statements[DeferredFrom:] run after it. The typechecker, which knows
	// the tail's type, binds a valued tail to a temporary before them and
	// resets this to zero.
	DeferredFrom int
	// DeferredAt aligns with the deferred suffix. Each entry is the
	// number of ordinary statements preceding its source registration.
	// The return lowering uses it to unwind just the reached defers.
	DeferredAt []int
}

func (bs *BlockStatement) statementNode()       {}
func (bs *BlockStatement) TokenLiteral() string { return bs.Token.Literal }
func (bs *BlockStatement) String() string {
	var out bytes.Buffer

	for _, s := range bs.Statements {
		out.WriteString(s.String())
	}
	if bs.Order != "" {
		// An order block prints as declared (docs/spec/55-parallelism.md
		// section 4): the order once, then its statements.
		return "order " + bs.Order + " { " + out.String() + " }"
	}

	return out.String()
}

// BlockExpression is a braced statement sequence used in expression position,
// most importantly as a function block body. Every statement is retained; the
// block's value is the trailing expression statement's expression, or unit
// when the block is empty or ends with a non-expression statement.
type BlockExpression struct {
	// ReturnContinuation marks a parser-generated statement sequence that shares its enclosing lexical scope.
	ReturnContinuation bool `json:"-"`
	BaseNode
	Token token.Token // { token
	Block *BlockStatement
}

func (be *BlockExpression) expressionNode()      {}
func (be *BlockExpression) TokenLiteral() string { return be.Token.Literal }
func (be *BlockExpression) String() string {
	if be.Block == nil {
		return "{}"
	}
	if be.Block.Order != "" {
		return be.Block.String()
	}
	return "{ " + be.Block.String() + " }"
}

// Result returns the trailing expression statement's expression, or nil when
// the block's value is unit.
func (be *BlockExpression) Result() Expression {
	if be.Block == nil || len(be.Block.Statements) == 0 {
		return nil
	}
	if exprStmt, ok := be.Block.Statements[len(be.Block.Statements)-1].(*ExpressionStatement); ok && !exprStmt.Discard {
		return exprStmt.Expression
	}
	return nil
}

// FunctionTypeExpression is a function interface type: (T1, T2) -> R.
type FunctionTypeExpression struct {
	BaseNode
	Token      token.Token // ( token
	Parameters []Expression
	Return     Expression
	// Effects is the effect row of the type (`(T) -> R effects { A.B }`,
	// docs/spec/60-effects-allocation.md section 2a): a value of the type
	// performs at most these effects, so a call through it is known to the
	// effect analysis. EffectsDeclared distinguishes `effects { }` (none)
	// from no row (unknown, as before).
	Effects         []*EffectName
	EffectsDeclared bool
}

// exposedFunctionRow reports a callable tail whose effect row could capture
// the enclosing callable's row without parentheses. Array/view prefixes do
// not close their element type; generic brackets and record braces do.
func exposedFunctionRow(expr Expression) bool {
	switch e := expr.(type) {
	case *FunctionTypeExpression:
		return true
	case *IndexExpression:
		return e.TypeForm == IndexArrayType && exposedFunctionRow(e.Left)
	case *InfixExpression:
		return e.Operator == "&" && exposedFunctionRow(e.Right)
	}
	return false
}

func (ft *FunctionTypeExpression) expressionNode()      {}
func (ft *FunctionTypeExpression) TokenLiteral() string { return ft.Token.Literal }
func (ft *FunctionTypeExpression) String() string {
	var out bytes.Buffer
	out.WriteRune('(')
	for i, param := range ft.Parameters {
		if i > 0 {
			out.WriteString(", ")
		}
		out.WriteString(param.String())
	}
	out.WriteString(") -> ")
	if ft.Return != nil {
		if exposedFunctionRow(ft.Return) {
			out.WriteRune('(')
		}
		out.WriteString(ft.Return.String())
		if exposedFunctionRow(ft.Return) {
			out.WriteRune(')')
		}
	} else {
		out.WriteString("()")
	}
	if ft.EffectsDeclared {
		out.WriteString(" effects {")
		for i, e := range ft.Effects {
			if i > 0 {
				out.WriteString(",")
			}
			out.WriteString(" " + e.String())
		}
		out.WriteString(" }")
	}
	return out.String()
}

// FunctionLiteral is a function value written in expression position
// (docs/spec/10-syntax.md section 3c). Arguments always holds the parameter
// names. Parameters and ReturnType are set for the typed shape
// `fn(a: T): R { ... }`; ExpressionBody marks `fn(a: T): R = expr`, whose
// expression is held as the single statement of Body so every consumer
// sees one body shape.
type FunctionLiteral struct {
	BaseNode
	Token          token.Token // fn
	Arguments      []*Identifier
	Parameters     []*FunctionParameter // typed shape only; same order as Arguments
	ReturnType     Expression           // typed shape only; nil when unannotated
	ExpressionBody bool
	Body           *BlockStatement
}

func (fl *FunctionLiteral) expressionNode()      {}
func (fl *FunctionLiteral) TokenLiteral() string { return fl.Token.Literal }
func (fl *FunctionLiteral) String() string {
	var out bytes.Buffer

	out.WriteString(fl.TokenLiteral())
	out.WriteRune('(')
	if len(fl.Parameters) > 0 {
		params := []string{}
		for _, param := range fl.Parameters {
			params = append(params, param.String())
		}
		out.WriteString(strings.Join(params, ", "))
	} else {
		args := []string{}
		for _, arg := range fl.Arguments {
			args = append(args, arg.String())
		}
		out.WriteString(strings.Join(args, ", "))
	}
	out.WriteRune(')')
	if fl.ReturnType != nil {
		out.WriteString(": ")
		out.WriteString(fl.ReturnType.String())
	}
	if fl.ExpressionBody && fl.Body != nil && len(fl.Body.Statements) == 1 {
		if stmt, ok := fl.Body.Statements[0].(*ExpressionStatement); ok && stmt.Expression != nil {
			out.WriteString(" = ")
			out.WriteString(stmt.Expression.String())
			return out.String()
		}
	}
	if fl.Body != nil {
		out.WriteString(fl.Body.String())
	}

	return out.String()
}

// CallBinding identifies the dispatch path selected while checking an invocation.
// The same identifier can be a compiler intrinsic or a value in scope.
type CallBinding uint8

const (
	CallUnresolved CallBinding = iota
	CallIntrinsic
	CallPackageBinding
	CallValue
	CallRefinement
	// CallSelf is the call of the package function whose body holds it: the
	// callee resolved to the signature the checker binds there for
	// recursion. Any other binding in scope that carries the function's
	// name, such as the parameter of a function literal, is a CallValue.
	CallSelf
	// CallLibrary is a call of a member of a compiler-known library, `c`,
	// `arm64` or `simd` (docs/spec/92-ffi.md sections 2 and 3,
	// docs/spec/93-simd.md): `arm64.rev32(x)`, `simd.add_u32x4(a, b)`,
	// `c.Int(n)`, and the forms of `c` that carry a bracket,
	// `c.borrow[T](p, n)` and `c.msg_send[(c.Int) -> c.Ptr](o, s, i)`.
	//
	// The mark promises what the spelling of the callee cannot: where the
	// call stands, the name before the dot is the library's and no binding
	// of the program's, and for `arm64` and `simd` the member is one of the
	// library's catalog. A library's name steps aside for a binding of its
	// spelling (docs/spec/92-ffi.md section 2), so `arm64.rev32(x)` under a
	// local `arm64` is a method of the local's type or a function `rev32`
	// with the local as its first argument (docs/spec/10-syntax.md section
	// 13), and only a scope tells the two apart. The checker has the
	// scope. It sets the mark where it types the call as the library's
	// (typechecker/ffi.go, markLibraryCall), a pass that writes such a call
	// after the checker has run sets it where it writes the call, and a
	// pass that copies a call copies the mark with it. A call without the
	// mark is not a library call, whatever its callee is spelled like.
	CallLibrary
)

// LibraryMember reads call as `library.member(...)`, a call of a member of
// the compiler-known library (CallLibrary), and returns the member. It is
// the one reading of such a call: the callee's spelling alone says nothing,
// because the library's name steps aside for a binding of its spelling, so
// a call the checker (or the pass that wrote it) did not mark is not a
// library call here, and a tree no checker typed holds none.
func (call *InvocationExpression) LibraryMember(library string) (member string, ok bool) {
	if call == nil || call.CheckedBinding != CallLibrary {
		return "", false
	}
	access, isAccess := call.Function.(*IndexExpression)
	if !isAccess || !access.Dot {
		return "", false
	}
	base, isBase := access.Left.(*Identifier)
	name, isName := access.Index.(*Identifier)
	if !isBase || !isName || base.Value != library {
		return "", false
	}
	return name.Value, true
}

type InvocationExpression struct {
	BaseNode
	Token     token.Token // ( token
	Function  Expression  // Identifier || FunctionLiteral
	Arguments []Expression
	// ResolvedMethod is set by the type checker when Function is the dotted
	// form `recv.method` and recv is an ADT declaring the method: the
	// checker's `Type::method` identity. The receiver stays in Function
	// (it is not an argument, so explicit argument indices never shift);
	// the backend lowers the call to the method's C function with the
	// receiver as its first parameter (docs/spec/90-backend.md).
	ResolvedMethod string      `json:",omitempty"`
	CheckedBinding CallBinding `json:"-"`
	// Written is what the compiler meant by a call it wrote before the
	// checker ran: CallIntrinsic for a call of a builtin, in the text a
	// derive, a codec, a protocol's projection or a literal set generates
	// (docs/spec/83-modules.md section 3.4). A call the program writes has
	// none, and neither has a call the compiler writes of a library member
	// or of a helper of its own.
	//
	// The callee of such a call is a builtin's spelling, and a spelling is
	// looked up where it stands: beside `u8: type = u16 where value > 5`
	// the generated `u8(0)` was the refinement's construction. The checker
	// resets CheckedBinding when it checks a call, so the generator cannot
	// say there what it wrote; it says it here, the checker does not ask
	// the program's declarations about such a call, and holds that it
	// bound the call to the builtin (typechecker, checkInvocationExpression).
	// A pass that copies a call copies the mark with it.
	Written CallBinding `json:"-"`
	// FrameBorrow is what the borrow checker found about the arguments
	// (borrowchecker/frame_borrow.go). A backend that turns a tail call
	// into a jump within the caller's frame reads it
	// (docs/spec/85-discipline.md §2).
	FrameBorrow FrameBorrow `json:"-"`
}

// ViewedSpan identifies the source of the checked read-only reborrow view(s).
// view(&owner) constructs a descriptor from owned storage instead.
func ViewedSpan(expr Expression) *Identifier {
	call, ok := expr.(*InvocationExpression)
	if !ok || call.CheckedBinding != CallIntrinsic || len(call.Arguments) != 1 {
		return nil
	}
	fn, ok := call.Function.(*Identifier)
	if !ok || fn.Value != "view" {
		return nil
	}
	source, _ := call.Arguments[0].(*Identifier)
	return source
}

// FrameBorrow says whether an argument of a call carries a view or span of
// storage that belongs to the calling function's own frame: a local, a
// parameter passed by value, or the unnamed array behind a literal. Such an
// argument is valid for as long as the caller's frame is, so the call cannot
// be given that frame. A borrow of the caller's caller (through a view, span
// or region parameter) or of static storage outlives the frame and does not
// count.
type FrameBorrow uint8

const (
	// FrameBorrowUnchecked: the borrow checker has not seen this call. A
	// reader decides from the syntax, conservatively.
	FrameBorrowUnchecked FrameBorrow = iota
	// FrameBorrowNone: no argument borrows the calling frame.
	FrameBorrowNone
	// FrameBorrowLocal: an argument borrows the calling frame, or carries a
	// borrow whose source the checker could not trace.
	FrameBorrowLocal
)

func (ie InvocationExpression) expressionNode()      {}
func (ie InvocationExpression) TokenLiteral() string { return ie.Token.Literal }
func (ie InvocationExpression) String() string {
	var out bytes.Buffer

	args := []string{}
	for _, arg := range ie.Arguments {
		args = append(args, arg.String())
	}

	out.WriteString(ie.Function.String())
	out.WriteRune('(')
	out.WriteString(strings.Join(args, ", "))
	out.WriteRune(')')

	return out.String()

}

// ReturnFieldContext records the source of a record field's expected type when
// return lowering has to evaluate that field before the record constructor.
type ReturnFieldContext struct {
	Name        string
	Constructor *Identifier
	Annotation  Expression
	Binding     *Identifier
	// Parameter is one-based for a named call, zero for assignment.
	Parameter int
}

// Variable declaration: a: type = value or a: type
type VariableDeclaration struct {
	// ReturnPlace marks a compiler-created operand binding for a store or
	// index receiver. Checking keeps an owned place in its original storage
	// while a view or span binding snapshots the descriptor.
	ReturnPlace bool                `json:"-"`
	ReturnField *ReturnFieldContext `json:"-"`

	BaseNode
	Token token.Token
	Name  *Identifier
	Type  Expression // optional type annotation
	Value Expression // optional initial value
	// Exported marks a `pub` declaration (docs/spec/83-modules.md section
	// 6); visibility is never inferred from spelling. Opaque marks
	// `pub(opaque)`: the name is exported, the definition is not.
	Exported bool
	Opaque   bool
	// NativeAddressed marks a mutable top-level scalar some natively
	// lowered body addresses through its symbol (docs/spec/94-assembler.md
	// §9): the C emitter gives it external linkage under the assembler
	// label the native code names. Set by the native backend.
	NativeAddressed bool
	// LiteralStorage is hygienically generated backing for a text literal.
	// Source programs can only obtain a read-only view of this array.
	LiteralStorage bool
	// Section is the declared linker section of a static
	// (ring: [8]u64 (section: "shared")); empty for the default
	// (docs/spec/65-machine-memory.md). Fixed addresses stay with the
	// linker script; only the section is language surface.
	Section string
	// Measured marks a measured constant (docs/spec/60-effects-allocation.md
	// section 10b): `TILE: u32 (measured: 16, 1024) = 128` is a constant
	// whose value is supplied at load time within the stated range and
	// pinned to its initializer otherwise; nil for an ordinary binding.
	Measured *MeasuredClause
	// Threadgroup marks a kernel-local fixed array declared as threadgroup
	// memory, `tile: [64]f32 (threadgroup)` (docs/spec/56-kernels.md
	// section 2a): one array per position, shared by the group's lanes.
	Threadgroup bool
}

// MeasuredClause is the range of a measured constant, inclusive at both
// ends, as the declaration spells it.
type MeasuredClause struct {
	Lo, Hi int64
}

func (vd *VariableDeclaration) statementNode()       {}
func (vd *VariableDeclaration) TokenLiteral() string { return vd.Token.Literal }
func (vd *VariableDeclaration) String() string {
	var out bytes.Buffer
	out.WriteString(vd.Name.String())
	if vd.Type != nil {
		out.WriteString(": ")
		out.WriteString(vd.Type.String())
	}
	if vd.Section != "" {
		out.WriteString(fmt.Sprintf(" (section: %q)", vd.Section))
	}
	if vd.Measured != nil {
		out.WriteString(fmt.Sprintf(" (measured: %d, %d)", vd.Measured.Lo, vd.Measured.Hi))
	}
	if vd.Threadgroup {
		out.WriteString(" (threadgroup)")
	}
	if vd.Value != nil {
		out.WriteString(" = ")
		out.WriteString(vd.Value.String())
	}
	return out.String()
}

// Assignment statement: a = b
type AssignmentStatement struct {
	BaseNode
	Token token.Token
	Name  *Identifier
	Value Expression
}

func (as *AssignmentStatement) statementNode()       {}
func (as *AssignmentStatement) TokenLiteral() string { return as.Token.Literal }
func (as *AssignmentStatement) String() string {
	var out bytes.Buffer
	out.WriteString(as.Name.String())
	out.WriteString(" = ")
	out.WriteString(as.Value.String())
	return out.String()
}

// Pattern matching expression
type MatchExpression struct {
	// Try is set on the match the lowering of a `try` wrote
	// (compiler/try.go), and says which variants it wrote it with.
	Try TryMatch `json:"-"`
	BaseNode
	Token     token.Token // '?' token
	Scrutinee Expression
	Arms      []*MatchArm
}

// TryMatch is what the lowering of a `try` read from the spelling of the
// function's result (docs/spec/10-syntax.md section 2d) and wrote into the
// match that stands for the `try`: `Result[…]` is the pair Ok and Err,
// `Option[…]` the pair Some and None. The arms of such a match are the
// lowering's text and not the program's, so the type checker judges the
// function's result and the operand against the pair before it reads the
// arms (typechecker/propagation.go), and what it refuses it refuses at
// the `try`, in terms of the program's types. The zero value marks a
// match the program wrote.
type TryMatch struct {
	// Ok is the variant whose payload the `try` binds, Err the variant it
	// leaves the function with: empty on a match the program wrote.
	Ok, Err string
	// ErrPayload is true when Err carries the error (`Result`) and false
	// when it carries nothing (`Option`).
	ErrPayload bool
	// Rewrap is true for a `try e` that is its block's value: the Ok arm
	// wraps the payload again, where the other forms hold the rest of the
	// block.
	Rewrap bool
}

// Lowered reports whether the match stands for a `try`.
func (t TryMatch) Lowered() bool { return t.Ok != "" }

// TryExpression is the propagation form `try e` (docs/spec/10-syntax.md
// section 2d): in a block whose value is the enclosing function's Result
// or Option, `x: T = try e` binds the Ok/Some payload and re-raises the
// Err/None. The compiler lowers it to the match the library writes by
// hand before checking (compiler/try.go); no later phase sees the node.
type TryExpression struct {
	BaseNode
	Token   token.Token // 'try'
	Operand Expression
}

func (te *TryExpression) expressionNode()      {}
func (te *TryExpression) TokenLiteral() string { return te.Token.Literal }
func (te *TryExpression) String() string {
	if te.Operand == nil {
		return "try"
	}
	return "try " + te.Operand.String()
}

// QuantifierExpression is a bounded quantifier (docs/spec/10-syntax.md
// section 3e): `forall (x: T) { body }` and `exists (x: T) { body }` are
// Bool expressions whose binders range over finite types — Bool, the 8-
// and 16-bit integers, payload-free sum types. Universal reads the
// conjunction of the body over the domain, otherwise the disjunction.
// `forall` and `exists` are contextual: an identifier followed by `(`,
// an identifier, and `:` is the quantifier, anything else a name.
type QuantifierExpression struct {
	BaseNode
	Token     token.Token // 'forall' or 'exists'
	Universal bool
	Binders   []*FunctionParameter
	Body      *BlockExpression
}

func (qe *QuantifierExpression) expressionNode()      {}
func (qe *QuantifierExpression) TokenLiteral() string { return qe.Token.Literal }
func (qe *QuantifierExpression) String() string {
	var out strings.Builder
	if qe.Universal {
		out.WriteString("forall (")
	} else {
		out.WriteString("exists (")
	}
	for i, binder := range qe.Binders {
		if i > 0 {
			out.WriteString(", ")
		}
		out.WriteString(binder.Name.String())
		out.WriteString(": ")
		if binder.Type != nil {
			out.WriteString(binder.Type.String())
		}
	}
	out.WriteString(") ")
	if qe.Body != nil {
		out.WriteString(qe.Body.String())
	}
	return out.String()
}

// FieldAccessorExpression is Elm-style .field sugar. It is a contextual,
// structurally polymorphic function: .name(value) is value.name.
type FieldAccessorExpression struct {
	BaseNode
	Token token.Token
	Field *Identifier
	// ResolvedRecord is filled by contextual type checking when the
	// accessor is used as a first-class (Record) -> Field function. It is
	// deliberately absent for direct .field(value) sugar.
	ResolvedRecord string
}

func (fa *FieldAccessorExpression) expressionNode()      {}
func (fa *FieldAccessorExpression) TokenLiteral() string { return fa.Token.Literal }
func (fa *FieldAccessorExpression) String() string       { return "." + fa.Field.String() }

// Variant expression: .Ok or Status::Ok
type VariantExpression struct {
	BaseNode
	Token    token.Token
	TypeName *Identifier // optional, for Status::Ok
	Variant  *Identifier // .Ok or Ok
	Payload  Expression  // optional, for .Some(value)
}

func (ve *VariantExpression) expressionNode()      {}
func (ve *VariantExpression) TokenLiteral() string { return ve.Token.Literal }
func (ve *VariantExpression) String() string {
	var out bytes.Buffer
	if ve.TypeName != nil {
		out.WriteString(ve.TypeName.String())
		out.WriteString("::")
	}
	out.WriteString(".")
	out.WriteString(ve.Variant.String())
	if ve.Payload != nil {
		out.WriteRune('(')
		out.WriteString(ve.Payload.String())
		out.WriteRune(')')
	}
	return out.String()
}

// BoolBranches recognizes a Bool condition match: two arms whose
// patterns are the true/false literals (a trailing wildcard covers the
// remaining case). Returns the branch bodies.
func (match *MatchExpression) BoolBranches() (trueBody, falseBody Expression, ok bool) {
	if match == nil || match.Scrutinee == nil || len(match.Arms) != 2 {
		return nil, nil, false
	}
	for i, arm := range match.Arms {
		if arm == nil {
			return nil, nil, false
		}
		switch pattern := arm.Pattern.(type) {
		case *LiteralPattern:
			boolLit, isBool := pattern.Value.(*Boolean)
			if !isBool {
				return nil, nil, false
			}
			if boolLit.Value {
				trueBody = arm.Body
			} else {
				falseBody = arm.Body
			}
		case *WildcardPattern:
			if i != 1 {
				return nil, nil, false
			}
			if trueBody == nil {
				trueBody = arm.Body
			} else {
				falseBody = arm.Body
			}
		case *BindingPattern:
			if i != 1 || pattern.Name == nil || pattern.Name.Value != "_" {
				return nil, nil, false
			}
			if trueBody == nil {
				trueBody = arm.Body
			} else {
				falseBody = arm.Body
			}
		default:
			return nil, nil, false
		}
	}
	if trueBody == nil || falseBody == nil {
		return nil, nil, false
	}
	return trueBody, falseBody, true
}

// BindsPayload reports whether an arm introduces a payload with this name.
func (match *MatchExpression) BindsPayload(name string) bool {
	for _, arm := range match.Arms {
		if variant, ok := arm.Pattern.(*VariantPattern); ok {
			if payload, ok := variant.Payload.(*BindingPattern); ok && payload.Name != nil && payload.Name.Value == name {
				return true
			}
		}
	}
	return false
}

func (me *MatchExpression) expressionNode()      {}
func (me *MatchExpression) TokenLiteral() string { return me.Token.Literal }
func (me *MatchExpression) String() string {
	var out bytes.Buffer

	out.WriteString(me.Scrutinee.String())
	out.WriteString(" ? ")
	for i, arm := range me.Arms {
		if i > 0 {
			out.WriteString(" | ")
		}
		out.WriteString(arm.String())
	}

	return out.String()
}

// Pattern matching arm
type MatchArm struct {
	Token   token.Token // '|' or first token
	Pattern Pattern
	Body    Expression
}

func (ma *MatchArm) String() string {
	var out bytes.Buffer
	out.WriteString(ma.Pattern.String())
	out.WriteString(" -> ")
	out.WriteString(ma.Body.String())
	return out.String()
}

// Pattern interface
type Pattern interface {
	Node
	patternNode()
}

// Wildcard pattern
type WildcardPattern struct {
	BaseNode
	Token token.Token // '_'
}

func (wp *WildcardPattern) patternNode()         {}
func (wp *WildcardPattern) TokenLiteral() string { return wp.Token.Literal }
func (wp *WildcardPattern) String() string       { return "_" }

// Binding pattern
type BindingPattern struct {
	BaseNode
	Token token.Token
	Name  *Identifier
	// Ascribed is the type the binding was declared with, when the
	// pattern was synthesized from a declaration (`x: T = try e`,
	// compiler/try.go): the checker compares it with the payload's type.
	// Nil for a pattern the parser produced.
	Ascribed Expression
}

func (bp *BindingPattern) patternNode()         {}
func (bp *BindingPattern) TokenLiteral() string { return bp.Token.Literal }
func (bp *BindingPattern) String() string       { return bp.Name.String() }

// Literal pattern
type LiteralPattern struct {
	BaseNode
	Token token.Token
	Value Expression // IntegerLiteral, StringLiteral, etc.
}

func (lp *LiteralPattern) patternNode()         {}
func (lp *LiteralPattern) TokenLiteral() string { return lp.Token.Literal }
func (lp *LiteralPattern) String() string       { return lp.Value.String() }

// Variant pattern
type VariantPattern struct {
	BaseNode
	Token    token.Token
	TypeName *Identifier // optional type name for Type.Variant patterns
	Variant  *Identifier // .Ok, .Some, etc.
	Payload  Pattern     // optional, for .Some(x)
}

func (vp *VariantPattern) patternNode()         {}
func (vp *VariantPattern) TokenLiteral() string { return vp.Token.Literal }
func (vp *VariantPattern) String() string {
	var out bytes.Buffer
	if vp.TypeName != nil {
		// Type.Variant form
		out.WriteString(vp.TypeName.String())
		out.WriteString(".")
		out.WriteString(vp.Variant.String())
	} else {
		// .Variant or bare variant form
		out.WriteString(".")
		out.WriteString(vp.Variant.String())
	}
	if vp.Payload != nil {
		out.WriteRune('(')
		out.WriteString(vp.Payload.String())
		out.WriteRune(')')
	}
	return out.String()
}

// Interface type definition
// Example: Reader: interface = fn (self) read(...) -> ...
type InterfaceType struct {
	BaseNode
	Token      token.Token // 'interface' token
	EndToken   token.Token // Last token of the interface definition
	Name       *Identifier
	TypeParams []*TypeParameter   // Optional type parameters: [T, Tag]
	Methods    []*InterfaceMethod // Method signatures
	// Exported marks a `pub` declaration (docs/spec/83-modules.md section
	// 6); visibility is never inferred from spelling. Opaque marks
	// `pub(opaque)`: the name is exported, the definition is not.
	Exported bool
	Opaque   bool
}

// InterfaceMethod represents a method signature in an interface
type InterfaceMethod struct {
	BaseNode
	Token        token.Token
	Name         *Identifier
	ReceiverType Expression // Optional receiver type: (self: *T) or (self)
	Parameters   []*FunctionParameter
	ReturnType   Expression
}

func (im *InterfaceMethod) statementNode()       {}
func (im *InterfaceMethod) TokenLiteral() string { return im.Token.Literal }
func (im *InterfaceMethod) String() string {
	var out bytes.Buffer
	out.WriteString("fn (self")
	if im.ReceiverType != nil {
		out.WriteString(": ")
		out.WriteString(im.ReceiverType.String())
	}
	out.WriteString(") ")
	out.WriteString(im.Name.String())
	out.WriteString("(")
	for i, param := range im.Parameters {
		if i > 0 {
			out.WriteString(", ")
		}
		out.WriteString(param.String())
	}
	out.WriteString(") -> ")
	out.WriteString(im.ReturnType.String())
	return out.String()
}

func (it *InterfaceType) statementNode()       {}
func (it *InterfaceType) TokenLiteral() string { return it.Token.Literal }
func (it *InterfaceType) String() string {
	var out bytes.Buffer
	if it.Exported {
		out.WriteString("pub ")
	}
	out.WriteString(it.Name.String())
	if len(it.TypeParams) > 0 {
		out.WriteString("[")
		for i, tp := range it.TypeParams {
			if i > 0 {
				out.WriteString(", ")
			}
			out.WriteString(tp.String())
		}
		out.WriteString("]")
	}
	out.WriteString(": interface =")
	if len(it.Methods) > 0 {
		for i, method := range it.Methods {
			if i > 0 {
				out.WriteString("\n  ")
			} else {
				out.WriteString(" ")
			}
			out.WriteString(method.String())
		}
	}
	return out.String()
}

// ADT type definition
type ADTType struct {
	BaseNode
	Token      token.Token // 'type' token
	EndToken   token.Token // Last token of the ADT definition (for end position)
	Name       *Identifier
	TypeParams []*TypeParameter // Optional type parameters: [T: Ordered]
	Variants   []*ADTVariant
	// Refinement is the predicate of `Name: type = Base where <expr>`
	// (docs/spec/20-types.md section 12): a Bool expression over `value`,
	// the candidate of the base type. The single variant's Payload is the
	// base. Nil for every other declaration.
	Refinement Expression
	// Exported marks a `pub` declaration (docs/spec/83-modules.md section
	// 6); visibility is never inferred from spelling. Opaque marks
	// `pub(opaque)`: the name is exported, the definition is not.
	Exported bool
	Opaque   bool
	// TagValues, when set, fixes each variant's tag value in the C
	// representation (one per variant, in order) instead of the
	// declaration index — a representation choice the protocol projection
	// makes for shift-DFA state types (tags are the offsets 6*i). Matching
	// compares tags by name, so nothing else observes the values.
	TagValues []int `json:",omitempty"`
	// ZeroInit makes every constructor zero the whole value before storing
	// the tag and payload, so a read of any payload member finds
	// initialized bytes. The protocol projection sets it on the step type
	// of a mixed-symbol machine, whose lowered step reads each classed
	// payload member and selects on the tag (90-backend.md section 14).
	ZeroInit bool `json:",omitempty"`
}

func (adt *ADTType) statementNode()       {}
func (adt *ADTType) TokenLiteral() string { return adt.Token.Literal }
func (adt *ADTType) String() string {
	var out bytes.Buffer
	out.WriteString(adt.Name.String())
	out.WriteString(": type")
	for i, v := range adt.Variants {
		if i == 0 {
			out.WriteString(" = ")
		} else {
			out.WriteString(" | ")
		}
		out.WriteString(v.String())
	}
	return out.String()
}

// ADT variant
type ADTVariant struct {
	Token   token.Token
	Name    *Identifier
	Payload Expression // optional payload type, e.g. Some: T
	Literal Expression // optional literal tag/default, e.g. Ok: 200
	Result  Expression // optional indexed result type, e.g. Expr[i64]
	// Excluded says that no value of this declaration is this variant. It
	// is set on the declaration of an instance of an indexed sum type
	// (docs/spec/30-adts-patterns.md section 9), for a variant whose
	// result does not unify with the instance: Flag in Expr_i64, with
	// `Flag: Bool => Expr[Bool]`. The type checker decides it
	// (typechecker.VariantExcluded) and every stage behind it reads it
	// here. The variant stays in the list with its tag and its payload,
	// so the layout and the other tags are those of every instance
	// (docs/spec/90-backend.md section 5c). It is false on a declaration
	// the program wrote, on an instance of a sum type that is not
	// indexed, and wherever the checker has not decided: a reader that
	// does not know the field sees what it saw.
	Excluded bool `json:",omitempty"`
}

func (v *ADTVariant) String() string {
	var out bytes.Buffer
	out.WriteString(v.Name.String())
	if v.Payload != nil {
		out.WriteRune('(')
		out.WriteString(v.Payload.String())
		out.WriteRune(')')
	}
	if v.Literal != nil {
		out.WriteString(": ")
		out.WriteString(v.Literal.String())
	}
	if v.Result != nil {
		out.WriteString(" => ")
		out.WriteString(v.Result.String())
	}
	return out.String()
}

// Package declaration. TypeParams make the package generic
// (`package ring[T, N: u32]`, docs/spec/83-modules.md section 6.7); each
// import instantiates it with arguments.
type PackageStatement struct {
	BaseNode
	Token      token.Token // 'package' token
	Name       *Identifier
	TypeParams []*TypeParameter
}

func (ps *PackageStatement) statementNode()       {}
func (ps *PackageStatement) TokenLiteral() string { return ps.Token.Literal }
func (ps *PackageStatement) String() string {
	return "package " + ps.Name.String()
}

// ModuleDeclaration is a nested module (docs/spec/83-modules.md section
// 3.5): `module name { declarations }` inside a package file declares the
// package `<enclosing path>/name` with its own `pub` boundary. The loader
// extracts the body into that package and binds `name` in the enclosing
// package as an implicit import.
type ModuleDeclaration struct {
	BaseNode
	Token token.Token // the contextual 'module' identifier
	Name  *Identifier
	Body  *BlockStatement
}

func (md *ModuleDeclaration) statementNode()       {}
func (md *ModuleDeclaration) TokenLiteral() string { return md.Token.Literal }
func (md *ModuleDeclaration) String() string {
	var out bytes.Buffer
	out.WriteString("module ")
	if md.Name != nil {
		out.WriteString(md.Name.String())
	}
	out.WriteString(" ")
	if md.Body != nil {
		out.WriteString(md.Body.String())
	}
	return out.String()
}

// ImportStatement is a package import (docs/spec/83-modules.md section 3).
// The statement form `import("example.com/net")` binds the path's last
// segment; the binding forms `net := import("example.com/net")` and
// `n: Sig = import("example.com/net")` name the binding explicitly, the
// latter sealing the import to the signature Sig.
type ImportStatement struct {
	BaseNode
	Token token.Token // 'import' token
	// Path is the import path; its Value is the full path text ("a/b").
	Path *Identifier
	// Alias is the explicit binding name of a binding-form import; nil
	// means the last path segment.
	Alias *Identifier
	// Signature is the sealing type of `alias: Sig = import(path)`; nil
	// for an unsealed import.
	Signature Expression
	// Arguments instantiate a generic package: import("...")[u8, 8].
	Arguments []Expression
	// Names are the unqualified bindings of a selective import
	// `{ f, g } := import(path)`; Alias is nil for those.
	Names []*Identifier
	// Open marks `open import(path)`: every exported member of the package
	// is bound unqualified (docs/spec/83-modules.md section 3.2).
	Open bool
	// Implicit marks an import the loader synthesized for a nested module
	// (section 3.5); it is never reported unused.
	Implicit bool
}

func (is *ImportStatement) statementNode()       {}
func (is *ImportStatement) TokenLiteral() string { return is.Token.Literal }
func (is *ImportStatement) String() string {
	var out bytes.Buffer
	if is.Open {
		out.WriteString("open ")
	}
	if is.Alias != nil {
		out.WriteString(is.Alias.String())
		if is.Signature != nil {
			out.WriteString(": ")
			out.WriteString(is.Signature.String())
			out.WriteString(" = ")
		} else {
			out.WriteString(" := ")
		}
	}
	out.WriteString("import(\"")
	if is.Path != nil {
		out.WriteString(is.Path.Value)
	}
	out.WriteString("\")")
	return out.String()
}

// ImportExpression is `import(path)` in expression position. It is legal
// only as the whole initializer of a top-level binding, where the parser
// folds it into an ImportStatement; anywhere else the loader rejects it.
type ImportExpression struct {
	BaseNode
	Token     token.Token // 'import' token
	Path      *Identifier
	Arguments []Expression
}

func (ie *ImportExpression) expressionNode()      {}
func (ie *ImportExpression) TokenLiteral() string { return ie.Token.Literal }
func (ie *ImportExpression) String() string {
	if ie.Path == nil {
		return "import()"
	}
	return "import(\"" + ie.Path.Value + "\")"
}

// TypeParameter represents a type parameter with optional constraint
// Examples: T, T: Reader, T: Reader & Writer
type TypeParameter struct {
	BaseNode
	Token      token.Token // IDENT token for the type parameter name
	Name       *Identifier // Type parameter name (e.g., "T", "U")
	Constraint Expression  // Optional constraint expression (interface or intersection)
}

func (tp *TypeParameter) statementNode()       {}
func (tp *TypeParameter) TokenLiteral() string { return tp.Token.Literal }
func (tp *TypeParameter) String() string {
	if tp.Constraint != nil {
		return fmt.Sprintf("%s: %s", tp.Name.Value, tp.Constraint.String())
	}
	return tp.Name.Value
}

// Function declaration (top-level)
// LawClause is one declared operator law: its name and, for `identity(e)`,
// the identity element (docs/spec/10-syntax.md section 14a).
type LawClause struct {
	Name     string
	Argument Expression // nil for a bare law name
}

// String prints the clause as declared: `identity(zero())`, `associative`.
func (l *LawClause) String() string {
	if l.Argument == nil {
		return l.Name
	}
	return l.Name + "(" + l.Argument.String() + ")"
}

// ProtocolProofOrigin identifies a theorem emitted by the protocol generator.
// An invariant obligation carries its owner, a guard pair its two lines.
type ProtocolProofOrigin struct {
	Invariant string
	Protocol  string
	Step      string
	State     string
	First     int
	Second    int
}

type FunctionStatement struct {
	BaseNode
	Token      token.Token        // 'fn' token
	EndToken   token.Token        // Last token of the function (for end position)
	TypeParams []*TypeParameter   // Optional type parameters: [T: Reader, U: Writer]
	Receiver   *FunctionParameter // optional receiver for methods: fn (recv: Type) method(...)
	Name       *Identifier
	Parameters []*FunctionParameter
	ReturnType Expression // type expression
	Body       Expression
	// Theorem marks `name: theorem (params) { Bool }`
	// (docs/spec/125-verification.md): a Bool-valued function whose
	// parameters are universally quantified. It is checked and compiled as
	// an ordinary function; `oak prove` discharges it.
	Theorem bool
	// Invariant marks an explicit protocol invariant declaration
	// `name: invariant (params) { Bool }` (docs/spec/125-verification.md
	// section 2a). It is a theorem (Theorem is true) whose claim is about
	// the protocol's reachable states; the protocol machinery generates its
	// induction obligations. A plain `theorem` is always universal, whatever
	// its parameters are named or how they are ordered.
	Invariant     bool
	ProtocolProof *ProtocolProofOrigin // nil for source declarations
	// ExternSymbol, when non-empty, marks an extern C binding
	// (docs/spec/92-ffi.md section 2.3): the definition was
	// `c.extern("symbol")`, the function has no Oak body, and calls
	// lower to the foreign symbol.
	ExternSymbol string
	// AsmBacked marks a definition-less declaration whose body an asm
	// translation unit provides (docs/spec/94-assembler.md): the Oak side
	// is the typed interface, the unit the instruction sequence. Set by the
	// compilation when a unit's matching signature is found; a body-less
	// declaration with no unit is a compile error.
	AsmBacked bool
	// AsmArch is the lane of the unit backing an AsmBacked declaration
	// ("arm64" or "rv64", docs/spec/94-assembler.md §9): the C backend
	// emits the Oak fallback body under the lane's negated condition.
	AsmArch string
	// NativeBacked marks a body the native backend lowered (nativegen,
	// docs/spec/94-assembler.md §9): the C backend emits the Oak body only
	// for the portable realization, as for an asm unit with a fallback.
	NativeBacked bool
	// Exported marks a `pub` declaration (docs/spec/83-modules.md section
	// 6); visibility is never inferred from spelling. Opaque marks
	// `pub(opaque)`: the name is exported, the definition is not.
	Exported bool
	Opaque   bool
	// Kernel marks a `name: (gid: u32, ...): () (kernel) = ...` declaration
	// (docs/spec/56-kernels.md): a function in the kernel subset that the
	// Metal emitter compiles to a compute kernel and the C backend to an
	// ordinary function whose first parameter is the grid position.
	Kernel bool
	// Operator is the symbol an `operator(SYM)` marker binds to this
	// function for a left operand of its first parameter's type
	// (docs/spec/10-syntax.md section 14); empty for ordinary functions.
	Operator string
	// ExportSymbol is the C symbol an `export("symbol")` marker gives this
	// function at the C ABI boundary (docs/spec/92-ffi.md section 2.9): a
	// pub function of any package becomes callable from C under that
	// program-unique name. Empty for functions without the marker; the root
	// package's pub functions are exported implicitly as `oak_<name>`.
	ExportSymbol string
	// Effect clauses (docs/spec/60-effects-allocation.md section 2):
	// `effects { Memory.Allocate, ... }` declares the effects this function
	// itself performs (EffectsDeclared distinguishes an empty clause, an
	// assertion of purity for an extern, from no clause); `forbids { ... }`
	// rejects the program when any of these effects is reachable from the
	// function through the call graph.
	Effects         []*EffectName
	EffectsDeclared bool
	Forbids         []*EffectName
	// Laws are the algebraic properties an operator definition declares on
	// the author's authority (`laws { associative, commutative,
	// identity(zero()), idempotent }`, docs/spec/10-syntax.md section
	// 14a): the permission a backend has to regroup or reorder applications
	// of the operator, and a statement the REPL's :lean can put to Lean and
	// `oak prove` can decide. Empty for ordinary functions.
	Laws []*LawClause
	// Dispatch names the function's processor-feature realizations
	// (`dispatch { sve: f_sve, rvv: f_rvv }`, docs/spec/93-simd.md
	// section 6): each slot is a feature of the closed catalog and a
	// function of the identical signature the program selects, once at
	// startup, when the processor has the feature. The body remains the
	// meaning; a slot is the author's claim of observational equality,
	// checked differentially, never assumed. Empty for ordinary functions.
	Dispatch []*DispatchSlot
	// Lowering, when set, is the compiler-known lowering of a projected
	// protocol step function (docs/spec/112-protocols.md section 2a,
	// 90-backend.md section 14): the C backend emits a transition table
	// or shift-DFA body in place of the Oak body, which remains the
	// function's meaning for the interpreter and the Lean extraction.
	// Set by the protocol projection only; never by the parser.
	Lowering *ProtocolLowering `json:",omitempty"`
}

// ProtocolLowering is the resolved transition table of a protocol without
// a data record, attached to its projected `legal`, `next`, and `run`
// functions. Symbols are the step tags, or the 256 values of the single
// step's u8 payload when ByteSymbol is set (guards over the payload are
// evaluated at compile time for every value). Table holds (States+1) rows
// of Symbols entries: the next state's index, or States (the sink, also
// the illegal sentinel); the sink row maps every symbol to the sink. A
// mixed-symbol machine (steps with read payloads beside steps without, or
// a u16 payload) sets Bases: step i owns the symbols from Bases[i], one
// when Classes[i] is nil, else one per class of its payload values, with
// Classes[i][value] the class and ClassVariant[i] the variant carrying the
// payload; the runtime symbol is Bases[tag] + Classes[tag][payload]. Shift
// selects the shift-DFA form, admitted when States+1 <= 10, under which the
// state ADT's tags are the offsets 6*i (ADTType.TagValues) and a step is
// (rows[symbol] >> state) & 63. Oak.Protocol proves both forms compute the
// declaration's first-match semantics.
type ProtocolLowering struct {
	Protocol   string
	Kind       string // "legal", "next", or "run"
	States     int
	Symbols    int
	ByteSymbol bool
	StepName   string // the variant carrying the byte payload, ByteSymbol only
	Table      []int
	Shift      bool
	// Mixed symbols, nil otherwise.
	Bases        []int
	Classes      [][]int
	ClassVariant []string
}

// EffectName is one `Namespace.Name` in an effect clause.
type EffectName struct {
	BaseNode
	Token     token.Token
	Namespace string
	Name      string
}

func (e *EffectName) TokenLiteral() string { return e.Token.Literal }
func (e *EffectName) String() string       { return e.Namespace + "." + e.Name }

// BindingName identifies a top-level function or receiver method in the
// checked call graph. The loader has already qualified imported names.
func (fn *FunctionStatement) BindingName() string {
	if fn == nil || fn.Name == nil {
		return ""
	}
	if fn.Receiver == nil {
		return fn.Name.Value
	}
	if fn.Receiver.Type == nil {
		return ""
	}
	return fn.Receiver.Type.String() + "::" + fn.Name.Value
}

func (fs *FunctionStatement) statementNode()       {}
func (fs *FunctionStatement) TokenLiteral() string { return fs.Token.Literal }
func (fs *FunctionStatement) String() string {
	var out bytes.Buffer
	if fs.Operator != "" {
		out.WriteString("operator(" + fs.Operator + ") ")
	}
	if fs.ExportSymbol != "" {
		out.WriteString(fmt.Sprintf("export(%q) ", fs.ExportSymbol))
	}
	if fs.Exported {
		if fs.Opaque {
			out.WriteString("pub(opaque) ")
		} else {
			out.WriteString("pub ")
		}
	}
	if !fs.Theorem && !fs.Kernel {
		out.WriteString("fn ")
		if len(fs.TypeParams) > 0 {
			out.WriteRune('[')
			for i, param := range fs.TypeParams {
				if i > 0 {
					out.WriteString(", ")
				}
				out.WriteString(param.String())
			}
			out.WriteString("] ")
		}
	}
	if fs.Receiver != nil {
		out.WriteRune('(')
		out.WriteString(fs.Receiver.String())
		out.WriteRune(')')
		out.WriteRune(' ')
	}
	out.WriteString(fs.Name.String())
	if fs.Kernel || fs.Theorem {
		if len(fs.TypeParams) > 0 {
			out.WriteRune('[')
			for i, param := range fs.TypeParams {
				if i > 0 {
					out.WriteString(", ")
				}
				out.WriteString(param.String())
			}
			out.WriteRune(']')
		}
		out.WriteString(": ")
		if fs.Theorem {
			if fs.Invariant {
				out.WriteString("invariant ")
			} else {
				out.WriteString("theorem ")
			}
		}
	}
	out.WriteRune('(')
	for i, param := range fs.Parameters {
		if i > 0 {
			out.WriteString(", ")
		}
		out.WriteString(param.String())
	}
	out.WriteRune(')')
	if fs.ReturnType != nil && !fs.Theorem {
		if fs.Kernel {
			out.WriteString(": ")
		} else {
			out.WriteString(" -> ")
		}
		if exposedFunctionRow(fs.ReturnType) {
			out.WriteRune('(')
		}
		out.WriteString(fs.ReturnType.String())
		if exposedFunctionRow(fs.ReturnType) {
			out.WriteRune(')')
		}
	}
	if fs.Kernel {
		out.WriteString(" (kernel)")
	}
	writeEffects := func(keyword string, names []*EffectName) {
		out.WriteString(" " + keyword + " {")
		for i, e := range names {
			if i > 0 {
				out.WriteString(",")
			}
			out.WriteString(" " + e.String())
		}
		out.WriteString(" }")
	}
	if fs.EffectsDeclared {
		writeEffects("effects", fs.Effects)
	}
	if fs.Forbids != nil {
		writeEffects("forbids", fs.Forbids)
	}
	if len(fs.Laws) > 0 {
		names := make([]string, 0, len(fs.Laws))
		for _, law := range fs.Laws {
			names = append(names, law.String())
		}
		out.WriteString(" laws { ")
		out.WriteString(strings.Join(names, ", "))
		out.WriteString(" }")
	}
	if len(fs.Dispatch) > 0 {
		slots := make([]string, 0, len(fs.Dispatch))
		for _, slot := range fs.Dispatch {
			slots = append(slots, slot.Feature+": "+slot.Realization)
		}
		out.WriteString(" dispatch { ")
		out.WriteString(strings.Join(slots, ", "))
		out.WriteString(" }")
	}
	// A body-less declaration (a dispatching function realized by its
	// slots, or one paired with an assembly unit, docs/spec/94-assembler.md
	// §7) prints its signature alone.
	if fs.Body != nil {
		if fs.Kernel || fs.Theorem {
			out.WriteString(" =")
		}
		out.WriteRune(' ')
		out.WriteString(fs.Body.String())
	}
	return out.String()
}

// DispatchSlot is one `feature: realization` pair of a dispatch clause.
type DispatchSlot struct {
	Token       token.Token
	Feature     string
	Realization string
}

// Function parameter
type FunctionParameter struct {
	Token token.Token
	Name  *Identifier
	Type  Expression // type expression (the element type when Variadic)
	// Variadic marks a Go-style trailing parameter (rest: ...T); legal only
	// in last position. The body sees it as []T.
	Variadic bool
}

func (fp *FunctionParameter) String() string {
	if fp.Variadic {
		return fp.Name.String() + ": ..." + fp.Type.String()
	}
	return fp.Name.String() + ": " + fp.Type.String()
}

// While loop
// IfStatement is the INTERNAL branch statement: Oak has no if/else
// keywords — the surface form is the `?` condition sugar over Bool
// (docs/spec/10-syntax.md §3a), and lowering converts statement-position
// Bool matches into this node so side-effecting branches emit as C
// if/else.
type IfStatement struct {
	BaseNode
	Token       token.Token // 'if' token
	Condition   Expression
	Consequence *BlockStatement
	// Alternative is nil, an *IfStatement (else if ...), or a
	// *BlockStatement (final else).
	Alternative Statement
}

func (is *IfStatement) statementNode()       {}
func (is *IfStatement) TokenLiteral() string { return is.Token.Literal }
func (is *IfStatement) String() string {
	var out bytes.Buffer
	out.WriteString("if ")
	out.WriteString(is.Condition.String())
	out.WriteString(" { ")
	if is.Consequence != nil {
		out.WriteString(is.Consequence.String())
	}
	out.WriteString(" }")
	if is.Alternative != nil {
		out.WriteString(" else ")
		out.WriteString(is.Alternative.String())
	}
	return out.String()
}

// BreakStatement leaves the innermost enclosing while loop
// (docs/spec/85-discipline.md section 3): `break` is legal only inside a
// loop body, and a bounded loop stays bounded when a break leaves it early.
// DeferStatement is `defer <statement>` (docs/spec/10-syntax.md section
// 4b). It exists only between parsing a statement and finishing its
// enclosing block: the parser reorders deferred statements to where they
// run, so no later phase sees this node.
type DeferStatement struct {
	BaseNode
	Token token.Token // 'defer' token
	Body  Statement
}

func (ds *DeferStatement) statementNode()       {}
func (ds *DeferStatement) TokenLiteral() string { return ds.Token.Literal }
func (ds *DeferStatement) String() string {
	if ds.Body == nil {
		return "defer"
	}
	return "defer " + ds.Body.String()
}

type BreakStatement struct {
	BaseNode
	Token token.Token // 'break' token
}

// ReturnStatement is the early return `return e` / `return`
// (docs/spec/10-syntax.md section 2e). It exists only between parsing a
// statement and finishing its enclosing function: the parser lowers every
// return into the function's tail-expression shapes (parser/return.go) —
// a conditional whose arm yields the value with the rest of the block
// nested into the other arm, or, inside a loop, a flag and a value cell
// set before a `break` — so no later phase sees this node. Propagated
// marks the return the lowering itself places after a loop that
// returned (`return__done ? { return return__value }`).
type ReturnStatement struct {
	BaseNode
	Token      token.Token // 'return' token
	Value      Expression  // nil for a bare `return` in a unit function
	Propagated bool
}

func (rs *ReturnStatement) statementNode()       {}
func (rs *ReturnStatement) TokenLiteral() string { return rs.Token.Literal }
func (rs *ReturnStatement) String() string {
	if rs.Value == nil {
		return "return"
	}
	return "return " + rs.Value.String()
}

func (bs *BreakStatement) statementNode()       {}
func (bs *BreakStatement) TokenLiteral() string { return bs.Token.Literal }
func (bs *BreakStatement) String() string       { return "break" }

type WhileStatement struct {
	BaseNode
	Token     token.Token // 'while' token
	Condition Expression
	Body      *BlockStatement
}

func (ws *WhileStatement) statementNode()       {}
func (ws *WhileStatement) TokenLiteral() string { return ws.Token.Literal }
func (ws *WhileStatement) String() string {
	var out bytes.Buffer
	out.WriteString("while ")
	out.WriteString(ws.Condition.String())
	out.WriteRune(' ')
	out.WriteString(ws.Body.String())
	return out.String()
}

// IndexAssignmentStatement writes an element through an index: s[i] = value.
// The target must be a writable span or an owned array; views are read-only.
type IndexAssignmentStatement struct {
	BaseNode
	Token  token.Token // the '=' token
	Target *IndexExpression
	Value  Expression
}

func (ia *IndexAssignmentStatement) statementNode()       {}
func (ia *IndexAssignmentStatement) TokenLiteral() string { return ia.Token.Literal }
func (ia *IndexAssignmentStatement) String() string {
	return ia.Target.String() + " = " + ia.Value.String()
}

// Unsafe block
type UnsafeBlock struct {
	BaseNode
	Token token.Token // 'unsafe' token
	Body  *BlockStatement
}

func (ub *UnsafeBlock) statementNode()       {}
func (ub *UnsafeBlock) TokenLiteral() string { return ub.Token.Literal }
func (ub *UnsafeBlock) String() string {
	var out bytes.Buffer
	out.WriteString("unsafe ")
	out.WriteString(ub.Body.String())
	return out.String()
}

// REPLCommand represents a REPL directive like :exit, :quit, :help.
// A directive is REPL input, not Oak source: only the REPL's parser
// (parser.NewREPL) produces this node, and no compilation unit holds one.
type REPLCommand struct {
	BaseNode
	Token token.Token  // ':' token
	Name  string       // command name: "exit", "quit", "help", "typeof"
	Args  []Expression // optional arguments to the command (e.g., expression for typeof)
}

func (rc *REPLCommand) statementNode() {}
func (rc *REPLCommand) TokenLiteral() string {
	if rc == nil {
		return ""
	}
	return rc.Token.Literal
}
func (rc *REPLCommand) String() string {
	if rc == nil {
		return "<nil REPLCommand>"
	}
	return ":" + rc.Name
}

// FloatLiteral is a floating-point literal (docs/spec/20-types.md section
// 11.3.2): `1.5`, `2.0e-5`, `1e3`. Text keeps the source spelling so the
// typechecker can round it correctly to the width its context requires
// (f32 or f64) from the exact decimal value, never through an intermediate
// width; Value is the f64 reading for phases that only need a number.
type FloatLiteral struct {
	BaseNode
	Token token.Token
	Text  string
	Value float64
}

func (fl *FloatLiteral) expressionNode()      {}
func (fl *FloatLiteral) TokenLiteral() string { return fl.Token.Literal }
func (fl *FloatLiteral) String() string       { return fl.Text }

// ProtocolDeclaration is `Name: protocol = { ... }` (docs/spec/112-protocols.md):
// a finite control-state machine declared once and projected into the
// state and step types, the legality and transition functions, the
// model-checker module, and (through `via`) the resource protocol facts.
// `protocol` is contextual, like `tag`: only IDENT ':' protocol '=' '{'
// reads as a declaration.
type ProtocolDeclaration struct {
	BaseNode
	Token       token.Token // the protocol name token
	EndToken    token.Token // closing brace
	Name        *Identifier
	Resources   []*Identifier  // `resource T`: nominal types governed by the protocol
	Initial     *Identifier    // `initial S`
	Data        *RecordLiteral // `data { field: T, ... }`: the machine's data record, or nil
	Init        *RecordLiteral // `init { field: value, ... }`: the initial data, required with Data
	Transitions []*ProtocolTransition
	// Fairness and Liveness are the `fair step` / `strongly fair step` and
	// `eventually target` / `eventually from -> target` entries
	// (docs/spec/112-protocols.md section 1): assumptions and temporal
	// properties the model-checker module states; the projection into
	// Oak reads neither.
	Fairness []*ProtocolFairness
	Liveness []*ProtocolLiveness
	// Facts are the `fact F = A | B` clauses: the further phantom indices of
	// a typestate-indexed resource beyond its state, each drawn from a
	// closed set of markers (docs/spec/112-protocols.md section 5a).
	Facts    []*ProtocolFact
	Exported bool
}

// ProtocolFact is one `fact F = A | B` clause: the index name and its
// markers, projected to marker types like the states.
type ProtocolFact struct {
	Token   token.Token
	Name    *Identifier
	Markers []*Identifier
}

// ConcurrentDeclaration is a concurrent test, `Name: concurrent { setup {
// ... } thread { ... } thread { ... } check { ... } }`
// (docs/spec/110-testing.md, "Concurrent tests"): thread bodies that
// `oak test` runs under every schedule within a preemption bound
// (package modelcheck). The compiler turns each block into a function of
// its own before checking (compiler/concurrent.go), so every thread body
// is checked, borrows included, as the function it runs as.
type ConcurrentDeclaration struct {
	BaseNode
	Token    token.Token // the declaration name token
	EndToken token.Token // closing brace
	Name     *Identifier
	Setup    *BlockStatement   // runs once before the threads; nil for none
	Threads  []*BlockStatement // at least two
	Check    *BlockStatement   // a Bool, true once every thread finished; nil for none
}

func (d *ConcurrentDeclaration) statementNode()       {}
func (d *ConcurrentDeclaration) TokenLiteral() string { return d.Token.Literal }
func (d *ConcurrentDeclaration) String() string {
	var out bytes.Buffer
	out.WriteString(d.Name.Value)
	out.WriteString(": concurrent {")
	if d.Setup != nil {
		out.WriteString(" setup ")
		out.WriteString(d.Setup.String())
	}
	for _, thread := range d.Threads {
		out.WriteString(" thread ")
		out.WriteString(thread.String())
	}
	if d.Check != nil {
		out.WriteString(" check ")
		out.WriteString(d.Check.String())
	}
	out.WriteString(" }")
	return out.String()
}

// LiteralsDeclaration is `Name: literals = { "GET ", "POST " }`
// (docs/spec/113-literals.md): a set of byte-string literals the compiler
// projects into a scanner — the nibble tables of the Teddy prefilter
// computed at compile time and `name_count`, `name_find`, `name_which`
// over the standard library's kernel.
type LiteralsDeclaration struct {
	BaseNode
	Token    token.Token // the declaration name token
	EndToken token.Token // closing brace
	Name     *Identifier
	Literals []*StringLiteral
	Exported bool
}

func (d *LiteralsDeclaration) statementNode()       {}
func (d *LiteralsDeclaration) TokenLiteral() string { return d.Token.Literal }
func (d *LiteralsDeclaration) String() string {
	var out bytes.Buffer
	out.WriteString(d.Name.Value)
	out.WriteString(": literals = {")
	for i, lit := range d.Literals {
		if i > 0 {
			out.WriteString(",")
		}
		out.WriteString(" ")
		out.WriteString(fmt.Sprintf("%q", lit.Value))
	}
	out.WriteString(" }")
	return out.String()
}

// ProtocolFairness is one `fair step` (weak) or `strongly fair step`
// entry: every line of the step, its payload quantified.
type ProtocolFairness struct {
	Token  token.Token
	Step   *Identifier
	Strong bool
}

// ProtocolLiveness is one `eventually target` or `eventually from ->
// target` entry. Each side is a state name (spelled like a variant) or a
// Bool expression over `data` in the guard subset.
type ProtocolLiveness struct {
	Token  token.Token
	From   Expression // nil for `eventually target`
	Target Expression
}

// ProtocolTransition is one
// `name(param: T)?: From -> To (when guard)? (then { effects })? (via callable)?` line.
type ProtocolTransition struct {
	Token    token.Token
	Name     *Identifier
	Param    *FunctionParameter // optional payload: one fixed-width scalar or Bool
	From     *Identifier
	To       *Identifier
	Guard    Expression      // optional `when` expression over data.field and the payload
	Effects  *BlockStatement // optional `then { ... }` statements over data.field and the payload
	Callable *Identifier     // optional `via f`: the function that performs it
	// CallableType is set when the callable is spelled `Type.method`: the
	// receiver type whose method performs the transition. The checker knows
	// the method as `Type::method`.
	CallableType *Identifier
	// Trusted marks `via unsafe f(...)`: the result identity written on
	// this line is an assumption the compiler records instead of a claim
	// it validates against f's body (docs/spec/112-protocols.md section 5).
	Trusted      bool
	TrustedToken token.Token
	// Modes are the resource parameter modes written after the callable,
	// `via f(consumed h, borrowed other, borrowed mut receiver)`
	// (docs/spec/112-protocols.md section 5): each names one of f's
	// parameters, or `receiver`, with its authority mode — or, for a
	// function-typed parameter, the callable contract it requires.
	Modes []*ProtocolParameterMode
	// Result is the result identity written after the parenthesized
	// modes, `: fresh`, `: alias h`, `: borrow h, g`, or `: borrow mut h`.
	Result *ProtocolResultClause
}

// ProtocolParameterMode is one entry of a `via` clause: `mode name` for a
// resource parameter, or `name(contract)` for a function-typed parameter.
type ProtocolParameterMode struct {
	Token token.Token // the mode keyword, or the parameter name for a contract entry
	Mode  string      // "borrowed", "borrowed mut", or "consumed"; empty for a contract entry
	Name  *Identifier // a parameter name of the callable, or `receiver`
	// Contract is the callable contract of a function-typed parameter,
	// `op(borrowed, _): fresh`: one mode per parameter of the function
	// type, positionally, and whether the callable must return fresh
	// authority.
	Contract *ProtocolCallableContract
}

// ProtocolCallableContract is the contract a `via` clause requires of the
// function values passed for one function-typed parameter. Modes are
// positional over the function type's parameters: "borrowed", "borrowed
// mut", "consumed", or "_" for a parameter the contract leaves unmarked.
type ProtocolCallableContract struct {
	Token        token.Token
	Modes        []string
	ModeTokens   []token.Token
	ReturnsFresh bool
}

// ProtocolResultClause is the result identity of a `via` line: Kind is
// "fresh" (no names), "alias" (exactly one parameter name), "borrow" or
// "borrow mut" (one or more parameter names, the origins).
type ProtocolResultClause struct {
	Token token.Token
	Kind  string
	Names []*Identifier
}

func (pd *ProtocolDeclaration) statementNode()       {}
func (pd *ProtocolDeclaration) TokenLiteral() string { return pd.Token.Literal }
func (pd *ProtocolDeclaration) String() string {
	var out bytes.Buffer
	out.WriteString(pd.Name.String())
	out.WriteString(": protocol = {")
	for _, r := range pd.Resources {
		out.WriteString(" resource ")
		out.WriteString(r.String())
	}
	if pd.Initial != nil {
		out.WriteString(" initial ")
		out.WriteString(pd.Initial.String())
	}
	for _, t := range pd.Transitions {
		out.WriteString(" ")
		out.WriteString(t.Name.String())
		if t.Param != nil {
			out.WriteString("(")
			out.WriteString(t.Param.Name.String())
			out.WriteString(": ")
			out.WriteString(t.Param.Type.String())
			out.WriteString(")")
		}
		out.WriteString(": ")
		out.WriteString(t.From.String())
		out.WriteString(" -> ")
		out.WriteString(t.To.String())
		if t.Guard != nil {
			out.WriteString(" when ")
			out.WriteString(t.Guard.String())
		}
		if t.Effects != nil {
			out.WriteString(" then ")
			out.WriteString(t.Effects.String())
		}
		if t.Callable != nil {
			out.WriteString(" via ")
			if t.Trusted {
				out.WriteString("unsafe ")
			}
			if t.CallableType != nil {
				out.WriteString(t.CallableType.String())
				out.WriteString(".")
			}
			out.WriteString(t.Callable.String())
			if len(t.Modes) > 0 {
				out.WriteString("(")
				for i, mode := range t.Modes {
					if i > 0 {
						out.WriteString(", ")
					}
					if mode.Contract != nil {
						out.WriteString(mode.Name.String())
						out.WriteString("(")
						out.WriteString(strings.Join(mode.Contract.Modes, ", "))
						out.WriteString(")")
						if mode.Contract.ReturnsFresh {
							out.WriteString(": fresh")
						}
						continue
					}
					out.WriteString(mode.Mode + " " + mode.Name.String())
				}
				out.WriteString(")")
			}
			if t.Result != nil {
				out.WriteString(": ")
				out.WriteString(t.Result.Kind)
				for i, name := range t.Result.Names {
					if i > 0 {
						out.WriteString(",")
					}
					out.WriteString(" ")
					out.WriteString(name.String())
				}
			}
		}
	}
	out.WriteString(" }")
	return out.String()
}

// ExpressionToken is the token that positions an expression — the one the
// checker's position-keyed recordings (typechecker.positionKey) and the
// backend's rewrites agree on. Nodes without a positioning token report
// false.
func ExpressionToken(expr Expression) (token.Token, bool) {
	switch e := expr.(type) {
	case *Identifier:
		return e.Token, true
	case *IntegerLiteral:
		return e.Token, true
	case *FloatLiteral:
		return e.Token, true
	case *StringLiteral:
		return e.Token, true
	case *Boolean:
		return e.Token, true
	case *PrefixExpression:
		return e.Token, true
	case *InfixExpression:
		return e.Token, true
	case *IndexExpression:
		return e.Token, true
	case *SliceExpression:
		return e.Token, true
	case *InvocationExpression:
		return e.Token, true
	case *ArrayLiteral:
		return e.Token, true
	case *RecordLiteral:
		return e.Token, true
	case *BlockExpression:
		return e.Token, true
	case *MatchExpression:
		return e.Token, true
	case *VariantExpression:
		return e.Token, true
	case *FunctionLiteral:
		return e.Token, true
	case *TryExpression:
		return e.Token, true
	case *QuantifierExpression:
		return e.Token, true
	case *FieldAccessorExpression:
		return e.Token, true
	}
	return token.Token{}, false
}
