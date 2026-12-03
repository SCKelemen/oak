package diagnostic

import (
	"fmt"
	"reflect"
	"strings"
	"unicode/utf16"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/lsp"
	"github.com/SCKelemen/oak/token"
)

// DiagnosticSeverity represents the severity of a diagnostic.
type DiagnosticSeverity int

const (
	SeverityError       DiagnosticSeverity = 1
	SeverityWarning     DiagnosticSeverity = 2
	SeverityInformation DiagnosticSeverity = 3
	SeverityHint        DiagnosticSeverity = 4
)

func (s DiagnosticSeverity) String() string {
	switch s {
	case SeverityError:
		return "error"
	case SeverityWarning:
		return "warning"
	case SeverityInformation:
		return "info"
	case SeverityHint:
		return "hint"
	default:
		return "diagnostic"
	}
}

// Category is the semantic subsystem responsible for a diagnostic. Category is
// data, not presentation text; renderers decide how much of it to show.
type Category string

const (
	CategoryUnknown        Category = "unknown"
	CategoryParser         Category = "parser"
	CategoryType           Category = "type"
	CategoryBorrow         Category = "borrow"
	CategoryEffect         Category = "effect"
	CategoryRepresentation Category = "representation"
	CategorySource         Category = "source"
	CategoryCompiler       Category = "compiler"
	CategoryInternal       Category = "internal"
)

// Code is a stable diagnostic identifier. Human wording may improve without
// breaking editor configuration, tests, documentation links, or tooling.
type Code string

// The fallback of each family: the code of a diagnostic built without one
// (docs/spec/15-diagnostics.md section 2). Every code is listed in the
// registry of section 2.1, which diagnostic/registry_test.go holds the
// packages to; section 2.2 says how a new one is taken.
const (
	CodeParserGeneric   Code = "OAK-P0000"
	CodeTypeGeneric     Code = "OAK-T0000"
	CodeBorrowGeneric   Code = "OAK-B0000"
	CodeEffectGeneric   Code = "OAK-E0000"
	CodeReprGeneric     Code = "OAK-R0000"
	CodeSourceGeneric   Code = "OAK-S0000"
	CodeCompilerGeneric Code = "OAK-C0000"
	CodeInternalGeneric Code = "OAK-I0000"
)

type DiagnosticTag int

const (
	TagUnnecessary DiagnosticTag = 1
	TagDeprecated  DiagnosticTag = 2
)

type DiagnosticRelatedInformation struct {
	Location lsp.Location
	Message  string
}

type CodeDescription struct {
	Href string
}

// LabelStyle identifies the role one source range plays in explaining a
// diagnostic. A well-formed diagnostic has exactly one primary label.
type LabelStyle int

const (
	LabelPrimary LabelStyle = iota + 1
	LabelSecondary
)

// Label explains why one source range participates in the diagnostic. URI is
// optional for same-file labels; cross-file context continues to use
// RelatedInformation/LSP locations until source IDs are threaded everywhere.
type Label struct {
	Range   lsp.Range
	Style   LabelStyle
	Message string
}

// AdviceKind distinguishes explanation from an actionable suggestion.
type AdviceKind int

const (
	AdviceNote AdviceKind = iota + 1
	AdviceHelp
)

type Advice struct {
	Kind    AdviceKind
	Message string
}

// Diagnostic is Oak's first-class error/warning model. Message and Range are
// retained as LSP-compatible compatibility fields; Title, Labels, and Advice
// are the richer compiler-facing structure. New constructors populate both.
type Diagnostic struct {
	Range    lsp.Range
	Severity DiagnosticSeverity
	// File is the source file the primary cause lives in, when the node's
	// tokens carry one (package builds stamp `package#file` into token
	// contexts, docs/spec/83-modules.md section 7); empty otherwise.
	File string
	// Package is the import path of the package the primary cause lives in,
	// read from the same token context ("" for the root package or when
	// unknown). Discipline profiles are applied per package
	// (docs/spec/85-discipline.md section 1).
	Package            string
	Code               string
	CodeDescription    *CodeDescription
	Source             string
	Category           Category
	Title              string
	Message            string
	Labels             []Label
	Advice             []Advice
	Tags               []DiagnosticTag
	RelatedInformation []DiagnosticRelatedInformation
	Data               interface{}
	// AsWritten says that the texts of the diagnostic spell every name as
	// the program wrote it and hold no name the compiler made. The
	// diagnostic of a reserved identifier is one: `utf8__valid` is what
	// the program wrote, and it is spelled like the internal name of a
	// member of another package. A renderer prints such a text as it is
	// (Spelled, docs/spec/15-diagnostics.md section 4).
	AsWritten bool
}

func categoryForSource(source string) Category {
	switch source {
	case "parser":
		return CategoryParser
	case "typechecker", "typecheck", "type":
		return CategoryType
	case "borrowchecker", "borrow":
		return CategoryBorrow
	case "effect", "effects":
		return CategoryEffect
	case "representation", "layout":
		return CategoryRepresentation
	case "source", "scanner":
		return CategorySource
	case "compiler", "asm", "native", "codec":
		// The assembler stitcher, the native backend and the derived
		// codecs are stages of the build pipeline. They had no family, so
		// what they reported without a code printed `OAK-0000`, which is
		// not a code (docs/spec/15-diagnostics.md section 2.1).
		return CategoryCompiler
	case "internal":
		return CategoryInternal
	default:
		return CategoryUnknown
	}
}

func defaultCode(category Category) Code {
	switch category {
	case CategoryParser:
		return CodeParserGeneric
	case CategoryType:
		return CodeTypeGeneric
	case CategoryBorrow:
		return CodeBorrowGeneric
	case CategoryEffect:
		return CodeEffectGeneric
	case CategoryRepresentation:
		return CodeReprGeneric
	case CategorySource:
		return CodeSourceGeneric
	case CategoryCompiler:
		return CodeCompilerGeneric
	case CategoryInternal:
		return CodeInternalGeneric
	default:
		// A source that no family claims. A diagnostic built without a
		// code under one is the compiler's mistake, not the program's, so
		// it prints the internal fallback; the registry test refuses such
		// a source in the packages.
		return CodeInternalGeneric
	}
}

func newDiagnostic(rng lsp.Range, severity DiagnosticSeverity, source string, code Code, title string) *Diagnostic {
	// A function declared under a builtin's name is checked under an
	// internal spelling (ast.BuiltinShadowName); a message names it as the
	// program does.
	title = ast.SourceSpelling(title)
	category := categoryForSource(source)
	if code == "" {
		code = defaultCode(category)
	}
	return &Diagnostic{
		Range:    rng,
		Severity: severity,
		Code:     string(code),
		Source:   source,
		Category: category,
		Title:    title,
		Message:  title,
		Labels: []Label{{
			Range: rng,
			Style: LabelPrimary,
		}},
	}
}

func NewDiagnostic(rng lsp.Range, source, message string) *Diagnostic {
	return newDiagnostic(rng, SeverityError, source, "", message)
}

func NewDiagnosticWithCode(rng lsp.Range, source, code, message string) *Diagnostic {
	return newDiagnostic(rng, SeverityError, source, Code(code), message)
}

func NewWarning(rng lsp.Range, source, message string) *Diagnostic {
	return newDiagnostic(rng, SeverityWarning, source, "", message)
}

func NewInformation(rng lsp.Range, source, message string) *Diagnostic {
	return newDiagnostic(rng, SeverityInformation, source, "", message)
}

func NewHint(rng lsp.Range, source, message string) *Diagnostic {
	return newDiagnostic(rng, SeverityHint, source, "", message)
}

// SetPrimary replaces the diagnostic's primary source cause while preserving
// all secondary labels. This keeps Range synchronized for LSP compatibility.
func (d *Diagnostic) SetPrimary(rng lsp.Range, msg string) *Diagnostic {
	if d == nil {
		return d
	}
	labels := d.Labels[:0]
	for _, label := range d.Labels {
		if label.Style != LabelPrimary {
			labels = append(labels, label)
		}
	}
	d.Labels = append([]Label{{Range: rng, Style: LabelPrimary, Message: ast.SourceSpelling(msg)}}, labels...)
	d.Range = rng
	return d
}

func (d *Diagnostic) AddSecondary(rng lsp.Range, msg string) *Diagnostic {
	if d != nil {
		d.Labels = append(d.Labels, Label{Range: rng, Style: LabelSecondary, Message: ast.SourceSpelling(msg)})
	}
	return d
}

func (d *Diagnostic) AddNote(msg string) *Diagnostic {
	if d != nil && msg != "" {
		d.Advice = append(d.Advice, Advice{Kind: AdviceNote, Message: ast.SourceSpelling(msg)})
	}
	return d
}

func (d *Diagnostic) AddHelp(msg string) *Diagnostic {
	if d != nil && msg != "" {
		d.Advice = append(d.Advice, Advice{Kind: AdviceHelp, Message: ast.SourceSpelling(msg)})
	}
	return d
}

func (d *Diagnostic) AddRelatedInformation(loc lsp.Location, msg string) {
	d.RelatedInformation = append(d.RelatedInformation, DiagnosticRelatedInformation{Location: loc, Message: msg})
}

func (d *Diagnostic) AddTag(tag DiagnosticTag) { d.Tags = append(d.Tags, tag) }

// Validate checks structural diagnostic invariants independently of rendering.
func (d *Diagnostic) Validate() error {
	if d == nil {
		return fmt.Errorf("nil diagnostic")
	}
	if d.Code == "" {
		return fmt.Errorf("diagnostic has no stable code")
	}
	if strings.TrimSpace(d.Title) == "" {
		return fmt.Errorf("diagnostic has no title")
	}
	primary := 0
	for _, label := range d.Labels {
		if label.Style == LabelPrimary {
			primary++
		}
	}
	if primary != 1 {
		return fmt.Errorf("diagnostic must have exactly one primary label, got %d", primary)
	}
	return nil
}

// HasPosition reports whether the diagnostic names a place in its source: a
// line and a column (docs/spec/15-diagnostics.md section 10). The zero Range
// is the one value that names none: a diagnostic about a file or a build as
// a whole, or an internal error. Line 1, column 1 is a place like any
// other. A token there has a width, so its range is not the zero Range.
func (d *Diagnostic) HasPosition() bool {
	return d != nil && d.Range != (lsp.Range{})
}

// PlainText renders the semantic diagnostic without source snippets. CLI code
// can add file/excerpt rendering around this while LSP consumes the same object.
func (d *Diagnostic) PlainText() string {
	return d.Rendered(nil)
}

// Spelled is one text of the diagnostic, its title, a label, a note or a
// help line, as a renderer prints it: with the names the compiler made
// spelled as the source spells them, which is what spell does to a text
// (modules.DemangleText). A diagnostic that spells its names as the program
// wrote them (AsWritten) is left as it is: decoding it would rename what
// the program wrote.
func (d *Diagnostic) Spelled(text string, spell func(string) string) string {
	if d == nil || d.AsWritten || spell == nil {
		return text
	}
	return spell(text)
}

// Rendered is PlainText with every text of the diagnostic spelled by spell
// (Spelled). The place is never spelled: the file is a name of the file
// system, and a file or a directory may be called `a__b`, which reads as
// the internal name of a member of another package and is none
// (docs/spec/15-diagnostics.md sections 4 and 10).
func (d *Diagnostic) Rendered(spell func(string) string) string {
	if d == nil {
		return ""
	}
	var out strings.Builder
	title := d.Spelled(d.Title, spell)
	switch {
	case d.File != "":
		fmt.Fprintf(&out, "%s[%s]: %s:%d:%d: %s", d.Severity.String(), d.Code, d.File, d.Range.Start.Line+1, d.Range.Start.Character+1, title)
	case d.HasPosition():
		// A known position is rendered even when the file is unknown
		// (single-source compilations): docs/spec/15-diagnostics.md
		// section 10 — never drop an exact location the value carries.
		// Line 1, column 1 is one: testing the start against 0:0 dropped
		// the position of every diagnostic at the first token of a file.
		fmt.Fprintf(&out, "%s[%s]: %d:%d: %s", d.Severity.String(), d.Code, d.Range.Start.Line+1, d.Range.Start.Character+1, title)
	default:
		fmt.Fprintf(&out, "%s[%s]: %s", d.Severity.String(), d.Code, title)
	}
	for _, label := range d.Labels {
		if label.Message == "" {
			continue
		}
		kind := "primary"
		if label.Style == LabelSecondary {
			kind = "secondary"
		}
		fmt.Fprintf(&out, "\n  = %s: %s", kind, d.Spelled(label.Message, spell))
	}
	for _, advice := range d.Advice {
		kind := "note"
		if advice.Kind == AdviceHelp {
			kind = "help"
		}
		fmt.Fprintf(&out, "\n  = %s: %s", kind, d.Spelled(advice.Message, spell))
	}
	return out.String()
}

// MapText applies rewrite to every text the diagnostic prints: its title
// and message, the message of each label, each note and help line, and the
// message of each related location. A pass that changes how a diagnostic
// names something goes through here, so that no text of it is left as it
// was (docs/spec/15-diagnostics.md section 4).
func (d *Diagnostic) MapText(rewrite func(string) string) {
	if d == nil {
		return
	}
	d.Title = rewrite(d.Title)
	d.Message = rewrite(d.Message)
	for i := range d.Labels {
		d.Labels[i].Message = rewrite(d.Labels[i].Message)
	}
	for i := range d.Advice {
		d.Advice[i].Message = rewrite(d.Advice[i].Message)
	}
	for i := range d.RelatedInformation {
		d.RelatedInformation[i].Message = rewrite(d.RelatedInformation[i].Message)
	}
}

// MapRanges applies place to every range of the diagnostic that lies in
// its own file: its range and the range of each label. A related location
// names its own document and is left alone. A pass that moves a diagnostic
// to another file moves all of them (docs/spec/15-diagnostics.md section
// 10).
func (d *Diagnostic) MapRanges(place func(lsp.Range) lsp.Range) {
	if d == nil {
		return
	}
	d.Range = place(d.Range)
	for i := range d.Labels {
		d.Labels[i].Range = place(d.Labels[i].Range)
	}
}

type DiagnosticReporter interface {
	AddDiagnostic(*Diagnostic)
	Diagnostics() []*Diagnostic
}

type DiagnosticCollector struct {
	diagnostics []*Diagnostic
}

func NewDiagnosticCollector() *DiagnosticCollector {
	return &DiagnosticCollector{diagnostics: []*Diagnostic{}}
}

func (dc *DiagnosticCollector) AddDiagnostic(d *Diagnostic) {
	dc.diagnostics = append(dc.diagnostics, d)
}

func (dc *DiagnosticCollector) Diagnostics() []*Diagnostic { return dc.diagnostics }

func (dc *DiagnosticCollector) Errors() []*Diagnostic {
	var errors []*Diagnostic
	for _, d := range dc.diagnostics {
		if d.Severity == SeverityError {
			errors = append(errors, d)
		}
	}
	return errors
}

func (dc *DiagnosticCollector) Warnings() []*Diagnostic {
	var warnings []*Diagnostic
	for _, d := range dc.diagnostics {
		if d.Severity == SeverityWarning {
			warnings = append(warnings, d)
		}
	}
	return warnings
}

func (dc *DiagnosticCollector) HasErrors() bool {
	for _, d := range dc.diagnostics {
		if d.Severity == SeverityError {
			return true
		}
	}
	return false
}

func (dc *DiagnosticCollector) Clear() { dc.diagnostics = []*Diagnostic{} }

// TokenToPosition converts Oak's 1-based UTF-16 token coordinates to LSP's
// 0-based UTF-16 coordinates.
func TokenToPosition(tok *token.Token) lsp.Position {
	return lsp.Position{Line: tok.Line - 1, Character: tok.Column - 1}
}

// TokenToEndPosition returns the exact scanner-recorded end coordinate. The
// fallback exists only for hand-constructed/legacy tokens that predate end
// coordinates; normal compiler tokens never estimate their range.
func TokenToEndPosition(tok *token.Token) lsp.Position {
	if tok.EndLine > 0 && tok.EndColumn > 0 {
		return lsp.Position{Line: tok.EndLine - 1, Character: tok.EndColumn - 1}
	}
	start := TokenToPosition(tok)
	return lsp.Position{Line: start.Line, Character: start.Character + utf16Width(tok.Literal)}
}

// TokenToRange is the range of a token of the source. A token without a
// line is not one: a compiler pass built it, and it has the zero range,
// which names no place (HasPosition). Converting its coordinates gave line
// 0, column 0, which no source has.
func TokenToRange(tok *token.Token) lsp.Range {
	if clause, generated := generatedClause(tok); generated {
		return clause
	}
	if tok.Line <= 0 {
		return lsp.Range{}
	}
	return lsp.Range{Start: TokenToPosition(tok), End: TokenToEndPosition(tok)}
}

func TokenPairToRange(startTok, endTok *token.Token) lsp.Range {
	if clause, generated := generatedClause(startTok); generated {
		return clause
	}
	if startTok.Line <= 0 {
		return lsp.Range{}
	}
	return lsp.Range{Start: TokenToPosition(startTok), End: TokenToEndPosition(endTok)}
}

// generatedClause is the place of a token of generated syntax: the clause
// of the program that asked for the code (token.Generated). The token has
// no line of its own, or a line of a text nobody has, so every range a
// diagnostic takes from it is the clause's
// (docs/spec/15-diagnostics.md section 10).
func generatedClause(tok *token.Token) (lsp.Range, bool) {
	generated := tok.Generated
	if generated == nil || generated.Line <= 0 && generated.File != "" {
		// Source text, or generated syntax that is the text of a file.
		return lsp.Range{}, false
	}
	if generated.Line <= 0 {
		// No clause asked for it: a line of the generated text would name
		// a place in no file.
		return lsp.Range{}, true
	}
	return lsp.Range{
		Start: lsp.Position{Line: generated.Line - 1, Character: generated.Column - 1},
		End:   lsp.Position{Line: generated.EndLine - 1, Character: generated.EndColumn - 1},
	}, true
}

// TokenOrigin is the package and the file a diagnostic about a token
// names: the ones the token was stamped with (token.Token.Origin), and for
// a token of generated syntax the ones of the clause that asked for the
// code. The stamp of generated syntax names the generated function, which
// is a file nobody has and, for a codec, a package nobody has.
func TokenOrigin(tok *token.Token) (pkg, file string) {
	if generated := tok.Generated; generated != nil {
		return generated.Package, generated.File
	}
	return tok.Origin()
}

// noteGenerated says what was generated, on a diagnostic about generated
// syntax: the diagnostic is placed at the clause that asked for the code,
// where nothing shows the code it is about.
func (d *Diagnostic) noteGenerated(tok *token.Token) {
	if d == nil || tok.Generated == nil || tok.Generated.What == "" {
		return
	}
	d.AddNote("in the code the compiler generated for " + tok.Generated.What)
}

func NewDiagnosticFromToken(tok *token.Token, source, message string) *Diagnostic {
	d := NewDiagnostic(TokenToRange(tok), source, message)
	d.noteGenerated(tok)
	return d
}

func NewDiagnosticFromTokenWithCode(tok *token.Token, source, code, message string) *Diagnostic {
	d := NewDiagnosticWithCode(TokenToRange(tok), source, code, message)
	d.noteGenerated(tok)
	return d
}

// NodeToRange is the position projection of the syntax tree: the range of
// the token a node carries, or the zero range for a node that carries none
// or whose token a compiler pass built.
func NodeToRange(node ast.Node) lsp.Range {
	switch n := node.(type) {
	case *ast.Identifier:
		return TokenToRange(&n.Token)
	case *ast.IntegerLiteral:
		return TokenToRange(&n.Token)
	case *ast.FloatLiteral:
		return TokenToRange(&n.Token)
	case *ast.StringLiteral:
		return TokenToRange(&n.Token)
	case *ast.Boolean:
		return TokenToRange(&n.Token)
	case *ast.VariantExpression:
		return TokenToRange(&n.Token)
	case *ast.PrefixExpression:
		return TokenToRange(&n.Token)
	case *ast.InfixExpression:
		return TokenToRange(&n.Token)
	case *ast.IndexExpression:
		return TokenToRange(&n.Token)
	case *ast.SliceExpression:
		return TokenToRange(&n.Token)
	case *ast.InvocationExpression:
		return TokenToRange(&n.Token)
	case *ast.FunctionLiteral:
		return TokenToRange(&n.Token)
	case *ast.RecordLiteral:
		return TokenToRange(&n.Token)
	case *ast.ArrayLiteral:
		return TokenToRange(&n.Token)
	case *ast.MatchExpression:
		return TokenToRange(&n.Token)
	case *ast.VariableDeclaration:
		return TokenToRange(&n.Token)
	case *ast.AssignmentStatement:
		return TokenToRange(&n.Token)
	case *ast.FunctionStatement:
		return TokenToRange(&n.Token)
	case *ast.BlockStatement:
		return TokenToRange(&n.Token)
	case *ast.BlockExpression:
		return TokenToRange(&n.Token)
	case *ast.WhileStatement:
		return TokenToRange(&n.Token)
	case *ast.ADTType:
		return TokenToRange(&n.Token)
	case *ast.InterfaceType:
		return TokenToRange(&n.Token)
	case *ast.TryExpression:
		return TokenToRange(&n.Token)
	case *ast.VariantPattern:
		return TokenToRange(&n.Token)
	case *ast.BindingPattern:
		return TokenToRange(&n.Token)
	case *ast.ExpressionStatement:
		return TokenToRange(&n.Token)
	case *ast.EffectName:
		return TokenToRange(&n.Token)
	default:
		// Every other kind of node has the range of the token it carries
		// (docs/spec/15-diagnostics.md section 2: every node a diagnostic
		// can be reported at has a range in this projection). The cases
		// above are the frequent kinds, read without reflection. A node
		// with no case used to get the zero range, so a diagnostic at a
		// field assignment, a return or an if had no position.
		if tok, ok := firstToken(reflect.ValueOf(node), 0); ok {
			return TokenToRange(&tok)
		}
		return lsp.Range{}
	}
}

func NewDiagnosticFromNode(node ast.Node, source, message string) *Diagnostic {
	d := NewDiagnostic(NodeToRange(node), source, message)
	d.originOf(node)
	return d
}

func NewDiagnosticFromNodeWithCode(node ast.Node, source, code, message string) *Diagnostic {
	d := NewDiagnosticWithCode(NodeToRange(node), source, code, message)
	d.originOf(node)
	return d
}

// originOf gives a diagnostic the package and the file of the node it is
// about, and says what was generated when the node is generated syntax.
func (d *Diagnostic) originOf(node ast.Node) {
	if node == nil {
		return
	}
	tok, ok := firstToken(reflect.ValueOf(node), 0)
	if !ok {
		return
	}
	d.Package, d.File = TokenOrigin(&tok)
	d.noteGenerated(&tok)
}

// NodeFile reads the source file a node's first token was stamped with
// (`package#file` in SemanticContext); "" when unknown.
func NodeFile(node ast.Node) string {
	_, file := NodeOrigin(node)
	return file
}

// NodeOrigin reads the package and source file a node's first token was
// stamped with (`package#file`, optionally `|instantiation`, in
// SemanticContext; docs/spec/83-modules.md section 7). A context without
// `#` names a package only (the spliced prelude's `std`); a missing context
// yields two empty strings, the root package of a single-source build.
func NodeOrigin(node ast.Node) (pkg, file string) {
	if node == nil {
		return "", ""
	}
	tok, ok := firstToken(reflect.ValueOf(node), 0)
	if !ok {
		return "", ""
	}
	return TokenOrigin(&tok)
}

var tokenReflectType = reflect.TypeOf(token.Token{})

func firstToken(v reflect.Value, depth int) (token.Token, bool) {
	if depth > 3 {
		return token.Token{}, false
	}
	switch v.Kind() {
	case reflect.Interface, reflect.Pointer:
		if v.IsNil() {
			return token.Token{}, false
		}
		return firstToken(v.Elem(), depth)
	case reflect.Struct:
		if v.Type() == tokenReflectType {
			return v.Interface().(token.Token), true
		}
		for i := 0; i < v.NumField(); i++ {
			if !v.Type().Field(i).IsExported() {
				continue
			}
			if tok, ok := firstToken(v.Field(i), depth+1); ok {
				return tok, true
			}
		}
	}
	return token.Token{}, false
}

func utf16Width(text string) int {
	width := 0
	for _, r := range text {
		if n := utf16.RuneLen(r); n > 0 {
			width += n
		} else {
			width++
		}
	}
	return width
}
