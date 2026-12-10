package parser

import (
	"fmt"
	"math"
	"strconv"
	"strings"
	"unicode"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/internal/stats"
	"github.com/SCKelemen/oak/token"
	"github.com/SCKelemen/oak/util"
)

type Parser struct {
	parsingProgram        bool
	pendingReturns        []pendingReturnBody
	globalReturnValues    map[string]bool
	staticReturnFunctions map[string]bool
	returnSourceNames     map[string]bool
	functionDepth         int
	sawReturn             bool // Avoid scanning return-free files for nested function exits.
	source                token.LookaheadSource
	currentToken          token.Token
	peekToken             token.Token
	// blockDepth counts open statement blocks, so `defer` can be rejected
	// outside one; deferCounter names the temporaries that hold a block's
	// value while its deferred statements run.
	blockDepth   int
	deferCounter int

	diagnostics *diagnostic.DiagnosticCollector

	prefixParseFns map[token.TokenKind]prefixParseFn
	infixParseFns  map[token.TokenKind]infixParseFn

	// postfixParseFns map[token.TokenKind]postfixParseFn

	// braceLiteralDisabled suppresses the TypeName { ... } composite-literal
	// infix while parsing a statement-header expression (a while condition),
	// where '{' opens the statement's block — Go's composite-literal rule.
	braceLiteralDisabled bool
	// armDepth > 0 while parsing a bare-expression ?-match arm body, where
	// bare | is the arm separator, not bitwise or (parens re-enable).
	armDepth int
	// replDirectives admits a REPL directive (`:help`, `:typeof(x)`) as a
	// top-level item of the input. Only NewREPL sets it: a directive is
	// REPL input, never source syntax (docs/spec/10-syntax.md section 1).
	replDirectives bool
	// endOfInput is the source's end-of-input token, once the parser has
	// reached it: where anchor reports a diagnostic about a token that
	// carries no position.
	endOfInput token.Token

	// The parser's limits (limits.go; docs/spec/10-syntax.md section 15).
	// depth is the number of levels of nesting open around the current
	// token and run the longest run of the tree under the open one;
	// errorCount is the number of errors recorded. stopped is set when
	// one of them passes its limit: the rest of the input then reads as
	// its end and nothing more is recorded. maxDepth, maxRun and
	// maxErrors are MaxNestingDepth, MaxOperatorChain and MaxSyntaxErrors.
	depth, run          int
	longestRun          int
	errorCount          int
	maxDepth, maxErrors int
	maxRun              int
	stopped             bool
	// maxReturnChain is MaxReturnChain, the limit on what the lowering of
	// early returns nests, and loweredHeights the height of the tree of
	// each function body whose returns were lowered (return_depth.go).
	maxReturnChain int
	loweredHeights map[*ast.BlockStatement]int

	// joined is the string literal the last fold of two literals made, and
	// joinedLiteral and joinedValue its text (parseInfixExpression).
	joined                     *ast.StringLiteral
	joinedLiteral, joinedValue *strings.Builder

	// tokens and nodes count what this parser has read and built since it
	// last reported them (counted): the tokens it advanced over, and the
	// nodes it made, which are the statements a program or a block takes
	// and the expressions. copied counts the nodes the lowering of early
	// returns copied (returnLowering.copyStatements).
	tokens, nodes int
	copied        int
}

// counted reports a parsed source text to the process's counters
// (internal/stats): one file, its tokens, its nodes, and the nodes the
// lowering of its early returns copied. The parser counts in its own
// fields as it goes, which costs an increment, and adds them here once.
func (p *Parser) counted() {
	stats.Files.Add(1)
	stats.Tokens.Add(uint64(p.tokens))
	stats.Nodes.Add(uint64(p.nodes))
	stats.ReturnCopies.Add(uint64(p.copied))
	p.tokens, p.nodes, p.copied = 0, 0, 0
}

func New(source token.Source) *Parser {
	buffered, ok := source.(token.LookaheadSource)
	if !ok {
		buffered = token.NewCursor(source)
	}
	p := &Parser{
		source:      buffered,
		diagnostics: diagnostic.NewDiagnosticCollector(),
		maxDepth:    MaxNestingDepth,
		maxErrors:   MaxSyntaxErrors,
		maxRun:      MaxOperatorChain,

		maxReturnChain: MaxReturnChain,
	}

	// register functions
	p.prefixParseFns = make(map[token.TokenKind]prefixParseFn)
	p.registerPrefix(token.IDENT, p.parseIdentifier)
	p.registerPrefix(token.INT, p.parseIntegerLiteral)
	p.registerPrefix(token.FLOAT, p.parseFloatLiteral)
	p.registerPrefix(token.STRING, p.parseStringLiteral)
	p.registerPrefix(token.BANG, p.parsePrefixExpression)
	p.registerPrefix(token.NEG, p.parsePrefixExpression)
	p.registerPrefix(token.AMP, p.parsePrefixExpression)   // address-of operator: &value
	p.registerPrefix(token.CARET, p.parsePrefixExpression) // bitwise complement: ^mask (Go-style)
	p.registerPrefix(token.TRUE, p.parseBoolean)
	p.registerPrefix(token.DOT, p.parseDotVariantExpression)
	p.registerPrefix(token.FALSE, p.parseBoolean)
	p.registerPrefix(token.LPAREN, p.parseExpressionGroup)
	p.registerPrefix(token.STRUCT, p.parseStructLiteral)
	p.registerPrefix(token.LBRACE, p.parseRecordLiteral)
	p.registerPrefix(token.LBRACK, p.parseArrayLiteral)
	p.registerPrefix(token.FN, p.parseFunctionLiteral)
	p.registerPrefix(token.IMPORT, p.parseImportExpression)
	p.registerPrefix(token.TYPE, p.parseTypeKindExpression)
	p.registerPrefix(token.TRY, p.parseTryExpression)

	p.infixParseFns = make(map[token.TokenKind]infixParseFn)
	p.registerInfix(token.SUM, p.parseInfixExpression)
	p.registerInfix(token.AMP, p.parseInfixExpression)  // bitwise and
	p.registerInfix(token.PIPE, p.parseInfixExpression) // bitwise or (arm-separator rule: parenthesize inside ? arms)
	p.registerInfix(token.PIPE_FORWARD, p.parsePipelineExpression)
	p.registerInfix(token.CARET, p.parseInfixExpression) // bitwise xor
	p.registerInfix(token.SHL, p.parseInfixExpression)
	p.registerInfix(token.SHR, p.parseInfixExpression)
	p.registerInfix(token.NEG, p.parseInfixExpression)
	p.registerInfix(token.MUL, p.parseInfixExpression)
	p.registerInfix(token.QUO, p.parseInfixExpression)
	p.registerInfix(token.EQL, p.parseInfixExpression)
	p.registerInfix(token.REM, p.parseInfixExpression)
	p.registerInfix(token.LAND, p.parseInfixExpression)
	p.registerInfix(token.LOR, p.parseInfixExpression)
	p.registerInfix(token.NEQL, p.parseInfixExpression)
	p.registerInfix(token.LCHEV, p.parseInfixExpression)
	p.registerInfix(token.LEQ, p.parseInfixExpression)
	p.registerInfix(token.GEQ, p.parseInfixExpression)
	p.registerInfix(token.RCHEV, p.parseInfixExpression)
	p.registerInfix(token.QMARK, p.parseMatchExpression)
	p.registerInfix(token.LPAREN, p.parseInvocationExpression)
	p.registerInfix(token.DOT, p.parseFieldAccess)
	p.registerInfix(token.LBRACK, p.parseIndexOrSliceExpression)
	p.registerInfix(token.LBRACE, p.parseTypeQualifiedLiteral)

	// load the first 2 tokens
	p.nextToken()
	p.nextToken()

	return p
}

// NewREPL returns a parser for one REPL input. It differs from New in one
// rule: a top-level item of the input may be a REPL directive, `:name` with
// optional arguments (`:help`, `:typeof(x)`, `:ptrsize(32)`), which the REPL
// acts on and never compiles (docs/spec/83-modules.md section 10). Source
// text has no such form: New reports the `:` where it stands as a token that
// cannot begin a statement (OAK-P1003; docs/spec/10-syntax.md section 1).
func NewREPL(source token.Source) *Parser {
	p := New(source)
	p.replDirectives = true
	return p
}

// Errors returns errors as strings for backward compatibility
func (p *Parser) Errors() []string {
	errors := []string{}
	for _, d := range p.diagnostics.Errors() {
		errors = append(errors, d.Message)
	}
	return errors
}

// Diagnostics returns all diagnostics
func (p *Parser) Diagnostics() []*diagnostic.Diagnostic {
	return p.diagnostics.Diagnostics()
}

// AddDiagnostic adds a diagnostic to the parser
func (p *Parser) AddDiagnostic(d *diagnostic.Diagnostic) {
	p.report(d)
}

// addErrorAtToken creates and adds a diagnostic from a token
func (p *Parser) addErrorAtToken(tok *token.Token, message string) {
	d := diagnostic.NewDiagnosticFromToken(p.anchor(tok), "parser", message)
	p.report(d)
}

// addErrorAtCurrentToken creates and adds a diagnostic from the current token
func (p *Parser) addErrorAtCurrentToken(message string) {
	p.addErrorAtToken(&p.currentToken, message)
}

// addErrorAtPeekToken creates and adds a diagnostic from the peek token
func (p *Parser) addErrorAtPeekToken(message string) {
	p.addErrorAtToken(&p.peekToken, message)
}

func (p *Parser) registerPrefix(TokenKind token.TokenKind, fn prefixParseFn) {
	p.prefixParseFns[TokenKind] = fn
}

func (p *Parser) registerInfix(TokenKind token.TokenKind, fn infixParseFn) {
	p.infixParseFns[TokenKind] = fn
}

func (p *Parser) nextToken() {
	p.tokens++
	p.currentToken = p.peekToken
	p.peekToken = p.source.NextToken()

	// Skip ILLEGAL tokens and report errors
	// Note: zero-initialized tokens have TokenKind == 0 (ILLEGAL), but Line == 0 indicates uninitialized
	for p.currentToken.TokenKind == token.ILLEGAL && p.currentToken.Line > 0 {
		p.addCodedErrorAtToken(&p.currentToken, CodeMalformedToken, illegalTokenMessage(p.currentToken))
		// Skip the illegal token and continue
		p.currentToken = p.peekToken
		p.peekToken = p.source.NextToken()
	}

	// Skip trivia and comment tokens for currentToken. They are not kept:
	// no node takes them, and a list of every one of them was 112 bytes a
	// token that nothing read.
	for p.currentToken.TokenKind == token.TRIVIA || p.currentToken.TokenKind == token.COMMENT {
		p.currentToken = p.peekToken
		p.peekToken = p.source.NextToken()

		// Skip any ILLEGAL tokens that appear after trivia/comments
		for p.currentToken.TokenKind == token.ILLEGAL && p.currentToken.Line > 0 {
			p.addCodedErrorAtToken(&p.currentToken, CodeMalformedToken, illegalTokenMessage(p.currentToken))
			p.currentToken = p.peekToken
			p.peekToken = p.source.NextToken()
		}
	}

	// Skip ILLEGAL tokens in peekToken
	// Note: zero-initialized tokens have TokenKind == 0 (ILLEGAL), but Line == 0 indicates uninitialized
	for p.peekToken.TokenKind == token.ILLEGAL && p.peekToken.Line > 0 {
		p.addCodedErrorAtToken(&p.peekToken, CodeMalformedToken, illegalTokenMessage(p.peekToken))
		// Skip the illegal token
		p.peekToken = p.source.NextToken()
	}

	// Also skip trivia and comment tokens for peekToken
	for p.peekToken.TokenKind == token.TRIVIA || p.peekToken.TokenKind == token.COMMENT {
		p.peekToken = p.source.NextToken()

		// Skip any ILLEGAL tokens that appear after trivia/comments
		for p.peekToken.TokenKind == token.ILLEGAL && p.peekToken.Line > 0 {
			p.addCodedErrorAtToken(&p.peekToken, CodeMalformedToken, illegalTokenMessage(p.peekToken))
			p.peekToken = p.source.NextToken()
		}
	}
	if p.currentToken.TokenKind == token.IDENT && strings.HasPrefix(p.currentToken.Literal, "return__") {
		if p.returnSourceNames == nil {
			p.returnSourceNames = make(map[string]bool)
		}
		p.returnSourceNames[p.currentToken.Literal] = true
	}

	if p.currentToken.TokenKind == token.EOF && p.currentToken.Line > 0 {
		p.endOfInput = p.currentToken
	}
}

// parseOrderBlock parses `order <tree|left|bounded> { ... }`: a block
// statement whose Order the typechecker applies to the reduce.reduce calls
// inside it (docs/spec/55-parallelism.md section 4, "Declaring the order
// once"). `bounded` is the permission to regroup, checked against the
// combine's declared law; there is no unchecked `any`.
func (p *Parser) parseOrderBlock() ast.Statement {
	orderToken := p.currentToken
	p.nextToken() // the order name
	name := p.currentToken.Literal
	switch name {
	case "tree", "left", "bounded":
	case "any":
		p.addErrorAtCurrentToken("order block: there is no unchecked order — `order bounded` regroups under a declared law (docs/spec/55-parallelism.md section 4)")
		return nil
	default:
		p.addErrorAtCurrentToken(fmt.Sprintf("order block: the order is tree, left, or bounded, got %q", name))
		return nil
	}
	p.nextToken() // {
	block := p.parseBlockStatement()
	if block == nil {
		return nil
	}
	block.Order = name
	block.Token = orderToken
	return block
}

func (p *Parser) parseBlockStatement() *ast.BlockStatement {
	// A brace block restores '|' as bitwise or, wherever it sits inside a
	// ?-match arm (docs/spec/10-syntax.md section 3b).
	defer p.operatorPipe()()
	blocc := &ast.BlockStatement{Token: p.currentToken}
	blocc.Statements = []ast.Statement{}
	p.blockDepth++
	p.nextToken()
	for !p.currentTokenIs(token.RBRACE) && !p.currentTokenIs(token.EOF) {
		start, mark := p.currentToken, p.diagnosticMark()
		stmt := p.parseStatement()
		if stmt != nil {
			p.nodes++
			blocc.Statements = append(blocc.Statements, stmt)
		} else {
			p.requireStatement(start, mark)
		}
		p.nextToken()
	}
	p.blockDepth--
	if p.currentTokenIs(token.EOF) {
		p.addCodedErrorAtToken(&blocc.Token, CodeUnclosedBlock, "missing closing brace: expected '}' before end of input")
	}
	p.desugarDefers(blocc)
	return blocc
}

// parseStatement parses a statement at one more level of nesting
// (limits.go): a statement inside a block, and a declaration behind `pub`,
// an operator marker or `defer`, all come through here.
func (p *Parser) parseStatement() ast.Statement {
	outer, ok := p.descend()
	if !ok {
		return nil
	}
	stmt := p.statement()
	p.ascend(outer)
	return stmt
}

// statement parses the statement of the level parseStatement opened.
func (p *Parser) statement() ast.Statement {
	// Skip statement terminators (semicolons, etc.)
	if p.currentTokenIs(token.SEMI) {
		return nil
	}

	// Each case guards against typed-nil pointers escaping into the
	// ast.Statement interface: a failed parse must return an untyped nil so
	// callers' nil checks hold and downstream stages never see nil nodes.
	switch p.currentToken.TokenKind {
	case token.PACKAGE:
		if stmt := p.parsePackageStatement(); stmt != nil {
			return stmt
		}
		return nil
	case token.IMPORT:
		if stmt := p.parseImportStatement(); stmt != nil {
			return stmt
		}
		return nil
	case token.TYPE:
		if stmt := p.parseADTType(); stmt != nil {
			return stmt
		}
		return nil
	case token.INTERFACE:
		if stmt := p.parseInterfaceType(); stmt != nil {
			return stmt
		}
		return nil
	case token.FN:
		if stmt := p.parseFunctionStatement(); stmt != nil {
			return stmt
		}
		return nil
	case token.WHILE:
		if stmt := p.parseWhileStatement(); stmt != nil {
			return stmt
		}
		return nil
	case token.BREAK:
		return &ast.BreakStatement{Token: p.currentToken}
	case token.RETURN:
		return p.parseReturnStatement()
	case token.DEFER:
		return p.parseDeferStatement()
	case token.UNSAFE:
		if stmt := p.parseUnsafeBlock(); stmt != nil {
			return stmt
		}
		return nil
	case token.PUB:
		if stmt := p.parsePubDeclaration(); stmt != nil {
			return stmt
		}
		return nil
	case token.LBRACE:
		if p.selectiveImportAhead() {
			if stmt := p.parseSelectiveImport(); stmt != nil {
				return stmt
			}
			return nil
		}
		// A bare `{ ... }` in statement position is a block statement with
		// a scope of its own (docs/spec/10-syntax.md section 4c), unless it
		// reads as record syntax — `{ x: 1, y: 2 }`, `{ r | name: string }`
		// — which the REPL and record tests evaluate as expressions.
		if p.recordLiteralAhead() {
			return p.parseExpressionStatementOrIndexAssignment()
		}
		return p.parseBlockStatement()
	case token.IDENT:
		// `open import(path)` binds every exported member unqualified
		// (docs/spec/83-modules.md section 3.2); `open` is contextual.
		if p.currentToken.Literal == "open" && p.peekTokenIs(token.IMPORT) {
			return p.parseOpenImport()
		}
		// `operator(SYM) name: (a: T, b: U): R = ...` binds SYM for a left
		// operand of type T (docs/spec/10-syntax.md section 14); `operator`
		// is contextual, so `operator := 1` stays an ordinary binding.
		if p.currentToken.Literal == "operator" && p.operatorMarkerAhead() {
			return p.parseOperatorDeclaration()
		}
		// `kernel name: (gid: u32, ...): () = ...` declares a compute kernel
		// (docs/spec/56-kernels.md); `kernel` is contextual, so `kernel := 1`
		// and `kernel: u32 = 1` stay ordinary bindings.
		if p.currentToken.Literal == "kernel" && p.peekTokenIs(token.IDENT) && (p.lookaheadSignificant(2).TokenKind == token.COLON || p.lookaheadSignificant(2).TokenKind == token.LBRACK) {
			return p.parseKernelDeclaration()
		}
		// `export("symbol") pub name: (...)` gives a pub function a C ABI
		// symbol (docs/spec/92-ffi.md section 2.9); `export` is contextual,
		// so `export := 1` stays an ordinary binding.
		if p.currentToken.Literal == "export" && p.peekTokenIs(token.LPAREN) && p.lookaheadSignificant(2).TokenKind == token.STRING && p.lookaheadSignificant(3).TokenKind == token.RPAREN && p.exportDeclarationAhead() {
			return p.parseExportDeclaration()
		}
		// `module name { ... }` declares a nested module (section 3.5);
		// `module` is contextual, so `module := 1` stays an ordinary binding.
		if p.currentToken.Literal == "module" && p.peekTokenIs(token.IDENT) && p.lookaheadSignificant(2).TokenKind == token.LBRACE {
			return p.parseModuleDeclaration()
		}
		// `order tree { ... }` declares a block's reduction order once
		// (docs/spec/55-parallelism.md section 4); `order` is contextual, so
		// `order := 1` and `order: u32 = 1` stay ordinary bindings.
		if p.currentToken.Literal == "order" && p.peekTokenIs(token.IDENT) && p.lookaheadSignificant(2).TokenKind == token.LBRACE {
			return p.parseOrderBlock()
		}
		// Variable declarations and assignments:
		// - x := expr -> declaration with type inference (short declaration)
		// - x: T = expr -> declaration with type annotation
		// - x = expr -> assignment (must refer to existing variable)
		// - Name: type = ... -> type definition (ADT type)
		// - Name[E, Unit]: type = ... -> generic type definition
		if p.peekTokenIs(token.COLON_ASSIGN) {
			// := always declares an inferred value. In particular, a | b is
			// an ordinary bitwise expression, never an ADT declaration.
			if stmt := p.parseShortVariableDeclaration(); stmt != nil {
				return stmt
			}
			return nil
		} else if p.peekTokenIs(token.COLON) {
			// Centralize IDENT ":" ... handling
			return p.parseIdentLedStatement()
		} else if p.peekTokenIs(token.LBRACK) && p.bracketGroupPrecedesColon() {
			// IDENT "[" ... "]" ":" is a generic type definition or annotated
			// declaration head: Name[E, Unit]: type = ...
			// Without the trailing ':', IDENT "[" starts an index or slice
			// expression statement (e.g. buf[0:8]) and falls through below.
			return p.parseIdentLedStatement()
		} else if p.peekTokenIs(token.ASSIGN) && p.currentToken.Literal == "_" {
			// Explicit discard: _ = expr (docs/spec/85-discipline.md §6)
			if stmt := p.parseDiscardStatement(); stmt != nil {
				return stmt
			}
			return nil
		} else if p.peekTokenIs(token.ASSIGN) {
			// Assignment: x = expr (must refer to existing variable)
			if stmt := p.parseAssignmentStatement(); stmt != nil {
				return stmt
			}
			return nil
		} else if p.peekTokenIs(token.LPAREN) && !p.quantifierAhead() && p.callableDefinitionAhead() {
			// Colon-less definition form (docs/spec/10-syntax.md §3):
			// add(l: u32, r: u32): u32 = l + r
			name := &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal}
			p.nextToken() // move to '('
			fn := p.parseFunctionDefinitionFromName(name)
			if fn == nil {
				return nil
			}
			return fn
		}
		fallthrough
	default:
		return p.parseExpressionStatementOrIndexAssignment()
	}
}

// parseExpressionStatementOrIndexAssignment is the statement fallback: an
// expression statement, or an index/field assignment when '=' follows.
func (p *Parser) parseExpressionStatementOrIndexAssignment() ast.Statement {
	stmt := p.parseExpressionStatement()
	if stmt == nil {
		return nil
	}
	// Index assignment: s[i] = value (docs/spec/50-borrowing.md: spans
	// and owners are writable; views are read-only).
	if target, ok := stmt.Expression.(*ast.IndexExpression); ok && p.peekTokenIs(token.ASSIGN) {
		p.nextToken() // move to '='
		assignToken := p.currentToken
		value := p.parseAssignedExpression()
		if value == nil {
			return nil
		}
		return &ast.IndexAssignmentStatement{Token: assignToken, Target: target, Value: value}
	}
	return stmt
}

func (p *Parser) parseExpressionStatement() *ast.ExpressionStatement {
	stmt := &ast.ExpressionStatement{Token: p.currentToken}

	errorsBefore := p.errorCount
	stmt.Expression = p.parseExpression(LOWEST)
	if stmt.Expression == nil {
		// A token that cannot begin an expression in statement position
		// is a syntax error here and now — an extra `}` after a function
		// body, a stray `)` — never a statement with no expression that a
		// later phase reports without a position.
		if p.errorCount == errorsBefore {
			switch p.currentToken.TokenKind {
			case token.RBRACE:
				p.addCodedErrorAtToken(&p.currentToken, CodeStrayToken, "unexpected '}': no block is open here (one closing brace too many?)")
			case token.RPAREN, token.RBRACK:
				p.addCodedErrorAtToken(&p.currentToken, CodeStrayToken, fmt.Sprintf("unexpected '%s': nothing is open here", p.currentToken.Literal))
			default:
				p.addCodedErrorAtToken(&p.currentToken, CodeStrayToken, "unexpected "+describeToken(p.currentToken)+": not a statement")
			}
		}
		return nil
	}

	if p.peekTokenIs(token.SEMI) {
		p.nextToken()
	}
	return stmt
}

// parseExpression parses an expression at one more level of nesting
// (limits.go): every operand, element, argument and group comes through
// here.
func (p *Parser) parseExpression(precedence Precedence) ast.Expression {
	outer, ok := p.descend()
	if !ok {
		return nil
	}
	expr := p.expression(precedence)
	p.ascend(outer)
	return expr
}

// expression parses the expression of the level parseExpression opened.
func (p *Parser) expression(precendece Precedence) ast.Expression {
	// Delimiters can end an optional expression. Operators cannot: an
	// infix-only operator here is a missing operand, not an empty expression.
	if p.currentTokenIs(token.COMMA) || p.currentTokenIs(token.SEMI) ||
		p.currentTokenIs(token.RPAREN) || p.currentTokenIs(token.RBRACE) ||
		p.currentTokenIs(token.RBRACK) ||
		p.currentTokenIs(token.COLON) || p.currentTokenIs(token.COLON_ASSIGN) {
		// COLON_ASSIGN (:=) can't start an expression - it's an assignment operator
		return nil
	}

	prefix := p.prefixParseFns[p.currentToken.TokenKind]
	if prefix == nil {
		if p.infixParseFns[p.currentToken.TokenKind] != nil {
			p.addCodedErrorAtToken(&p.currentToken, CodeExpectedExpression, fmt.Sprintf("unknown operator %q in prefix position: expected an expression", p.currentToken.Literal))
			return nil
		}
		p.noPrefixParseFn(p.currentToken.TokenKind)
		return nil
	}
	leftExp := prefix()
	if leftExp == nil {
		return nil
	}
	p.nodes++

	// After prefix parse, currentToken is still the prefix token (prefix parsers don't advance)
	// peekToken is what comes after the expression
	// Stop if we see a comma, semicolon, closing paren, closing brace, closing bracket, or colon (these terminate expressions)
	// Colon terminates expressions because it's used in slice syntax [start:end] and type annotations
	// Also stop if precedence is too low
	// Note: We stop at commas and brackets to allow array/record literal parsers to handle them
	for !p.peekTokenIs(token.SEMI) && !p.peekTokenIs(token.COMMA) && !p.peekTokenIs(token.RPAREN) && !p.peekTokenIs(token.RBRACE) && !p.peekTokenIs(token.RBRACK) && !p.peekTokenIs(token.COLON) {
		// Type-qualified record construction: TypeName { field: value }.
		// Admitted only for an identifier receiver and outside statement
		// headers (Go's composite-literal rule), so 'while ready {' keeps
		// its block. Checked before the precedence gate: '{' carries no
		// operator precedence.
		if p.peekTokenIs(token.LBRACE) && !p.braceLiteralDisabled {
			if _, isIdent := leftExp.(*ast.Identifier); isIdent || p.qualifiedTypeReceiver(leftExp) {
				if !p.deepen(&p.peekToken) {
					return nil
				}
				p.nextToken() // move to '{'
				leftExp = p.parseTypeQualifiedLiteral(leftExp)
				if leftExp == nil {
					return nil
				}
				p.nodes++
				continue
			}
		}

		// Check precedence - if it's too low, stop
		if precendece >= p.peekPrecedence() {
			break
		}

		// A '.' opening a NEW LINE starts a bare-variant expression (a new
		// statement), never a continuation of the previous line: a
		// statement-final call followed by `.Some(v)` must not glue into a
		// member access on the call's result.
		if p.peekTokenIs(token.DOT) && p.peekToken.Line != p.currentToken.Line {
			break
		}

		// Check for match expression (postfix ?)
		if p.peekTokenIs(token.QMARK) {
			if !p.deepen(&p.peekToken) {
				return nil
			}
			p.nextToken() // consume ?
			leftExp = p.parseMatchExpression(leftExp)
			if leftExp == nil {
				return nil
			}
			p.nodes++
			continue
		}

		infix := p.infixParseFns[p.peekToken.TokenKind]
		if infix == nil {
			return leftExp
		}

		// The operator's node holds everything parsed so far as its left
		// operand: a chain is one level deeper with each operator.
		if !p.deepen(&p.peekToken) {
			return nil
		}
		p.nextToken()
		leftExp = infix(leftExp)
		if leftExp == nil {
			return nil
		}
		p.nodes++

		// After infix parse, check if we should stop
		// (infix parsers like parseIndexExpression may have advanced past stop tokens)
		// Also check currentToken in case the infix parser advanced past the stop token
		// IMPORTANT: Some infix parsers (like parseInvocationExpression) may consume the closing paren,
		// leaving currentToken as the stop token. However, we should only stop if peekToken is also
		// a stop token, because we might have more operators to parse (e.g., "1 + (2 + 3) + 4")
		if p.currentTokenIs(token.SEMI) || p.currentTokenIs(token.COMMA) || p.currentTokenIs(token.RBRACE) {
			// These are always stop tokens
			break
		}
		// After an index expression currentToken is ']'; the expression
		// continues when an operator follows (v[i] < limit) — the loop head
		// decides from peekToken like everywhere else.
		// For RPAREN, only stop if peekToken is also a stop token
		// This allows expressions like "1 + (2 + 3) + 4" to continue parsing
		if p.currentTokenIs(token.RPAREN) {
			// Only stop if peekToken is also a stop token
			if p.peekTokenIs(token.SEMI) || p.peekTokenIs(token.COMMA) || p.peekTokenIs(token.RPAREN) || p.peekTokenIs(token.RBRACE) || p.peekTokenIs(token.RBRACK) || p.peekTokenIs(token.EOF) {
				break
			}
			// Otherwise, continue parsing (peekToken is likely an operator)
		}
		if p.peekTokenIs(token.SEMI) || p.peekTokenIs(token.COMMA) || p.peekTokenIs(token.RPAREN) || p.peekTokenIs(token.RBRACE) || p.peekTokenIs(token.RBRACK) {
			break
		}
	}
	return leftExp
}

func (p *Parser) parseIdentifier() ast.Expression {
	// Check if this is a variant construction: .Variant or Type.Variant
	literal := p.currentToken.Literal
	if len(literal) > 0 && literal[0] == '.' {
		// This is a variant: .Ok
		return p.parseVariantExpression()
	}

	// A bounded quantifier (docs/spec/10-syntax.md section 3e): `forall`
	// or `exists` followed by `(`, a name, and `:` binds; the words stay
	// ordinary identifiers everywhere else (`exists` is a local in the
	// library).
	if p.quantifierAhead() {
		return p.parseQuantifierExpression()
	}

	// Check if this might be Type.Variant (Type followed by DOT)
	// We'll check this in parseVariantExpression if needed
	// For now, return identifier and let field access handle Type.Variant
	return &ast.Identifier{Token: p.currentToken, Value: literal}
}

// quantifierAhead reports the binder form of a bounded quantifier at the
// current token: `forall` or `exists`, then `(`, a name, and `:`
// (docs/spec/10-syntax.md section 3e). At statement level it takes
// precedence over the colon-less definition form, so `forall (x: u8) { … }`
// is a quantifier statement, never a function named forall.
func (p *Parser) quantifierAhead() bool {
	literal := p.currentToken.Literal
	return (literal == "forall" || literal == "exists") && p.peekTokenIs(token.LPAREN) &&
		p.lookaheadSignificant(2).TokenKind == token.IDENT && p.lookaheadSignificant(3).TokenKind == token.COLON
}

// parseQuantifierExpression parses `forall (x: T, y: U) { body }` with the
// current token on the quantifier word: the binders read as a parameter
// list, the body is a brace block (docs/spec/10-syntax.md section 3e).
func (p *Parser) parseQuantifierExpression() ast.Expression {
	expr := &ast.QuantifierExpression{Token: p.currentToken, Universal: p.currentToken.Literal == "forall"}
	p.nextToken() // onto '('
	binders := p.parseFunctionParameters()
	if binders == nil {
		return nil
	}
	for _, binder := range binders {
		if binder.Variadic {
			p.addErrorAtToken(&binder.Token, "a quantifier binder cannot be variadic")
			return nil
		}
	}
	expr.Binders = binders
	if !p.expectPeek(token.LBRACE) {
		return nil
	}
	block := p.parseBlockStatement()
	if block == nil {
		return nil
	}
	expr.Body = &ast.BlockExpression{Token: block.Token, Block: block}
	return expr
}

// parseDotVariantExpression parses bare variant construction in expression
// position: .Ok, .Some(value). The ADT is resolved from context (declared
// type, or unique variant name).
func (p *Parser) parseDotVariantExpression() ast.Expression {
	dotToken := p.currentToken
	if !p.expectPeek(token.IDENT) {
		return nil
	}
	name := p.currentToken.Literal
	first, _ := firstRune(name)
	if unicode.IsLower(first) {
		return &ast.FieldAccessorExpression{
			Token: dotToken,
			Field: &ast.Identifier{Token: p.currentToken, Value: name},
		}
	}
	expr := &ast.VariantExpression{Token: dotToken}
	expr.Variant = &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal}
	if p.peekTokenIs(token.LPAREN) {
		p.nextToken() // move to '('
		p.nextToken() // move to the payload expression
		expr.Payload = p.parseRequiredExpression(LOWEST, p.currentToken, "expected a variant payload after '('")
		if !p.expectPeek(token.RPAREN) || expr.Payload == nil {
			return nil
		}
	}
	return expr
}

// Parse variant expression: .Ok, .Some(value), or Type.Variant
func (p *Parser) parseVariantExpression() ast.Expression {
	expr := &ast.VariantExpression{Token: p.currentToken}

	literal := p.currentToken.Literal
	if len(literal) > 0 && literal[0] == '.' {
		// .Variant form - extract variant name
		variantName := literal[1:]
		expr.Variant = &ast.Identifier{Token: p.currentToken, Value: variantName}

		// Check for payload: .Some(value)
		if p.peekTokenIs(token.LPAREN) {
			p.nextToken() // consume (
			p.nextToken() // consume value
			expr.Payload = p.parseExpression(LOWEST)
			if !p.expectPeek(token.RPAREN) {
				return nil
			}
		}
	} else {
		// Type.Variant form - current token is Type, next should be DOT
		expr.TypeName = &ast.Identifier{Token: p.currentToken, Value: literal}
		if !p.expectPeek(token.DOT) {
			// Not Type.Variant, treat as regular identifier
			return &ast.Identifier{Token: p.currentToken, Value: literal}
		}
		p.nextToken() // consume DOT
		if !p.expectPeek(token.IDENT) {
			return nil
		}
		p.nextToken() // consume variant name
		expr.Variant = &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal}

		// Check for payload: Type.Some(value)
		if p.peekTokenIs(token.LPAREN) {
			p.nextToken() // consume (
			p.nextToken() // consume value
			expr.Payload = p.parseExpression(LOWEST)
			if !p.expectPeek(token.RPAREN) {
				return nil
			}
		}
	}

	return expr
}

// parseFloatLiteral parses a FLOAT token (docs/spec/20-types.md section
// 11.3.2). The text is kept for width-correct rounding in the typechecker;
// a literal that does not even fit f64 is rejected here.
func (p *Parser) parseFloatLiteral() ast.Expression {
	lit := &ast.FloatLiteral{Token: p.currentToken, Text: p.currentToken.Literal}
	value, err := strconv.ParseFloat(lit.Text, 64)
	if err != nil {
		if numErr, ok := err.(*strconv.NumError); ok && numErr.Err == strconv.ErrRange && !math.IsInf(value, 0) {
			// Underflow to zero or a subnormal is the IEEE result, not an error.
			lit.Value = value
			return lit
		}
		p.addCodedErrorAtToken(&p.currentToken, CodeMalformedNumber, fmt.Sprintf("floating-point literal out of range: %q", lit.Text))
		return nil
	}
	lit.Value = value
	return lit
}

// illegalTokenMessage explains an illegal token; the scanner's own message
// (e.g. "unterminated block comment") wins, known foreign spellings get a
// hint, and anything else names its position.
func illegalTokenMessage(tok token.Token) string {
	switch tok.Literal {
	case "":
		return fmt.Sprintf("illegal token at line %d, column %d", tok.Line, tok.Column)
	case "~":
		return "unexpected ~: bitwise complement is the prefix operator ^ in Oak (Go style), e.g. x & ^mask"
	}
	return tok.Literal
}

func (p *Parser) parseIntegerLiteral() ast.Expression {
	lit := &ast.IntegerLiteral{Token: p.currentToken}

	// Check if this is a radix literal (e.g., "16r1000", "2r1010")
	literal := p.currentToken.Literal
	if strings.ContainsAny(literal, "rR") {
		value, wide, err := p.parseRadixLiteral(literal)
		if err != nil {
			p.addCodedErrorAtToken(&p.currentToken, CodeMalformedNumber, fmt.Sprintf("invalid radix literal %q: %v", literal, err))
			return nil
		}
		lit.Value = value
		lit.Wide = wide
		return lit
	}

	value, err := strconv.ParseInt(literal, 10, 64)
	if err != nil {
		var msg string
		numErr, ok := err.(*strconv.NumError)
		if ok && numErr.Err == strconv.ErrRange {
			// Above the signed range: the full u64 range is still a literal
			// (docs/spec/20-types.md), carried as its bit pattern.
			if wide, wideErr := strconv.ParseUint(literal, 10, 64); wideErr == nil {
				lit.Value = int64(wide)
				lit.Wide = true
				return lit
			}
			msg = fmt.Sprintf("integer literal out of range: %q", literal)
		} else {
			msg = fmt.Sprintf("could not parse %q as integer", literal)
		}
		p.addCodedErrorAtToken(&p.currentToken, CodeMalformedNumber, msg)
		return nil
	}

	lit.Value = value
	return lit
}

// parseRadixLiteral parses a radix literal like "16r1000" or "2r1010"
// Returns the integer value and nil error if successful, or 0 and error if not a radix literal or invalid
func (p *Parser) parseRadixLiteral(literal string) (int64, bool, error) {
	// Find the 'r' or 'R' separator
	rIndex := -1
	for i, ch := range literal {
		if ch == 'r' || ch == 'R' {
			rIndex = i
			break
		}
	}
	if rIndex == -1 {
		return 0, false, fmt.Errorf("not a radix literal")
	}

	// Parse the radix (base)
	radixStr := util.NormalizeDigits(literal[:rIndex])
	radix, err := strconv.Atoi(radixStr)
	if err != nil {
		return 0, false, fmt.Errorf("invalid radix: %s", radixStr)
	}
	if radix < 2 || radix > 16 {
		return 0, false, fmt.Errorf("radix must be between 2 and 16, got %d", radix)
	}

	// Parse the digits after 'r' (skip the 'r' itself)
	digitsStr := util.NormalizeDigits(literal[rIndex+1:])
	if digitsStr == "" {
		return 0, false, fmt.Errorf("missing digits after radix separator")
	}
	if err := validateDigitSeparators(digitsStr); err != nil {
		return 0, false, err
	}
	digitsStrClean := strings.ReplaceAll(digitsStr, "_", "")
	if digitsStrClean == "" {
		return 0, false, fmt.Errorf("missing digits after radix separator")
	}

	// Convert from the given radix: the full u64 range is admitted, values
	// above the signed range travel as their bit pattern with Wide set.
	value, err := strconv.ParseInt(digitsStrClean, radix, 64)
	if err != nil {
		if numErr, ok := err.(*strconv.NumError); ok && numErr.Err == strconv.ErrRange {
			if wide, wideErr := strconv.ParseUint(digitsStrClean, radix, 64); wideErr == nil {
				return int64(wide), true, nil
			}
			return 0, false, fmt.Errorf("integer literal out of range for radix %d", radix)
		}
		return 0, false, fmt.Errorf("invalid digits for radix %d: %s", radix, digitsStrClean)
	}

	return value, false, nil
}

func validateDigitSeparators(digits string) error {
	prevUnderscore := false
	for i, ch := range digits {
		if ch != '_' {
			prevUnderscore = false
			continue
		}
		if i == 0 {
			return fmt.Errorf("digit separator '_' is not allowed at the beginning of digits")
		}
		if prevUnderscore {
			return fmt.Errorf("consecutive digit separators are not allowed")
		}
		prevUnderscore = true
	}
	if prevUnderscore {
		return fmt.Errorf("digit separator '_' is not allowed at the end of digits")
	}
	return nil
}

func (p *Parser) parseStringLiteral() ast.Expression {
	lit := &ast.StringLiteral{Token: p.currentToken, Value: p.currentToken.Literal}
	// Note: We don't advance the token here because parseExpression's loop handles it
	// The prefix parser should just return the AST node, and the expression parser advances
	return lit
}

// parseFunctionLiteral parses a function literal in expression position
// (docs/spec/10-syntax.md section 3c). Two shapes share the node:
//
//	fn(a, b) { ... }                       untyped names, block body
//	fn(a: T, b: U): R { ... }              typed parameters, optional return
//	fn(a: T): R = expr                     typed parameters, expression body
//
// The typed shape is recognized by `name :` (or `)` followed by a return
// annotation) right after the opening parenthesis. Arguments always holds
// the parameter names, so every walker that only needs names is unchanged;
// Parameters and ReturnType carry the annotations.
func (p *Parser) parseFunctionLiteral() ast.Expression {
	lit := &ast.FunctionLiteral{Token: p.currentToken}

	if !p.expectPeek(token.LPAREN) {
		return nil
	}

	second, third := p.lookaheadSignificant(1), p.lookaheadSignificant(2)
	typed := (second.TokenKind == token.IDENT && third.TokenKind == token.COLON) ||
		(second.TokenKind == token.RPAREN && (third.TokenKind == token.COLON || third.TokenKind == token.ARROW))
	if !typed {
		lit.Arguments = p.parseFunctionArgs()
		if !p.expectPeek(token.LBRACE) {
			return nil
		}
		leaveReturnScope := p.enterReturnScope()
		defer leaveReturnScope()
		lit.Body = p.parseBlockStatement()
		p.lowerReturns(lit.Body, nil, false, lit.Arguments, nil)
		return lit
	}

	lit.Parameters = p.parseFunctionParameters()
	if lit.Parameters == nil && !p.currentTokenIs(token.RPAREN) {
		return nil
	}
	for _, param := range lit.Parameters {
		if param == nil || param.Name == nil {
			return nil
		}
		if param.Variadic {
			p.addErrorAtToken(&param.Token, "a function literal takes no variadic parameter")
			return nil
		}
		lit.Arguments = append(lit.Arguments, param.Name)
	}
	if p.peekTokenIs(token.COLON) || p.peekTokenIs(token.ARROW) {
		p.nextToken()
		p.nextToken()
		lit.ReturnType = p.parseTypeExpression()
		if lit.ReturnType == nil {
			return nil
		}
	}
	leaveReturnScope := p.enterReturnScope()
	defer leaveReturnScope()
	switch {
	case p.peekTokenIs(token.LBRACE):
		p.nextToken()
		lit.Body = p.parseBlockStatement()
	case p.peekTokenIs(token.ASSIGN):
		p.nextToken() // =
		if p.peekTokenIs(token.LBRACE) {
			p.nextToken()
			lit.Body = p.parseBlockStatement()
		} else {
			value := p.parseAssignedExpression()
			if value == nil {
				return nil
			}
			lit.ExpressionBody = true
			lit.Body = &ast.BlockStatement{Token: lit.Token, Statements: []ast.Statement{&ast.ExpressionStatement{Token: lit.Token, Expression: value}}}
		}
	default:
		p.peekError(token.LBRACE)
		return nil
	}
	if lit.Body == nil {
		return nil
	}
	p.lowerReturns(lit.Body, lit.ReturnType, lit.ReturnType != nil, lit.Arguments, lit.Parameters)
	return lit
}

func (p *Parser) parseFunctionArgs() []*ast.Identifier {
	args, ok := p.parseDelimited[*ast.Identifier](token.LPAREN, token.RPAREN, token.COMMA, false, func() (*ast.Identifier, bool) {
		return &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal}, true
	})
	if !ok {
		return nil
	}
	return args
}
func (p *Parser) parseInvocationExpression(function ast.Expression) ast.Expression {
	exp := &ast.InvocationExpression{Token: p.currentToken, Function: function}
	defer p.operatorPipe()()
	// Inside parentheses a '{' can only be a composite literal, even when
	// the call sits in a statement header (Go's rule).
	wasDisabled := p.braceLiteralDisabled
	p.braceLiteralDisabled = false
	args, ok := p.parseDelimited[ast.Expression](
		token.LPAREN,
		token.RPAREN,
		token.COMMA,
		false,
		func() (ast.Expression, bool) {
			arg := p.parseExpression(LOWEST)
			return arg, arg != nil
		},
	)
	p.braceLiteralDisabled = wasDisabled
	if !ok {
		return nil
	}
	exp.Arguments = args
	return exp
}

// Parse field access: record.field
// Also handles Type.Variant (ADT constructor) - these are parsed as IndexExpression
// and converted to VariantExpression during type checking
func (p *Parser) parseFieldAccess(left ast.Expression) ast.Expression {
	// Record field access: record.field
	// Or ADT constructor: Type.Variant
	exp := &ast.IndexExpression{Token: p.currentToken, Left: left, Dot: true}
	p.nextToken()
	if !p.currentTokenIs(token.IDENT) {
		p.currentError(token.IDENT)
		return nil
	}
	exp.Index = &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal}
	return exp
}

// parseIndexOrSliceExpression handles both array[index] and array[low:high] syntax
// This is a unified Pratt hook for '[' that pattern-matches on ':' to choose index vs slice
// isMessageSendAccess reports whether expr is the library access
// `c.msg_send` (docs/spec/92-ffi.md section 2.12), whose bracket argument
// is a boundary function type rather than a value.
func isMessageSendAccess(expr ast.Expression) bool {
	access, isAccess := expr.(*ast.IndexExpression)
	if !isAccess || !access.Dot {
		return false
	}
	base, isIdent := access.Left.(*ast.Identifier)
	member, memberIsIdent := access.Index.(*ast.Identifier)
	return isIdent && memberIsIdent && base.Value == "c" && member.Value == "msg_send"
}

// isLayoutBuiltinName recognizes the callee of a layout builtin, whose
// bracket names the type it asks about.
func isLayoutBuiltinName(expr ast.Expression) bool {
	name, isName := expr.(*ast.Identifier)
	return isName && (name.Value == "size_of" || name.Value == "align_of" || name.Value == "offset_of")
}

func (p *Parser) parseIndexOrSliceExpression(left ast.Expression) ast.Expression {
	tok := p.currentToken // '['
	defer p.operatorPipe()()
	p.nextToken() // move to first token after '['

	// `c.msg_send[(params) -> ret](receiver, selector, args...)` (docs/spec/
	// 92-ffi.md section 2.12): the bracket carries a boundary function
	// type, not a value, so it is read with the type grammar. The callee
	// is the one place a function type appears in expression position.
	if isMessageSendAccess(left) && p.currentTokenIs(token.LPAREN) {
		signature := p.parseTypeExpression()
		if signature == nil {
			return nil
		}
		if _, isFn := signature.(*ast.FunctionTypeExpression); !isFn {
			p.addErrorAtCurrentToken("c.msg_send takes a function type in brackets: c.msg_send[(params) -> ret]")
			return nil
		}
		if !p.expectPeek(token.RBRACK) {
			return nil
		}
		if !p.peekTokenIs(token.LPAREN) {
			p.peekError(token.LPAREN)
			return nil
		}
		return &ast.IndexExpression{Token: tok, Left: left, Index: signature}
	}

	// `size_of[T]()`, `align_of[T]()` and `offset_of[T](field)` (docs/spec/
	// 40-records.md section 6b): the bracket holds a type. An array, view
	// or span type opens with '[', which the expression grammar would read
	// as an array literal, so that one is read with the type grammar.
	if p.currentTokenIs(token.LBRACK) && isLayoutBuiltinName(left) {
		queried := p.parseTypeExpression()
		if queried == nil || !p.expectPeek(token.RBRACK) {
			return nil
		}
		return &ast.IndexExpression{Token: tok, Left: left, Index: queried}
	}

	// Case 1: a[:...] or a[:]
	if p.currentTokenIs(token.COLON) {
		// [:high] or [:]
		low := (ast.Expression)(nil)
		// skip ':'
		p.nextToken()
		var high ast.Expression
		if !p.currentTokenIs(token.RBRACK) {
			high = p.parseRequiredExpression(LOWEST, p.currentToken, "expected a slice bound after ':'")
			if high == nil {
				return nil
			}
		}
		if high != nil && !p.expectPeek(token.RBRACK) {
			return nil
		}
		return &ast.SliceExpression{
			Token: tok,
			Seq:   left,
			Low:   low,
			High:  high,
		}
	}

	// Otherwise we expect an expression first: candidate for index or low bound.
	first := p.parseRequiredExpression(LOWEST, p.currentToken, "expected an index after '['")
	if first == nil {
		return nil
	}

	// Comma-separated explicit type arguments normalize to the existing
	// nested application AST. The list is a type application in a call or a nested argument;
	// ordinary subscripts and slices keep their existing grammar.
	if p.peekTokenIs(token.COMMA) {
		var application ast.Expression = &ast.IndexExpression{Token: tok, TypeForm: ast.IndexGenericType, Left: left, Index: first}
		for p.peekTokenIs(token.COMMA) {
			// Each further argument applies the application before it.
			if !p.deepen(&p.peekToken) {
				return nil
			}
			p.nextToken()
			p.nextToken()
			if p.currentTokenIs(token.RBRACK) || p.currentTokenIs(token.EOF) || p.currentTokenIs(token.COMMA) {
				p.addCodedErrorAtToken(&p.currentToken, CodeExpectedExpression, "expected a type argument after comma")
				return nil
			}
			arg := p.parseRequiredExpression(LOWEST, p.currentToken, "expected a type argument after comma")
			if arg == nil {
				return nil
			}
			application = &ast.IndexExpression{Token: tok, TypeForm: ast.IndexGenericType, Left: application, Index: arg}
		}
		if !p.expectPeek(token.RBRACK) {
			return nil
		}
		if !p.peekTokenIs(token.LPAREN) && !p.peekTokenIs(token.RBRACK) && !p.peekTokenIs(token.COMMA) {
			p.peekError(token.LPAREN)
			return nil
		}
		return application
	}

	// Now inspect what comes next
	switch {
	case p.peekTokenIs(token.RBRACK):
		// a[expr] — index
		if !p.expectPeek(token.RBRACK) {
			return nil
		}
		return &ast.IndexExpression{
			Token: tok,
			Left:  left,
			Index: first,
		}
	case p.peekTokenIs(token.COLON):
		// a[expr:...]
		p.nextToken() // move to ':'
		p.nextToken() // move to start of high expr (or ']')
		var high ast.Expression
		if !p.currentTokenIs(token.RBRACK) {
			high = p.parseRequiredExpression(LOWEST, p.currentToken, "expected a slice bound after ':'")
			if high == nil {
				return nil
			}
		}
		if high != nil && !p.expectPeek(token.RBRACK) {
			return nil
		}
		return &ast.SliceExpression{
			Token: tok,
			Seq:   left,
			Low:   first,
			High:  high,
		}
	default:
		// a[expr ???] – syntax error
		p.peekError(token.RBRACK)
		return nil
	}
}

func (p *Parser) parseBoolean() ast.Expression {
	return &ast.Boolean{Token: p.currentToken, Value: p.currentTokenIs(token.TRUE)}
}

// functionTypeAhead reports whether the parenthesized group at currentToken
// is followed by `->`, i.e. spells a function type `(T1, T2) -> R`.
func (p *Parser) functionTypeAhead() bool {
	cursor := p.source
	depth := 1
	next := func(i int) token.Token {
		if i == 0 {
			return p.peekToken
		}
		return cursor.Peek(i - 1)
	}
	for i := 0; ; i++ {
		tok := next(i)
		switch tok.TokenKind {
		case token.LPAREN:
			depth++
		case token.RPAREN:
			depth--
			if depth == 0 {
				// next(i+1) is cursor.Peek(i), including for an empty group.
				return significantAt(cursor, i) == token.ARROW
			}
		case token.EOF:
			return false
		}
	}
}

// significantAt returns the first non-trivia kind at or after a raw offset.
// EOF is itself significant and terminates the scan.
func significantAt(cursor token.LookaheadSource, offset int) token.TokenKind {
	for ; ; offset++ {
		kind := cursor.Peek(offset).TokenKind
		if kind != token.TRIVIA && kind != token.COMMENT {
			return kind
		}
	}
}

// qualifiedTypeReceiver reports whether leftExp is `pkg.Type` immediately
// followed (same line) by `{`: a package-qualified typed record literal
// (docs/spec/83-modules.md section 3.4). The same-line rule keeps a field
// access that ends a line from swallowing a following block.
func (p *Parser) qualifiedTypeReceiver(leftExp ast.Expression) bool {
	access, isAccess := leftExp.(*ast.IndexExpression)
	if !isAccess || !access.Dot {
		return false
	}
	_, baseOK := access.Left.(*ast.Identifier)
	member, memberOK := access.Index.(*ast.Identifier)
	return baseOK && memberOK && member.Token.Line == p.peekToken.Line
}

// foldImportBinding turns a top-level binding whose whole initializer is
// `import(path)` into an ImportStatement carrying the binding name and the
// optional sealing signature (docs/spec/83-modules.md section 3.2).
func (p *Parser) foldImportBinding(stmt ast.Statement) ast.Statement {
	decl, ok := stmt.(*ast.VariableDeclaration)
	if !ok {
		return stmt
	}
	imp, isImport := decl.Value.(*ast.ImportExpression)
	if !isImport {
		return stmt
	}
	if decl.Exported {
		p.addErrorAtToken(&decl.Token, "an import binding cannot be pub")
		return stmt
	}
	return &ast.ImportStatement{BaseNode: decl.BaseNode, Token: imp.Token, Path: imp.Path, Alias: decl.Name, Signature: decl.Type, Arguments: imp.Arguments}
}

// parseTopLevel parses one top-level item of the input: a statement, or,
// for the REPL's parser alone (NewREPL), a directive such as `:exit` or
// `:typeof(x)`. A directive is REPL input and not a statement, so it is
// recognized here and nowhere else: no block and no source file holds one.
// Everywhere else `:` begins nothing (docs/spec/10-syntax.md section 1), and
// the statement fallback reports the token where it stands (OAK-P1003).
// `:=` is one token (COLON_ASSIGN), so a COLON is never a short declaration.
func (p *Parser) parseTopLevel() ast.Statement {
	if p.replDirectives && p.currentTokenIs(token.COLON) && p.peekTokenIs(token.IDENT) {
		// An untyped nil for a directive that did not parse, as
		// parseStatement returns for a statement that did not.
		if directive := p.parseREPLCommand(); directive != nil {
			return directive
		}
		return nil
	}
	return p.parseStatement()
}

func (p *Parser) ParseProgram() *ast.Program {
	return p.ParseProgramBeforeReturnLowering(nil)
}

// ParseProgramBeforeReturnLowering allows a read-only check of the source
// tree immediately before return lowering renames or discards statements.
// The observer runs only when the program has pending return bodies.
func (p *Parser) ParseProgramBeforeReturnLowering(inspect func(*ast.Program)) *ast.Program {
	defer p.counted()
	p.parsingProgram = true
	program := &ast.Program{}
	program.Statements = []ast.Statement{}

	for p.currentToken.TokenKind != token.EOF {
		mark := p.diagnosticMark()
		start := p.currentToken
		stmt := p.parseTopLevel()
		if stmt != nil {
			p.nodes++
			program.Statements = append(program.Statements, p.foldImportBinding(stmt))
		} else {
			p.requireStatement(start, mark)
		}
		// Check if currentToken is already at the start of the next statement
		// This can happen if parseStatement() left currentToken at the start of the next statement
		// (e.g., after parsing an ADT definition with variant lists)
		// In that case, we should NOT call p.nextToken() because we're already at the next statement
		// We detect this by checking if currentToken is a token that can start a statement
		// Note: trivia tokens are skipped by nextToken(), so if currentToken is TRIVIA,
		// we should call p.nextToken() to skip it and get to the actual next statement
		canStartStatement := (p.currentTokenIs(token.IDENT) ||
			p.currentTokenIs(token.FN) ||
			p.currentTokenIs(token.TYPE) ||
			p.currentTokenIs(token.INTERFACE) ||
			p.currentTokenIs(token.PACKAGE) ||
			p.currentTokenIs(token.IMPORT) ||
			p.currentTokenIs(token.PUB) ||
			p.currentTokenIs(token.WHILE) ||
			p.currentTokenIs(token.UNSAFE) ||
			p.currentTokenIs(token.COLON)) && // COLON: a REPL directive (NewREPL), or a stray token to report
			!p.currentTokenIs(token.TRIVIA) &&
			!p.currentTokenIs(token.COMMENT)
		// A token can only be the START of the next top-level statement if it
		// sits on a later line than this statement began AND at the start of
		// its line (column 1): a statement-final identifier — a type name in
		// a value-less declaration, an identifier value, or an indented
		// final ADT variant — belongs to the statement just parsed and must
		// be advanced past, not re-parsed as a stray expression statement.
		// Always advance if peekToken is EOF, regardless of canStartStatement
		// This prevents infinite loops when currentToken looks like it can start a statement
		// but is actually the last token of the previous statement
		if !canStartStatement || p.currentToken.Line <= start.Line ||
			p.currentToken.Column != 1 || p.peekTokenIs(token.EOF) {
			// currentToken is not at the start of a statement (or is trivia), so advance it
			p.nextToken()
		}
		// Progress guard: if parseStatement made no token progress, force an advance to avoid infinite loops.
		// This keeps recovery moving on malformed or unsupported constructs.
		if p.currentToken.TokenKind == start.TokenKind &&
			p.currentToken.Line == start.Line &&
			p.currentToken.Column == start.Column &&
			p.currentToken.ByteStart == start.ByteStart &&
			p.currentToken.ByteEnd == start.ByteEnd &&
			p.currentToken.Literal == start.Literal {
			p.nextToken()
		}
		// If canStartStatement is true and peekToken is not EOF, currentToken is already at the start of the next statement,
		// so we don't call p.nextToken() - we'll parse it in the next iteration
	}

	p.parsingProgram = false
	if len(p.pendingReturns) > 0 {
		if inspect != nil {
			inspect(program)
		}
		p.globalReturnValues = make(map[string]bool)
		p.staticReturnFunctions = make(map[string]bool)
		for _, stmt := range program.Statements {
			if fn, ok := stmt.(*ast.FunctionStatement); ok && fn.Receiver == nil && fn.Name != nil {
				p.staticReturnFunctions[fn.Name.Value] = true
			}
			if d, ok := stmt.(*ast.VariableDeclaration); ok && d.Name != nil {
				p.globalReturnValues[d.Name.Value] = true
			}
		}
		for _, pending := range p.pendingReturns {
			p.lowerReturnBody(pending)
		}
		p.holdRunsTogether(program)
		p.pendingReturns = nil
		p.globalReturnValues = nil
		p.staticReturnFunctions = nil
	}
	return program
}

func (p *Parser) currentTokenIs(t token.TokenKind) bool {
	return p.currentToken.TokenKind == t
}

func (p *Parser) peekTokenIs(t token.TokenKind) bool {
	return p.peekToken.TokenKind == t
}

func (p *Parser) expectPeek(t token.TokenKind) bool {
	if p.peekTokenIs(t) {
		p.nextToken()
		return true
	} else {
		p.peekError(t)
		return false
	}
}

// collectTrailingTrivia collects trivia tokens that appear after a node
// This should be called after parsing a node to collect any trailing trivia
func (p *Parser) collectTrailingTrivia() []token.Token {
	trivia := []token.Token{}
	// Look ahead to collect trivia before the next non-trivia token
	peek := p.peekToken
	for peek.TokenKind == token.TRIVIA {
		trivia = append(trivia, peek)
		// Advance to get next peek
		oldCurrent := p.currentToken
		p.currentToken = peek
		p.peekToken = p.source.NextToken()
		peek = p.peekToken
		// Restore current if we didn't find more trivia
		if peek.TokenKind != token.TRIVIA {
			// Put back the last trivia as current, next peek is non-trivia
			p.currentToken = oldCurrent
		}
	}
	return trivia
}

// peekError reports that the token after the one the parser stands on is
// not the one the grammar requires next. Both are named as the source
// spells them (describeKind, describeToken), never by the name of a token
// kind.
func (p *Parser) peekError(t token.TokenKind) {
	msg := fmt.Sprintf("expected next token to be %s, received %s", describeKind(t), describeToken(p.peekToken))
	p.addCodedErrorAtToken(&p.peekToken, CodeUnexpectedToken, msg)
}

// currentError reports that the token the parser stands on is not the one
// the grammar requires here. A site that has already advanced onto the
// token reports it with this, at that token: peekError there described the
// token after it, at that token's position.
func (p *Parser) currentError(t token.TokenKind) {
	msg := fmt.Sprintf("expected %s, found %s", describeKind(t), describeToken(p.currentToken))
	p.addCodedErrorAtToken(&p.currentToken, CodeUnexpectedToken, msg)
}

// pratt and whitney parsing engines

type (
	prefixParseFn func() ast.Expression
	infixParseFn  func(ast.Expression) ast.Expression
	// postfixParseFn func() ast.Expression
)

// we should really move this father up (token.go/scanner.go)
type Precedence int

const (
	_ Precedence = iota
	LOWEST
	CONDITION   // ? (match binds looser than any operator: x < 2 ? a | b)
	PIPELINE    // |>
	LOGICAL_OR  // ||
	LOGICAL_AND // &&
	EQUALITY    // ==
	COMPARE     // > or <
	SUMMATION   // +
	PRODUCT     // *
	PREFIX      // -x or !x
	INVOCATION  // aka Call, myfunction(x)
	INDEX       // record.field or array[index] - highest precedence
)

// noPrefixParseFn reports a token that cannot begin an expression where
// one is required.
func (p *Parser) noPrefixParseFn(t token.TokenKind) {
	p.addCodedErrorAtToken(&p.currentToken, CodeExpectedExpression, "expected an expression, found "+describeToken(p.currentToken))
}

// parseRequiredExpression gives required value positions a diagnostic when the
// optional-expression parser returns nil silently. Existing expression errors
// remain authoritative; callers choose the missing-value diagnostic's location.
func (p *Parser) parseRequiredExpression(precedence Precedence, at token.Token, message string) ast.Expression {
	errorsBefore := p.errorCount
	value := p.parseExpression(precedence)
	return p.requireExpression(value, at, message, errorsBefore)
}

// requireExpression preserves diagnostics emitted while entering or parsing a
// required expression, including lexical errors encountered by nextToken.
func (p *Parser) requireExpression(value ast.Expression, at token.Token, message string, errorsBefore int) ast.Expression {
	if value == nil && p.errorCount == errorsBefore {
		p.addCodedErrorAtToken(&at, CodeExpectedExpression, message)
	}
	return value
}

// parseOperatorOperand advances past an operator and requires its operand.
// Delimiters may denote absence in other productions (for example slice
// bounds), but an operator must never turn that absence into a successful
// expression or an absent declaration initializer.
func (p *Parser) parseOperatorOperand(operator token.Token, precedence Precedence) ast.Expression {
	errorsBefore := p.errorCount
	p.nextToken()
	operand := p.parseExpression(precedence)
	if operand != nil {
		return operand // Keep diagnostic formatting off the successful hot path.
	}
	return p.requireExpression(operand, operator, fmt.Sprintf("expected operand after %q", operator.Literal), errorsBefore)
}

func (p *Parser) parsePrefixExpression() ast.Expression {
	exp := &ast.PrefixExpression{
		Token:    p.currentToken,
		Operator: p.currentToken.Literal,
	}

	exp.Right = p.parseOperatorOperand(exp.Token, PREFIX)
	if exp.Right == nil {
		return nil
	}
	return exp
}

func firstRune(s string) (rune, int) {
	for _, r := range s {
		return r, len(string(r))
	}
	return 0, 0
}

// Pipelines lower to ordinary calls. A pre-applied right side receives the
// piped value last: value |> f(a) becomes f(a, value).
func (p *Parser) parsePipelineExpression(left ast.Expression) ast.Expression {
	tok := p.currentToken
	if left == nil {
		p.addCodedErrorAtToken(&tok, CodeExpectedExpression, fmt.Sprintf("expected operand before %q", tok.Literal))
		return nil
	}
	precedence := p.currentPrecedence()
	right := p.parseOperatorOperand(tok, precedence)
	if right == nil {
		return nil
	}
	if accessor, ok := right.(*ast.FieldAccessorExpression); ok {
		return &ast.IndexExpression{Token: tok, Left: left, Index: accessor.Field, Dot: true}
	}
	if call, ok := right.(*ast.InvocationExpression); ok {
		call.Arguments = append(call.Arguments, left)
		return call
	}
	return &ast.InvocationExpression{Token: tok, Function: right, Arguments: []ast.Expression{left}}
}

func (p *Parser) parseInfixExpression(left ast.Expression) ast.Expression {
	if left == nil {
		p.addCodedErrorAtToken(&p.currentToken, CodeExpectedExpression, fmt.Sprintf("expected operand before %q", p.currentToken.Literal))
		return nil
	}
	exp := &ast.InfixExpression{
		Token:    p.currentToken,
		Operator: p.currentToken.Literal,
		Left:     left,
	}

	precedence := p.currentPrecedence()
	exp.Right = p.parseOperatorOperand(exp.Token, precedence)
	if exp.Right == nil {
		return nil
	}

	// Two string literals joined by `+` are one literal (docs/spec/10-syntax.md
	// section 2a): the parser folds them, so a long literal may be split
	// across lines and a spelling assembled from pieces costs nothing at
	// run time. A chain folds pairwise, left to right.
	if exp.Operator == "+" {
		if left, isLiteral := exp.Left.(*ast.StringLiteral); isLiteral {
			if right, isLiteral := exp.Right.(*ast.StringLiteral); isLiteral {
				// The left literal of every fold of a chain after the
				// first is the one the fold before it made. Its text is
				// kept in two builders, and the next piece is appended to
				// them: joining the two strings copied the whole literal
				// for each of its pieces.
				if left != p.joined {
					p.joinedLiteral, p.joinedValue = new(strings.Builder), new(strings.Builder)
					p.joinedLiteral.WriteString(left.Token.Literal)
					p.joinedValue.WriteString(left.Value)
				}
				p.joinedLiteral.WriteString(right.Token.Literal)
				p.joinedValue.WriteString(right.Value)
				joined := left.Token
				joined.Literal = p.joinedLiteral.String()
				// One literal stands where the operator and its operands
				// stood: a literal split over any number of lines is no
				// run (limits.go).
				p.run = 0
				p.joined = &ast.StringLiteral{BaseNode: left.BaseNode, Token: joined, Value: p.joinedValue.String()}
				return p.joined
			}
		}
	}

	return exp
}

// operatorPipe re-enables '|' as bitwise or for the extent of a bracketed
// construct inside a ?-match arm body: parentheses, call arguments, index
// brackets, and array and record literals all close before the arm can
// (docs/spec/10-syntax.md section 3b). The returned function restores the
// arm depth; callers defer it.
func (p *Parser) operatorPipe() func() {
	saved := p.armDepth
	p.armDepth = 0
	return func() { p.armDepth = saved }
}

func (p *Parser) parseExpressionGroup() ast.Expression {
	// Skip opening paren - currentToken is LPAREN, advance to expression.
	defer p.operatorPipe()()
	p.nextToken()
	exp := p.parseRequiredExpression(LOWEST, p.currentToken, "expected an expression after '('")
	// After parseExpression, currentToken is the last token of the expression
	// peekToken should be RPAREN
	if !p.expectPeek(token.RPAREN) {
		return nil
	}
	// After expectPeek, currentToken is RPAREN, peekToken is what comes after
	return exp
}

// all of these should probably move down to the lexer/scanner
var precedences = map[token.TokenKind]Precedence{
	token.PIPE_FORWARD: PIPELINE,
	token.LOR:          LOGICAL_OR,
	token.LAND:         LOGICAL_AND,
	token.EQL:          EQUALITY,
	token.NEQL:         EQUALITY,
	token.LCHEV:        COMPARE,
	token.LEQ:          COMPARE,
	token.GEQ:          COMPARE,
	token.RCHEV:        COMPARE,
	token.NEG:          SUMMATION,
	token.SUM:          SUMMATION,
	token.PIPE:         SUMMATION, // bitwise or (Go's precedence model)
	token.CARET:        SUMMATION, // bitwise xor
	token.AMP:          PRODUCT,   // bitwise and
	token.SHL:          PRODUCT,
	token.SHR:          PRODUCT,
	token.MUL:          PRODUCT,
	token.QUO:          PRODUCT,
	token.REM:          PRODUCT,
	token.LPAREN:       INVOCATION,
	token.QMARK:        CONDITION, // the whole operator expression is the scrutinee
	token.DOT:          INDEX,     // Field access has highest precedence
	token.LBRACK:       INDEX,     // Array indexing has highest precedence
}

func (p *Parser) peekPrecedence() Precedence {
	// Inside a bare-expression ?-match arm body, '|' is the arm separator,
	// never bitwise or — parenthesize (a | b) to use the operator there.
	// Parens and brace blocks reset the suppression.
	if p.armDepth > 0 && p.peekToken.TokenKind == token.PIPE {
		return LOWEST
	}
	// A call or an index never continues across a line break: a line that
	// starts with '(' or '[' begins a new statement (F18). Go's rule, without
	// the semicolon insertion.
	// The same holds for '-': a line that starts with a minus negates what
	// follows, it does not subtract from the line above (an operator that
	// continues an expression sits at the END of a line). '!' has no infix
	// reading, so it already starts a statement.
	if (p.peekToken.TokenKind == token.LPAREN || p.peekToken.TokenKind == token.LBRACK || p.peekToken.TokenKind == token.NEG) &&
		p.peekToken.Line > p.currentToken.Line && p.currentToken.Line > 0 {
		return LOWEST
	}
	if p, ok := precedences[p.peekToken.TokenKind]; ok {
		return p
	}
	return LOWEST
}

func (p *Parser) currentPrecedence() Precedence {
	if p, ok := precedences[p.currentToken.TokenKind]; ok {
		return p
	}

	return LOWEST
}

// Package statement
func (p *Parser) parsePackageStatement() *ast.PackageStatement {
	stmt := &ast.PackageStatement{Token: p.currentToken}

	if !p.expectPeek(token.IDENT) {
		return nil
	}

	stmt.Name = &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal}
	// A generic package declares its parameters after the name
	// (docs/spec/83-modules.md section 6.7).
	if p.peekTokenIs(token.LBRACK) {
		stmt.TypeParams = p.parseTypeParameters()
		if stmt.TypeParams == nil {
			return nil
		}
	}
	return stmt
}

// Import statement (docs/spec/83-modules.md section 3): import(path).
func (p *Parser) parseImportStatement() *ast.ImportStatement {
	stmt := &ast.ImportStatement{Token: p.currentToken}
	path, arguments, ok := p.parseImportPath()
	if !ok {
		return nil
	}
	stmt.Path, stmt.Arguments = path, arguments
	return stmt
}

// parseImportPath parses `( path )` after `import`. The path is a string
// literal; a bare identifier is sugar for a single-segment path
// (`import(std)`).
func (p *Parser) parseImportPath() (*ast.Identifier, []ast.Expression, bool) {
	if !p.expectPeek(token.LPAREN) {
		return nil, nil, false
	}
	p.nextToken()
	var path *ast.Identifier
	switch p.currentToken.TokenKind {
	case token.STRING, token.IDENT:
		path = &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal}
	default:
		p.addErrorAtCurrentToken("import path must be a string literal or identifier, got " + describeToken(p.currentToken))
		return nil, nil, false
	}
	if !p.expectPeek(token.RPAREN) {
		return nil, nil, false
	}
	// Generic package instantiation: import("...")[u8, 8].
	var arguments []ast.Expression
	if p.peekTokenIs(token.LBRACK) {
		p.nextToken()
		args, ok := p.parseDelimited[ast.Expression](
			token.LBRACK, token.RBRACK, token.COMMA, false,
			func() (ast.Expression, bool) {
				if p.currentTokenIs(token.INT) {
					// A literal that does not parse is a failed item.
					arg := p.parseIntegerLiteral()
					return arg, arg != nil
				}
				arg := p.parseTypeExpression()
				return arg, arg != nil
			},
		)
		if !ok {
			return nil, nil, false
		}
		arguments = args
	}
	return path, arguments, true
}

// selectiveImportAhead reports whether currentToken `{` opens
// `{ name, name } := import(...)` (docs/spec/83-modules.md section 3.2).
func (p *Parser) selectiveImportAhead() bool {
	cursor := p.source
	next := func(i int) token.Token {
		if i == 0 {
			return p.peekToken
		}
		return cursor.Peek(i - 1)
	}
	expectIdent := true
	for i := 0; ; i++ {
		tok := next(i)
		if tok.TokenKind == token.TRIVIA || tok.TokenKind == token.COMMENT {
			continue
		}
		if expectIdent {
			if tok.TokenKind != token.IDENT {
				return false
			}
			expectIdent = false
			continue
		}
		switch tok.TokenKind {
		case token.COMMA:
			expectIdent = true
		case token.RBRACE:
			// `:=` then `import`, skipping trivia.
			seen := 0
			for j := i + 1; ; j++ {
				after := next(j)
				if after.TokenKind == token.TRIVIA || after.TokenKind == token.COMMENT {
					continue
				}
				if seen == 0 {
					if after.TokenKind != token.COLON_ASSIGN {
						return false
					}
					seen++
					continue
				}
				return after.TokenKind == token.IMPORT
			}
		default:
			return false
		}
	}
}

// parseSelectiveImport parses `{ f, g } := import(path)`.
func (p *Parser) parseSelectiveImport() ast.Statement {
	var names []*ast.Identifier
	for {
		if !p.expectPeek(token.IDENT) {
			return nil
		}
		names = append(names, &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal})
		if p.peekTokenIs(token.COMMA) {
			p.nextToken()
			continue
		}
		break
	}
	if !p.expectPeek(token.RBRACE) || !p.expectPeek(token.COLON_ASSIGN) || !p.expectPeek(token.IMPORT) {
		return nil
	}
	stmt := &ast.ImportStatement{Token: p.currentToken, Names: names}
	path, arguments, ok := p.parseImportPath()
	if !ok {
		return nil
	}
	stmt.Path, stmt.Arguments = path, arguments
	return stmt
}

// parseModuleDeclaration parses `module name { declarations }`.
func (p *Parser) parseModuleDeclaration() ast.Statement {
	stmt := &ast.ModuleDeclaration{Token: p.currentToken}
	if !p.expectPeek(token.IDENT) {
		return nil
	}
	stmt.Name = &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal}
	if !p.expectPeek(token.LBRACE) {
		return nil
	}
	stmt.Body = p.parseBlockStatement()
	if stmt.Body == nil {
		return nil
	}
	// The block is a package body: `x := import(...)` and `x: Sig = import(...)`
	// are import statements there, as at the top of a file.
	for i, inner := range stmt.Body.Statements {
		stmt.Body.Statements[i] = p.foldImportBinding(inner)
	}
	return stmt
}

// parseOpenImport parses `open import(path)`.
func (p *Parser) parseOpenImport() ast.Statement {
	if !p.expectPeek(token.IMPORT) {
		return nil
	}
	stmt := &ast.ImportStatement{Token: p.currentToken, Open: true}
	path, arguments, ok := p.parseImportPath()
	if !ok {
		return nil
	}
	stmt.Path, stmt.Arguments = path, arguments
	return stmt
}

// parseImportExpression parses `import(path)` in expression position. Only a
// top-level binding initializer is legal (ParseProgram folds it into an
// ImportStatement); the loader rejects any other placement.
func (p *Parser) parseImportExpression() ast.Expression {
	expr := &ast.ImportExpression{Token: p.currentToken}
	path, arguments, ok := p.parseImportPath()
	if !ok {
		return nil
	}
	expr.Path, expr.Arguments = path, arguments
	return expr
}

// parseTypeKindExpression admits the keyword `type` as a member type inside
// a signature shape (`{ Key: type, hash: (k: Key): u64 }`,
// docs/spec/83-modules.md section 6.3). Elsewhere the type checker rejects
// `type` as a value.
func (p *Parser) parseTypeKindExpression() ast.Expression {
	return &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal}
}

// parseTryExpression parses `try e` (docs/spec/10-syntax.md section 2d):
// the operand is a whole expression, so `try f(x)` takes the call.
func (p *Parser) parseTryExpression() ast.Expression {
	tok := p.currentToken
	p.nextToken()
	operand := p.parseExpression(LOWEST)
	if operand == nil {
		p.addErrorAtToken(&tok, "try needs the Result or Option expression to propagate")
		return nil
	}
	return &ast.TryExpression{Token: tok, Operand: operand}
}

// parsePubDeclaration parses `pub decl` and `pub(opaque) decl`
// (docs/spec/83-modules.md section 6). pub applies to package-level
// declarations only; pub(opaque) applies to type declarations only.
// operatorSymbols are the symbols an operator declaration may bind
// (docs/spec/10-syntax.md section 14): arithmetic and comparison. Bool and
// bitwise operators keep their fixed meaning and are not bindable.
var operatorSymbols = map[token.TokenKind]string{
	token.SUM: "+", token.NEG: "-", token.MUL: "*", token.QUO: "/", token.REM: "%",
	token.EQL: "==", token.NEQL: "!=", token.LCHEV: "<", token.LEQ: "<=", token.RCHEV: ">", token.GEQ: ">=",
}

// operatorMarkerAhead recognizes the closed symbol form, not arbitrary
// calls to a function named operator. No legal value expression consists
// solely of one of these binary symbols, so ordinary calls remain calls.
func (p *Parser) operatorMarkerAhead() bool {
	if !p.peekTokenIs(token.LPAREN) || p.lookaheadSignificant(3).TokenKind != token.RPAREN {
		return false
	}
	symbol := p.lookaheadSignificant(2).TokenKind
	if _, bound := operatorSymbols[symbol]; bound {
		return true
	}
	// Invalid symbol markers still get the targeted binding diagnostic.
	// None of these tokens is a complete argument expression on its own.
	switch symbol {
	case token.LAND, token.LOR, token.AMP, token.PIPE, token.CARET, token.SHL, token.SHR, token.BANG:
		return true
	}
	return false
}

// An export marker must precede a declaration. Keep the dedicated missing-pub
// diagnostic for a declaration without pub, while a standalone export call is
// an ordinary expression statement.
func (p *Parser) exportDeclarationAhead() bool {
	next := p.lookaheadSignificant(4)
	if next.TokenKind == token.PUB {
		return true
	}
	// A plain call can be followed by a declaration on the next line.
	// Only pub continues an export marker across that statement boundary.
	if next.Line > p.lookaheadSignificant(3).EndLine {
		return false
	}
	if next.TokenKind == token.FN {
		return true
	}
	return next.TokenKind == token.IDENT && (p.lookaheadSignificant(5).TokenKind == token.COLON || p.lookaheadSignificant(5).TokenKind == token.LBRACK)
}

// parseOperatorDeclaration parses `operator(SYM)` followed by a function
// declaration and records the bound symbol on it.
func (p *Parser) parseOperatorDeclaration() ast.Statement {
	marker := p.currentToken
	p.nextToken() // (
	p.nextToken() // the symbol
	symbol, bindable := operatorSymbols[p.currentToken.TokenKind]
	if !bindable {
		p.addErrorAtCurrentToken(fmt.Sprintf("operator(%s): only + - * / %% == != < <= > >= can be bound (docs/spec/10-syntax.md section 14)", p.currentToken.Literal))
		return nil
	}
	if !p.expectPeek(token.RPAREN) {
		return nil
	}
	if p.peekTokenIs(token.EOF) {
		p.addErrorAtToken(&marker, "operator(%s) must be followed by a function declaration")
		return nil
	}
	if p.peekTokenIs(token.SEMI) {
		// `;` is the empty statement: parseStatement answers it with nil
		// and no diagnostic, and the marker would vanish with it.
		p.addCodedErrorAtToken(&p.peekToken, CodeUnexpectedToken, "operator("+symbol+") must be followed by a function declaration")
		return nil
	}
	p.nextToken()
	stmt := p.parseStatement()
	if stmt == nil {
		return nil
	}
	fn, isFunction := stmt.(*ast.FunctionStatement)
	if !isFunction {
		p.addErrorAtToken(&marker, "operator("+symbol+") must be followed by a function declaration")
		return nil
	}
	fn.Operator = symbol
	return fn
}

// parseKernelDeclaration diagnoses the removed prefix and consumes its declaration
// for recovery. Kernels use the callable suffix (kernel).
func (p *Parser) parseKernelDeclaration() ast.Statement {
	marker := p.currentToken
	p.addErrorAtToken(&marker, "kernel declarations use name: (params): () (kernel) = body; move kernel after the signature")
	p.nextToken()
	stmt := p.parseStatement()
	if stmt == nil {
		return nil
	}
	fn, isFunction := stmt.(*ast.FunctionStatement)
	if !isFunction {
		p.addErrorAtToken(&marker, "kernel must be followed by a function declaration")
		return nil
	}
	fn.Kernel = true
	return fn
}

// parseExportDeclaration parses `export("symbol")` followed by a `pub`
// function declaration and records the C ABI symbol on it
// (docs/spec/92-ffi.md section 2.9). The symbol's grammar, uniqueness, and
// the function's shape are checked by the type checker (OAK-F0108/F0109);
// the parser only fixes the syntax: a string literal, then a pub function.
func (p *Parser) parseExportDeclaration() ast.Statement {
	marker := p.currentToken
	p.nextToken() // (
	p.nextToken() // the symbol
	symbol := p.currentToken.Literal
	if !p.expectPeek(token.RPAREN) {
		return nil
	}
	if !p.peekTokenIs(token.PUB) {
		p.addErrorAtToken(&marker, "export(\""+symbol+"\") must be followed by a pub function declaration (docs/spec/92-ffi.md section 2.9)")
		return nil
	}
	p.nextToken()
	stmt := p.parsePubDeclaration()
	if stmt == nil {
		return nil
	}
	fn, isFunction := stmt.(*ast.FunctionStatement)
	if !isFunction || fn.Receiver != nil {
		p.addErrorAtToken(&marker, "export(\""+symbol+"\") must be followed by a pub function declaration (docs/spec/92-ffi.md section 2.9)")
		return nil
	}
	fn.ExportSymbol = symbol
	return fn
}

func (p *Parser) parsePubDeclaration() ast.Statement {
	pubToken := p.currentToken
	opaque := false
	if p.peekTokenIs(token.LPAREN) {
		p.nextToken() // (
		if !p.expectPeek(token.IDENT) {
			return nil
		}
		if p.currentToken.Literal != "opaque" {
			p.addErrorAtCurrentToken(fmt.Sprintf("pub accepts only the opaque modifier, got pub(%s)", p.currentToken.Literal))
			return nil
		}
		if !p.expectPeek(token.RPAREN) {
			return nil
		}
		opaque = true
	}
	if p.peekTokenIs(token.EOF) {
		p.addErrorAtToken(&pubToken, "pub must be followed by a declaration")
		return nil
	}
	if p.peekTokenIs(token.SEMI) {
		// `;` is the empty statement: parseStatement answers it with nil
		// and no diagnostic, and the marker would vanish with it.
		p.addCodedErrorAtToken(&p.peekToken, CodeUnexpectedToken, "pub must be followed by a declaration")
		return nil
	}
	p.nextToken()
	stmt := p.parseStatement()
	if stmt == nil {
		return nil
	}
	isType := false
	switch decl := stmt.(type) {
	case *ast.FunctionStatement:
		decl.Exported, decl.Opaque = true, opaque
	case *ast.VariableDeclaration:
		decl.Exported, decl.Opaque = true, opaque
	case *ast.ADTType:
		decl.Exported, decl.Opaque = true, opaque
		isType = true
	case *ast.InterfaceType:
		decl.Exported, decl.Opaque = true, opaque
	case *ast.TagDeclaration:
		decl.Exported, decl.Opaque = true, opaque
	case *ast.ProtocolDeclaration:
		decl.Exported = true
	case *ast.LiteralsDeclaration:
		decl.Exported = true
	default:
		p.addErrorAtToken(&pubToken, "pub applies only to package-level declarations (functions, values, types, interfaces, tag schemas, protocols, literals)")
		return nil
	}
	if opaque && !isType {
		p.addErrorAtToken(&pubToken, "pub(opaque) applies only to type declarations")
		return nil
	}
	return stmt
}

// ADT type definition
// This handles the "type Name: type = ..." syntax (when TYPE keyword is present).
// For "Name: type = ..." syntax, use parseADTTypeFromName instead.
func (p *Parser) parseADTType() *ast.ADTType {
	// currentToken is TYPE
	adt := &ast.ADTType{Token: p.currentToken}

	// Next should be IDENT (the type name)
	if !p.expectPeek(token.IDENT) {
		return nil
	}
	name := &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal}
	adt.Name = name

	// Parse optional type parameters: type Name[T: Ordered]: type = ...
	if p.peekTokenIs(token.LBRACK) {
		adt.TypeParams = p.parseTypeParameters()
		if adt.TypeParams == nil {
			return nil // Error already reported
		}
	}

	// Expect ':'
	if !p.expectPeek(token.COLON) {
		return nil
	}

	// Expect 'type'
	if !p.expectPeek(token.TYPE) {
		return nil
	}

	// Expect '='
	if !p.expectPeek(token.ASSIGN) {
		return nil
	}

	// Move to the first token of the body. Keep a leading `|` visible so
	// this prefix form follows the same constructor-list contract as
	// `Name: type = | ...`.
	p.nextToken()

	// Check if this is a semantic record, concrete struct, or record composition.
	// Both product forms go through the type parser; struct carries a distinct
	// STRUCT token so later semantic projection can select representation.
	if p.currentTokenIs(token.LBRACE) || p.currentTokenIs(token.STRUCT) {
		recordType := p.parseTypePrimary()
		if recordType == nil {
			return nil
		}
		variant := &ast.ADTVariant{
			Token:   p.currentToken,
			Name:    adt.Name,
			Literal: recordType,
		}
		adt.Variants = []*ast.ADTVariant{variant}
	} else if p.currentTokenIs(token.IDENT) {
		// Could be: TypeName (type alias) or TypeName & RecordType (composition)
		// Use parseTypeExpression which now handles intersections
		typeExpr := p.parseTypeExpression()
		if typeExpr == nil {
			return nil
		}
		// parseTypeExpression leaves currentToken at the last token of the type expression.
		// For "Point2 & { z: u8 }", currentToken is on '}' (last token of record type).
		// For "Point2", currentToken is on "Point2" (the identifier itself).

		// Check if it's an intersection (InfixExpression with &) or a simple type
		if infix, ok := typeExpr.(*ast.InfixExpression); ok && infix.Operator == "&" {
			// Record composition: TypeName & TypeName & { ... }
			// Store composition as a variant with the composition expression
			variant := &ast.ADTVariant{
				Token:   p.currentToken,
				Name:    adt.Name,
				Literal: typeExpr, // Store composition expression
			}
			adt.Variants = []*ast.ADTVariant{variant}
		} else {
			// Type alias: Name: type = OtherType
			// Parse as a variant with payload
			// parseTypeExpression leaves currentToken on the last token of the type.
			// For identifiers, that's the identifier itself, so we don't need to advance.
			variant := &ast.ADTVariant{
				Token:   p.currentToken,
				Name:    adt.Name,
				Payload: typeExpr, // Store type alias target
			}
			adt.Variants = []*ast.ADTVariant{variant}
		}
	} else {
		// Parse as ADT variants: | Variant1 | Variant2 | ...
		adt.Variants = []*ast.ADTVariant{}
		if p.currentTokenIs(token.PIPE) {
			p.nextToken() // first constructor name
		}
		variant := p.parseADTVariant()
		if variant == nil {
			return nil
		}
		adt.Variants = append(adt.Variants, variant)

		// Parse remaining variants
		for p.peekTokenIs(token.PIPE) {
			p.nextToken() // consume |
			p.nextToken() // consume next token
			variant := p.parseADTVariant()
			if variant == nil {
				return nil
			}
			adt.Variants = append(adt.Variants, variant)
		}
	}

	// Set end token to the last token we consumed (last variant's end)
	if len(adt.Variants) > 0 {
		lastVariant := adt.Variants[len(adt.Variants)-1]
		// Try to get end token from last variant's literal or name
		if lastVariant.Literal != nil {
			if recordLit, ok := lastVariant.Literal.(*ast.RecordLiteral); ok {
				adt.EndToken = recordLit.EndToken
			} else {
				// For other literals, use the literal's token
				adt.EndToken = p.currentToken
			}
		} else {
			adt.EndToken = lastVariant.Name.Token
		}
	} else {
		adt.EndToken = p.currentToken
	}

	return p.finishTypeDeclaration(adt)
}

// A parenthesized payload is a constructor use. Splitting it off as a
// second same-line statement would silently change the declared type.
func (p *Parser) finishTypeDeclaration(adt *ast.ADTType) *ast.ADTType {
	if p.currentTokenIs(token.IDENT) && p.peekTokenIs(token.LPAREN) && p.peekToken.Line == p.currentToken.EndLine {
		p.addCodedErrorAtToken(&p.peekToken, CodeUnexpectedToken, "expected ':' before a variant payload type")
		return nil
	}
	return adt
}

// parseRecordComposition parses record composition: TypeName & TypeName & { ... }
// Returns an InfixExpression representing the composition chain
func (p *Parser) parseRecordComposition() ast.Expression {
	// We're already at the first identifier
	var left ast.Expression = &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal}

	// Parse composition chain: TypeName & TypeName & { ... }
	for p.peekTokenIs(token.AMP) {
		if !p.deepen(&p.peekToken) {
			return nil
		}
		p.nextToken() // consume &
		p.nextToken() // consume next component

		var right ast.Expression
		if p.currentTokenIs(token.LBRACE) {
			// Record literal: { field: Type, ... }
			right = p.parseRecordLiteral()
		} else if p.currentTokenIs(token.IDENT) {
			// Type name
			right = &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal}
		} else {
			p.addErrorAtCurrentToken(fmt.Sprintf("expected type name or record literal in composition, got %s", p.currentToken.Literal))
			return nil
		}

		if right == nil {
			return nil
		}

		// Create intersection expression
		left = &ast.InfixExpression{
			Token:    p.currentToken,
			Left:     left,
			Operator: "&",
			Right:    right,
		}
	}

	return left
}

// Interface type definition: Name: interface = fn (self) method(...) -> ...
// Example: Reader: interface = fn (self) read(...) -> ...
// Example: IntrusiveListNode[T, Tag]: interface = fn (self: *T) hook( _: Tag ) -> *ListHook[T, Tag]
func (p *Parser) parseInterfaceType() *ast.InterfaceType {
	it := &ast.InterfaceType{Token: p.currentToken}

	if !p.expectPeek(token.IDENT) {
		return nil
	}

	it.Name = &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal}

	// Parse optional type parameters: Name[T, Tag]: interface = ...
	if p.peekTokenIs(token.LBRACK) {
		it.TypeParams = p.parseTypeParameters()
		if it.TypeParams == nil {
			return nil // Error already reported
		}
	}

	if !p.expectPeek(token.COLON) {
		return nil
	}

	if !p.expectPeek(token.INTERFACE) {
		return nil
	}

	return p.parseInterfaceTypeFromName(it.Name, it.TypeParams)
}

// parseInterfaceTypeFromName shares the canonical and compatibility interface
// body grammar. currentToken is INTERFACE after the name and colon.
func (p *Parser) parseInterfaceTypeFromName(name *ast.Identifier, params []*ast.TypeParameter) *ast.InterfaceType {
	it := &ast.InterfaceType{Token: name.Token, Name: name, TypeParams: params}
	if !p.expectPeek(token.ASSIGN) {
		return nil
	}

	// Parse method signature(s)
	// For now, we'll parse a single function signature
	// In the future, this could be a list of methods
	p.nextToken()

	// Parse the method as a function signature
	// Interface methods are function types: fn (self) method(...) -> ...
	if !p.currentTokenIs(token.FN) {
		p.addCodedErrorAtToken(&p.currentToken, CodeUnexpectedToken, fmt.Sprintf("expected 'fn' in interface definition, got %s", p.currentToken.Literal))
		return nil
	}

	// Parse function signature for the interface method
	method := p.parseInterfaceMethod()
	if method == nil {
		return nil
	}
	it.Methods = []*ast.InterfaceMethod{method}

	it.EndToken = p.currentToken

	return it
}

// parseInterfaceMethod parses a method signature for an interface
// Example: fn (self) read( buf: [*]Byte ) -> Result[u32, Error]
// Example: fn (self: *T) hook( _: Tag ) -> *ListHook[T, Tag]
func (p *Parser) parseInterfaceMethod() *ast.InterfaceMethod {
	method := &ast.InterfaceMethod{Token: p.currentToken}

	// We're already at 'fn', so parse the function signature
	// Parse receiver: (self) or (self: Type)
	if !p.expectPeek(token.LPAREN) {
		return nil
	}

	p.nextToken()
	if !p.currentTokenIs(token.IDENT) {
		p.addCodedErrorAtToken(&p.currentToken, CodeUnexpectedToken, "expected the receiver name of an interface method, found "+describeToken(p.currentToken))
		return nil
	}

	// Check for receiver type annotation
	if p.peekTokenIs(token.COLON) {
		p.nextToken() // consume :
		p.nextToken() // consume type
		receiverType := p.parseTypeExpression()
		if receiverType == nil {
			return nil
		}
		method.ReceiverType = receiverType
	}

	if !p.expectPeek(token.RPAREN) {
		return nil
	}

	// Parse method name
	if !p.expectPeek(token.IDENT) {
		return nil
	}
	method.Name = &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal}

	// Parse parameters
	if !p.expectPeek(token.LPAREN) {
		return nil
	}
	method.Parameters = p.parseFunctionParameters()

	// Parse return type
	if !p.expectPeek(token.ARROW) {
		return nil
	}
	p.nextToken() // consume ->
	method.ReturnType = p.parseTypeExpression()
	if method.ReturnType == nil {
		return nil
	}

	return method
}

// ADT variant: Name | Name(T) | Name: literal
func (p *Parser) parseADTVariant() *ast.ADTVariant {
	variant := &ast.ADTVariant{Token: p.currentToken}
	if !p.currentTokenIs(token.IDENT) {
		p.currentError(token.IDENT)
		return nil
	}
	variant.Name = &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal}

	if p.peekTokenIs(token.COLON) {
		p.nextToken() // ':'
		p.nextToken() // payload type or literal tag
		switch p.currentToken.TokenKind {
		case token.INT, token.STRING:
			variant.Literal = p.parseLiteralExpression()
		default:
			variant.Payload = p.parseTypeExpression()
			if variant.Payload == nil {
				return nil
			}
			if p.peekTokenIs(token.ASSIGN) {
				p.nextToken() // '='
				p.nextToken() // default value
				variant.Literal = p.parseLiteralExpression()
				if variant.Literal == nil {
					return nil
				}
			}
		}
	} else if p.peekTokenIs(token.COLON_ASSIGN) {
		p.nextToken() // ':='
		p.nextToken() // inferred literal/default value
		variant.Literal = p.parseLiteralExpression()
		if variant.Literal == nil {
			return nil
		}
	}

	// An explicit result freezes constructor result indices:
	//     | Int: i64 => Expr[i64]
	// Constructors without this clause implicitly return the enclosing ADT
	// applied to its declared parameters.
	if p.peekTokenIs(token.FAT_ARROW) {
		p.nextToken() // '=>'
		p.nextToken() // first token of result type
		variant.Result = p.parseTypeExpression()
		if variant.Result == nil {
			p.addErrorAtCurrentToken("expected indexed constructor result type after '=>'")
			return nil
		}
	}

	// Contract: leave currentToken on the final token belonging to this
	// constructor and peekToken on the separator or following statement.
	return variant
}

// Parse type expression: identifier, record type { field: Type, ... }, struct{ ... }, array type [Type], or intersection Type1 & Type2
// parseTypeExpression parses type expressions like:
//
//	Point2
//	{ x: u8, y: u8 }
//	struct{ x: u8, y: u8 }
//	Point2 & { z: u8 }
//	(Point2 & Point3)
//
// Contract: It assumes currentToken is at the first token of the type
// and leaves currentToken at the last token of the type (does NOT advance beyond it).
//
// It parses the type at one more level of nesting (limits.go): the element
// of an array type, the argument of a generic type, the parameter and the
// result of a function type and the field of a record type come through
// here.
func (p *Parser) parseTypeExpression() ast.Expression {
	outer, ok := p.descend()
	if !ok {
		return nil
	}
	typ := p.typeExpression()
	p.ascend(outer)
	return typ
}

// typeExpression parses the type of the level parseTypeExpression opened.
func (p *Parser) typeExpression() ast.Expression {
	// `type` in type position is the abstract type member of an import
	// signature shape (docs/spec/83-modules.md section 6.3); parseTypePrimary
	// admits it as an identifier the type checker interprets.
	left := p.parseTypePrimary()
	if left == nil {
		return nil
	}

	// Handle left-associative intersections: T1 & T2 & T3
	for p.peekTokenIs(token.AMP) {
		if !p.deepen(&p.peekToken) {
			return nil
		}
		p.nextToken() // move to '&'
		ampToken := p.currentToken

		p.nextToken() // move to start of RHS type
		right := p.parseTypePrimary()
		if right == nil {
			return nil
		}

		left = &ast.InfixExpression{
			Token:    ampToken,
			Left:     left,
			Operator: "&",
			Right:    right,
		}
		// Note: currentToken is whatever parseTypePrimary left us at
		// (the last token of `right`). We do not advance further here.
	}

	return left
}

// parseTypePrimary parses the "atomic" type forms: identifiers, records,
// struct{ ... }, array types, and parens/unit.
// parseEffectNameList parses `{ A.B, C.D }` after an `effects`/`forbids`
// keyword at currentToken, leaving currentToken at '}'.
func (p *Parser) parseEffectNameList() ([]*ast.EffectName, bool) {
	if !p.expectPeek(token.LBRACE) {
		return nil, false
	}
	names := []*ast.EffectName{}
	for !p.peekTokenIs(token.RBRACE) {
		if !p.expectPeek(token.IDENT) {
			return nil, false
		}
		effect := &ast.EffectName{Token: p.currentToken, Namespace: p.currentToken.Literal}
		if !p.expectPeek(token.DOT) {
			return nil, false
		}
		if !p.expectPeek(token.IDENT) {
			return nil, false
		}
		effect.Name = p.currentToken.Literal
		if p.peekTokenIs(token.LBRACK) {
			// A clause names a class and never an instance of one
			// (docs/spec/60-effects-allocation.md section 2c): the
			// class covers each of its instances, and the notation
			// `Memory.MMIOWrite[u32]` is the specification's, not
			// source syntax. The list is skipped so that the clause
			// reports this once.
			p.addCodedErrorAtToken(&p.peekToken, CodeUnexpectedToken, fmt.Sprintf("an effect clause names a class and never an instance: write %s, which covers every instance of the class (docs/spec/60-effects-allocation.md section 2c)", effect.String()))
			for !p.peekTokenIs(token.RBRACK) && !p.peekTokenIs(token.RBRACE) && !p.peekTokenIs(token.EOF) {
				p.nextToken()
			}
			if p.peekTokenIs(token.RBRACK) {
				p.nextToken()
			}
		}
		names = append(names, effect)
		if p.peekTokenIs(token.COMMA) {
			p.nextToken()
		} else if !p.peekTokenIs(token.RBRACE) {
			p.peekError(token.RBRACE)
			return nil, false
		}
	}
	p.nextToken() // '}'
	return names, true
}

// parseFunctionTypeRow reads an optional effect row after a function type's
// return type (docs/spec/60-effects-allocation.md section 2a): `effects {
// A.B, ... }`, contextual, at most once. The row binds to the innermost
// function type; a function statement returning a function type and
// declaring its own clause parenthesizes the return type.
func (p *Parser) parseFunctionTypeRow(ft *ast.FunctionTypeExpression) ast.Expression {
	if p.peekTokenIs(token.IDENT) && p.peekToken.Literal == "effects" {
		p.nextToken()
		names, ok := p.parseEffectNameList()
		if !ok {
			return nil
		}
		ft.Effects, ft.EffectsDeclared = names, true
	}
	return ft
}

// Contract: Assumes currentToken is at the first token of the type,
// leaves currentToken at the last token of the type (does NOT advance beyond it).
func (p *Parser) parseTypePrimary() ast.Expression {
	switch p.currentToken.TokenKind {
	case token.STRUCT:
		return p.parseStructType()

	case token.LBRACE:
		return p.parseRecordType()

	case token.LBRACK:
		return p.parseArrayType()

	case token.LPAREN:
		openToken := p.currentToken
		if p.peekTokenIs(token.RPAREN) {
			p.nextToken() // move to ')'
			if p.peekTokenIs(token.ARROW) {
				// Nullary function type: () -> R
				p.nextToken() // move to '->'
				p.nextToken() // move to return type
				returnType := p.parseTypeExpression()
				if returnType == nil {
					return nil
				}
				return p.parseFunctionTypeRow(&ast.FunctionTypeExpression{Token: openToken, Return: returnType})
			}
			// Unit type: ()
			return &ast.Identifier{
				Token: openToken,
				Value: "()",
			}
		}
		// Parenthesized type (T), or function type (T1, T2, ...) -> R.
		p.nextToken() // move to inner type
		inner := p.parseTypeExpression()
		if inner == nil {
			return nil
		}
		parameters := []ast.Expression{inner}
		for p.peekTokenIs(token.COMMA) {
			p.nextToken() // move to ','
			p.nextToken() // move to next type
			next := p.parseTypeExpression()
			if next == nil {
				return nil
			}
			parameters = append(parameters, next)
		}
		if !p.expectPeek(token.RPAREN) {
			return nil
		}
		if p.peekTokenIs(token.ARROW) {
			p.nextToken() // move to '->'
			p.nextToken() // move to return type
			returnType := p.parseTypeExpression()
			if returnType == nil {
				return nil
			}
			return p.parseFunctionTypeRow(&ast.FunctionTypeExpression{Token: openToken, Parameters: parameters, Return: returnType})
		}
		if len(parameters) > 1 {
			p.addCodedErrorAtToken(&p.currentToken, CodeUnexpectedToken, "a parenthesized type list must be a function type: (T1, T2) -> R")
			return nil
		}
		// currentToken is ')', last token of the type
		return inner

	case token.TYPE:
		// `type` as a member type: an abstract type member of an import
		// signature shape (docs/spec/83-modules.md section 6.3). The type
		// checker rejects it anywhere else.
		return &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal}

	case token.IDENT:
		ident := &ast.Identifier{
			Token: p.currentToken,
			Value: p.currentToken.Literal,
		}
		// Qualified library type: c.Int32, c.Ptr, ... (docs/spec/92-ffi.md
		// section 2.1). The dotted name stays one identifier; the type
		// checker resolves the library member.
		if p.peekTokenIs(token.DOT) {
			p.nextToken() // move to '.'
			if !p.expectPeek(token.IDENT) {
				return nil
			}
			ident.Value = ident.Value + "." + p.currentToken.Literal
			// A qualified package type may still take type arguments
			// (pkg.Ring[u8, 8]); fall through to the generic check.
		}
		// Check if this is a generic type: Name[TypeArg1, TypeArg2, ...]
		if p.peekTokenIs(token.LBRACK) {
			p.nextToken() // move to '['
			arguments := 0
			typeArgs, ok := p.parseDelimited[ast.Expression](
				token.LBRACK,
				token.RBRACK,
				token.COMMA,
				false,
				func() (ast.Expression, bool) {
					// The application of an argument holds the application
					// of the one before it (the loop below): each further
					// argument is one more level.
					if arguments++; arguments > 1 && !p.deepen(&p.currentToken) {
						return nil, false
					}
					// Const parameters: integer literals are type arguments
					// (Ring[u8, 16] — docs/spec/20-types.md). A literal
					// that does not parse is a failed item.
					if p.currentTokenIs(token.INT) {
						arg := p.parseIntegerLiteral()
						return arg, arg != nil
					}
					arg := p.parseTypeExpression()
					return arg, arg != nil
				},
			)
			if !ok {
				return nil
			}

			var result ast.Expression = ident
			for _, arg := range typeArgs {
				result = &ast.IndexExpression{
					TypeForm: ast.IndexGenericType,
					Token:    p.currentToken,
					Left:     result,
					Index:    arg,
				}
			}
			return result
		}
		// Not a generic type - return identifier as-is
		// We do NOT advance here; caller/intersection loop
		// can decide when to step past the type.
		return ident

	default:
		p.addCodedErrorAtToken(&p.currentToken, CodeExpectedType, "unexpected token in type expression: "+describeToken(p.currentToken))
		return nil
	}
}

// parseRecordType parses a record *type*: { field: Type, field2: Type2, ... }
// Contract: Assumes currentToken is '{', consumes the closing '}' and leaves currentToken past it.
func (p *Parser) parseRecordType() ast.Expression {
	record := &ast.RecordLiteral{
		Token:  p.currentToken, // '{'
		Fields: make(map[string]ast.Expression),
	}

	// currentToken is '{'. Look ahead:
	if p.peekTokenIs(token.RBRACE) {
		p.nextToken() // move to '}'
		record.EndToken = p.currentToken
		// Leave currentToken at '}' (contract: parseTypePrimary leaves currentToken at last token)
		return record
	}

	// Move to first field name or row variable.
	p.nextToken() // currentToken should be IDENT, RBRACE, or COMMA (leading comma)
	if p.currentTokenIs(token.IDENT) && p.peekTokenIs(token.PIPE) {
		record.Extension = &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal}
		p.nextToken() // move to |
		p.nextToken() // move to first required field
	}

	for {
		// Skip leading comma if present (allows: { , A: u32, B: u32 })
		if p.currentTokenIs(token.COMMA) {
			p.nextToken() // consume leading comma
		}

		// Check for closing brace (allows trailing comma: { A: u32, B: u32, })
		if p.currentTokenIs(token.RBRACE) {
			record.EndToken = p.currentToken
			// Leave currentToken at '}' (contract: parseTypePrimary leaves currentToken at last token)
			break
		}

		if !p.currentTokenIs(token.IDENT) {
			p.currentError(token.IDENT)
			return nil
		}
		// Grouped field names share one type: { a, b: u8 } declares both a
		// and b as u8, in written order (docs/spec/40-records.md §1). A bare
		// name followed by ',' has no other reading in type position.
		fieldTokens := []token.Token{p.currentToken}
		for p.peekTokenIs(token.COMMA) {
			p.nextToken() // to ','
			if !p.expectPeek(token.IDENT) {
				return nil
			}
			fieldTokens = append(fieldTokens, p.currentToken)
		}

		// Optional per-field spec, mirroring the struct clause:
		// id(align: 8, json: "user_id"): u64. `align` is the reserved
		// representation key; every other name must be a declared tag
		// schema (checked by the typechecker — unknown namespaces are
		// errors, never silent metadata). Packing is a property of
		// placement BETWEEN fields, so it belongs to the container.
		var fieldAlign uint32
		var fieldTags []ast.FieldTag
		if p.peekTokenIs(token.LPAREN) {
			p.nextToken() // to (
			align, tags, ok := p.parseFieldSpec()
			if !ok {
				return nil
			}
			fieldAlign = align
			fieldTags = tags
			// parseFieldSpec leaves the cursor after ')'.
			if !p.currentTokenIs(token.COLON) {
				p.currentError(token.COLON)
				return nil
			}
		} else if !p.expectPeek(token.COLON) {
			return nil
		}

		p.nextToken() // move to first token of field type
		fieldType := p.parseTypeExpression()
		if fieldType == nil {
			return nil
		}
		// A shared type member of a signature: `Key: type = u64`
		// (docs/spec/83-modules.md section 6.3).
		var manifest ast.Expression
		if kind, isKind := fieldType.(*ast.Identifier); isKind && kind.Value == "type" && p.peekTokenIs(token.ASSIGN) {
			p.nextToken() // to '='
			p.nextToken() // to the shared type
			manifest = p.parseTypeExpression()
			if manifest == nil {
				return nil
			}
		}
		for _, fieldToken := range fieldTokens {
			if !record.AddField(fieldToken, fieldToken.Literal, fieldType) {
				p.addErrorAtCurrentToken(fmt.Sprintf("duplicate record field %q", fieldToken.Literal))
				return nil
			}
			record.FieldOrder[len(record.FieldOrder)-1].Manifest = manifest
			// The declared alignment and tags ride on the ordered entry
			// AddField just appended; AddField's proven construction
			// contract (Oak.SemanticRecord) covers name/value, not
			// representation or metadata.
			record.FieldOrder[len(record.FieldOrder)-1].Align = fieldAlign
			record.FieldOrder[len(record.FieldOrder)-1].Tags = fieldTags
		}

		// parseTypeExpression() leaves currentToken at the last token of the field type.
		// For simple types like "u32", that's the identifier itself.
		// Next token should be ',' or '}' or another IDENT (for next field without comma).
		// We need to advance past the type to see what's next.
		p.nextToken() // advance past the type expression

		if p.currentTokenIs(token.COMMA) {
			p.nextToken() // move past ','
			// Continue loop - will handle leading comma on next iteration if present
			continue
		}

		if p.currentTokenIs(token.RBRACE) {
			record.EndToken = p.currentToken
			// Leave currentToken at '}' (contract: parseTypePrimary leaves currentToken at last token)
			break
		}

		// Allow fields without commas (newline-separated): { A: u32\n B: u32 }
		// If next token is IDENT, it's the next field name
		if p.currentTokenIs(token.IDENT) {
			// Continue loop - currentToken is already the next field name
			continue
		}

		// Anything else is a syntax error
		p.currentError(token.RBRACE)
		return nil
	}

	// After the loop, currentToken should be at the closing brace
	// (parseRecordType contract: leaves currentToken at '}' - last token of the type)
	// This matches the contract of parseTypePrimary/parseTypeExpression
	if !p.currentTokenIs(token.RBRACE) {
		// This shouldn't happen - we should have broken out of the loop when we saw '}'
		p.addErrorAtCurrentToken("parseRecordType: expected closing brace")
		return nil
	}
	record.EndToken = p.currentToken

	return record
}

// Parse struct type: struct{ field: Type, ... } with an optional declared
// layout spec: struct(packed) { ... }, struct(align: 64) { ... },
// struct(packed, align: 4) { ... } (docs/spec/40-records.md).
func (p *Parser) parseStructType() ast.Expression {
	// currentToken is STRUCT
	structToken := p.currentToken
	p.nextToken() // consume struct

	var layout *ast.RecordLayoutSpec
	if p.currentTokenIs(token.LPAREN) {
		layout = p.parseRecordLayoutSpec()
		if layout == nil {
			return nil
		}
	}

	// Expect opening brace
	if !p.currentTokenIs(token.LBRACE) {
		p.currentError(token.LBRACE)
		return nil
	}

	// Parse the record type (struct uses same syntax as record types)
	record := p.parseRecordType()
	if record == nil {
		return nil
	}

	// Mark this as a struct type by wrapping it or adding metadata
	// For now, we'll use the same RecordLiteral AST node but the STRUCT token
	// indicates it's a struct type
	if rl, ok := record.(*ast.RecordLiteral); ok {
		rl.Token = structToken // Use struct token instead of brace token
		rl.Layout = layout
	}
	return record
}

// parseFieldSpec parses the parenthesized per-field clause: `align: N`
// (reserved representation key) and `namespace: value` tag entries,
// comma-separated. Leaves the cursor after ')'.
func (p *Parser) parseFieldSpec() (uint32, []ast.FieldTag, bool) {
	var align uint32
	var tags []ast.FieldTag
	seen := map[string]bool{}
	p.nextToken() // consume (
	for {
		if !p.currentTokenIs(token.IDENT) {
			p.addErrorAtCurrentToken("expected 'align' or a tag namespace in field spec")
			return 0, nil, false
		}
		switch p.currentToken.Literal {
		case "packed":
			p.addErrorAtCurrentToken("'packed' is a struct-level spec: padding lives between fields; use a nested struct(packed) for a dense region")
			return 0, nil, false
		case "align":
			if align != 0 {
				p.addErrorAtCurrentToken("duplicate 'align' in field spec")
				return 0, nil, false
			}
			if !p.peekTokenIs(token.COLON) {
				p.addErrorAtCurrentToken("expected ':' after 'align' in field spec")
				return 0, nil, false
			}
			p.nextToken() // to :
			if !p.peekTokenIs(token.INT) {
				p.addErrorAtCurrentToken("expected integer alignment after 'align:'")
				return 0, nil, false
			}
			p.nextToken() // to the integer
			value, err := strconv.ParseUint(p.currentToken.Literal, 10, 32)
			if err != nil || value == 0 || value&(value-1) != 0 {
				p.addErrorAtCurrentToken("field alignment must be a nonzero power-of-two u32")
				return 0, nil, false
			}
			align = uint32(value)
			p.nextToken()
		default:
			namespace := p.currentToken
			name := namespace.Literal
			// A tag schema of an imported package: alias.schema
			// (docs/spec/83-modules.md section 6.8).
			if p.peekTokenIs(token.DOT) {
				p.nextToken()
				if !p.expectPeek(token.IDENT) {
					return 0, nil, false
				}
				name = name + "." + p.currentToken.Literal
			}
			if seen[name] {
				p.addErrorAtCurrentToken(fmt.Sprintf("duplicate tag namespace %q in field spec", name))
				return 0, nil, false
			}
			seen[name] = true
			if !p.expectPeek(token.COLON) {
				return 0, nil, false
			}
			p.nextToken() // to the value
			value := p.parseFieldTagValue()
			if value == nil {
				return 0, nil, false
			}
			tags = append(tags, ast.FieldTag{Token: namespace, Name: name, Value: value})
			p.nextToken() // past the value's last token
		}
		if p.currentTokenIs(token.COMMA) {
			p.nextToken()
			continue
		}
		break
	}
	if !p.currentTokenIs(token.RPAREN) {
		p.currentError(token.RPAREN)
		return 0, nil, false
	}
	p.nextToken() // consume )
	return align, tags, true
}

// parseTagDeclarationFromName parses a tag schema declaration after the
// name and ':' were consumed: json: tag = { name: string, omit: Bool }.
// currentToken sits on the contextual `tag` identifier.
func (p *Parser) parseTagDeclarationFromName(name *ast.Identifier) *ast.TagDeclaration {
	decl := &ast.TagDeclaration{Token: name.Token, Name: name}
	p.nextToken() // consume `tag`; currentToken is '='
	if !p.currentTokenIs(token.ASSIGN) {
		p.currentError(token.ASSIGN)
		return nil
	}
	p.nextToken() // to '{'
	if !p.currentTokenIs(token.LBRACE) {
		p.currentError(token.LBRACE)
		return nil
	}
	schema := p.parseRecordType()
	if schema == nil {
		return nil
	}
	recordLit, isRecord := schema.(*ast.RecordLiteral)
	if !isRecord || len(recordLit.FieldOrder) == 0 {
		p.addErrorAtCurrentToken("tag schema requires at least one field")
		return nil
	}
	decl.Schema = recordLit
	decl.EndToken = recordLit.EndToken
	return decl
}

// parseLiteralsDeclarationFromName parses the body of `Name: literals = {
// "a", "b" }`: string literals separated by commas or newlines. The cursor
// is on `literals`. Structure only: the compiler checks the set (at least
// one literal, every literal at least three bytes, no duplicates).
func (p *Parser) parseLiteralsDeclarationFromName(name *ast.Identifier) *ast.LiteralsDeclaration {
	decl := &ast.LiteralsDeclaration{Token: name.Token, Name: name}
	p.nextToken() // consume `literals`; currentToken is '='
	if !p.currentTokenIs(token.ASSIGN) {
		p.currentError(token.ASSIGN)
		return nil
	}
	p.nextToken() // to '{'
	if !p.currentTokenIs(token.LBRACE) {
		p.currentError(token.LBRACE)
		return nil
	}
	p.nextToken() // first literal, or '}'
	for {
		for p.currentTokenIs(token.COMMA) || p.currentTokenIs(token.SEMI) {
			p.nextToken()
		}
		if p.currentTokenIs(token.RBRACE) {
			decl.EndToken = p.currentToken
			break
		}
		if p.currentTokenIs(token.EOF) {
			p.addErrorAtCurrentToken("literals declaration is missing its closing brace")
			return nil
		}
		if !p.currentTokenIs(token.STRING) {
			p.addErrorAtCurrentToken("literals entries are string literals")
			return nil
		}
		decl.Literals = append(decl.Literals, &ast.StringLiteral{Token: p.currentToken, Value: p.currentToken.Literal})
		p.nextToken()
	}
	return decl
}

// parseProtocolDeclarationFromName parses the body of `Name: protocol = {
// ... }`: `resource T`, `initial S`, and transition lines
// `name(param: T)?: From -> To (via callable)?`, separated by newlines or
// commas. The cursor is on `protocol`. Structure only: states are the
// names the transitions and `initial` mention, and the compiler checks
// that the initial state exists and that names are unique.
// parseConcurrentDeclarationFromName parses the clauses of a concurrent
// test: `setup { ... }` and `check { ... }` at most once each, and at least
// two `thread { ... }` bodies, in any order.
func (p *Parser) parseConcurrentDeclarationFromName(name *ast.Identifier) *ast.ConcurrentDeclaration {
	decl := &ast.ConcurrentDeclaration{Token: name.Token, Name: name}
	p.nextToken() // consume `concurrent`; currentToken is '{'
	p.nextToken() // first clause, or '}'
	for {
		for p.currentTokenIs(token.COMMA) || p.currentTokenIs(token.SEMI) {
			p.nextToken()
		}
		if p.currentTokenIs(token.RBRACE) {
			decl.EndToken = p.currentToken
			break
		}
		if p.currentTokenIs(token.EOF) {
			p.addErrorAtCurrentToken("concurrent test is missing its closing brace")
			return nil
		}
		clause := p.currentToken
		if !p.currentTokenIs(token.IDENT) || !p.peekTokenIs(token.LBRACE) {
			p.addErrorAtCurrentToken("a concurrent test's clauses are `setup { ... }`, `thread { ... }` and `check { ... }`")
			return nil
		}
		p.nextToken() // '{'
		block := p.parseBlockStatement()
		switch clause.Literal {
		case "setup":
			if decl.Setup != nil {
				p.addErrorAtToken(&clause, "a concurrent test has at most one setup clause")
				return nil
			}
			decl.Setup = block
		case "thread":
			decl.Threads = append(decl.Threads, block)
		case "check":
			if decl.Check != nil {
				p.addErrorAtToken(&clause, "a concurrent test has at most one check clause")
				return nil
			}
			decl.Check = block
		default:
			p.addErrorAtToken(&clause, "a concurrent test's clauses are `setup { ... }`, `thread { ... }` and `check { ... }`")
			return nil
		}
		p.nextToken() // past the clause's '}'
	}
	if len(decl.Threads) < 2 {
		p.addErrorAtToken(&decl.Token, "a concurrent test runs at least two threads")
		return nil
	}
	return decl
}

func (p *Parser) parseProtocolDeclarationFromName(name *ast.Identifier) *ast.ProtocolDeclaration {
	decl := &ast.ProtocolDeclaration{Token: name.Token, Name: name}
	p.nextToken() // consume `protocol`; currentToken is '='
	if !p.currentTokenIs(token.ASSIGN) {
		p.currentError(token.ASSIGN)
		return nil
	}
	p.nextToken() // to '{'
	if !p.currentTokenIs(token.LBRACE) {
		p.currentError(token.LBRACE)
		return nil
	}
	p.nextToken() // first entry, or '}'
	for {
		for p.currentTokenIs(token.COMMA) || p.currentTokenIs(token.SEMI) {
			p.nextToken()
		}
		if p.currentTokenIs(token.RBRACE) {
			decl.EndToken = p.currentToken
			break
		}
		if p.currentTokenIs(token.EOF) {
			p.addErrorAtCurrentToken("protocol declaration is missing its closing brace")
			return nil
		}
		if !p.currentTokenIs(token.IDENT) {
			p.addErrorAtCurrentToken("protocol entries are `resource T`, `initial S`, `fair step`, `eventually S`, or `name: From -> To`")
			return nil
		}
		switch p.currentToken.Literal {
		case "fair", "strongly":
			// `fair step` / `strongly fair step` (docs/spec/112-protocols.md
			// section 1): a fairness assumption on one step.
			fairness := &ast.ProtocolFairness{Token: p.currentToken}
			if p.currentToken.Literal == "strongly" {
				fairness.Strong = true
				if !p.peekTokenIs(token.IDENT) || p.peekToken.Literal != "fair" {
					p.addErrorAtCurrentToken("`strongly` is followed by `fair step`")
					return nil
				}
				p.nextToken()
			}
			if !p.expectPeek(token.IDENT) {
				return nil
			}
			fairness.Step = &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal}
			decl.Fairness = append(decl.Fairness, fairness)
			p.nextToken()
		case "eventually":
			// `eventually target` / `eventually from -> target`: a liveness
			// property over states or data.
			liveness := &ast.ProtocolLiveness{Token: p.currentToken}
			p.nextToken()
			liveness.Target = p.parseRequiredExpression(LOWEST, p.currentToken, "expected a state or a condition after 'eventually'")
			if liveness.Target == nil {
				return nil
			}
			if p.peekTokenIs(token.ARROW) {
				p.nextToken() // ->
				p.nextToken() // first token of the target
				liveness.From = liveness.Target
				liveness.Target = p.parseRequiredExpression(LOWEST, p.currentToken, "expected a state or a condition after '->'")
				if liveness.Target == nil {
					return nil
				}
			}
			decl.Liveness = append(decl.Liveness, liveness)
			p.nextToken()
		case "data", "init":
			keyword := p.currentToken.Literal
			if !p.expectPeek(token.LBRACE) {
				return nil
			}
			if keyword == "data" {
				if decl.Data != nil {
					p.addErrorAtCurrentToken("protocol declares its data record once")
					return nil
				}
				shape := p.parseRecordType()
				record, ok := shape.(*ast.RecordLiteral)
				if !ok || record == nil {
					return nil
				}
				decl.Data = record
			} else {
				if decl.Init != nil {
					p.addErrorAtCurrentToken("protocol declares its initial data once")
					return nil
				}
				values := p.parseRecordLiteral()
				record, ok := values.(*ast.RecordLiteral)
				if !ok || record == nil {
					return nil
				}
				decl.Init = record
			}
			p.nextToken()
		case "fact":
			// `fact F = A | B`: a further phantom index of a typestate-indexed
			// resource and the closed set of markers it ranges over
			// (docs/spec/112-protocols.md section 5a).
			fact := &ast.ProtocolFact{Token: p.currentToken}
			if !p.expectPeek(token.IDENT) {
				return nil
			}
			fact.Name = &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal}
			if !p.expectPeek(token.ASSIGN) {
				return nil
			}
			for {
				if !p.expectPeek(token.IDENT) {
					return nil
				}
				fact.Markers = append(fact.Markers, &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal})
				if !p.peekTokenIs(token.PIPE) {
					break
				}
				p.nextToken() // |
			}
			decl.Facts = append(decl.Facts, fact)
			p.nextToken()
		case "resource", "initial":
			keyword := p.currentToken.Literal
			if !p.expectPeek(token.IDENT) {
				return nil
			}
			ident := &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal}
			if keyword == "resource" {
				decl.Resources = append(decl.Resources, ident)
			} else {
				if decl.Initial != nil {
					p.addErrorAtCurrentToken("protocol declares its initial state once")
					return nil
				}
				decl.Initial = ident
			}
			p.nextToken()
		default:
			transition := &ast.ProtocolTransition{Token: p.currentToken, Name: &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal}}
			if p.peekTokenIs(token.LPAREN) {
				p.nextToken() // (
				if !p.expectPeek(token.IDENT) {
					return nil
				}
				param := &ast.FunctionParameter{Token: p.currentToken, Name: &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal}}
				if !p.expectPeek(token.COLON) {
					return nil
				}
				p.nextToken()
				param.Type = p.parseTypeExpression()
				if param.Type == nil {
					return nil
				}
				if !p.expectPeek(token.RPAREN) {
					return nil
				}
				transition.Param = param
			}
			if !p.expectPeek(token.COLON) {
				return nil
			}
			if !p.expectPeek(token.IDENT) {
				return nil
			}
			transition.From = &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal}
			if !p.expectPeek(token.ARROW) {
				return nil
			}
			if !p.expectPeek(token.IDENT) {
				return nil
			}
			transition.To = &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal}
			if p.peekTokenIs(token.IDENT) && p.peekToken.Literal == "when" {
				p.nextToken() // when
				p.nextToken() // first token of the guard
				transition.Guard = p.parseRequiredExpression(LOWEST, p.currentToken, "expected a guard after 'when'")
				if transition.Guard == nil {
					return nil
				}
			}
			if p.peekTokenIs(token.IDENT) && p.peekToken.Literal == "then" {
				p.nextToken() // then
				if !p.expectPeek(token.LBRACE) {
					return nil
				}
				transition.Effects = p.parseBlockStatement()
				if transition.Effects == nil {
					return nil
				}
			}
			if p.peekTokenIs(token.IDENT) && p.peekToken.Literal == "via" {
				p.nextToken() // via
				if !p.parseViaClause(transition) {
					return nil
				}
			}
			decl.Transitions = append(decl.Transitions, transition)
			p.nextToken()
		}
	}
	return decl
}

// recordLiteralAhead decides, with the cursor on a statement-position `{`,
// whether the braces hold record syntax rather than a block
// (docs/spec/10-syntax.md section 4c). Record syntax is `IDENT :` followed
// at nesting depth zero by `,` or `}` before any `=`, `:=`, or `;` — a
// block's first statement `x: T = v` reaches `=` first — or `IDENT |`, the
// extensible record type. Anything else (an empty brace, a call, an
// assignment, a `:=` declaration, a nested block) is a block.
func (p *Parser) recordLiteralAhead() bool {
	first := p.peekToken
	if first.TokenKind != token.IDENT {
		return false
	}
	second := p.lookaheadSignificant(2)
	if second.TokenKind == token.PIPE {
		return true
	}
	if second.TokenKind != token.COLON {
		return false
	}
	cursor := p.source
	depth := 0
	for offset := 0; ; offset++ {
		tok := cursor.Peek(offset)
		switch tok.TokenKind {
		case token.TRIVIA, token.COMMENT:
			continue
		case token.LPAREN, token.LBRACK, token.LBRACE:
			depth++
		case token.RPAREN, token.RBRACK:
			depth--
		case token.RBRACE:
			if depth == 0 {
				return true
			}
			depth--
		case token.COMMA:
			if depth == 0 {
				return true
			}
		case token.ASSIGN, token.COLON_ASSIGN, token.SEMI:
			if depth == 0 {
				return false
			}
		case token.EOF:
			return false
		}
	}
}

// parseViaClause parses what follows `via` on a protocol transition line
// (docs/spec/112-protocols.md section 5). The cursor is on `via`; on
// success it rests on the last token of the clause.
//
//	via [unsafe] callable [ '(' entry {',' entry} ')' ] [ ':' result ]
//	callable := IDENT | IDENT '.' IDENT            // a function, or Type.method
//	entry    := mode IDENT                         // a resource parameter, or `receiver`
//	          | IDENT '(' [cmode {',' cmode}] ')' [':' 'fresh']   // a callable contract
//	mode     := 'borrowed' ['mut'] | 'consumed'
//	cmode    := mode | '_'
//	result   := 'fresh' | 'alias' IDENT | 'borrow' ['mut'] IDENT {',' IDENT}
//
// The vocabulary is closed: every word in a mode or result position must
// be one of the words above, so a misspelling is a parse error here rather
// than a silently weaker contract downstream.
func (p *Parser) parseViaClause(transition *ast.ProtocolTransition) bool {
	if p.peekTokenIs(token.UNSAFE) {
		p.nextToken()
		transition.Trusted = true
		transition.TrustedToken = p.currentToken
	}
	if !p.expectPeek(token.IDENT) {
		return false
	}
	transition.Callable = &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal}
	if p.peekTokenIs(token.DOT) {
		p.nextToken() // .
		if !p.expectPeek(token.IDENT) {
			return false
		}
		transition.CallableType = transition.Callable
		transition.Callable = &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal}
	}
	// parseMode reads `borrowed`, `borrowed mut`, or `consumed` at the
	// peek token, or `_` when underscore is admitted; it returns the
	// spelling and whether a word was read.
	parseMode := func(underscore bool) (string, token.Token, bool) {
		if !p.peekTokenIs(token.IDENT) {
			p.peekError(token.IDENT)
			return "", token.Token{}, false
		}
		p.nextToken()
		word := p.currentToken
		switch word.Literal {
		case "borrowed":
			if p.peekTokenIs(token.IDENT) && p.peekToken.Literal == "mut" {
				p.nextToken()
				return "borrowed mut", word, true
			}
			return "borrowed", word, true
		case "consumed":
			return "consumed", word, true
		case "_":
			if underscore {
				return "_", word, true
			}
		}
		expected := "borrowed, borrowed mut, consumed"
		if underscore {
			expected += ", _"
		}
		p.addErrorAtCurrentToken(fmt.Sprintf("via: expected a parameter mode (%s), got %s", expected, word.Literal))
		return "", token.Token{}, false
	}
	if p.peekTokenIs(token.LPAREN) {
		p.nextToken() // (
		for !p.peekTokenIs(token.RPAREN) {
			if !p.peekTokenIs(token.IDENT) {
				p.peekError(token.IDENT)
				return false
			}
			// A parameter name followed by `(` is a callable contract;
			// anything else is a mode word.
			if next := p.lookaheadSignificant(2); next.TokenKind == token.LPAREN {
				p.nextToken() // the parameter name
				entry := &ast.ProtocolParameterMode{Token: p.currentToken, Name: &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal}}
				p.nextToken() // (
				contract := &ast.ProtocolCallableContract{Token: p.currentToken}
				for !p.peekTokenIs(token.RPAREN) {
					mode, word, ok := parseMode(true)
					if !ok {
						return false
					}
					contract.Modes = append(contract.Modes, mode)
					contract.ModeTokens = append(contract.ModeTokens, word)
					if p.peekTokenIs(token.COMMA) {
						p.nextToken()
					} else if !p.peekTokenIs(token.RPAREN) {
						p.peekError(token.RPAREN)
						return false
					}
				}
				p.nextToken() // )
				if p.peekTokenIs(token.COLON) {
					p.nextToken() // :
					if !p.expectPeek(token.IDENT) {
						return false
					}
					if p.currentToken.Literal != "fresh" {
						p.addErrorAtCurrentToken(fmt.Sprintf("via: a callable contract's result is `fresh`, got %s", p.currentToken.Literal))
						return false
					}
					contract.ReturnsFresh = true
				}
				entry.Contract = contract
				transition.Modes = append(transition.Modes, entry)
			} else {
				mode, word, ok := parseMode(false)
				if !ok {
					return false
				}
				entry := &ast.ProtocolParameterMode{Token: word, Mode: mode}
				if !p.expectPeek(token.IDENT) {
					return false
				}
				entry.Name = &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal}
				transition.Modes = append(transition.Modes, entry)
			}
			if p.peekTokenIs(token.COMMA) {
				p.nextToken()
			} else if !p.peekTokenIs(token.RPAREN) {
				p.peekError(token.RPAREN)
				return false
			}
		}
		p.nextToken() // )
	}
	if p.peekTokenIs(token.COLON) {
		p.nextToken() // :
		if !p.expectPeek(token.IDENT) {
			return false
		}
		result := &ast.ProtocolResultClause{Token: p.currentToken, Kind: p.currentToken.Literal}
		switch result.Kind {
		case "fresh":
		case "alias":
			if !p.expectPeek(token.IDENT) {
				return false
			}
			result.Names = append(result.Names, &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal})
		case "borrow":
			if p.peekTokenIs(token.IDENT) && p.peekToken.Literal == "mut" {
				p.nextToken()
				result.Kind = "borrow mut"
			}
			for {
				if !p.expectPeek(token.IDENT) {
					return false
				}
				result.Names = append(result.Names, &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal})
				if !p.peekTokenIs(token.COMMA) {
					break
				}
				p.nextToken() // ,
			}
		default:
			p.addErrorAtCurrentToken(fmt.Sprintf("via: expected a result identity (fresh, alias NAME, borrow NAME, borrow mut NAME), got %s", result.Kind))
			return false
		}
		transition.Result = result
	}
	return true
}

// parseFieldTagValue parses one tag value in a field clause: a bare
// literal (string, integer, true/false — bound to the schema's first
// declared field) or a record literal over schema fields. The closed
// value vocabulary is deliberate: tag values are compile-time data for
// projections, not expressions.
func (p *Parser) parseFieldTagValue() ast.Expression {
	switch p.currentToken.TokenKind {
	case token.STRING:
		return &ast.StringLiteral{Token: p.currentToken, Value: p.currentToken.Literal}
	case token.INT:
		return p.parseIntegerLiteral()
	case token.TRUE, token.FALSE:
		return &ast.Boolean{Token: p.currentToken, Value: p.currentTokenIs(token.TRUE)}
	case token.LBRACE:
		return p.parseRecordLiteral()
	default:
		p.addErrorAtCurrentToken("tag value must be a string, integer, true/false, or a record literal")
		return nil
	}
}

// parseAlignmentFact parses an optional `align N` inside a span or view
// type's brackets, leaving the cursor on the token after it (the `]`). N
// is a nonzero power-of-two u32 literal; 0 means no fact was written.
func (p *Parser) parseAlignmentFact() (uint32, bool) {
	if !(p.currentTokenIs(token.IDENT) && p.currentToken.Literal == "align") {
		return 0, true
	}
	if !p.peekTokenIs(token.INT) {
		p.addErrorAtPeekToken("expected an integer alignment after 'align' in a span or view type")
		return 0, false
	}
	p.nextToken()
	value, err := strconv.ParseUint(p.currentToken.Literal, 10, 32)
	if err != nil || value == 0 || value&(value-1) != 0 {
		p.addErrorAtCurrentToken("a span or view alignment must be a nonzero power-of-two u32")
		return 0, false
	}
	p.nextToken()
	return uint32(value), true
}

// parseRecordLayoutSpec parses the parenthesized layout clause after
// `struct`: comma-separated entries, each the word `packed`, the word
// `no_padding`, or `align: <integer literal>`. Anything else is a parse
// error — the layout vocabulary is closed. On success the cursor sits on
// the token after `)`.
func (p *Parser) parseRecordLayoutSpec() *ast.RecordLayoutSpec {
	spec := &ast.RecordLayoutSpec{}
	p.nextToken() // consume (
	for {
		if !p.currentTokenIs(token.IDENT) {
			p.addErrorAtCurrentToken("expected 'packed', 'no_padding', or 'align' in struct layout spec")
			return nil
		}
		switch p.currentToken.Literal {
		case "packed":
			if spec.Packed {
				p.addErrorAtCurrentToken("duplicate 'packed' in struct layout spec")
				return nil
			}
			spec.Packed = true
			p.nextToken()
		case "no_padding":
			if spec.NoPadding {
				p.addErrorAtCurrentToken("duplicate 'no_padding' in struct layout spec")
				return nil
			}
			spec.NoPadding = true
			p.nextToken()
		case "align":
			if spec.Align != 0 {
				p.addErrorAtCurrentToken("duplicate 'align' in struct layout spec")
				return nil
			}
			if !p.peekTokenIs(token.COLON) {
				p.addErrorAtCurrentToken("expected ':' after 'align' in struct layout spec")
				return nil
			}
			p.nextToken() // to :
			if !p.peekTokenIs(token.INT) {
				p.addErrorAtCurrentToken("expected integer alignment after 'align:'")
				return nil
			}
			p.nextToken() // to the integer
			value, err := strconv.ParseUint(p.currentToken.Literal, 10, 32)
			if err != nil || value == 0 || value&(value-1) != 0 {
				p.addErrorAtCurrentToken("struct alignment must be a nonzero power-of-two u32")
				return nil
			}
			spec.Align = uint32(value)
			p.nextToken()
		default:
			p.addErrorAtCurrentToken("expected 'packed', 'no_padding', or 'align' in struct layout spec")
			return nil
		}
		if p.currentTokenIs(token.COMMA) {
			p.nextToken()
			continue
		}
		break
	}
	if !p.currentTokenIs(token.RPAREN) {
		p.currentError(token.RPAREN)
		return nil
	}
	p.nextToken() // consume )
	return spec
}

// Parse struct literal: struct{ field: value, ... } (value context)
func (p *Parser) parseStructLiteral() ast.Expression {
	// currentToken is STRUCT
	structToken := p.currentToken
	p.nextToken() // consume struct

	// Expect opening brace
	if !p.currentTokenIs(token.LBRACE) {
		p.currentError(token.LBRACE)
		return nil
	}

	// Parse the record literal (struct uses same syntax as record literals)
	record := p.parseRecordLiteral()
	if record == nil {
		return nil
	}

	// Mark this as a struct literal by using the STRUCT token
	if rl, ok := record.(*ast.RecordLiteral); ok {
		rl.Token = structToken // Use struct token instead of brace token
	}
	return record
}

// peekTokenIsArithmetic reports whether the next token is an arithmetic
// operator, the start of a const-arithmetic array length.
func (p *Parser) peekTokenIsArithmetic() bool {
	switch p.peekToken.TokenKind {
	case token.SUM, token.NEG, token.MUL, token.QUO, token.REM:
		return true
	}
	return false
}

// Parse array type: [Type] or [N]Type
func (p *Parser) parseArrayType() ast.Expression {
	// Skip opening bracket (currentToken is [)
	p.nextToken()

	// Check for span type: [*]Type, or [* align N]Type with an alignment
	// fact (docs/spec/50-borrowing.md section 2a).
	if p.currentTokenIs(token.MUL) {
		// This is a span type: [*]Type
		p.nextToken() // consume * - this advances to ] or `align`
		align, ok := p.parseAlignmentFact()
		if !ok {
			return nil
		}
		// Check for closing bracket
		if !p.currentTokenIs(token.RBRACK) {
			p.currentError(token.RBRACK)
			return nil
		}
		p.nextToken() // consume ] - this advances to the element type
		// Now parse the element type
		elementType := p.parseTypeExpression()
		if elementType == nil {
			return nil
		}
		// parseTypeExpression leaves currentToken on the last token of the type.
		// For identifiers, that's the identifier itself.
		// We do NOT advance past it here - let the caller handle token positioning.
		// Return as IndexExpression with "*" identifier for span
		return &ast.IndexExpression{
			TypeForm: ast.IndexArrayType,
			Token:    p.currentToken,
			Left:     elementType,
			Index:    &ast.Identifier{Token: p.currentToken, Value: "*"},
			Align:    align,
		}
	}

	// A view with an alignment fact: [align N]Type. (A symbolic length
	// `[N]T` is an identifier followed by `]`, never by an integer.)
	if p.currentTokenIs(token.IDENT) && p.currentToken.Literal == "align" && p.peekTokenIs(token.INT) {
		align, ok := p.parseAlignmentFact()
		if !ok {
			return nil
		}
		if !p.currentTokenIs(token.RBRACK) {
			p.currentError(token.RBRACK)
			return nil
		}
		p.nextToken()
		elementType := p.parseTypeExpression()
		if elementType == nil {
			return nil
		}
		return &ast.IndexExpression{
			TypeForm: ast.IndexArrayType,
			Token:    p.currentToken,
			Left:     elementType,
			Index:    &ast.Identifier{Token: p.currentToken, Value: ""},
			Align:    align,
		}
	}

	// Arithmetic length: [M*K]T or [N+1]T over const parameters, folded to
	// a literal at instantiation (docs/spec/20-types.md section 11.0). Type
	// position has no literal ambiguity, so the length is an ordinary
	// expression up to the closing bracket.
	if p.currentTokenIs(token.LPAREN) || ((p.currentTokenIs(token.IDENT) || p.currentTokenIs(token.INT)) && p.peekTokenIsArithmetic()) {
		length := p.parseExpression(LOWEST)
		if length == nil || !p.expectPeek(token.RBRACK) {
			return nil
		}
		p.nextToken() // move to the element type
		elementType := p.parseTypeExpression()
		if elementType == nil {
			return nil
		}
		return &ast.IndexExpression{
			TypeForm: ast.IndexArrayType,
			Token:    p.currentToken,
			Left:     elementType,
			Index:    length,
		}
	}

	// Symbolic length: [N]T inside a generic template, where N is a const
	// parameter substituted at instantiation (docs/spec/20-types.md).
	if p.currentTokenIs(token.IDENT) && p.peekTokenIs(token.RBRACK) {
		lengthParam := &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal}
		p.nextToken() // move to ']'
		p.nextToken() // move to the element type
		elementType := p.parseTypeExpression()
		if elementType == nil {
			return nil
		}
		return &ast.IndexExpression{
			TypeForm: ast.IndexArrayType,
			Token:    p.currentToken,
			Left:     elementType,
			Index:    lengthParam,
		}
	}

	// Check for size: [N]Type
	var size *ast.IntegerLiteral
	if p.currentTokenIs(token.INT) {
		// Could be fixed-size array: [N]Type
		// But could also be array literal: [N, ...]
		// Check what comes after the integer
		size, _ = p.parseIntegerLiteral().(*ast.IntegerLiteral)
		if size == nil {
			return nil
		}
		// parseIntegerLiteral doesn't advance, so currentToken is still the INT
		// Check peekToken to see if it's ] (array type) or , (array literal)
		if !p.peekTokenIs(token.RBRACK) {
			// Not an array type. The cursor has moved past '[', so no
			// caller can read these tokens again as a value: a length
			// that ']' does not follow is an error here, never a type
			// that is silently absent.
			p.peekError(token.RBRACK)
			return nil
		}
		// Advance past the integer to get to the closing bracket
		p.nextToken() // advance past the size integer
		// Now currentToken should be ]
	}

	// Check if this is a slice type: []Type (no size, just closing bracket)
	if size == nil && p.currentTokenIs(token.RBRACK) {
		// This is a slice type: []Type
		// We need to advance past ] and then parse the element type
		p.nextToken() // consume ]
		// Now parse the element type
		elementType := p.parseTypeExpression()
		if elementType == nil {
			return nil
		}
		// parseTypeExpression leaves currentToken on the last token of the type.
		// For identifiers, that's the identifier itself.
		// We do NOT advance past it here - let the caller handle token positioning.
		// Return as IndexExpression with empty identifier for slice
		return &ast.IndexExpression{
			TypeForm: ast.IndexArrayType,
			Token:    p.currentToken,
			Left:     elementType,
			Index:    &ast.Identifier{Token: p.currentToken, Value: ""},
		}
	}

	// This is a fixed-size array: [N]Type
	// After parsing the size, currentToken should be the closing bracket ]
	if size != nil {
		// Check for closing bracket after size
		if !p.currentTokenIs(token.RBRACK) {
			// Not an array type - likely an array literal
			// Return nil without error so caller can try parsing as value expression
			return nil
		}
		p.nextToken() // consume ] - this advances to the element type
		// Now currentToken should be the element type (IDENT, LBRACE, or LBRACK)
		elementType := p.parseTypeExpression()
		if elementType == nil {
			return nil
		}
		// parseTypeExpression leaves currentToken on the last token of the type.
		// For identifiers, that's the identifier itself.
		// We do NOT advance past it here - let the caller handle token positioning.
		// Return as IndexExpression with size as IntegerLiteral
		return &ast.IndexExpression{
			TypeForm: ast.IndexArrayType,
			Token:    p.currentToken,
			Left:     elementType,
			Index:    size,
		}
	}

	// Nothing after '[' reads as an array type. As above, the tokens cannot
	// be read again as a value, so the type reports where it stopped.
	if p.currentTokenIs(token.IDENT) {
		// A symbolic length that ']' does not follow.
		p.peekError(token.RBRACK)
	} else {
		p.addCodedErrorAtToken(&p.currentToken, CodeUnexpectedToken, "expected an array length, '*' or ']' after '[' in a type, found "+describeToken(p.currentToken))
	}
	return nil
}

// Parse literal expression (integer, string, or record literal)
func (p *Parser) parseLiteralExpression() ast.Expression {
	switch p.currentToken.TokenKind {
	case token.INT:
		return p.parseIntegerLiteral()
	case token.STRING:
		return p.parseStringLiteral()
	case token.LBRACE:
		return p.parseRecordLiteral()
	default:
		// The token here is the one that is not a literal. Reporting the
		// token after it gave "expected next token to be 'INT', received
		// INT" for `Less: i8 = -1`, at the 1.
		p.addCodedErrorAtToken(&p.currentToken, CodeUnexpectedToken, "expected an integer, a string or a record literal, found "+describeToken(p.currentToken))
		return nil
	}
}

// Record literal: { field: value, ... }
func (p *Parser) parseRecordLiteral() ast.Expression {
	record := &ast.RecordLiteral{
		Token:  p.currentToken,
		Fields: make(map[string]ast.Expression),
	}
	defer p.operatorPipe()()

	// Skip opening brace (currentToken is {)
	p.nextToken()

	// Contract: leaves currentToken ON the closing '}' (the last token of
	// the literal), like every other prefix/infix expression parser — the
	// Pratt loop and statement loop advance past it themselves.

	// Extensible record type: { r | field: Type, ... }.
	if p.currentTokenIs(token.IDENT) && p.peekTokenIs(token.PIPE) {
		record.Extension = &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal}
		p.nextToken()
		p.nextToken()
	}

	// Handle empty record: {}
	if p.currentTokenIs(token.RBRACE) {
		record.EndToken = p.currentToken // } token
		return record
	}

	// Parse fields until closing brace
	for {
		// Skip leading comma if present (allows: { , A: 1, B: 2 })
		if p.currentTokenIs(token.COMMA) {
			p.nextToken() // consume leading comma
		}

		// Check for closing brace (allows trailing comma: { A: 1, B: 2, })
		if p.currentTokenIs(token.RBRACE) {
			record.EndToken = p.currentToken
			break
		}

		// Parse field name (identifier)
		if !p.currentTokenIs(token.IDENT) {
			p.currentError(token.IDENT)
			return nil
		}
		fieldToken := p.currentToken
		fieldName := fieldToken.Literal

		// Expect colon (used for both type annotations and value assignments)
		if !p.expectPeek(token.COLON) {
			return nil
		}

		// Parse field value
		p.nextToken() // Advance past colon to the value
		var fieldValue ast.Expression
		if p.currentTokenIs(token.LPAREN) && p.functionTypeAhead() {
			// A function-typed member of a signature shape declared as
			// `Name: type = { hash: (Key) -> u64 }` (docs/spec/83-modules.md
			// section 6.3): the group is a type, not a value.
			fieldValue = p.parseTypeExpression()
		} else {
			fieldValue = p.parseRequiredExpression(LOWEST, p.currentToken, "expected record field value")
		}
		if fieldValue == nil {
			return nil
		}

		if !record.AddField(fieldToken, fieldName, fieldValue) {
			p.addErrorAtCurrentToken(fmt.Sprintf("duplicate record field %q", fieldName))
			return nil
		}

		// After parseExpression returns:
		// - For simple literals (string, int), currentToken is still the literal token
		//   (prefix parsers don't advance tokens)
		// - peekToken should be the comma or closing brace
		// We need to advance past the expression token to see what's next

		// Advance past the expression's last token
		p.nextToken()

		// Now currentToken should be comma or closing brace
		if p.currentTokenIs(token.COMMA) {
			p.nextToken() // Advance past comma
			// Continue loop - will handle leading comma on next iteration if present
		} else if p.currentTokenIs(token.RBRACE) {
			// We're done - closing brace stays current (contract above)
			record.EndToken = p.currentToken
			break
		} else {
			// The field parser left currentToken on its final token, and we
			// advanced exactly once. A later separator cannot justify silently
			// dropping the unexpected token now at the cursor.
			p.addCodedErrorAtToken(&p.currentToken, CodeUnexpectedToken, "expected ',' or '}' after record field value")
			return nil
		}
	}

	return record
}

// Array literal: [expr1, expr2, ...] or [N]Type{ expr1, expr2, ... }
func (p *Parser) parseArrayLiteral() ast.Expression {
	open := p.currentToken

	// Typed slice literal: []Type{ ... }.
	if p.lookaheadSignificant(1).TokenKind == token.RBRACK &&
		p.lookaheadSignificant(2).TokenKind == token.IDENT &&
		p.lookaheadSignificant(3).TokenKind == token.LBRACE {
		p.nextToken() // ]
		p.nextToken() // element type
		elementType := &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal}
		return p.parseTypedArrayLiteralWithToken(open, nil, elementType)
	}

	// Typed nested array literal: [N][M]Type{ ... } — the element type is
	// itself an array type, parsed by the type grammar.
	if p.lookaheadSignificant(1).TokenKind == token.INT &&
		p.lookaheadSignificant(2).TokenKind == token.RBRACK &&
		p.lookaheadSignificant(3).TokenKind == token.LBRACK {
		p.nextToken() // N
		size, isInt := p.parseIntegerLiteral().(*ast.IntegerLiteral)
		if !isInt {
			return nil
		}
		p.nextToken() // ]
		p.nextToken() // [ opening the element type
		elementType := p.parseArrayType()
		if elementType == nil {
			return nil
		}
		return p.parseTypedArrayLiteralWithToken(open, size, elementType)
	}

	// Typed fixed array literal: [N]Type{ ... }.
	if p.lookaheadSignificant(1).TokenKind == token.INT &&
		p.lookaheadSignificant(2).TokenKind == token.RBRACK &&
		p.lookaheadSignificant(3).TokenKind == token.IDENT &&
		p.lookaheadSignificant(4).TokenKind == token.LBRACE {
		p.nextToken() // N
		sizeExpr := p.parseIntegerLiteral()
		size, ok := sizeExpr.(*ast.IntegerLiteral)
		if !ok || size == nil {
			return nil
		}
		p.nextToken() // ]
		p.nextToken() // element type
		elementType := &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal}
		return p.parseTypedArrayLiteralWithToken(open, size, elementType)
	}

	elements, ok := p.parseDelimited[ast.Expression](
		token.LBRACK,
		token.RBRACK,
		token.COMMA,
		false,
		func() (ast.Expression, bool) {
			element := p.parseExpression(LOWEST)
			return element, element != nil
		},
	)
	if !ok {
		return nil
	}
	return &ast.ArrayLiteral{Token: open, Elements: elements}
}

// Parse type-qualified literal: TypeName{ field: value, ... }
// This is called as an infix handler when we see TypeName {
func (p *Parser) parseTypeQualifiedLiteral(typeName ast.Expression) ast.Expression {
	// typeName is the left expression (the type identifier)
	// currentToken is LBRACE
	typeIdent, ok := typeName.(*ast.Identifier)
	if !ok {
		// A package-qualified type (pkg.Point { ... }, docs/spec/83-modules.md
		// section 3.4): keep the dotted name as one identifier for the
		// module elaborator to resolve, exactly like type position does.
		if access, isAccess := typeName.(*ast.IndexExpression); isAccess && access.Dot {
			base, baseOK := access.Left.(*ast.Identifier)
			member, memberOK := access.Index.(*ast.Identifier)
			if baseOK && memberOK {
				typeIdent = &ast.Identifier{Token: base.Token, Value: base.Value + "." + member.Value}
				ok = true
			}
		}
		if !ok {
			p.addErrorAtCurrentToken("a typed record literal requires a type name before {")
			return nil
		}
	}

	// Parse the record literal inside the braces
	// currentToken is LBRACE, parseRecordLiteral expects currentToken to be LBRACE
	record := p.parseRecordLiteral()
	if record == nil {
		return nil
	}

	// Attach the type name to the record literal
	if rl, ok := record.(*ast.RecordLiteral); ok {
		rl.TypeName = typeIdent
	}

	return record
}

// Parse typed array literal: [N]Type{ expr1, expr2, ... } or []Type{ expr1, expr2, ... }
// size can be nil for slice literals ([]Type{ ... })
// This is a wrapper that should not be called directly - use parseTypedArrayLiteralWithToken instead
// Kept for backward compatibility but will use a fallback token
func (p *Parser) parseTypedArrayLiteral(size *ast.IntegerLiteral, elementType ast.Expression) ast.Expression {
	// Fallback: try to use the element type's token as a reference
	// This is not ideal but maintains backward compatibility
	bracketToken := elementType.(*ast.Identifier).Token
	return p.parseTypedArrayLiteralWithToken(bracketToken, size, elementType)
}

// parseTypedArrayLiteralWithToken is the internal implementation that takes the bracket token
func (p *Parser) parseTypedArrayLiteralWithToken(bracketToken token.Token, size *ast.IntegerLiteral, elementType ast.Expression) ast.Expression {
	defer p.operatorPipe()()
	var index ast.Expression
	if size == nil {
		index = &ast.Identifier{Token: bracketToken, Value: ""}
	} else {
		index = size
	}
	arrayType := &ast.IndexExpression{Token: bracketToken, Left: elementType, Index: index, TypeForm: ast.IndexArrayType}

	if !p.expectPeek(token.LBRACE) {
		return nil
	}
	elements, ok := p.parseDelimited[ast.Expression](
		token.LBRACE,
		token.RBRACE,
		token.COMMA,
		false,
		func() (ast.Expression, bool) {
			element := p.parseExpression(LOWEST)
			return element, element != nil
		},
	)
	if !ok {
		return nil
	}
	return &ast.ArrayLiteral{Token: bracketToken, Elements: elements, Type: arrayType}
}

// Function statement (top-level function or method)
func (p *Parser) parseFunctionStatement() *ast.FunctionStatement {
	stmt := &ast.FunctionStatement{Token: p.currentToken}

	// Parse optional type parameters: fn [T: Reader, U: Writer] name(...)
	if p.peekTokenIs(token.LBRACK) {
		stmt.TypeParams = p.parseTypeParameters()
		if stmt.TypeParams == nil {
			return nil // Error already reported
		}
	}

	// Check if this is a method: fn (recv: Type) method(...)
	// vs regular function: fn name(...)
	if p.peekTokenIs(token.LPAREN) {
		// Look ahead to see if this is a receiver: fn ( ident : type )
		p.nextToken() // consume (
		if !p.expectPeek(token.IDENT) {
			return nil
		}
		// expectPeek consumed the identifier and left it current. Advancing here
		// would skip ':' and corrupt every receiver declaration into a nil AST.
		recvIdentToken := p.currentToken
		if p.peekTokenIs(token.COLON) {
			// This is a receiver: fn (recv: Type)
			receiver := &ast.FunctionParameter{
				Token: recvIdentToken, // Save the IDENT token
				Name:  &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal},
			}
			p.nextToken() // consume :
			p.nextToken() // consume type identifier
			receiver.Type = p.parseTypeExpression()
			if !p.expectPeek(token.RPAREN) || receiver.Type == nil {
				return nil
			}
			stmt.Receiver = receiver
			// Now parse method name
			if !p.expectPeek(token.IDENT) {
				return nil
			}
			stmt.Name = &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal}
		} else {
			// Not a receiver: `fn (name` continues only with ':' and the
			// receiver's type. The '(' and the name are consumed, so this
			// is an error at the token that follows, never a declaration
			// that is silently absent.
			p.peekError(token.COLON)
			return nil
		}
	} else {
		// Regular function: fn name(...)
		if !p.expectPeek(token.IDENT) {
			return nil
		}
		stmt.Name = &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal}
	}

	// Parse parameters
	if !p.expectPeek(token.LPAREN) {
		return nil
	}

	parsed := p.parseFunctionDefinitionWithStyle(stmt.Name, true)
	if parsed == nil {
		return nil
	}
	parsed.Token, parsed.TypeParams, parsed.Receiver = stmt.Token, stmt.TypeParams, stmt.Receiver
	return parsed
}

// parseFunctionParameters parses parameters in literals and interface methods.
func (p *Parser) parseFunctionParameters() []*ast.FunctionParameter {
	params, ok := p.parseDelimited[*ast.FunctionParameter](token.LPAREN, token.RPAREN, token.COMMA, false, func() (*ast.FunctionParameter, bool) {
		param := &ast.FunctionParameter{
			Token: p.currentToken,
			Name:  &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal},
		}
		if !p.expectPeek(token.COLON) {
			return nil, false
		}
		p.nextToken()
		if p.currentTokenIs(token.ELLIPSIS) {
			// Variadic trailing parameter: rest: ...T (the element type).
			param.Variadic = true
			p.nextToken()
		}
		param.Type = p.parseTypeExpression()
		return param, true
	})
	if !ok {
		return nil
	}
	for i, param := range params {
		if param.Type == nil {
			// The type did not parse and said why: no parameter without
			// its type reaches the tree.
			return nil
		}
		if param.Variadic && i != len(params)-1 {
			p.addErrorAtToken(&param.Token, "only the last parameter may be variadic")
			return nil
		}
	}
	return params
}

func (p *Parser) parseTypeParameters() []*ast.TypeParameter {
	if !p.expectPeek(token.LBRACK) {
		return nil
	}
	params, ok := p.parseDelimited[*ast.TypeParameter](token.LBRACK, token.RBRACK, token.COMMA, false, func() (*ast.TypeParameter, bool) {
		param := p.parseTypeParameter()
		return param, param != nil
	})
	if !ok {
		return nil
	}
	return params
}
func (p *Parser) parseTypeParameter() *ast.TypeParameter {
	param := &ast.TypeParameter{
		Token: p.currentToken,
		Name:  &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal},
	}

	// Check for constraint: T: Constraint
	if p.peekTokenIs(token.COLON) {
		p.nextToken() // consume :
		p.nextToken() // consume constraint start

		// Parse constraint expression (can be identifier or intersection)
		constraint := p.parseConstraintExpression()
		if constraint == nil {
			return nil
		}
		param.Constraint = constraint
	}

	return param
}

// parseConstraintExpression parses a constraint: Interface or Interface1 & Interface2 & ...
// This is essentially a type expression that can use intersection
func (p *Parser) parseConstraintExpression() ast.Expression {
	// Start with first interface name
	first := p.parseTypeExpression()
	if first == nil {
		return nil
	}

	// Check for intersection: & Interface2 & ...
	if !p.peekTokenIs(token.AMP) {
		return first
	}

	// Parse intersection: Interface1 & Interface2 & ...
	// We'll represent this as a chain of infix expressions with &
	// For now, parse as a left-associative chain
	left := first
	for p.peekTokenIs(token.AMP) {
		if !p.deepen(&p.peekToken) {
			return nil
		}
		p.nextToken() // consume &
		p.nextToken() // consume next interface name
		right := p.parseTypeExpression()
		if right == nil {
			return nil
		}
		// Create intersection expression
		left = &ast.InfixExpression{
			Token:    p.currentToken,
			Left:     left,
			Operator: "&",
			Right:    right,
		}
	}

	return left
}

// parseTypeExpressionSimple parses a simple type expression (identifier only)
// Used for function parameters and return types
func (p *Parser) parseTypeExpressionSimple() ast.Expression {
	if !p.currentTokenIs(token.IDENT) {
		return nil
	}
	return &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal}
}

// Block expression: { stmt1; stmt2; expr }
// Every statement is retained so downstream checkers and backends see the
// whole body; the block's value is the trailing expression statement.
func (p *Parser) parseBlockExpression() ast.Expression {
	block := p.parseBlockStatement()
	return &ast.BlockExpression{Token: block.Token, Block: block}
}

// While statement
func (p *Parser) parseWhileStatement() *ast.WhileStatement {
	stmt := &ast.WhileStatement{Token: p.currentToken}

	p.nextToken()
	// The condition is a statement header: '{' after it opens the loop
	// body, never a composite literal.
	wasDisabled := p.braceLiteralDisabled
	p.braceLiteralDisabled = true
	stmt.Condition = p.parseRequiredExpression(LOWEST, p.currentToken, "expected a loop condition after 'while'")
	p.braceLiteralDisabled = wasDisabled

	if stmt.Condition == nil || !p.expectPeek(token.LBRACE) {
		return nil
	}

	stmt.Body = p.parseBlockStatement()
	return stmt
}

// Unsafe block
func (p *Parser) parseUnsafeBlock() *ast.UnsafeBlock {
	block := &ast.UnsafeBlock{Token: p.currentToken}

	if !p.expectPeek(token.LBRACE) {
		return nil
	}

	block.Body = p.parseBlockStatement()
	return block
}

// parseREPLCommand parses REPL directives like :exit, :quit, :help
func (p *Parser) parseREPLCommand() *ast.REPLCommand {
	stmt := &ast.REPLCommand{Token: p.currentToken}

	// Expect an identifier after the colon
	if !p.expectPeek(token.IDENT) {
		p.addErrorAtPeekToken("expected REPL command name after ':' (exit, quit, help, clear, reset)")
		return nil
	}

	commandName := p.currentToken.Literal
	// Validate command name
	validCommands := map[string]bool{
		"exit":        true,
		"quit":        true,
		"help":        true,
		"clear":       true,
		"reset":       true,
		"typeof":      true,
		"ptrsize":     true,
		"obligations": true,
		"strict":      true,
		"lean":        true,
		"intsize":     true,
	}
	if !validCommands[commandName] {
		p.addErrorAtCurrentToken(fmt.Sprintf("unknown REPL command: %s (valid: exit, quit, help, clear, reset, typeof, ptrsize, intsize, obligations, strict, lean)", commandName))
		return nil
	}

	stmt.Name = commandName

	// Parse arguments for commands that take them
	if commandName == "ptrsize" || commandName == "intsize" {
		// These commands take an optional integer argument: :ptrsize(32) or :ptrsize()
		if p.peekTokenIs(token.LPAREN) {
			p.nextToken() // consume (
			if p.peekTokenIs(token.RPAREN) {
				// No argument: :ptrsize()
				p.nextToken()                  // consume )
				stmt.Args = []ast.Expression{} // empty args
			} else {
				// Parse integer argument
				p.nextToken() // advance to the integer
				if !p.currentTokenIs(token.INT) {
					p.addErrorAtCurrentToken(fmt.Sprintf("expected integer argument for :%s (e.g., :%s(32) or :%s(64))", commandName, commandName, commandName))
					return nil
				}
				intLit := p.parseIntegerLiteral()
				if intLit == nil {
					return nil
				}
				// Consume closing paren
				if !p.peekTokenIs(token.RPAREN) {
					p.addErrorAtPeekToken("expected ')' after integer argument")
					return nil
				}
				p.nextToken() // consume )
				stmt.Args = []ast.Expression{intLit}
			}
		}
		// If no parens, treat as no-arg version (just print current size)
	} else if commandName == "typeof" {
		if p.peekTokenIs(token.LPAREN) {
			p.nextToken() // consume (
			// typeof() can accept both value expressions and type expressions
			// We need to distinguish between array types and array literals
			// Strategy: try type expression first, but if it fails or positions incorrectly, try value expression
			var expr ast.Expression
			p.nextToken() // advance to the first token of the expression

			// Save initial state for potential reset
			initialToken := p.currentToken
			initialPeek := p.peekToken
			initialErrorCount := p.errorCount

			// Try parsing as type expression if it looks like one
			if p.currentTokenIs(token.LBRACK) || p.currentTokenIs(token.LBRACE) || p.currentTokenIs(token.IDENT) || p.currentTokenIs(token.LPAREN) {
				expr = p.parseTypeExpression()
				newErrorCount := p.errorCount

				// Check if we successfully parsed and are positioned at the closing paren
				if expr != nil && (p.currentTokenIs(token.RPAREN) || p.peekTokenIs(token.RPAREN)) {
					// Success! Advance to closing paren if needed
					if p.peekTokenIs(token.RPAREN) {
						p.nextToken() // advance to )
					}
				} else {
					// Parsing failed or wrong position - this might be a value expression
					// Reset token position and clear any errors from type expression parsing
					expr = nil
					p.currentToken = initialToken
					p.peekToken = initialPeek
					// Remove errors added during failed type expression parsing
					// But keep original errors if any
					// Note: We can't easily rollback diagnostics, so we'll keep them
					// In a more sophisticated implementation, we'd snapshot/restore diagnostics
					_ = newErrorCount
					_ = initialErrorCount
				}
			}

			// If type expression parsing didn't work, try value expression
			if expr == nil {
				expr = p.parseExpression(LOWEST)
				if expr != nil {
					// After parseExpression, currentToken is at the last token of the expression
					// peekToken should be the closing paren. Advance to it if needed.
					if p.peekTokenIs(token.RPAREN) {
						p.nextToken() // advance to )
					}
				}
			}

			if expr == nil {
				p.addErrorAtCurrentToken("expected expression or type in typeof()")
				return nil
			}

			// Now consume the closing paren
			if !p.currentTokenIs(token.RPAREN) {
				p.addErrorAtCurrentToken("expected ')' after expression in typeof()")
				return nil
			}
			p.nextToken() // consume )
			stmt.Args = []ast.Expression{expr}
		}
	}

	return stmt
}

// Match expression: expr ? | pattern -> expr | ...
func (p *Parser) parseMatchExpression(left ast.Expression) ast.Expression {
	match := &ast.MatchExpression{Token: p.currentToken}
	match.Scrutinee = left
	match.Arms = []*ast.MatchArm{}

	// Parse match arms
	if p.peekTokenIs(token.LBRACE) {
		if p.lookaheadSignificant(2).TokenKind == token.PIPE {
			// Braced arm list: ? { | pattern => expr | ... }
			p.nextToken() // consume {
			match.Arms = p.parseMatchArms()
			if !p.expectPeek(token.RBRACE) || match.Arms == nil {
				return nil
			}
		} else {
			// Bool-condition sugar with a block true branch:
			// cond ? { stmts } [| else-branch]
			return p.parseConditionSugarArms(match)
		}
	} else if p.positionalArmsAhead() {
		// Bool-condition sugar: cond ? branch1 | branch2 (and the
		// leading-pipe multiline layout).
		return p.parseConditionSugarArms(match)
	} else {
		// Inline form: ? | pattern -> expr | ...
		match.Arms = p.parseMatchArms()
		if match.Arms == nil {
			// The arms did not parse and said why: no match without arms
			// reaches the tree.
			return nil
		}
	}

	return match
}

// positionalArmsAhead reports whether the arms after '?' are the Bool
// condition sugar (docs/spec/10-syntax.md §3a): patternless branches
// separated by '|'. Detected by scanning the first arm segment — a
// depth-0 '|' before any '->'/'=>' means positional; an arrow means
// pattern arms. Leading pipes (multiline layout) are skipped.
func (p *Parser) positionalArmsAhead() bool {
	depth := 0
	leading := true
	cursor := p.source
	// Walk raw tokens once. A long expression before the separator is
	// still a positional arm, regardless of its length or trivia.
	for offset, tok := 0, p.peekToken; ; offset, tok = offset+1, cursor.Peek(offset) {
		switch tok.TokenKind {
		case token.TRIVIA, token.COMMENT:
			continue
		case token.SEMI:
			if depth == 0 {
				return false
			}
		case token.PIPE:
			if leading {
				continue
			}
			if depth == 0 {
				return true
			}
		case token.ARROW, token.FAT_ARROW:
			if depth == 0 {
				return false
			}
		case token.LPAREN, token.LBRACK, token.LBRACE:
			depth++
		case token.RPAREN, token.RBRACK, token.RBRACE:
			depth--
			if depth < 0 {
				return false
			}
		case token.EOF:
			return false
		}
		leading = false
	}
}

// parseConditionSugarArms parses the Bool-condition sugar into ordinary
// true/false literal arms, so everything downstream sees one match form:
//
//	cond ? branch1 | branch2
//	cond ? | branch1 | branch2   (multiline layout)
//	cond ? { stmts } | { stmts } (block branches; else branch optional)
//
// currentToken is '?'.
func (p *Parser) parseConditionSugarArms(match *ast.MatchExpression) ast.Expression {
	qmark := p.currentToken

	// Multiline layout puts a leading '|' before the true branch.
	if p.peekTokenIs(token.PIPE) {
		p.nextToken()
	}
	trueBody := p.parseConditionBranch()
	if trueBody == nil {
		return nil
	}

	var falseBody ast.Expression
	if p.peekTokenIs(token.PIPE) {
		p.nextToken() // consume '|'
		falseBody = p.parseConditionBranch()
		if falseBody == nil {
			return nil
		}
		// A Bool conditional has two arms. A third bare '|' after them is
		// the classic misreading of a bitwise or inside an arm (F16): it
		// used to parse as an or over the whole conditional. Refuse it and
		// say what to write instead.
		if _, block := falseBody.(*ast.BlockExpression); !block && p.peekTokenIs(token.PIPE) {
			p.addCodedErrorAtToken(&p.peekToken, CodeConditionalThirdArm, "a `?` conditional has two arms and this `|` would start a third: inside a bare arm `|` is the arm separator, so write a bitwise or as `(a | b)` or brace the arm `{ a | b }`")
			return nil
		}
	} else {
		// No else branch: the false arm is an empty (unit) block, so the
		// match stays exhaustive and statement-position use is natural.
		falseBody = &ast.BlockExpression{Token: qmark, Block: &ast.BlockStatement{Token: qmark}}
	}

	match.Arms = []*ast.MatchArm{
		{Token: qmark, Pattern: &ast.LiteralPattern{Token: qmark, Value: &ast.Boolean{Token: qmark, Value: true}}, Body: trueBody},
		{Token: qmark, Pattern: &ast.LiteralPattern{Token: qmark, Value: &ast.Boolean{Token: qmark, Value: false}}, Body: falseBody},
	}
	return match
}

// parseConditionBranch parses one sugar branch: a brace block or an
// expression. currentToken is the token before the branch.
func (p *Parser) parseConditionBranch() ast.Expression {
	if p.peekTokenIs(token.LBRACE) {
		p.nextToken() // move to '{'
		return p.parseBlockExpression()
	}
	p.nextToken() // move to the expression
	p.armDepth++
	defer func() { p.armDepth-- }()
	return p.parseRequiredExpression(LOWEST, p.currentToken, "expected a branch of the '?' conditional")
}

// Parse match arms: | pattern -> expr | pattern2 -> expr2
func (p *Parser) parseMatchArms() []*ast.MatchArm {
	arms := []*ast.MatchArm{}

	// First arm (may or may not have leading |)
	if p.peekTokenIs(token.PIPE) {
		p.nextToken() // consume |
	}

	p.nextToken() // consume pattern token
	pattern := p.parsePattern()
	if pattern == nil {
		return nil
	}

	// The canonical match arrow is =>. The parser also accepts ->.
	if !p.peekTokenIs(token.ARROW) && !p.peekTokenIs(token.FAT_ARROW) {
		p.peekError(token.FAT_ARROW)
		return nil
	}
	p.nextToken() // consume -> or =>
	p.nextToken() // advance to body token

	body := p.parseMatchArmBody()
	if body == nil {
		return nil
	}

	arm := &ast.MatchArm{
		Token:   p.currentToken,
		Pattern: pattern,
		Body:    body,
	}
	arms = append(arms, arm)

	// Parse remaining arms
	for p.peekTokenIs(token.PIPE) {
		p.nextToken() // consume |
		p.nextToken() // consume pattern token
		pattern := p.parsePattern()
		if pattern == nil {
			return nil
		}

		// The canonical match arrow is =>. The parser also accepts ->.
		if !p.peekTokenIs(token.ARROW) && !p.peekTokenIs(token.FAT_ARROW) {
			p.peekError(token.FAT_ARROW)
			return nil
		}
		p.nextToken() // consume -> or =>
		p.nextToken() // advance to body token

		body := p.parseMatchArmBody()
		if body == nil {
			return nil
		}

		arm := &ast.MatchArm{
			Token:   p.currentToken,
			Pattern: pattern,
			Body:    body,
		}
		arms = append(arms, arm)
	}

	return arms
}

// parseMatchArmBody parses one arm body: a brace block (statements, the
// block's trailing expression as its value) or an expression. currentToken
// is the body's first token.
func (p *Parser) parseMatchArmBody() ast.Expression {
	if p.currentTokenIs(token.LBRACE) {
		return p.parseBlockExpression()
	}
	p.armDepth++
	defer func() { p.armDepth-- }()
	return p.parseRequiredExpression(LOWEST, p.currentToken, "expected an arm body after the arrow")
}

// Parse pattern: _ | x | 200 | "string" | .Ok | .Some(x)
//
// It parses the pattern at one more level of nesting (limits.go): the
// payload of a variant pattern comes through here.
func (p *Parser) parsePattern() ast.Pattern {
	outer, ok := p.descend()
	if !ok {
		return nil
	}
	pattern := p.pattern()
	p.ascend(outer)
	return pattern
}

// pattern parses the pattern of the level parsePattern opened.
func (p *Parser) pattern() ast.Pattern {
	// Check for .Variant shorthand (DOT followed by IDENT)
	if p.currentTokenIs(token.DOT) && p.peekTokenIs(token.IDENT) {
		// This is .Variant form - parse as variant pattern
		// We need to create a synthetic token with ".Variant" as the literal
		dotToken := p.currentToken
		p.nextToken() // consume DOT, now currentToken is IDENT
		// Create a variant pattern with the variant name
		pattern := &ast.VariantPattern{Token: dotToken}
		pattern.Variant = &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal}
		// Check for payload: .Some(x)
		if p.peekTokenIs(token.LPAREN) {
			p.nextToken() // consume (
			p.nextToken() // consume pattern
			pattern.Payload = p.parsePattern()
			if !p.expectPeek(token.RPAREN) {
				return nil
			}
		}
		return pattern
	}

	switch p.currentToken.TokenKind {
	case token.IDENT:
		// Could be binding, variant, or Type.Variant
		// Check if this is Type.Variant (IDENT followed by DOT)
		if p.peekTokenIs(token.DOT) {
			// This could be Type.Variant - check if the identifier after DOT is capitalized
			// Save the type name
			typeNameToken := p.currentToken
			p.nextToken() // consume DOT
			if p.peekTokenIs(token.IDENT) {
				// This is Type.Variant form
				p.nextToken() // consume variant IDENT
				pattern := &ast.VariantPattern{Token: typeNameToken}
				pattern.TypeName = &ast.Identifier{Token: typeNameToken, Value: typeNameToken.Literal}
				pattern.Variant = &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal}
				// Check for payload: Type.Some(x)
				if p.peekTokenIs(token.LPAREN) {
					p.nextToken() // consume (
					p.nextToken() // consume pattern
					pattern.Payload = p.parsePattern()
					if !p.expectPeek(token.RPAREN) {
						return nil
					}
				}
				return pattern
			}
			// Not Type.Variant, backtrack (we consumed DOT and IDENT)
			// Actually, we can't easily backtrack, so this is an error
			p.addErrorAtCurrentToken("expected variant name after Type.")
			return nil
		}
		// Not Type.Variant, check if it's a bare variant
		if len(p.currentToken.Literal) > 0 && p.currentToken.Literal[0] >= 'A' && p.currentToken.Literal[0] <= 'Z' {
			// Capitalized identifier treated as variant (bare variant name)
			return p.parseVariantPattern()
		}
		// Binding pattern: x
		return &ast.BindingPattern{
			Token: p.currentToken,
			Name:  &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal},
		}
	case token.TRUE, token.FALSE:
		// Boolean literal patterns for the explicit conditional form:
		// cond ? | true => branch1 | false => branch2
		return &ast.LiteralPattern{
			Token: p.currentToken,
			Value: &ast.Boolean{Token: p.currentToken, Value: p.currentTokenIs(token.TRUE)},
		}
	case token.INT:
		// Literal pattern: 200. A literal that does not parse has said so
		// (OAK-P1006): no pattern without its literal reaches the tree.
		value := p.parseIntegerLiteral()
		if value == nil {
			return nil
		}
		return &ast.LiteralPattern{
			Token: p.currentToken,
			Value: value,
		}
	case token.STRING:
		// Literal pattern: "string"
		return &ast.LiteralPattern{
			Token: p.currentToken,
			Value: p.parseStringLiteral(),
		}
	default:
		// Try wildcard if it's an identifier named "_"
		if p.currentTokenIs(token.IDENT) && p.currentToken.Literal == "_" {
			return &ast.WildcardPattern{Token: p.currentToken}
		}
		// The token here is the one that begins no pattern (`-1 => ...`).
		p.addCodedErrorAtToken(&p.currentToken, CodeUnexpectedToken, "expected a pattern, found "+describeToken(p.currentToken))
		return nil
	}
}

// Variant pattern: .Ok | .Some(x) | Type.Variant
func (p *Parser) parseVariantPattern() ast.Pattern {
	pattern := &ast.VariantPattern{Token: p.currentToken}

	// Handle .Variant or Type.Variant
	var variantName string
	literal := p.currentToken.Literal
	if len(literal) > 0 && literal[0] == '.' {
		// .Variant form
		variantName = literal[1:]
		pattern.Variant = &ast.Identifier{Token: p.currentToken, Value: variantName}
	} else {
		// Might be Type.Variant - check if next token is DOT
		if p.peekTokenIs(token.DOT) {
			// Type.Variant form - store type name and variant name
			typeNameToken := p.currentToken
			pattern.TypeName = &ast.Identifier{Token: typeNameToken, Value: typeNameToken.Literal}
			p.nextToken() // consume DOT
			if !p.currentTokenIs(token.IDENT) {
				p.currentError(token.IDENT)
				return nil
			}
			variantName = p.currentToken.Literal
			pattern.Variant = &ast.Identifier{Token: p.currentToken, Value: variantName}
		} else {
			// Capitalized identifier treated as variant (bare variant name)
			variantName = literal
			pattern.Variant = &ast.Identifier{Token: p.currentToken, Value: variantName}
		}
	}

	// Check for payload: .Some(x) or Type.Some(x)
	if p.peekTokenIs(token.LPAREN) {
		p.nextToken() // consume (
		p.nextToken() // consume pattern
		pattern.Payload = p.parsePattern()
		if !p.expectPeek(token.RPAREN) {
			return nil
		}
	}

	return pattern
}

// bracketGroupPrecedesColon looks ahead, without consuming tokens, from a
// position where currentToken is IDENT and peekToken is '[': it reports
// whether the bracket group closes and is immediately followed by ':' —
// the shape of a generic type definition head (Name[E, Unit]: ...) as opposed
// to an index or slice expression statement (buf[0:8]).
func (p *Parser) bracketGroupPrecedesColon() bool {
	cursor := p.source
	depth := 1 // the '[' already sitting in peekToken
	for offset := 0; ; offset++ {
		tok := cursor.Peek(offset)
		switch tok.TokenKind {
		case token.LBRACK:
			depth++
		case token.RBRACK:
			depth--
			if depth == 0 {
				return significantAt(cursor, offset+1) == token.COLON
			}
		case token.EOF:
			return false
		}
	}
}

// parameterListAhead looks ahead, without consuming tokens, from a position
// where currentToken is '(' after `name:`. It reports whether the group is a
// parameter list — a top-level colon before the matching ')', or an empty
// group whose ')' is followed by a return annotation (':' or '->').
func (p *Parser) parameterListAhead() bool {
	cursor := p.source
	// The token stream position: currentToken is '(', peekToken is the first
	// token inside; cursor.Peek(0) is the token after peekToken.
	if p.peekTokenIs(token.RPAREN) {
		// Empty parameter list only when a return annotation follows.
		next := significantAt(cursor, 0)
		return next == token.COLON || next == token.ARROW
	}
	depth := 1
	if p.peekTokenIs(token.LPAREN) {
		depth++
	}
	if p.peekTokenIs(token.COLON) {
		return true
	}
	// Colons inside nested braces (record literals) or brackets (slices)
	// are not parameter annotations: f(Point { x: 1 }) and f(a[0:2]) are
	// calls, not signatures.
	braceDepth, bracketDepth := 0, 0
	if p.peekTokenIs(token.LBRACE) {
		braceDepth++
	}
	if p.peekTokenIs(token.LBRACK) {
		bracketDepth++
	}
	for offset := 0; ; offset++ {
		tok := cursor.Peek(offset)
		switch tok.TokenKind {
		case token.LPAREN:
			depth++
		case token.RPAREN:
			depth--
			if depth == 0 {
				return false
			}
		case token.LBRACE:
			braceDepth++
		case token.RBRACE:
			braceDepth--
		case token.LBRACK:
			bracketDepth++
		case token.RBRACK:
			bracketDepth--
		case token.COLON:
			if depth == 1 && braceDepth == 0 && bracketDepth == 0 {
				return true
			}
		case token.EOF:
			return false
		}
	}
}

// callableDefinitionAhead reports whether an IDENT-led statement whose next
// token is '(' is a colon-less function definition
// (docs/spec/10-syntax.md §3):
//
//	add(l: u32, r: u32): u32 = l + r
//
// rather than a call statement. The shape requires a parameter annotation
// colon at parenthesis depth 1 (outside nested braces/brackets), or an
// empty list, and a return annotation, '=', or block after the closing
// parenthesis. currentToken is the IDENT; peekToken is '('.
func (p *Parser) callableDefinitionAhead() bool {
	cursor := p.source
	depth := 1
	braceDepth, bracketDepth := 0, 0
	sawAnnotation := false
	for offset := 0; ; offset++ {
		tok := cursor.Peek(offset)
		switch tok.TokenKind {
		case token.LPAREN:
			depth++
		case token.RPAREN:
			depth--
			if depth == 0 {
				// After the parameter list: a definition continues with a
				// return annotation, '=', or a brace block. Nullary shapes
				// require the annotation ('f() = x' and 'f() {' stay
				// expression territory).
				switch significantAt(cursor, offset+1) {
				case token.COLON, token.ARROW:
					return true
				case token.ASSIGN, token.LBRACE:
					return sawAnnotation
				default:
					return false
				}
			}
		case token.LBRACE:
			braceDepth++
		case token.RBRACE:
			braceDepth--
		case token.LBRACK:
			bracketDepth++
		case token.RBRACK:
			bracketDepth--
		case token.COLON:
			if depth == 1 && braceDepth == 0 && bracketDepth == 0 {
				sawAnnotation = true
			}
		case token.EOF:
			return false
		}
	}
}

// parseFunctionDefinitionFromName parses the canonical declaration-form
// function definition. currentToken is '(' of the parameter list. Grouped
// names share one type: (a, b: i32, c: u8). The last group may be variadic.
func (p *Parser) parseFunctionDefinitionFromName(name *ast.Identifier) *ast.FunctionStatement {
	return p.parseFunctionDefinitionWithStyle(name, false)
}

// The legacy fn form admits an unmarked expression body, including (x + 1)
// and (kernel). Recognize its new clause only when a definition or another
// callable clause follows, so an existing parenthesized value stays a value.
func (p *Parser) kernelClauseAhead() bool {
	if p.lookaheadSignificant(2).Literal != "kernel" || p.lookaheadSignificant(3).TokenKind != token.RPAREN {
		return false
	}
	next := p.lookaheadSignificant(4)
	if next.TokenKind == token.ASSIGN || next.TokenKind == token.LBRACE {
		return true
	}
	return next.TokenKind == token.IDENT && (next.Literal == "effects" || next.Literal == "forbids" || next.Literal == "laws" || next.Literal == "dispatch")
}

// parseFunctionDefinitionWithStyle is the shared signature/clause/body grammar.
// The fn compatibility entry requires a result annotation and additionally
// permits its historical bare expression body; declaration form stays unchanged.
func (p *Parser) parseFunctionDefinitionWithStyle(name *ast.Identifier, legacy bool) *ast.FunctionStatement {
	stmt := &ast.FunctionStatement{Token: name.Token, Name: name}

	// Parse parameter groups.
	params := []*ast.FunctionParameter{}
	if !p.peekTokenIs(token.RPAREN) {
		for {
			// Collect the group's names.
			group := []*ast.Identifier{}
			for {
				if !p.expectPeek(token.IDENT) {
					return nil
				}
				group = append(group, &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal})
				if p.peekTokenIs(token.COLON) {
					break
				}
				if !p.expectPeek(token.COMMA) {
					return nil
				}
			}
			if !p.expectPeek(token.COLON) {
				return nil
			}
			p.nextToken()
			variadic := false
			if p.currentTokenIs(token.ELLIPSIS) {
				variadic = true
				p.nextToken()
			}
			groupType := p.parseTypeExpression()
			if groupType == nil {
				return nil
			}
			if variadic && len(group) != 1 {
				p.addErrorAtCurrentToken("a variadic parameter group must name exactly one parameter")
				return nil
			}
			for _, groupName := range group {
				params = append(params, &ast.FunctionParameter{
					Token:    groupName.Token,
					Name:     groupName,
					Type:     groupType,
					Variadic: variadic,
				})
			}
			if p.peekTokenIs(token.RPAREN) {
				break
			}
			if !p.expectPeek(token.COMMA) {
				return nil
			}
		}
	}
	if !p.expectPeek(token.RPAREN) {
		return nil
	}
	for i, param := range params {
		if param.Variadic && i != len(params)-1 {
			p.addErrorAtToken(&param.Token, "only the last parameter may be variadic")
			return nil
		}
	}
	stmt.Parameters = params

	// Return annotation: ':' or '->'.
	if legacy && !p.peekTokenIs(token.COLON) && !p.peekTokenIs(token.ARROW) {
		p.addCodedErrorAtToken(&p.peekToken, CodeUnexpectedToken, "expected ':' or '->' before function return type")
		return nil
	}
	if p.peekTokenIs(token.COLON) || p.peekTokenIs(token.ARROW) {
		p.nextToken()
		p.nextToken()
		stmt.ReturnType = p.parseTypeExpression()
		if stmt.ReturnType == nil {
			return nil
		}
	}

	// Callable declaration clause, not a return-type attribute. Keep the
	// vocabulary closed: no general attributes are introduced here.
	if p.peekTokenIs(token.LPAREN) && (!legacy || p.kernelClauseAhead()) {
		p.nextToken()
		if !p.expectPeek(token.IDENT) {
			return nil
		}
		if p.currentToken.Literal != "kernel" {
			p.addErrorAtCurrentToken("the clause after a callable signature is (kernel)")
			return nil
		}
		if !p.expectPeek(token.RPAREN) {
			return nil
		}
		stmt.Kernel = true
		if p.peekTokenIs(token.LPAREN) {
			p.addErrorAtPeekToken("a function declares one (kernel) clause")
			return nil
		}
	}

	// Effect clauses (docs/spec/60-effects-allocation.md section 2), in
	// either order, each at most once: effects { A.B, ... } forbids { ... }.
	// `effects` and `forbids` are contextual: only this position reads them.
	for p.peekTokenIs(token.IDENT) && (p.peekToken.Literal == "effects" || p.peekToken.Literal == "forbids") && (!legacy || p.lookaheadSignificant(2).TokenKind == token.LBRACE) {
		p.nextToken()
		keyword := p.currentToken.Literal
		if (keyword == "effects" && stmt.EffectsDeclared) || (keyword == "forbids" && stmt.Forbids != nil) {
			p.addErrorAtCurrentToken(fmt.Sprintf("a function declares one %s clause", keyword))
			return nil
		}
		names, ok := p.parseEffectNameList()
		if !ok {
			return nil
		}
		if keyword == "effects" {
			stmt.Effects, stmt.EffectsDeclared = names, true
		} else {
			stmt.Forbids = names
		}
	}

	// Operator laws (docs/spec/10-syntax.md section 14a): `laws { associative,
	// commutative }`, contextual like the effect clauses, at most once.
	if p.peekTokenIs(token.IDENT) && p.peekToken.Literal == "laws" && (!legacy || p.lookaheadSignificant(2).TokenKind == token.LBRACE) {
		p.nextToken()
		if stmt.Laws != nil {
			p.addErrorAtCurrentToken("a function declares one laws clause")
			return nil
		}
		if !p.expectPeek(token.LBRACE) {
			return nil
		}
		stmt.Laws = []*ast.LawClause{}
		for !p.peekTokenIs(token.RBRACE) {
			if !p.expectPeek(token.IDENT) {
				return nil
			}
			law := &ast.LawClause{Name: p.currentToken.Literal}
			// `identity(e)`: the law's element, an ordinary expression.
			if p.peekTokenIs(token.LPAREN) {
				p.nextToken()
				p.nextToken()
				law.Argument = p.parseRequiredExpression(LOWEST, p.currentToken, "expected the law's argument after '('")
				if law.Argument == nil || !p.expectPeek(token.RPAREN) {
					return nil
				}
			}
			stmt.Laws = append(stmt.Laws, law)
			if p.peekTokenIs(token.COMMA) {
				p.nextToken()
			} else if !p.peekTokenIs(token.RBRACE) {
				p.peekError(token.RBRACE)
				return nil
			}
		}
		p.nextToken() // '}'
		if len(stmt.Laws) == 0 {
			p.addErrorAtCurrentToken("a laws clause names at least one law (associative, commutative, identity(e), idempotent)")
			return nil
		}
	}

	// Processor-feature realizations (docs/spec/93-simd.md section 6):
	// `dispatch { sve: f_sve, rvv: f_rvv }`, contextual like the other
	// clauses, at most once; each slot a feature name and a function name.
	if p.peekTokenIs(token.IDENT) && p.peekToken.Literal == "dispatch" && (!legacy || p.lookaheadSignificant(2).TokenKind == token.LBRACE) {
		p.nextToken()
		if stmt.Dispatch != nil {
			p.addErrorAtCurrentToken("a function declares one dispatch clause")
			return nil
		}
		if !p.expectPeek(token.LBRACE) {
			return nil
		}
		stmt.Dispatch = []*ast.DispatchSlot{}
		for !p.peekTokenIs(token.RBRACE) {
			if !p.expectPeek(token.IDENT) {
				return nil
			}
			slot := &ast.DispatchSlot{Token: p.currentToken, Feature: p.currentToken.Literal}
			if !p.expectPeek(token.COLON) || !p.expectPeek(token.IDENT) {
				return nil
			}
			slot.Realization = p.currentToken.Literal
			stmt.Dispatch = append(stmt.Dispatch, slot)
			if p.peekTokenIs(token.COMMA) {
				p.nextToken()
			} else if !p.peekTokenIs(token.RBRACE) {
				p.peekError(token.RBRACE)
				return nil
			}
		}
		p.nextToken() // '}'
		if len(stmt.Dispatch) == 0 {
			p.addErrorAtCurrentToken("a dispatch clause names at least one realization (feature: function)")
			return nil
		}
	}

	leaveReturnScope := p.enterReturnScope()
	defer leaveReturnScope()
	// Body: '= expr', '= { block }', or a brace block.
	if p.peekTokenIs(token.ASSIGN) {
		p.nextToken() // '='
		if p.peekTokenIs(token.LBRACE) {
			p.nextToken()
			// '= {' opens a block body: whole-body anonymous record
			// literals need a named form (docs/spec/10-syntax.md §3).
			stmt.Body = p.parseBlockExpression()
		} else {
			stmt.Body = p.parseAssignedExpression()
		}
	} else if p.peekTokenIs(token.LBRACE) {
		p.nextToken()
		stmt.Body = p.parseBlockExpression()
	} else if legacy && !p.peekTokenIs(token.EOF) && !p.peekTokenIs(token.SEMI) && !p.peekTokenIs(token.RBRACE) {
		p.nextToken()
		stmt.Body = p.parseRequiredExpression(LOWEST, p.currentToken, "expected a function body after the signature")
	} else {
		// Definition-less declaration: the typed interface of a function
		// whose body an asm translation unit provides
		// (docs/spec/94-assembler.md §2). Legality — a unit must exist —
		// is the compilation's to decide, not the parser's.
		stmt.EndToken = p.currentToken
		return stmt
	}
	if stmt.Body == nil {
		return nil
	}
	stmt.EndToken = p.currentToken
	if block, isBlock := stmt.Body.(*ast.BlockExpression); isBlock {
		// A missing annotation is the unit type here (`main: () { … }`).
		p.lowerReturns(block.Block, stmt.ReturnType, true, nil, stmt.Parameters)
	} else if p.sawReturn {
		body := &ast.BlockStatement{Token: stmt.Token, Statements: []ast.Statement{returnExprStmt(stmt.Body)}}
		p.lowerReturns(body, stmt.ReturnType, true, nil, stmt.Parameters)
		stmt.Body = &ast.BlockExpression{Token: stmt.Token, Block: body}
	}
	if symbol, ok := externBindingSymbol(stmt.Body); ok {
		stmt.ExternSymbol = symbol
	}
	return stmt
}

// externBindingSymbol recognizes the extern binding definition shape
// `c.extern("symbol")` (docs/spec/92-ffi.md section 2.3). Validation of the
// symbol and of the signature belongs to the type checker; the parser only
// records the shape.
func externBindingSymbol(body ast.Expression) (string, bool) {
	call, ok := body.(*ast.InvocationExpression)
	if !ok || len(call.Arguments) != 1 {
		return "", false
	}
	access, ok := call.Function.(*ast.IndexExpression)
	if !ok {
		return "", false
	}
	library, ok := access.Left.(*ast.Identifier)
	if !ok || library.Value != "c" {
		return "", false
	}
	member, ok := access.Index.(*ast.Identifier)
	if !ok || member.Value != "extern" {
		return "", false
	}
	symbol, ok := call.Arguments[0].(*ast.StringLiteral)
	if !ok {
		return "", false
	}
	return symbol.Value, true
}

// parseIdentLedStatement handles statements that start with IDENT ":" ...
// This centralizes routing between ADT type definitions and variable declarations.
func (p *Parser) parseIdentLedStatement() ast.Statement {
	// currentToken is IDENT (the name)
	identTok := p.currentToken
	name := &ast.Identifier{Token: identTok, Value: identTok.Literal}

	// Check if this is a generic type definition: Name[E, Unit]: type = ...
	// If peekToken is LBRACK, we need to parse the generic parameters first
	var typeParams []*ast.TypeParameter
	if p.peekTokenIs(token.LBRACK) {
		// This could be either:
		// 1. Generic type definition: Name[E, Unit]: type = ...
		// 2. Generic type application in variable: x: Name[E, Unit] = ...
		// We'll parse it and check what comes after the ]
		typeParams = p.parseTypeParameters()
		if typeParams == nil {
			return nil // Error already reported
		}
		// After parseTypeParameters, currentToken should be on the token after ]
		// For "Name[E, Unit]: type =", that should be COLON
	}

	// Expect colon - this advances currentToken to COLON and peekToken to next token
	if !p.expectPeek(token.COLON) {
		return nil
	}
	// After expectPeek(token.COLON):
	// - currentToken = COLON
	// - peekToken = token after COLON (should be TYPE for "Name: type =")

	// Look at the token *after* ':' by advancing
	p.nextToken()
	// After nextToken():
	// - currentToken = what was peekToken (should be TYPE for "Name: type =")
	// - peekToken = token after that

	// These declaration kinds have no type-parameter contract. Do not route
	// a parsed binder list into an AST that cannot preserve it.
	if len(typeParams) > 0 && p.currentTokenIs(token.IDENT) && p.peekTokenIs(token.ASSIGN) {
		switch p.currentToken.Literal {
		case "tag", "protocol", "literals":
			p.addErrorAtToken(&identTok, fmt.Sprintf("%s declarations do not support type parameters", p.currentToken.Literal))
			return nil
		}
	}

	// Tag schema declaration: json: tag = { name: string }. `tag` is
	// contextual (it stays a legal field/variable name); only the exact
	// shape IDENT ':' tag '=' '{' reads as a declaration.
	if p.currentTokenIs(token.IDENT) && p.currentToken.Literal == "tag" && p.peekTokenIs(token.ASSIGN) {
		// An untyped nil on failure, as for the declarations below: a
		// typed-nil *ast.TagDeclaration would pass the caller's nil check.
		if decl := p.parseTagDeclarationFromName(name); decl != nil {
			return decl
		}
		return nil
	}
	// Protocol declaration: Name: protocol = { ... } (docs/spec/112-protocols.md).
	// `protocol` is contextual too.
	if p.currentTokenIs(token.IDENT) && p.currentToken.Literal == "protocol" && p.peekTokenIs(token.ASSIGN) {
		if decl := p.parseProtocolDeclarationFromName(name); decl != nil {
			return decl
		}
		return nil
	}
	// Literals declaration: Name: literals = { "a", "b" } (docs/spec/113-literals.md).
	// `literals` is contextual too.
	if p.currentTokenIs(token.IDENT) && p.currentToken.Literal == "literals" && p.peekTokenIs(token.ASSIGN) {
		if decl := p.parseLiteralsDeclarationFromName(name); decl != nil {
			return decl
		}
		return nil
	}
	// Concurrent test: Name: concurrent { setup { } thread { } thread { }
	// check { } } (docs/spec/110-testing.md, "Concurrent tests").
	// `concurrent` is contextual: only IDENT ':' concurrent '{' reads as one.
	if p.currentTokenIs(token.IDENT) && p.currentToken.Literal == "concurrent" && p.peekTokenIs(token.LBRACE) {
		if decl := p.parseConcurrentDeclarationFromName(name); decl != nil {
			return decl
		}
		return nil
	}
	// Theorem declaration: name: theorem (params) { Bool }
	// (docs/spec/125-verification.md). `theorem` is contextual: only the
	// shape IDENT ':' theorem '(' reads as one. The parameters are the
	// function grammar's; the result type is Bool and is never written.
	if p.currentTokenIs(token.IDENT) && p.currentToken.Literal == "theorem" && p.peekTokenIs(token.LPAREN) {
		kind := p.currentToken
		p.nextToken()
		fn := p.parseFunctionDefinitionFromName(name)
		if fn == nil {
			return nil
		}
		if fn.ReturnType != nil {
			p.addCodedErrorAtToken(&kind, CodeTheoremForm, "a theorem's result is Bool; it declares no return type")
			return nil
		}
		if fn.Body == nil {
			p.addCodedErrorAtToken(&kind, CodeTheoremForm, "a theorem states a Bool expression; it has no definition-less form")
			return nil
		}
		boolToken := kind
		boolToken.TokenKind = token.IDENT
		boolToken.Literal = "Bool"
		fn.ReturnType = &ast.Identifier{Token: boolToken, Value: "Bool"}
		fn.Theorem = true
		if len(typeParams) > 0 {
			fn.TypeParams = typeParams
		}
		return fn
	}

	// Protocol invariant: name: invariant (params) { Bool } (docs/spec/
	// 125-verification.md section 2a). `invariant` is contextual like
	// `theorem`: only IDENT ':' invariant '(' reads as one. It is a theorem
	// with explicit reachable-state semantics; a plain theorem is universal
	// whatever its parameter types are named.
	if p.currentTokenIs(token.IDENT) && p.currentToken.Literal == "invariant" && p.peekTokenIs(token.LPAREN) {
		kind := p.currentToken
		p.nextToken()
		fn := p.parseFunctionDefinitionFromName(name)
		if fn == nil {
			return nil
		}
		if fn.ReturnType != nil {
			p.addCodedErrorAtToken(&kind, CodeTheoremForm, "an invariant's result is Bool; it declares no return type")
			return nil
		}
		if fn.Body == nil {
			p.addCodedErrorAtToken(&kind, CodeTheoremForm, "an invariant states a Bool expression; it has no definition-less form")
			return nil
		}
		boolToken := kind
		boolToken.TokenKind = token.IDENT
		boolToken.Literal = "Bool"
		fn.ReturnType = &ast.Identifier{Token: boolToken, Value: "Bool"}
		fn.Theorem = true
		fn.Invariant = true
		if len(typeParams) > 0 {
			fn.TypeParams = typeParams
		}
		return fn
	}

	if p.currentTokenIs(token.INTERFACE) {
		if decl := p.parseInterfaceTypeFromName(name, typeParams); decl != nil {
			return decl
		}
		return nil
	}

	if p.currentTokenIs(token.TYPE) {
		// We're in `Name: type = ...` or `Name[E, Unit]: type = ...` - ADT type definition
		adt := p.parseADTTypeFromName(name)
		if adt == nil {
			return nil
		}
		if len(typeParams) > 0 {
			if len(adt.TypeParams) > 0 {
				p.addErrorAtToken(&identTok, "type parameters may appear after the name or after 'type', but not both")
				return nil
			}
			// Attach the type parameters we parsed earlier
			adt.TypeParams = typeParams
		}
		return adt
	}

	// Canonical function definition (docs/spec/10-syntax.md section 3):
	// name: (params): Ret = body  /  name: (params) -> Ret = body.
	// A parenthesized group that is a parameter list (top-level colon inside,
	// or an empty group followed by a return annotation) defines a function;
	// anything else stays a type expression, so variables of function type
	// are unaffected.
	if p.currentTokenIs(token.LPAREN) && p.parameterListAhead() {
		fn := p.parseFunctionDefinitionFromName(name)
		if fn == nil {
			return nil
		}
		if len(typeParams) > 0 {
			fn.TypeParams = typeParams
		}
		return fn
	}

	// We're in `Name: <TypeExpr> (= ...)?` - variable declaration.
	if len(typeParams) > 0 {
		p.addErrorAtToken(&identTok, "value declarations do not support type parameters")
		return nil
	}
	// Safety check: this should never be TYPE at this point
	if p.currentTokenIs(token.TYPE) {
		p.addErrorAtCurrentToken(fmt.Sprintf("parseIdentLedStatement: routing bug - currentToken is TYPE after check, this should not happen for '%s'", name.Value))
		return nil
	}

	// Return an untyped nil on failure: a typed-nil *ast.VariableDeclaration
	// inside the ast.Statement interface would pass callers' nil checks and
	// crash downstream stages.
	if decl := p.parseVarDeclFromNameAndTypeStart(name); decl != nil {
		return decl
	}
	return nil
}

// parseADTTypeFromName parses an ADT type definition starting from the name.
// Assumes currentToken is TYPE (the "type" keyword).
func (p *Parser) parseADTTypeFromName(name *ast.Identifier) *ast.ADTType {
	adt := &ast.ADTType{Token: name.Token, Name: name}

	// We are currently on `type`
	// Check if the name had generic parameters: Name[E, Unit]: type = ...
	// This would have been parsed as a generic type application in parseTypePrimary
	// But we need to extract the type parameters from the name instead
	// For now, we'll check if peekToken is LBRACK (type parameters after 'type')
	// But actually, type parameters come BEFORE the colon: Name[E, Unit]: type = ...
	// So we need to check the name itself - but at this point name is just an Identifier
	// The generic syntax would have been parsed in parseIdentLedStatement before we got here
	// Actually, wait - if we have "Name[E, Unit]: type =", then in parseIdentLedStatement:
	// - currentToken starts as IDENT "Name"
	// - We check peekToken for COLON
	// - But if there's [E, Unit] between Name and :, we need to handle that

	// For now, check if there are type parameters after 'type' keyword
	// This handles: Name: type [T: Constraint] = ... (unusual but possible)
	// But the common case is: Name[T: Constraint]: type = ...
	// Which means we need to parse the [T: Constraint] BEFORE the colon

	// Actually, the issue is that when we have "Name[E, Unit]: type =",
	// parseIdentLedStatement sees "Name" as IDENT, then checks for COLON
	// But there's [E, Unit] between Name and :, so peekToken isn't COLON
	// So it doesn't match the "peekTokenIs(token.COLON)" check!

	// We need to handle: IDENT [ ... ] : type = ...
	// Let me check if the name identifier itself can have generic syntax
	// Actually, in parseIdentLedStatement, we're at IDENT "Name"
	// If peekToken is LBRACK, we should parse the generic part first
	// Then check what comes after the ]

	// For now, parse optional type parameters after 'type' keyword
	// This handles the case: Name: type [T: Constraint] = ... (unusual syntax)
	if p.peekTokenIs(token.LBRACK) {
		adt.TypeParams = p.parseTypeParameters()
		if adt.TypeParams == nil {
			return nil // Error already reported
		}
	}

	// Expect '=' after 'type'
	if !p.expectPeek(token.ASSIGN) {
		return nil
	}

	// Move to first token of body (after the '=' sign)
	p.nextToken()

	// Parse body: record type or variant list
	// Variant list can start with | (optional) or directly with variant name
	// Check for variant list: | Variant1 | Variant2 | ... OR Variant1 | Variant2 | ...
	isVariantList := false
	if p.currentTokenIs(token.PIPE) {
		// Leading pipe - definitely a variant list
		isVariantList = true
	} else if p.currentTokenIs(token.IDENT) && p.peekTokenIs(token.PIPE) {
		// IDENT followed by PIPE - variant list without leading pipe
		isVariantList = true
	} else if p.currentTokenIs(token.IDENT) && p.peekTokenIs(token.COLON) {
		// IDENT followed by COLON - a payload-carrying first variant without
		// a leading pipe: Shape: type = Circle: i32 | Square: i32 | Empty
		// (aliases are bare identifiers, records use braces, so the colon is
		// unambiguous here).
		isVariantList = true
	}

	if isVariantList {
		// Variant list: | Variant1 | Variant2 | ... OR Variant1 | Variant2 | ...
		adt.Variants = []*ast.ADTVariant{}

		// Skip leading pipe if present
		if p.currentTokenIs(token.PIPE) {
			p.nextToken() // consume leading |
		}

		// Parse first variant
		variant := p.parseADTVariant()
		if variant == nil {
			return nil
		}
		adt.Variants = append(adt.Variants, variant)

		// Parse remaining variants while the separator is the next token
		for p.peekTokenIs(token.PIPE) {
			p.nextToken() // consume |
			p.nextToken() // next constructor name
			variant := p.parseADTVariant()
			if variant == nil {
				return nil
			}
			adt.Variants = append(adt.Variants, variant)
		}
	} else if p.currentTokenIs(token.LBRACE) || p.currentTokenIs(token.STRUCT) {
		// Semantic records and concrete structs share product-type parsing. The
		// RecordLiteral AST retains the opening token: LBRACE means semantic shape;
		// STRUCT means a concrete representation policy was explicitly selected.
		recordType := p.parseTypePrimary()
		if recordType == nil {
			return nil
		}
		variant := &ast.ADTVariant{
			Token:   p.currentToken,
			Name:    adt.Name,
			Literal: recordType,
		}
		adt.Variants = []*ast.ADTVariant{variant}
	} else if p.currentTokenIs(token.IDENT) {
		// Could be: TypeName (type alias) or TypeName & RecordType (composition)
		// Use parseTypeExpression which now handles intersections
		typeExpr := p.parseTypeExpression()
		if typeExpr == nil {
			return nil
		}

		// Check if it's an intersection (InfixExpression with &) or a simple type
		if infix, ok := typeExpr.(*ast.InfixExpression); ok && infix.Operator == "&" {
			// Record composition: TypeName & TypeName & { ... }
			// Store composition as a variant with the composition expression
			variant := &ast.ADTVariant{
				Token:   p.currentToken,
				Name:    adt.Name,
				Literal: typeExpr, // Store composition expression
			}
			adt.Variants = []*ast.ADTVariant{variant}
		} else {
			// Type alias: Name: type = OtherType
			variant := &ast.ADTVariant{
				Token:   p.currentToken,
				Name:    adt.Name,
				Payload: typeExpr, // Store type alias target
			}
			adt.Variants = []*ast.ADTVariant{variant}
		}
	} else {
		// Unknown syntax
		p.addCodedErrorAtToken(&p.currentToken, CodeExpectedType, "expected record type, type alias, or variant list after '=', got "+describeToken(p.currentToken))
		return nil
	}

	// Refinement: Name: type = Base where <Bool over value>
	// (docs/spec/20-types.md section 12). `where` is contextual; the base
	// is the single variant's type, whichever branch above read it.
	if len(adt.Variants) == 1 && p.peekToken.Literal == "where" {
		base := adt.Variants[0]
		if base.Payload == nil && base.Literal == nil && base.Name != nil {
			base.Payload = &ast.Identifier{Token: base.Name.Token, Value: base.Name.Value}
			base.Name = adt.Name
		}
		if base.Payload == nil {
			p.addErrorAtCurrentToken("a refinement names a base type before `where`")
			return nil
		}
		p.nextToken()
		p.nextToken()
		adt.Refinement = p.parseRequiredExpression(LOWEST, p.currentToken, "expected a predicate after 'where'")
		if adt.Refinement == nil {
			return nil
		}
		adt.EndToken = p.currentToken
		return adt
	}

	return p.finishTypeDeclaration(adt)
}

// validSectionName admits ELF (.shared) and Mach-O (__DATA,__shared)
// section spellings and nothing that could escape a C string literal.
func validSectionName(name string) bool {
	if name == "" {
		return false
	}
	for _, r := range name {
		switch {
		case r >= 'a' && r <= 'z', r >= 'A' && r <= 'Z', r >= '0' && r <= '9', r == '_', r == '.', r == ',', r == '$':
		default:
			return false
		}
	}
	return true
}

// parseVarDeclFromNameAndTypeStart parses a variable declaration starting from the type.
// Assumes currentToken is the first token of the type expression (after ':').
func (p *Parser) parseVarDeclFromNameAndTypeStart(name *ast.Identifier) *ast.VariableDeclaration {
	stmt := &ast.VariableDeclaration{Token: name.Token, Name: name}

	// Safety check: this should NEVER be called when currentToken is TYPE
	// If it is, routing is broken and we should have called parseADTTypeFromName instead
	if p.currentTokenIs(token.TYPE) {
		p.addErrorAtCurrentToken(fmt.Sprintf("parseVarDeclFromNameAndTypeStart: routing bug - saw TYPE token for variable '%s' at line %d. This should be handled by parseADTTypeFromName", name.Value, p.currentToken.Line))
		return nil
	}

	// Parse type annotation (currentToken is already the first token of the type)
	stmt.Type = p.parseTypeExpression()
	if stmt.Type == nil {
		return nil
	}

	// Optional clause after the type: a placement clause, name: Type
	// (section: "shared") — the section name is validated here so nothing
	// but a plain section spelling can reach generated C — or a measured
	// range, name: Type (measured: lo, hi) (docs/spec/60-effects-allocation.md
	// section 10b), two integer literals, inclusive.
	if p.peekTokenIs(token.LPAREN) {
		p.nextToken() // to (
		if !p.expectPeek(token.IDENT) {
			return nil
		}
		switch p.currentToken.Literal {
		case "section":
			if !p.expectPeek(token.COLON) || !p.expectPeek(token.STRING) {
				return nil
			}
			if !validSectionName(p.currentToken.Literal) {
				p.addErrorAtCurrentToken(fmt.Sprintf("section name %q must match [A-Za-z0-9_.,$]+", p.currentToken.Literal))
				return nil
			}
			stmt.Section = p.currentToken.Literal
		case "threadgroup":
			// Threadgroup memory in a kernel (docs/spec/56-kernels.md
			// section 2a): the clause has no argument.
			stmt.Threadgroup = true
		case "measured":
			if !p.expectPeek(token.COLON) {
				return nil
			}
			lo, ok := p.parseMeasuredBound()
			if !ok || !p.expectPeek(token.COMMA) {
				return nil
			}
			hi, ok := p.parseMeasuredBound()
			if !ok {
				return nil
			}
			stmt.Measured = &ast.MeasuredClause{Lo: lo, Hi: hi}
		default:
			p.addCodedErrorAtToken(&p.currentToken, CodeUnexpectedToken, "the clause after a declaration's type is (section: \"name\"), (measured: lo, hi), or (threadgroup)")
			return nil
		}
		if !p.expectPeek(token.RPAREN) {
			return nil
		}
	}

	// Check for optional assignment
	if p.peekTokenIs(token.ASSIGN) {
		p.nextToken() // consume =
		stmt.Value = p.parseAssignedExpression()
	}

	if p.peekTokenIs(token.SEMI) {
		p.nextToken()
	}

	return stmt
}

// Parse variable declaration: a: type = value or a: type
// This is kept for backward compatibility but should not be called directly
// from parseStatement - use parseIdentLedStatement instead.
func (p *Parser) parseVariableDeclaration() *ast.VariableDeclaration {
	stmt := &ast.VariableDeclaration{Token: p.currentToken}

	// Name is current token (IDENT)
	stmt.Name = &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal}

	// Expect colon
	if !p.expectPeek(token.COLON) {
		return nil
	}

	// Parse type annotation
	p.nextToken()
	stmt.Type = p.parseTypeExpression()

	// Check for optional assignment
	if p.peekTokenIs(token.ASSIGN) {
		p.nextToken() // consume =
		stmt.Value = p.parseAssignedExpression()
	}

	if p.peekTokenIs(token.SEMI) {
		p.nextToken()
	}

	return stmt
}

// parseAssignedExpression requires a value after '=' or ':='. The caller
// owns any optional initializer or block-body syntax; currentToken is the
// assignment token, which anchors a missing-value diagnostic.
func (p *Parser) parseAssignedExpression() ast.Expression {
	assignToken := p.currentToken
	errorsBefore := p.errorCount
	p.nextToken()
	value := p.parseExpression(LOWEST)
	message := "expected value expression after ="
	if assignToken.TokenKind == token.COLON_ASSIGN {
		message = "expected value expression after :="
	}
	return p.requireExpression(value, assignToken, message, errorsBefore)
}

// parseDiscardStatement parses the explicit discard form `_ = expr`
// (docs/spec/85-discipline.md section 6). It is an expression statement
// marked Discard: the value is evaluated and its result deliberately
// dropped; `_` binds nothing and is never a variable.
func (p *Parser) parseDiscardStatement() *ast.ExpressionStatement {
	stmt := &ast.ExpressionStatement{Token: p.currentToken, Discard: true}
	if !p.expectPeek(token.ASSIGN) {
		return nil
	}
	stmt.Expression = p.parseAssignedExpression()
	if p.peekTokenIs(token.SEMI) {
		p.nextToken()
	}
	if stmt.Expression == nil {
		// The value did not parse and said why: no discard without its
		// expression reaches the tree.
		return nil
	}
	return stmt
}

// Parse assignment statement: a = b
func (p *Parser) parseAssignmentStatement() *ast.AssignmentStatement {
	stmt := &ast.AssignmentStatement{Token: p.currentToken}

	// Name is current token (IDENT)
	stmt.Name = &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal}

	// Expect assignment operator
	if !p.expectPeek(token.ASSIGN) {
		return nil
	}

	stmt.Value = p.parseAssignedExpression()

	if p.peekTokenIs(token.SEMI) {
		p.nextToken()
	}
	if stmt.Value == nil {
		// The value did not parse and said why: no assignment without its
		// value reaches the tree.
		return nil
	}

	return stmt
}

// Parse short variable declaration: a := value (type inference)
func (p *Parser) parseShortVariableDeclaration() *ast.VariableDeclaration {
	stmt := &ast.VariableDeclaration{Token: p.currentToken}

	// Name is current token (IDENT)
	stmt.Name = &ast.Identifier{Token: p.currentToken, Value: p.currentToken.Literal}

	// Expect := operator
	if !p.expectPeek(token.COLON_ASSIGN) {
		return nil
	}

	if p.peekTokenIs(token.EOF) || p.peekTokenIs(token.SEMI) || p.peekTokenIs(token.RBRACE) {
		p.addCodedErrorAtToken(&p.currentToken, CodeExpectedExpression, "expected value expression after :=")
		return nil
	}
	if p.peekTokenIs(token.PIPE) {
		p.addCodedErrorAtToken(&p.currentToken, CodeExpectedExpression, "expected value expression after :=; declare an ADT with Name: type = | Variant | ...")
		return nil
	}
	stmt.Value = p.parseAssignedExpression()
	stmt.Type = nil // Type inference

	if p.peekTokenIs(token.SEMI) {
		p.nextToken()
	}
	if stmt.Value == nil {
		// The value did not parse and said why: no declaration with
		// neither a type nor a value reaches the tree.
		return nil
	}

	return stmt
}

// parseMeasuredBound reads one bound of a measured clause: an integer
// literal, optionally negated. The current token is the token before it.
func (p *Parser) parseMeasuredBound() (int64, bool) {
	negative := false
	if p.peekTokenIs(token.NEG) {
		p.nextToken()
		negative = true
	}
	if !p.expectPeek(token.INT) {
		return 0, false
	}
	value, err := strconv.ParseInt(p.currentToken.Literal, 0, 64)
	if err != nil {
		p.addErrorAtCurrentToken(fmt.Sprintf("measured bound %s is not a 64-bit integer literal", p.currentToken.Literal))
		return 0, false
	}
	if negative {
		value = -value
	}
	return value, true
}
