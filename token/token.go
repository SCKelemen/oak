package token

import (
	"sort"
	"strconv"
	"strings"
)

// TokenKind is the kind of a token. It is 32 bits wide so that it shares
// one word of a Token with Synthetic (see Token).
type TokenKind int32

// Token is one token of the source, or of syntax a compiler pass built.
//
// Every syntax node holds a token by value, most of them several, so the
// size of a Token is paid for by every node of every program: it is 96
// bytes, and TestTokenSize holds it there. A field more pushes a node into
// the next allocation class (an identifier of 112 bytes is allocated as
// 128), which measured as 6% of the peak memory of a compile. TokenKind
// and Synthetic therefore share the word after SemanticContext, and
// Generated takes the word they leave. A new field has to find its room
// the same way.
type Token struct {
	// Distinguishes imported/specialized syntax at identical source positions.
	// Lowering copies it with the token; it never changes diagnostic locations.
	SemanticContext string `json:",omitempty"`
	TokenKind       TokenKind
	Synthetic       bool // true when introduced by normalization rather than source text
	Literal         string
	Line            int // 1-based line number
	Column          int // 1-based UTF-16 column (VS Code/LSP compatible + 1)
	EndLine         int // 1-based line immediately after the token
	EndColumn       int // 1-based UTF-16 column immediately after the token
	ByteStart       int // UTF-8 byte offset where token starts
	ByteEnd         int // UTF-8 byte offset where token ends (exclusive)
	// Generated is set on the tokens of syntax the compiler generated for a
	// clause of the program: a derived body, a codec, the machine of a
	// protocol, the tables of a literal set. Such a token has no place of
	// its own in a source file, so a diagnostic about it is reported at the
	// clause and says what was generated (docs/spec/15-diagnostics.md
	// section 10). Nothing else reads it: scoping and the records keyed by
	// position use SemanticContext, Line and Column as before.
	Generated *Generated `json:"-"`
}

// Generated says what a piece of compiler-generated syntax is, for the
// reader of a diagnostic about it, and where the reader is sent.
type Generated struct {
	// What names the code as the program asked for it: "derive.hash of S",
	// "the JSON reader of Inner", "protocol Utf8".
	What string
	// Package and File, with Line, Column, EndLine and EndColumn (1-based,
	// as a token's), are the clause that asked for the code. A Line of 0
	// with a File means that the generated syntax is the text of that
	// file, one the reader can open, whose tokens keep their own lines; a
	// Line of 0 without a File means that there is no clause to name.
	Package, File                    string
	Line, Column, EndLine, EndColumn int
}

// Origin is the package and the source file the token was stamped with,
// read from SemanticContext: `package#file` (docs/spec/83-modules.md
// section 7), and `package#file|instance` on the tokens of a
// specialization, which are the template's with the instance after them.
// A context without `#` names a package only (the spliced prelude's `std`),
// and an empty one yields two empty strings, the root package of a
// single-source build. Every reader of the stamp goes through here: two
// that took the text after the `#` for the file named a file that does not
// exist, `<stdlib>/rings.oak|rings__mpsc_upublish_u32`.
func (t Token) Origin() (pkg, file string) {
	context := t.SemanticContext
	if index := strings.IndexByte(context, '|'); index >= 0 {
		context = context[:index]
	}
	if index := strings.IndexByte(context, '#'); index >= 0 {
		return context[:index], context[index+1:]
	}
	return context, ""
}

const (
	ILLEGAL TokenKind = iota
	EOF
	TRIVIA
	COMMENT

	IDENT
	INT    // for natural numbers
	FLOAT  // decimal literal with a fraction and/or exponent (docs/spec/20-types.md section 11.3.2)
	STRING // string literals

	LBRACK // [
	RBRACK // ]
	LBRACE // {
	RBRACE // }
	LPAREN // (
	RPAREN // )
	LCHEV  // <
	LEQ    // <=
	GEQ    // >=
	RCHEV  // >

	COMMA    // ,
	DOT      // .
	ELLIPSIS // ...
	COLON    // :
	SEMI     // ;

	ASSIGN       // =
	COLON_ASSIGN // :=
	ARROW        // ->
	FAT_ARROW    // =>

	PIPE         // |
	PIPE_FORWARD // |>
	AMP          // &
	BANG         // !
	QMARK        // ?
	CARET        // ^ (infix xor, prefix complement)
	SHL          // <<
	SHR          // >>

	// arithmeticy bits
	NEG // -
	SUM // +
	MUL // *
	QUO // /
	REM // %

	EQL  // ==
	NEQL // !=

	LAND // && (short-circuit logical and)
	LOR  // || (short-circuit logical or)

	_keywords_beg
	TYPE
	INTERFACE
	STRUCT
	TRUE
	FALSE
	PACKAGE
	IMPORT
	WHILE
	BREAK
	DEFER
	UNSAFE
	FN
	PUB
	TRY
	RETURN
	_keywords_end
)

var tokens = [...]string{
	ILLEGAL: "ILLEGAL",
	EOF:     "EOF",
	TRIVIA:  "TRIVIA",
	COMMENT: "COMMENT",

	IDENT:  "IDENTITY",
	INT:    "INT",
	FLOAT:  "FLOAT",
	STRING: "STRING",

	LBRACK: "[",
	RBRACK: "]",
	LBRACE: "{",
	RBRACE: "}",
	LPAREN: "(",
	RPAREN: ")",
	LCHEV:  "<",
	LEQ:    "<=",
	GEQ:    ">=",
	RCHEV:  ">",

	COMMA:    ",",
	DOT:      ".",
	ELLIPSIS: "...",
	COLON:    ":",
	SEMI:     ";",

	ASSIGN:       "=",
	COLON_ASSIGN: ":=",
	ARROW:        "->",
	FAT_ARROW:    "=>",

	PIPE:         "|",
	PIPE_FORWARD: "|>",
	AMP:          "&",
	CARET:        "^",
	SHL:          "<<",
	SHR:          ">>",
	BANG:         "!",
	QMARK:        "?",

	NEG: "-",
	SUM: "+",
	MUL: "*",
	QUO: "/",
	REM: "%",

	EQL:  "==",
	NEQL: "!=",

	LAND: "&&",
	LOR:  "||",

	TYPE:      "type",
	INTERFACE: "interface",
	STRUCT:    "struct",
	TRUE:      "true",
	FALSE:     "false",
	PACKAGE:   "package",
	IMPORT:    "import",
	WHILE:     "while",
	BREAK:     "break",
	DEFER:     "defer",
	UNSAFE:    "unsafe",
	FN:        "fn",
	PUB:       "pub",
	TRY:       "try",
	RETURN:    "return",
}

func (token TokenKind) String() string {
	s := ""
	if 0 <= token && token < TokenKind(len(tokens)) {
		s = tokens[token]
	}
	if s == "" {
		s = "token(" + strconv.Itoa(int(token)) + ")"
	}
	return s
}

var keywords map[string]TokenKind

func init() {
	keywords = make(map[string]TokenKind)
	for i := _keywords_beg + 1; i < _keywords_end; i++ {
		keywords[tokens[i]] = i
	}
}

func Lookup(candidate string) TokenKind {
	if tok, isKeyword := keywords[candidate]; isKeyword {
		return tok
	}
	return IDENT
}

// Keywords lists the reserved words, sorted (the language server's
// completion offers them).
func Keywords() []string {
	words := make([]string, 0, len(keywords))
	for word := range keywords {
		words = append(words, word)
	}
	sort.Strings(words)
	return words
}

// IsKeyword reports whether the kind is a reserved word.
func (k TokenKind) IsKeyword() bool {
	return k > _keywords_beg && k < _keywords_end
}
