package prove

import (
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/token"
)

// The binders of the text the prover writes (docs/spec/83-modules.md
// section 7; docs/spec/125-verification.md sections 2a and 3).
//
// An invariant's obligations, an operator's laws and the driver of a
// compiled witness are Oak text that no source file holds, checked in the
// package of the program they are about. Their parameters and locals were
// spelled as a reader of the chapter spells them: `s`, `d`, `step` and
// `buf`, `a`, `b` and `c`. A name is looked up by its spelling, so a
// global of the program under one of them was a second declaration in
// scope: `oak prove` refused, at a place of the generated text, a program
// that `oak vet` accepts and `oak run` runs ("parameter 's' already
// declared in outer scope").
//
// So the prover writes each binder of its text under a placeholder
// (binder) and reads the text through generatedText, which gives every
// placeholder the spelling of a binder the compiler declares
// (ast.CompilerBinder): it begins with a digit, and no program can write
// it. What the program's text puts beside the binders is left as it is: a
// theorem's or a protocol's name, an operand's type, a law's element. None
// of it can hold the placeholder, which begins with the sequence that no
// identifier of a program contains (modules.Reserved,
// docs/spec/83-modules.md section 7); spelledByProgram holds the
// generators to that.
//
// The internal spelling stays inside the prover: a counterexample names
// the parameters as the theorem declares them, and the certificate of a
// refutation reads its values back by those names
// (EmitCounterexampleCertificate).
// What a reader sees says the name the generator has for each binder:
// ShownText, at the commands' output.

// binderPlaceholder begins the placeholder of a binder in generated text.
const binderPlaceholder = "__oak_prove_"

// binder is the placeholder of the binder name in text the prover writes.
func binder(name string) string {
	return binderPlaceholder + name
}

// generatedText reads the tokens of text the prover wrote: a placeholder
// takes the spelling of a binder the compiler declares.
type generatedText struct{ token.Source }

func (g generatedText) NextToken() token.Token {
	tok := g.Source.NextToken()
	if tok.TokenKind == token.IDENT {
		if name, isBinder := strings.CutPrefix(tok.Literal, binderPlaceholder); isBinder && name != "" {
			tok.Literal = ast.CompilerBinder(ast.BinderOfGeneratedText, name)
		}
	}
	return tok
}

// parseGenerated parses text the prover wrote.
func parseGenerated(text string) (*ast.Program, []string) {
	p := parser.New(layout.New(generatedText{scanner.New(text)}))
	program := p.ParseProgram()
	return program, p.Errors()
}

// spelledByProgram reports the first text of the program, spliced into
// generated text, that writes the placeholder at the start of a word:
// read through generatedText, the program's name would be a binder's.
func spelledByProgram(texts ...string) (string, bool) {
	for _, text := range texts {
		for at := strings.Index(text, binderPlaceholder); at >= 0; {
			if at == 0 || !identifierByte(text[at-1]) {
				return text, true
			}
			next := strings.Index(text[at+1:], binderPlaceholder)
			if next < 0 {
				break
			}
			at += 1 + next
		}
	}
	return "", false
}

func identifierByte(b byte) bool {
	return b == '_' || (b >= '0' && b <= '9') || (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') || b >= 0x80
}

// shownName is the name a binder of generated text is shown under: the
// one its generator has for it. Any other name is shown as it is.
func shownName(name string) string {
	if declared, isBinder := ast.CompilerBinderNamed(name); isBinder {
		return declared
	}
	return name
}

// ShownText writes a row's detail, or any text of the prover's, the way
// the program and the chapters spell it (ast.SourceSpelling): the
// parameters of an obligation by the names the chapter gives them,
// `counterexample a = 0, b = 1, c = 1`, and the other internal spellings
// of names a program declared under their own.
func ShownText(text string) string {
	return ast.SourceSpelling(text)
}
