package typechecker

import (
	"sort"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/token"
)

// A literal that no context gives a type is an int
// (docs/spec/25-type-inference.md section 3a), and a literal is held to the
// range of its type (OAK-T1501). The checker held a literal to the range
// of int where an operator passed int down to it as its context: `(0 -
// 4294967295) < 0` was refused. Where it gave the literal the type int
// itself, because nothing passed a type down, it asked nothing:
// `4294967295 > 0`, `-4294967295 < 0` and `y := 4294967295` were accepted,
// and each lane read the literal at a width of its own. The C lane read a
// C long and the interpreter 64 bits where the native lane read 32, so the
// program that exits with 42 where `4294967295 > 0` holds exited with 42
// built through C and with 7 built natively, and both provers decided the
// theorem that it holds; the binding was cut to -1 on every lane
// (docs/notes/library-language-requests-2026-11.md, D53).
//
// The rule is asked in one place, reportLiteralsPastInt, of every literal
// the checker last gave the type int by default. An expression may be
// checked more than once, first with no context and then with one: the
// argument of a constructor is, `i64(-5000000000)`. A literal that a later
// check types is held to that type and not to int.
//
// Which type a literal without context has is road map decision Q4. Both
// of its answers refuse these programs; when it is answered the range may
// change, and this rule with it.

// intDefault is a literal the checker gave the type int by default, and
// that int does not hold.
type intDefault struct {
	node  ast.Node
	token token.Token
	// text is the literal as the program wrote it, with its sign.
	text string
}

// defaultsToInt records that the literal at tok has the type int because no
// context types it: node is the literal, or the minus over it, and fits
// says whether int holds its value. A literal that fits leaves nothing
// behind, whatever an earlier check of it noted.
func (tc *TypeChecker) defaultsToInt(node ast.Node, tok token.Token, text string, fits bool) {
	key := positionKey(tok)
	if fits {
		delete(tc.intDefaults, key)
		return
	}
	if tc.intDefaults == nil {
		tc.intDefaults = make(map[tokenKey]intDefault)
	}
	tc.intDefaults[key] = intDefault{node: node, token: tok, text: text}
}

// typedByContext forgets what defaultsToInt recorded for the literal at
// tok: a context types it now, and holds it to that type.
func (tc *TypeChecker) typedByContext(tok token.Token) {
	if len(tc.intDefaults) != 0 {
		delete(tc.intDefaults, positionKey(tok))
	}
}

// reportLiteralsPastInt reports, once for each place, the literals that
// have the type int by default and do not fit it, in the order of the
// source. It is called when the checker is through with a declaration, and
// so with every check of the expressions in it.
func (tc *TypeChecker) reportLiteralsPastInt() {
	if len(tc.intDefaults) == 0 {
		return
	}
	pending := make([]intDefault, 0, len(tc.intDefaults))
	for _, literal := range tc.intDefaults {
		pending = append(pending, literal)
	}
	tc.intDefaults = nil
	// The tokens of an instance of a generic function carry the instance's
	// name where the others carry their package and file: the literal of a
	// template is at one place whichever instance the checker read it in.
	place := func(tok token.Token) (string, int, int) {
		pkg, file := tok.Origin()
		if pkg == "" || (pkg[0] >= '0' && pkg[0] <= '9') {
			return file, tok.Line, tok.Column
		}
		return pkg + "#" + file, tok.Line, tok.Column
	}
	sort.Slice(pending, func(i, j int) bool {
		fileI, lineI, columnI := place(pending[i].token)
		fileJ, lineJ, columnJ := place(pending[j].token)
		if fileI != fileJ {
			return fileI < fileJ
		}
		if lineI != lineJ {
			return lineI < lineJ
		}
		return columnI < columnJ
	})
	for _, literal := range pending {
		// A template is checked once for each instantiation, at the same
		// place: the literal is reported once.
		file, line, column := place(literal.token)
		reported := intDefaultPlace{file: file, line: line, column: column, text: literal.text}
		if tc.intDefaultsReported[reported] {
			continue
		}
		if tc.intDefaultsReported == nil {
			tc.intDefaultsReported = make(map[intDefaultPlace]bool)
		}
		tc.intDefaultsReported[reported] = true
		tc.addCodedError(literal.node, CodeLiteralRange, "literal %s does not fit in type int", literal.text)
	}
}

// intDefaultPlace is where a literal past int was reported.
type intDefaultPlace struct {
	file   string
	line   int
	column int
	text   string
}
