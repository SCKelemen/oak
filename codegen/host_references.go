package codegen

import "strings"

// What a generated unit asks of its host by name (docs/spec/92-ffi.md
// section 2.9.3; library request D73).
//
// An export defines its symbol in the program. A unit that names a
// function of that symbol itself, meaning the host's, then names the
// export: `export("write")` in a program that writes through the host
// boundary built, wrote nothing and gave another value, because the
// boundary's `write` was the program's function. So the C stage refuses an
// export whose symbol the unit names as the host's (OAK-C0602,
// compiler/export_host.go), and it reads which names those are off the
// unit, here. No list of them is kept: a host section added to the emitter
// is read by being emitted.
//
// The unit names a function it does not define in two ways.
//
//   - It binds it by an assembler label: `__asm__(OAK_HOST_LABEL("write"))`
//     on the host boundary's declaration, `__asm__("syscall")` on the
//     dispatcher's. The label of an export, OAK_EXPORT_LABEL, is not one of
//     these, and neither is the label of an extern binding, which the
//     program wrote.
//   - It calls it: an identifier that a parenthesis follows.
//
// The second reading leans on three forms of the emitter, which make it
// exact for the names of the program. A function of the program is called
// under oak_ and its name. A call through a variable is `(name)( ... )`,
// the name in parentheses (library request D73, first change). And an
// export's own declaration under its symbol is `T (symbol)( ... )`. So an
// identifier of the program is followed by a parenthesis nowhere, and one
// that is belongs to the emitter's own text or to a header.
//
// What is left out is what holds no call: comments and literals; a
// member (`p.read(`, `p->read(`); a name pasted together (`##`); the
// parameters of a macro in its own definition (`T` in `oak_shl_##T(T v`);
// the arguments of `__attribute__((...))` (`target("+sha2")`); the
// operands of an assembler statement; and every preprocessor directive but
// the body of a `#define`, which is text the unit runs where it uses the
// macro. A keyword of C is not a name.
//
// The reading is of the text, and the text is one for every target: a
// call in a branch that a target's preprocessor drops is read (`free`
// stands in the WASI branch of the page shims), and so is the use of a
// function-like macro of a header (`isnan(x)`). Both make the refusal
// wider than the calls an object makes, by names nobody exports. What the
// text cannot show is a call the C compiler writes on its own
// (CCompilerCalls).

// HostReference is a place where the text of a generated unit names a
// function the unit does not define.
type HostReference struct {
	Line  int    // the line of the unit, counted from 1
	Text  string // that line, without the space around it
	Label bool   // the unit binds the name there by an assembler label; otherwise it calls it
	More  int    // how many other places of the unit name it

	// declared says that the place may be a declaration of the name and
	// no call (`extern int getentropy(void *buffer, size_t length);`): a
	// word or a star stands before it. A later place that is a call for
	// certain is the one shown.
	declared bool
}

// HostReferences reads a generated unit and returns, for each of the
// symbols asked that its text binds by a label or calls, the first place
// that does. With no symbol asked it returns every name the text binds or
// calls, the emitter's own among them.
func HostReferences(unit string, symbols ...string) map[string]HostReference {
	var wanted map[string]bool
	if len(symbols) != 0 {
		wanted = names(strings.Join(symbols, " "))
	}
	found := map[string]HostReference{}
	reader := unitReader{text: unit, line: 1}
	reader.read(func(name string, line int, label, declared bool) {
		if wanted != nil && !wanted[name] {
			return
		}
		prior, seen := found[name]
		if !seen {
			found[name] = HostReference{Line: line, Label: label, declared: declared}
			return
		}
		prior.More++
		if prior.declared && !declared {
			prior.Line, prior.Label, prior.declared = line, label, false
		}
		found[name] = prior
	})
	if len(found) == 0 {
		return found
	}
	lines := strings.Split(unit, "\n")
	for name, reference := range found {
		if reference.Line >= 1 && reference.Line <= len(lines) {
			reference.Text = strings.TrimSpace(lines[reference.Line-1])
			found[name] = reference
		}
	}
	return found
}

// cCompilerCalls are the functions a C compiler may call on its own, with
// no call of them in the text it compiles: where a unit copies, fills or
// compares storage. They are the compilers' stated contract and not a list
// of a target's headers. GCC names the four it requires of every
// environment ("GCC requires the freestanding environment provide memcpy,
// memmove, memset and memcmp", "Language Standards Supported by GCC",
// https://gcc.gnu.org/onlinedocs/gcc/Standards.html), and Clang calls the
// same four. Clang for macOS also calls bzero where a unit clears storage:
// that one is read off the objects of emitted units
// (TestAnObjectImportsWhatItsUnitNames, which fails on a host whose
// compiler calls another).
var cCompilerCalls = names(`memcpy memmove memset memcmp bzero`)

// CCompilerCalls reports a function the C compiler may call where a unit
// copies, fills or compares storage, whatever the unit's text names. In a
// hosted unit an export under that symbol would take those calls
// (OAK-C0602); a freestanding program is expected to provide the four.
func CCompilerCalls(symbol string) bool {
	return cCompilerCalls[symbol]
}

// unitReader reads the tokens of a generated unit: enough of C to tell an
// identifier from a comment, a literal and a directive.
type unitReader struct {
	text string
	at   int
	line int
}

const (
	cEnd = iota
	cNewline
	cWord   // an identifier or a keyword
	cString // a string literal: text is what stands between the quotes
	cOther  // a number, a character literal or a punctuator
)

type cToken struct {
	kind int
	text string
	line int
}

func identifierStart(c byte) bool {
	return c == '_' || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z')
}

func identifierPart(c byte) bool {
	return identifierStart(c) || (c >= '0' && c <= '9')
}

// next returns the next token. Space, comments and spliced lines are
// skipped; a newline is a token, since it ends a directive.
func (r *unitReader) next() cToken {
	for r.at < len(r.text) {
		c := r.text[r.at]
		rest := r.text[r.at:]
		switch {
		case c == '\n':
			r.at++
			r.line++
			return cToken{kind: cNewline, line: r.line - 1}
		case c == ' ' || c == '\t' || c == '\r' || c == '\f' || c == '\v':
			r.at++
		case strings.HasPrefix(rest, "\\\n"):
			r.at += 2
			r.line++
		case strings.HasPrefix(rest, "\\\r\n"):
			r.at += 3
			r.line++
		case strings.HasPrefix(rest, "/*"):
			stop := len(r.text)
			if end := strings.Index(rest[2:], "*/"); end >= 0 {
				stop = r.at + 2 + end + 2
			}
			r.line += strings.Count(r.text[r.at:stop], "\n")
			r.at = stop
		case strings.HasPrefix(rest, "//"):
			// The newline that ends the comment is the next token.
			if end := strings.IndexByte(rest, '\n'); end >= 0 {
				r.at += end
			} else {
				r.at = len(r.text)
			}
		case c == '"' || c == '\'':
			line := r.line
			start := r.at + 1
			i := start
			for i < len(r.text) && r.text[i] != c && r.text[i] != '\n' {
				if r.text[i] == '\\' && i+1 < len(r.text) {
					i++
					if r.text[i] == '\n' {
						r.line++
					}
				}
				i++
			}
			body := r.text[start:min(i, len(r.text))]
			if i < len(r.text) && r.text[i] == c {
				i++
			}
			r.at = min(i, len(r.text))
			if c == '"' {
				return cToken{kind: cString, text: body, line: line}
			}
			return cToken{kind: cOther, text: "'", line: line}
		case identifierStart(c):
			start := r.at
			for r.at < len(r.text) && identifierPart(r.text[r.at]) {
				r.at++
			}
			return cToken{kind: cWord, text: r.text[start:r.at], line: r.line}
		case (c >= '0' && c <= '9') || (c == '.' && len(rest) > 1 && rest[1] >= '0' && rest[1] <= '9'):
			// A preprocessing number: digits, letters and dots, and a sign
			// after an exponent's letter (1e+9, 0x1p-3). Its letters are no
			// identifier (`8u`, `0xfu`).
			start := r.at
			r.at++
			for r.at < len(r.text) {
				d := r.text[r.at]
				exponent := r.text[r.at-1]
				if identifierPart(d) || d == '.' ||
					((d == '+' || d == '-') && (exponent == 'e' || exponent == 'E' || exponent == 'p' || exponent == 'P')) {
					r.at++
					continue
				}
				break
			}
			return cToken{kind: cOther, text: r.text[start:r.at], line: r.line}
		case strings.HasPrefix(rest, "->") || strings.HasPrefix(rest, "##"):
			r.at += 2
			return cToken{kind: cOther, text: rest[:2], line: r.line}
		default:
			r.at++
			return cToken{kind: cOther, text: rest[:1], line: r.line}
		}
	}
	return cToken{kind: cEnd, line: r.line}
}

// peek returns the next token that is not a newline, or the next token
// when within is set (a directive ends at its newline), and leaves the
// reader where it was.
func (r *unitReader) peek(within bool) cToken {
	at, line := r.at, r.line
	token := r.next()
	for token.kind == cNewline && !within {
		token = r.next()
	}
	r.at, r.line = at, line
	return token
}

// group reads a parenthesized group, the opening parenthesis being the
// next token, and returns the tokens between the two parentheses. It
// reports false, and reads nothing, when no parenthesis follows. Within a
// directive the parenthesis is looked for on the directive's line.
func (r *unitReader) group(within bool) (inside []cToken, read bool) {
	if open := r.peek(within); open.kind != cOther || open.text != "(" {
		return nil, false
	}
	depth := 0
	for {
		token := r.next()
		switch {
		case token.kind == cEnd:
			return inside, true
		case token.kind == cNewline:
			continue
		case token.kind == cOther && token.text == "(":
			depth++
			if depth == 1 {
				continue
			}
		case token.kind == cOther && token.text == ")":
			depth--
			if depth == 0 {
				return inside, true
			}
		}
		inside = append(inside, token)
	}
}

// skipDirective moves to the newline that ends the directive the reader
// stands in, reading its text as bytes: an `#error` or an `#include` holds
// what is no token of C. A comment may run past the line's end.
func (r *unitReader) skipDirective() {
	for r.at < len(r.text) {
		rest := r.text[r.at:]
		switch {
		case rest[0] == '\n':
			return
		case strings.HasPrefix(rest, "\\\n"):
			r.at += 2
			r.line++
		case strings.HasPrefix(rest, "/*"):
			stop := len(r.text)
			if end := strings.Index(rest[2:], "*/"); end >= 0 {
				stop = r.at + 2 + end + 2
			}
			r.line += strings.Count(r.text[r.at:stop], "\n")
			r.at = stop
		default:
			r.at++
		}
	}
}

// macroHead reads the name of the macro a `#define` defines and, for a
// function-like one, its parameters, which are no names of the unit
// within the definition. The result is never nil.
func (r *unitReader) macroHead() map[string]bool {
	parameters := map[string]bool{}
	if name := r.peek(true); name.kind != cWord {
		return parameters
	}
	r.next()
	// A function-like macro's parenthesis touches its name.
	if r.at >= len(r.text) || r.text[r.at] != '(' {
		return parameters
	}
	for {
		token := r.peek(true)
		if token.kind == cEnd || token.kind == cNewline {
			return parameters
		}
		r.next()
		if token.kind == cWord {
			parameters[token.text] = true
		}
		if token.kind == cOther && token.text == ")" {
			return parameters
		}
	}
}

// assembler reads what follows `__asm__`: the qualifiers of a statement
// and the parenthesized group. It returns the label when the group is the
// label of a declaration that binds a function of the host: one string,
// or OAK_HOST_LABEL of one string, with the declaration's semicolon after
// it. An assembler statement has operands, a register pin an initializer,
// and a block of assembly at file scope is no identifier.
func (r *unitReader) assembler(within bool) (label string, bound bool) {
	for {
		qualifier := r.peek(within)
		if qualifier.kind != cWord || !assemblerQualifiers[qualifier.text] {
			break
		}
		for r.next().kind == cNewline {
		}
	}
	inside, read := r.group(within)
	if !read {
		return "", false
	}
	if after := r.peek(within); after.kind != cOther || after.text != ";" {
		return "", false
	}
	switch {
	case len(inside) == 1 && inside[0].kind == cString:
		label = inside[0].text
	case len(inside) == 4 && inside[0].kind == cWord && inside[0].text == "OAK_HOST_LABEL" &&
		inside[1].text == "(" && inside[2].kind == cString && inside[3].text == ")":
		label = inside[2].text
	}
	if label == "" || !identifierStart(label[0]) {
		return "", false
	}
	for i := 1; i < len(label); i++ {
		if !identifierPart(label[i]) {
			return "", false
		}
	}
	return label, true
}

var assemblerQualifiers = names(`volatile __volatile__ inline goto`)

// read passes over the unit and reports each name its text binds by a
// label or calls.
func (r *unitReader) read(note func(name string, line int, label, declared bool)) {
	before := ""              // the token before this one, on its line of code
	lineStart := true         // nothing but space stands before this token on its line
	var macro map[string]bool // the parameters of the macro being defined; nil outside a #define
	for {
		token := r.next()
		switch token.kind {
		case cEnd:
			return
		case cNewline:
			lineStart, macro, before = true, nil, ""
			continue
		}
		if lineStart && token.kind == cOther && token.text == "#" {
			lineStart = false
			directive := r.peek(true)
			if directive.kind == cWord && directive.text == "define" {
				r.next()
				macro = r.macroHead()
				continue
			}
			r.skipDirective()
			continue
		}
		lineStart = false
		if token.kind != cWord {
			before = token.text
			if token.kind == cString {
				before = `"`
			}
			continue
		}
		switch token.text {
		case "__attribute__", "__attribute":
			if _, read := r.group(macro != nil); read {
				before = ")"
				continue
			}
		case "__asm__", "__asm", "asm":
			if label, bound := r.assembler(macro != nil); bound {
				note(label, token.line, true, false)
			}
			before = ")"
			continue
		}
		called := !cKeywords[token.text] && !cUnderscoreKeywords[token.text] && !macro[token.text] &&
			before != "." && before != "->" && before != "##"
		if called {
			if following := r.peek(macro != nil); following.kind == cOther && following.text == "(" {
				// `int getentropy(` may declare where `return getentropy(`
				// calls: a type's last word, or the star of a pointer,
				// stands before a declarator.
				declared := before == "*" || (before != "" && identifierStart(before[0]) && !statementWords[before])
				note(token.text, token.line, false, declared)
			}
		}
		before = token.text
	}
}

// statementWords are the keywords an expression may follow directly.
var statementWords = names(`return else do`)
