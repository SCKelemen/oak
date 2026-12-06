package regressions

import (
	"fmt"
	"reflect"
	"regexp"
	"slices"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/token"
	"github.com/SCKelemen/oak/typechecker"
)

// The transformations that rewrite the bodies of a program (twins.go,
// twins/README.md): an operand bound to a local and back, a conditional
// written as a match and back, a block around the tail of a statement
// list, the body of a loop by indentation and in braces, a declaration
// that nothing uses taken away. Like the others they rewrite the text
// where the tree says, a token or a line at a time, and each twin is read
// again before it is used.

// twinEdit replaces the bytes from at up to end by text. With end equal to
// at it adds text before at.
type twinEdit struct {
	at, end int
	text    string
}

// twinPlan is what one of these transformations does to a program: its
// edits, what each is for the message of a difference, and whether the
// twin is to have the tree of the original (twinShape).
type twinPlan struct {
	edits []twinEdit
	notes []string
	same  bool
	// added are the names a plan declares, each of which the twin spells
	// twice: where it is declared and where it is read.
	added []string
}

func (p *twinPlan) edit(at, end int, text string) {
	p.edits = append(p.edits, twinEdit{at, end, text})
}

// twinNumbers are the types of numbers a call is known to give.
var twinNumbers = map[string]bool{
	"u8": true, "u16": true, "u32": true, "u64": true,
	"i8": true, "i16": true, "i32": true, "i64": true,
	"f32": true, "f64": true,
}

// twinConversion matches the conversions between numbers that give the
// type they begin with: u8_trunc_u32, i32_bits_u32. A checked conversion
// gives a sum and is not among them.
var twinConversion = regexp.MustCompile(`^(u8|u16|u32|u64|i8|i16|i32|i64|f32|f64)_(trunc|saturating|bits|round)_[a-z0-9]+$`)

// plan makes the plans of the transformations that rewrite bodies. It runs
// while the tree is as it was written.
func (s *twinSource) plan() {
	s.planHoists()
	s.planInlines()
	s.planConditionals()
	s.planTails()
	s.planWhiles()
	s.planRemovals()
	s.planParentheses()
	// The tree is lowered when the parser goes on: nothing reads it again.
	s.blocks, s.matches, s.whiles, s.bodies = nil, nil, nil, nil
}

// twinAnotherTree is why a twin is not made when its tree is not the
// original's and the transformation is one of two spellings the
// specification gives one tree: a conditional and its match, a block in
// braces and by indentation, an operand in parentheses. TestTwinsFiles
// fails for it: either the parser reads the two spellings as two trees,
// which is a finding, or the rewrite is wrong.
const twinAnotherTree = "the twin does not read as the tree of the original"

// edited applies the plan of a transformation and reads the twin again.
func (s *twinSource) edited(name string) (text, note, none string) {
	plan := s.plans[name]
	if plan == nil || len(plan.edits) == 0 {
		return "", "", "nothing in the program for it to rewrite"
	}
	edits := slices.Clone(plan.edits)
	slices.SortStableFunc(edits, func(a, b twinEdit) int { return a.at - b.at })
	var twin strings.Builder
	written := 0
	for _, edit := range edits {
		if edit.at < written || edit.end < edit.at || edit.end > len(s.text) {
			return "", "", "two of its edits are of the same text"
		}
		twin.WriteString(s.text[written:edit.at])
		twin.WriteString(edit.text)
		written = edit.end
	}
	twin.WriteString(s.text[written:])

	again, err := readTwinSource(twin.String())
	if err != nil {
		return "", "", "the rewritten program does not read back: " + err.Error()
	}
	if len(again.statements) != len(s.statements) {
		return "", "", "the rewritten program does not read back as the same declarations"
	}
	for i, statement := range again.statements {
		if statement.label != s.statements[i].label {
			return "", "", "the rewritten program does not read back as the same declarations"
		}
		if plan.same && statement.shape != s.statements[i].shape {
			return "", "", twinAnotherTree
		}
	}
	spelled := map[string]int{}
	for _, tok := range again.tokens {
		if tok.TokenKind == token.IDENT {
			spelled[tok.Literal]++
		}
	}
	for _, added := range plan.added {
		if spelled[added] != 2 {
			return "", "", "the rewritten program does not read back with each new local declared once and read once"
		}
	}
	return twin.String(), strings.Join(plan.notes, "\n"), ""
}

// place returns the place of a token of the tree among the tokens of the
// source.
func (s *twinSource) place(tok token.Token) (int, bool) {
	if !twinInSource(tok) {
		return 0, false
	}
	i, found := s.at[tok.ByteStart]
	return i, found && s.tokens[i].TokenKind == tok.TokenKind
}

// lineStart returns the byte the line of offset begins on.
func (s *twinSource) lineStart(offset int) int {
	return strings.LastIndexByte(s.text[:offset], '\n') + 1
}

// lineEnd returns the byte after the line of offset, its line break
// included.
func (s *twinSource) lineEnd(offset int) int {
	if i := strings.IndexByte(s.text[offset:], '\n'); i >= 0 {
		return offset + i + 1
	}
	return len(s.text)
}

// indent returns the white space the line of the token at i begins with,
// and whether the token is the first of its line.
func (s *twinSource) indent(i int) (string, bool) {
	start := s.lineStart(s.tokens[i].ByteStart)
	lead := s.text[start:s.tokens[i].ByteStart]
	return lead, strings.Trim(lead, " \t") == ""
}

// endsLine reports whether the token at i is the last of its line: only
// white space or a line comment follows it there.
func (s *twinSource) endsLine(i int) bool {
	end := s.tokens[i].ByteEnd
	rest := s.text[end:s.lineEnd(end)]
	rest = strings.TrimSpace(rest)
	return rest == "" || strings.HasPrefix(rest, "//")
}

// closing returns the place of the bracket that closes the one at open.
func (s *twinSource) closing(open int) (int, bool) {
	depth := 0
	for i := open; i < len(s.tokens); i++ {
		switch s.tokens[i].TokenKind {
		case token.LPAREN, token.LBRACK, token.LBRACE:
			depth++
		case token.RPAREN, token.RBRACK, token.RBRACE:
			if depth--; depth == 0 {
				return i, true
			}
		}
	}
	return 0, false
}

// first returns the place of the first token of a node of the tree.
func (s *twinSource) first(node any) (int, bool) {
	tok, found := twinFirstToken(reflect.ValueOf(node))
	if !found {
		return 0, false
	}
	return s.place(tok)
}

// extents returns, for each statement of a block written in braces, the
// places of its first token and of its last: the token before the next
// statement begins, or before the brace that closes the block. ok is false
// for a block the suite does not cut: one written by indentation, one
// whose statements it cannot place.
func (s *twinSource) extents(block *ast.BlockStatement) (firsts, lasts []int, closes int, ok bool) {
	open, found := s.place(block.Token)
	if !found || s.tokens[open].TokenKind != token.LBRACE {
		return nil, nil, 0, false
	}
	if closes, found = s.closing(open); !found {
		return nil, nil, 0, false
	}
	for _, statement := range block.Statements {
		first, found := s.first(statement)
		if !found || first <= open || first >= closes || (len(firsts) > 0 && first <= firsts[len(firsts)-1]) {
			return nil, nil, 0, false
		}
		firsts = append(firsts, first)
	}
	for i := range firsts {
		last := closes - 1
		if i+1 < len(firsts) {
			last = firsts[i+1] - 1
		}
		// A semicolon that ends the statement is not of it.
		for last > firsts[i] && s.tokens[last].TokenKind == token.SEMI {
			last--
		}
		lasts = append(lasts, last)
	}
	return firsts, lasts, closes, true
}

// twinOperand returns the expression a statement evaluates, for the
// statements whose expression is evaluated once where the statement
// stands: a declaration, an assignment to a name, an expression, a return.
func twinOperand(statement ast.Statement) ast.Expression {
	switch st := statement.(type) {
	case *ast.VariableDeclaration:
		return st.Value
	case *ast.AssignmentStatement:
		return st.Value
	case *ast.ExpressionStatement:
		return st.Expression
	case *ast.ReturnStatement:
		return st.Value
	}
	return nil
}

// callOf says what the suite knows of a call by the spelling of its
// callee: whether its arguments are evaluated in order before it, as the
// arguments of a function are (docs/spec/10-syntax.md section 3d), and the
// type of its result when that is a number or a Bool.
//
// A builtin is taken for such a call only when it is a conversion, a
// constructor of a number or an assertion: `len` of an array evaluates
// nothing, a layout query takes a type, `static_assert` is decided and
// never run.
func (s *twinSource) callOf(spelling string) (ordinary bool, result string) {
	inBodies := s.names[spelling] != nil && s.names[spelling].inBodies > 0
	declared := s.declared[spelling]
	if twinReserved(spelling) != "" {
		switch {
		case declared != 0 || inBodies:
		case twinNumbers[spelling]:
			return true, spelling
		case twinConversion.MatchString(spelling) && typechecker.CallBuiltinName(spelling):
			return true, twinConversion.FindStringSubmatch(spelling)[1]
		case spelling == "assert" || spelling == "assert_eq" || spelling == "assert_ne":
			return true, ""
		}
		return false, ""
	}
	switch {
	case declared == 1 && !inBodies:
		return true, s.scalars[spelling]
	case declared > 0 || inBodies:
		// A function of a body, a value of function type: called as a
		// function is, and what it gives is not read here.
		return true, ""
	}
	// A name the program does not declare: of the prelude, or a builtin
	// the checker's lists do not hold.
	return false, ""
}

// evaluatedFirst walks down from the expression of a statement along what
// is evaluated first: the left operand of an operator, the first argument
// of a call, what is indexed, the condition of a conditional. It returns
// the first call it meets below the statement's own expression whose
// result is a number or a Bool, with the type of that result, and the name
// the walk ends on when it ends on one: the first thing the statement
// reads.
func (s *twinSource) evaluatedFirst(root ast.Expression) (call *ast.InvocationExpression, result string, read *ast.Identifier) {
	expression := root
	for depth := 0; ; depth++ {
		switch e := expression.(type) {
		case *ast.Identifier:
			return call, result, e
		case *ast.InvocationExpression:
			callee, named := e.Function.(*ast.Identifier)
			if !named || callee.Origin != ast.OriginalIdentifier {
				return call, result, nil
			}
			ordinary, gives := s.callOf(callee.Value)
			if !ordinary {
				return call, result, nil
			}
			// A program may declare a type under a number's name, and
			// "written alone where a type stands, the name is then read
			// as the builtin type, whatever the program declares under
			// it", while the declaration is "what its own constructors
			// make" (docs/spec/20-types.md section 11.0c). So a call of
			// the name is the declaration's construction where that is a
			// refinement, no conversion to the number, and the type of
			// its result cannot be written: bound to a local
			// `twin_hoisted_1: u8 = u8(293)` beside `u8: type = u16 where
			// value < 300` the twin was another program, refused
			// (OAK-T1101), where its original builds. The call is still
			// one whose arguments are evaluated in order before it, and
			// its result a number: it is not bound first, and that is
			// all (planInlines and parenthesize read it as before).
			if twinNumbers[callee.Value] && s.types[callee.Value] {
				gives = ""
			}
			if call == nil && depth > 0 && gives != "" {
				call, result = e, gives
			}
			if len(e.Arguments) == 0 {
				return call, result, nil
			}
			expression = e.Arguments[0]
		case *ast.InfixExpression:
			if e.Operator == "|>" {
				// `value |> f(a)` is `f(a, value)`: what is written first
				// is not said to be evaluated first.
				return call, result, nil
			}
			expression = e.Left
		case *ast.IndexExpression:
			expression = e.Left
		case *ast.PrefixExpression:
			if e.Operator == "&" {
				return call, result, nil
			}
			expression = e.Right
		case *ast.MatchExpression:
			expression = e.Scrutinee
		default:
			return call, result, nil
		}
	}
}

// span returns the bytes of a call whose callee is a name: from the name
// to the parenthesis that closes its arguments.
func (s *twinSource) span(call *ast.InvocationExpression) (start, end, closes int, ok bool) {
	callee, named := call.Function.(*ast.Identifier)
	if !named {
		return 0, 0, 0, false
	}
	at, found := s.place(callee.Token)
	if !found || at+1 >= len(s.tokens) || s.tokens[at+1].TokenKind != token.LPAREN || s.tokens[at+1].ByteStart != call.Token.ByteStart {
		return 0, 0, 0, false
	}
	closes, found = s.closing(at + 1)
	if !found {
		return 0, 0, 0, false
	}
	return s.tokens[at].ByteStart, s.tokens[closes].ByteEnd, closes, true
}

// spelledTimes counts the tokens that spell a name.
func (s *twinSource) spelledTimes(name string) int {
	times := 0
	for _, tok := range s.tokens {
		if tok.TokenKind == token.IDENT && tok.Literal == name {
			times++
		}
	}
	return times
}

// planHoists binds, in each statement of a body, the call that is
// evaluated first to a local declared on the line before
// (docs/spec/10-syntax.md section 3d: within one expression evaluation is
// left to right, and an operand is evaluated completely before the operand
// to its right begins). What the statement evaluated first it still
// evaluates first, now a line earlier, and everything else in the order it
// had. The local is declared with the type of the call, which the call
// has wherever it stands: a function's declared result, a conversion's
// target. Only a number or a Bool is bound: a copy of one is the value.
func (s *twinSource) planHoists() {
	plan := &twinPlan{}
	taken := s.taken()
	var moved [][2]int
	for _, block := range s.blocks {
		for _, statement := range block.Statements {
			call, result, _ := s.evaluatedFirst(twinOperand(statement))
			if call == nil {
				continue
			}
			first, found := s.first(statement)
			start, end, _, spanned := s.span(call)
			if !found || !spanned || start < s.tokens[first].ByteStart {
				continue
			}
			lead, alone := s.indent(first)
			if !alone || slices.ContainsFunc(moved, func(m [2]int) bool { return start < m[1] && m[0] < end }) {
				continue
			}
			name := ""
			for n := len(plan.added) + 1; name == "" || taken[name]; n++ {
				name = fmt.Sprintf("twin_hoisted_%d", n)
			}
			taken[name] = true
			moved = append(moved, [2]int{start, end})
			plan.added = append(plan.added, name)
			declaration := fmt.Sprintf("%s%s: %s = %s\n", lead, name, result, s.text[start:end])
			plan.edit(s.lineStart(s.tokens[first].ByteStart), s.lineStart(s.tokens[first].ByteStart), declaration)
			plan.edit(start, end, name)
			plan.notes = append(plan.notes, "bound first: "+strings.TrimSpace(declaration))
		}
	}
	s.plans[TwinHoist] = plan
}

// planInlines is the other way: a local that holds the result of a call,
// a number or a Bool, and is read once, as the first thing the statement
// after its declaration evaluates, is taken away, and the call stands
// where it was read. The call is still what is evaluated first, and by the
// same statement that used its result.
func (s *twinSource) planInlines() {
	plan := &twinPlan{}
	for _, block := range s.blocks {
		firsts, lasts, _, ok := s.extents(block)
		if !ok {
			continue
		}
		for i := 0; i+1 < len(block.Statements); i++ {
			declaration, isDeclaration := block.Statements[i].(*ast.VariableDeclaration)
			if !isDeclaration || declaration.Name == nil {
				continue
			}
			call, isCall := declaration.Value.(*ast.InvocationExpression)
			if !isCall {
				continue
			}
			callee, named := call.Function.(*ast.Identifier)
			if !named {
				continue
			}
			ordinary, result := s.callOf(callee.Value)
			if !ordinary || result == "" {
				continue
			}
			if annotated, isName := declaration.Type.(*ast.Identifier); declaration.Type != nil && (!isName || annotated.Value != result) {
				continue
			}
			name := declaration.Name.Value
			_, _, read := s.evaluatedFirst(twinOperand(block.Statements[i+1]))
			if read == nil || read.Value != name || s.spelledTimes(name) != 2 {
				continue
			}
			use, found := s.place(read.Token)
			start, end, closes, spanned := s.span(call)
			_, alone := s.indent(firsts[i])
			if !found || !spanned || !alone || lasts[i] != closes || !s.endsLine(closes) ||
				s.tokens[firsts[i]].Line != s.tokens[closes].Line || use < firsts[i+1] {
				continue
			}
			line := s.lineStart(s.tokens[firsts[i]].ByteStart)
			plan.edit(line, s.lineEnd(s.tokens[closes].ByteEnd), "")
			plan.edit(s.tokens[use].ByteStart, s.tokens[use].ByteEnd, s.text[start:end])
			plan.notes = append(plan.notes, "read where it was bound: "+strings.TrimSpace(s.text[line:s.tokens[closes].ByteEnd]))
		}
	}
	s.plans[TwinInline] = plan
}

// planConditionals writes each conditional with positional branches as
// the match on true and false it is sugar for, and each such match with
// positional branches (docs/spec/10-syntax.md section 3a: "all of these
// are the same match"). The parser makes one tree of the two, so the twin
// is held to the tree of the original.
func (s *twinSource) planConditionals() {
	asMatch, asConditional := &twinPlan{same: true}, &twinPlan{same: true}
	for _, match := range s.matches {
		question, found := s.place(match.Token)
		if !found || s.tokens[question].TokenKind != token.QMARK || len(match.Arms) != 2 || match.Arms[0] == nil || match.Arms[1] == nil {
			continue
		}
		positional := match.Arms[0].Token.ByteStart == match.Token.ByteStart && match.Arms[1].Token.ByteStart == match.Token.ByteStart
		if positional {
			s.asMatch(asMatch, match, question)
		} else {
			s.asConditional(asConditional, match, question)
		}
	}
	s.plans[TwinAsMatch], s.plans[TwinAsConditional] = asMatch, asConditional
}

// asMatch writes `c ? a | b` as `c ? | true => a | false => b`, and
// `c ? { ... }`, which has no second branch, with `| false => {}` after
// its block.
func (s *twinSource) asMatch(plan *twinPlan, match *ast.MatchExpression, question int) {
	whenTrue, found := s.first(match.Arms[0].Body)
	if !found {
		return
	}
	var edits []twinEdit
	switch {
	case whenTrue == question+1:
		edits = append(edits, twinEdit{s.tokens[whenTrue].ByteStart, s.tokens[whenTrue].ByteStart, "| true => "})
	case whenTrue == question+2 && s.tokens[question+1].TokenKind == token.PIPE:
		edits = append(edits, twinEdit{s.tokens[question+1].ByteStart, s.tokens[question+1].ByteEnd, "| true =>"})
	default:
		return
	}
	if absent, isBlock := match.Arms[1].Body.(*ast.BlockExpression); isBlock && absent.Token.ByteStart == match.Token.ByteStart {
		// No second branch: the first is a block, and the match on false
		// is the empty one.
		if s.tokens[whenTrue].TokenKind != token.LBRACE {
			return
		}
		closes, found := s.closing(whenTrue)
		if !found {
			return
		}
		edits = append(edits, twinEdit{s.tokens[closes].ByteEnd, s.tokens[closes].ByteEnd, " | false => {}"})
	} else {
		whenFalse, found := s.first(match.Arms[1].Body)
		if !found || whenFalse < 2 || s.tokens[whenFalse-1].TokenKind != token.PIPE || whenFalse-1 <= whenTrue {
			return
		}
		edits = append(edits, twinEdit{s.tokens[whenFalse-1].ByteStart, s.tokens[whenFalse-1].ByteEnd, "| false =>"})
	}
	plan.edits = append(plan.edits, edits...)
	plan.notes = append(plan.notes, fmt.Sprintf("as a match on true and false: the conditional of line %d", s.tokens[question].Line))
}

// asConditional writes `c ? | true => a | false => b` as `c ? | a | b`:
// the two patterns and their arrows are taken away.
func (s *twinSource) asConditional(plan *twinPlan, match *ast.MatchExpression, question int) {
	if question+1 >= len(s.tokens) || s.tokens[question+1].TokenKind == token.LBRACE {
		return
	}
	var edits []twinEdit
	for i, want := range []bool{true, false} {
		pattern, isLiteral := match.Arms[i].Pattern.(*ast.LiteralPattern)
		if !isLiteral {
			return
		}
		value, isBool := pattern.Value.(*ast.Boolean)
		at, found := s.place(pattern.Token)
		if !isBool || value.Value != want || !found || at+2 >= len(s.tokens) {
			return
		}
		arrow := s.tokens[at+1]
		if arrow.TokenKind != token.FAT_ARROW && arrow.TokenKind != token.ARROW {
			return
		}
		// The white space after the arrow goes with it, up to the branch
		// when the branch stands on the same line.
		end := arrow.ByteEnd
		if next := s.tokens[at+2]; next.Line == arrow.Line {
			end = next.ByteStart
		}
		edits = append(edits, twinEdit{s.tokens[at].ByteStart, end, ""})
	}
	plan.edits = append(plan.edits, edits...)
	plan.notes = append(plan.notes, fmt.Sprintf("with positional branches: the match of line %d", s.tokens[question].Line))
}

// planTails puts, in each brace block of a body, the statements after the
// first in a block of their own (docs/spec/10-syntax.md section 4c: a
// brace block in statement position is a scope of its own, whose bindings
// end with it, and assignments inside reach the declaring scope).
//
// The block's last expression may be its value and stays outside. What
// the statements left outside read must still be declared: the new block
// begins after the last statement that declares a name they spell. A
// `defer` runs at the end of the block that holds it, so the new block
// begins after the last one too. And a propagation is legal only where
// the block's value is the function's result (section 2d: "a bare nested
// `{ … }` is a statement whose value is `()`, not a tail expression"), so
// in a block of its own it is refused (`OAK-M0401`): the new block begins
// after the last statement that holds a `try`.
func (s *twinSource) planTails() {
	plan := &twinPlan{}
	for _, block := range s.blocks {
		firsts, lasts, closes, ok := s.extents(block)
		if !ok || len(firsts) < 2 {
			continue
		}
		// The statements from begin up to end, end excluded, go in.
		begin, end := 1, len(firsts)
		if _, isExpression := block.Statements[end-1].(*ast.ExpressionStatement); isExpression {
			end--
		}
		outside := map[string]bool{}
		if end < len(firsts) {
			for _, tok := range s.tokens[firsts[end]:closes] {
				if tok.TokenKind == token.IDENT {
					outside[tok.Literal] = true
				}
			}
		}
		for i := begin; i < end; i++ {
			for _, tok := range s.tokens[firsts[i] : lasts[i]+1] {
				if tok.TokenKind == token.TRY {
					begin = i + 1
					break
				}
			}
			switch declares := block.Statements[i].(type) {
			case *ast.DeferStatement:
				begin = i + 1
			case *ast.VariableDeclaration:
				if declares.Name != nil && outside[declares.Name.Value] {
					begin = i + 1
				}
			case *ast.FunctionStatement:
				if declares.Name != nil && outside[declares.Name.Value] {
					begin = i + 1
				}
			case *ast.ADTType:
				if declares.Name != nil && outside[declares.Name.Value] {
					begin = i + 1
				}
			}
		}
		// A brace on the line after a name or a closing bracket is read with
		// it, as the record literal of a type (`Point` and then `{`): the
		// new block begins after a statement that ends in neither.
		// And braces whose content reads as record syntax are a record: a
		// name and a colon, and then a comma or the closing brace before
		// any `=` (section 4c; parser.recordLiteralAhead).
		for begin < end && (s.tokens[lasts[begin-1]].TokenKind == token.IDENT || s.tokens[lasts[begin-1]].TokenKind == token.RBRACK ||
			s.readsAsRecord(firsts[begin], lasts[end-1])) {
			begin++
		}
		if begin >= end {
			continue
		}
		// The braces go on lines of their own: before the first statement
		// that goes in, and before what follows the last.
		after := closes
		if end < len(firsts) {
			after = firsts[end]
		}
		lead, alone := s.indent(firsts[begin])
		_, afterAlone := s.indent(after)
		if !alone || !afterAlone || !s.endsLine(lasts[end-1]) {
			continue
		}
		plan.edit(s.lineStart(s.tokens[firsts[begin]].ByteStart), s.lineStart(s.tokens[firsts[begin]].ByteStart), lead+"{\n")
		plan.edit(s.lineStart(s.tokens[after].ByteStart), s.lineStart(s.tokens[after].ByteStart), lead+"}\n")
		plan.notes = append(plan.notes, fmt.Sprintf("in a block of their own: lines %d to %d", s.tokens[firsts[begin]].Line, s.tokens[lasts[end-1]].Line))
	}
	s.plans[TwinBlockTail] = plan
}

// readsAsRecord reports whether the tokens from first to last, put in
// braces in statement position, are read as a record and not as a block
// (docs/spec/10-syntax.md section 4c): a name and a colon followed, outside
// any bracket, by a comma or by the closing brace before any `=`, `:=` or
// `;`; or a name and a `|`.
func (s *twinSource) readsAsRecord(first, last int) bool {
	if s.tokens[first].TokenKind != token.IDENT || first+1 > last {
		return false
	}
	switch s.tokens[first+1].TokenKind {
	case token.PIPE:
		return true
	case token.COLON:
	default:
		return false
	}
	depth := 0
	for _, tok := range s.tokens[first+2 : last+1] {
		switch tok.TokenKind {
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
		}
	}
	return true
}

// planWhiles writes each loop body in braces by indentation, and each one
// written by indentation in braces (docs/spec/00-constitution.md, "Syntax
// equivalence": the two are spellings of one syntax tree and one
// semantics; docs/spec/10-syntax.md section 4). The twin is held to the
// tree of the original.
func (s *twinSource) planWhiles() {
	layout, braces := &twinPlan{same: true}, &twinPlan{same: true}
	for _, loop := range s.whiles {
		header, found := s.place(loop.Token)
		if !found || loop.Body == nil || len(loop.Body.Statements) == 0 {
			continue
		}
		// The loop's indentation is the column its line begins at.
		margin := s.tokens[header].Column
		for i := header; i > 0 && s.tokens[i-1].Line == s.tokens[header].Line; i-- {
			margin = s.tokens[i-1].Column
		}
		if open, explicit := s.place(loop.Body.Token); explicit && s.tokens[open].TokenKind == token.LBRACE {
			s.whileByIndentation(layout, header, open, margin)
		} else if loop.Body.Token.Synthetic {
			s.whileInBraces(braces, loop, header)
		}
	}
	s.plans[TwinWhileLayout], s.plans[TwinWhileBraces] = layout, braces
}

// whileByIndentation takes the braces of a loop body away. The layout pass
// opens a body at a line indented further than the loop's and closes it at
// the first line indented less than the body's first, so the brace that
// opens stands last on the loop's line, the one that closes alone on its
// line, and every line between them at the body's indentation or beyond.
func (s *twinSource) whileByIndentation(plan *twinPlan, header, open, margin int) {
	closes, found := s.closing(open)
	if !found || closes <= open+1 || s.tokens[open].Line != s.tokens[header].Line || !s.endsLine(open) {
		return
	}
	_, alone := s.indent(closes)
	if !alone || !s.endsLine(closes) || s.tokens[open+1].Line == s.tokens[open].Line {
		return
	}
	body := s.tokens[open+1].Column
	if body <= margin {
		return
	}
	depth := 0
	for i := open + 1; i < closes; i++ {
		tok := s.tokens[i]
		if depth == 0 && tok.Line > s.tokens[i-1].Line && tok.Column < body {
			return
		}
		switch tok.TokenKind {
		case token.LPAREN, token.LBRACK, token.LBRACE:
			depth++
		case token.RPAREN, token.RBRACK, token.RBRACE:
			depth--
		}
	}
	// What follows the body must end it: a line indented less, a closing
	// brace, the end of the file.
	if closes+1 < len(s.tokens) {
		if next := s.tokens[closes+1]; next.TokenKind != token.RBRACE && next.Column >= body {
			return
		}
	}
	plan.edit(s.tokens[open-1].ByteEnd, s.tokens[open].ByteEnd, "")
	plan.edit(s.lineStart(s.tokens[closes].ByteStart), s.lineEnd(s.tokens[closes].ByteEnd), "")
	plan.notes = append(plan.notes, fmt.Sprintf("by indentation: the loop of line %d", s.tokens[header].Line))
}

// whileInBraces puts a loop body written by indentation in braces: one
// after the loop's condition, one on a line of its own after the body's
// last line.
func (s *twinSource) whileInBraces(plan *twinPlan, loop *ast.WhileStatement, header int) {
	begins, found := s.first(loop.Body.Statements[0])
	if !found || begins <= header || s.tokens[begins].Line == s.tokens[header].Line {
		return
	}
	body := s.tokens[begins].Column
	ends := len(s.tokens) - 1
	depth := 0
scan:
	for i := begins; i < len(s.tokens); i++ {
		tok := s.tokens[i]
		if depth == 0 && i > begins && tok.Line > s.tokens[i-1].Line && tok.Column < body {
			ends = i - 1
			break
		}
		switch tok.TokenKind {
		case token.LPAREN, token.LBRACK, token.LBRACE:
			depth++
		case token.RPAREN, token.RBRACK, token.RBRACE:
			if depth--; depth < 0 {
				ends = i - 1
				break scan
			}
		}
	}
	if ends < begins || !s.endsLine(ends) || !s.endsLine(begins-1) {
		return
	}
	// The closing brace stands where the loop's line begins.
	line := s.text[s.lineStart(s.tokens[header].ByteStart):s.tokens[header].ByteStart]
	lead := line[:len(line)-len(strings.TrimLeft(line, " \t"))]
	closing := lead + "}\n"
	at := s.lineEnd(s.tokens[ends].ByteEnd)
	if at == len(s.text) && !strings.HasSuffix(s.text, "\n") {
		closing = "\n" + lead + "}\n"
	}
	plan.edit(s.tokens[begins-1].ByteEnd, s.tokens[begins-1].ByteEnd, " {")
	plan.edit(at, at, closing)
	plan.notes = append(plan.notes, fmt.Sprintf("in braces: the loop of line %d", s.tokens[header].Line))
}

// planRemovals takes away the declarations of bodies that nothing uses: a
// function whose name the program spells once, where it is declared
// (docs/spec/10-syntax.md section 3: a declaration runs nothing), and a
// binding spelled once whose initializer is a literal, a conversion of
// one, or absent (section 2: a zero value). Such an initializer has no
// effect, reaches no trap, and its value is read by nothing, which is all
// section 3d makes of an evaluation.
func (s *twinSource) planRemovals() {
	plan := &twinPlan{}
	for _, block := range s.blocks {
		firsts, lasts, _, ok := s.extents(block)
		if !ok || len(firsts) < 2 {
			continue
		}
		for i, statement := range block.Statements {
			name, what := "", ""
			switch declares := statement.(type) {
			case *ast.FunctionStatement:
				if declares.Name != nil && declares.Receiver == nil && declares.Body != nil && declares.ExternSymbol == "" {
					name, what = declares.Name.Value, "the function"
				}
			case *ast.VariableDeclaration:
				if declares.Name != nil && twinInert(declares.Value) && s.tokens[firsts[i]].Line == s.tokens[lasts[i]].Line {
					name, what = declares.Name.Value, "the binding"
				}
			}
			_, alone := s.indent(firsts[i])
			if name == "" || name == "_" || s.spelledTimes(name) != 1 || !alone || !s.endsLine(lasts[i]) {
				continue
			}
			plan.edit(s.lineStart(s.tokens[firsts[i]].ByteStart), s.lineEnd(s.tokens[lasts[i]].ByteEnd), "")
			plan.notes = append(plan.notes, fmt.Sprintf("taken away: %s %s of line %d", what, name, s.tokens[firsts[i]].Line))
		}
	}
	s.plans[TwinRemoveUnused] = plan
}

// twinInert reports an initializer whose evaluation is nothing but its
// value: none, a literal, the negation of one, a conversion of one to a
// number.
func twinInert(value ast.Expression) bool {
	switch v := value.(type) {
	case nil:
		return true
	case *ast.IntegerLiteral, *ast.FloatLiteral, *ast.Boolean, *ast.StringLiteral:
		return true
	case *ast.PrefixExpression:
		if v.Operator != "-" {
			return false
		}
		_, integer := v.Right.(*ast.IntegerLiteral)
		_, float := v.Right.(*ast.FloatLiteral)
		return integer || float
	case *ast.InvocationExpression:
		callee, named := v.Function.(*ast.Identifier)
		return named && twinNumbers[callee.Value] && len(v.Arguments) == 1 && twinInert(v.Arguments[0]) && v.Arguments[0] != nil
	}
	return false
}

// twinGrouped are the operators whose operands the suite puts in
// parentheses: those of arithmetic, of comparison, of logic and of bits.
var twinGrouped = map[string]bool{
	"+": true, "-": true, "*": true, "/": true, "%": true,
	"==": true, "!=": true, "<": true, "<=": true, ">": true, ">=": true,
	"&&": true, "||": true, "&": true, "|": true, "^": true, "<<": true, ">>": true,
}

// planParentheses puts every operand of an operator, every argument of a
// call and every index in parentheses. The specification says of
// parentheses that they group, and that the grouping of an expression is
// exactly its parse tree (docs/spec/20-types.md section 11.3, "Grouping
// and evaluation order are semantics"); an operand that is one already is
// grouped as it was. The tree has no node for a parenthesis, so the twin
// is held to having the original's tree, and a parser that reads the two
// as two trees is found without a compiler.
//
// Three things the syntax chapter says of a parenthesis bound the rewrite
// (docs/spec/10-syntax.md): a line that begins with one begins a statement
// (section 4a), so an operand that begins its line is left as it is;
// inside one a bare `|` is the operator and not the separator of arms
// (section 3b), which changes nothing for an operand that already was
// one; and each is a level of nesting (section 15), so a twin nested
// deeper than the parser reads is not made.
func (s *twinSource) planParentheses() {
	plan := &twinPlan{same: true}
	for _, body := range s.bodies {
		s.parenthesize(plan, body)
	}
	if len(plan.edits) != 0 {
		plan.notes = append(plan.notes, fmt.Sprintf("in parentheses: %d operands", len(plan.edits)/2))
	}
	s.plans[TwinParentheses] = plan
}

// group puts one operand in parentheses, when the suite can place it and
// it does not begin its line.
func (s *twinSource) group(plan *twinPlan, operand ast.Expression) {
	start, end, ok := s.extent(operand)
	if !ok {
		return
	}
	if at, found := s.at[start]; !found {
		return
	} else if _, alone := s.indent(at); alone {
		return
	}
	plan.edit(start, start, "(")
	plan.edit(end, end, ")")
}

// extent returns the bytes of an expression, for the kinds the suite can
// place: a name, a literal, a call, an index, a member, an operator with
// its operands. The brackets that close a call or an index are of it; a
// parenthesis around it is not, which the tree does not hold.
func (s *twinSource) extent(expression ast.Expression) (start, end int, ok bool) {
	switch e := expression.(type) {
	case *ast.Identifier:
		if at, found := s.place(e.Token); found && e.Origin == ast.OriginalIdentifier && e.Token.Literal == e.Value && s.tokens[at].TokenKind == token.IDENT {
			return e.Token.ByteStart, e.Token.ByteEnd, true
		}
	case *ast.IntegerLiteral, *ast.FloatLiteral, *ast.StringLiteral, *ast.Boolean:
		first, found := twinFirstToken(reflect.ValueOf(expression))
		last, _ := twinLastToken(reflect.ValueOf(expression))
		if _, placed := s.place(first); found && placed && first.ByteStart == last.ByteStart {
			return first.ByteStart, first.ByteEnd, true
		}
	case *ast.InvocationExpression:
		start, _, ok = s.extent(e.Function)
		open, found := s.place(e.Token)
		if !ok || !found || s.tokens[open].TokenKind != token.LPAREN {
			return 0, 0, false
		}
		if closes, found := s.closing(open); found {
			return start, s.tokens[closes].ByteEnd, true
		}
	case *ast.IndexExpression:
		start, _, ok = s.extent(e.Left)
		if !ok || e.TypeForm != 0 {
			return 0, 0, false
		}
		if e.Dot {
			_, end, ok = s.extent(e.Index)
			return start, end, ok
		}
		open, found := s.place(e.Token)
		if !found || s.tokens[open].TokenKind != token.LBRACK {
			return 0, 0, false
		}
		if closes, found := s.closing(open); found {
			return start, s.tokens[closes].ByteEnd, true
		}
	case *ast.PrefixExpression:
		_, end, ok = s.extent(e.Right)
		if _, found := s.place(e.Token); ok && found {
			return e.Token.ByteStart, end, true
		}
	case *ast.InfixExpression:
		start, _, ok = s.extent(e.Left)
		if !ok {
			return 0, 0, false
		}
		_, end, ok = s.extent(e.Right)
		return start, end, ok
	}
	return 0, 0, false
}

// parenthesize walks the expressions of a body that are values and groups
// their operands. It does not enter a type, a pattern, or the arguments of
// a builtin that may take something other than a value.
func (s *twinSource) parenthesize(plan *twinPlan, expression ast.Expression) {
	switch e := expression.(type) {
	case *ast.InfixExpression:
		if twinGrouped[e.Operator] {
			s.group(plan, e.Left)
			s.group(plan, e.Right)
			s.parenthesize(plan, e.Right)
		}
		s.parenthesize(plan, e.Left)
	case *ast.PrefixExpression:
		if e.Operator == "-" || e.Operator == "!" || e.Operator == "^" {
			s.group(plan, e.Right)
			s.parenthesize(plan, e.Right)
		}
	case *ast.InvocationExpression:
		switch callee := e.Function.(type) {
		case *ast.Identifier:
			if ordinary, _ := s.callOf(callee.Value); !ordinary {
				return
			}
		case *ast.IndexExpression:
			if !callee.Dot {
				return
			}
			s.parenthesize(plan, callee.Left)
		default:
			return
		}
		for _, argument := range e.Arguments {
			s.group(plan, argument)
			s.parenthesize(plan, argument)
		}
	case *ast.IndexExpression:
		if e.TypeForm != 0 {
			return
		}
		s.parenthesize(plan, e.Left)
		if !e.Dot {
			s.group(plan, e.Index)
			s.parenthesize(plan, e.Index)
		}
	case *ast.MatchExpression:
		s.parenthesize(plan, e.Scrutinee)
		for _, arm := range e.Arms {
			if arm != nil {
				s.parenthesize(plan, arm.Body)
			}
		}
	case *ast.BlockExpression:
		if e.Block != nil {
			s.parenthesizeStatements(plan, e.Block.Statements)
		}
	case *ast.FunctionLiteral:
		if e.Body != nil {
			s.parenthesizeStatements(plan, e.Body.Statements)
		}
	case *ast.ArrayLiteral:
		for _, element := range e.Elements {
			s.parenthesize(plan, element)
		}
	}
}

func (s *twinSource) parenthesizeStatements(plan *twinPlan, statements []ast.Statement) {
	for _, statement := range statements {
		switch st := statement.(type) {
		case *ast.VariableDeclaration:
			s.parenthesize(plan, st.Value)
		case *ast.AssignmentStatement:
			s.parenthesize(plan, st.Value)
		case *ast.ExpressionStatement:
			s.parenthesize(plan, st.Expression)
		case *ast.ReturnStatement:
			s.parenthesize(plan, st.Value)
		case *ast.IndexAssignmentStatement:
			if st.Target != nil {
				s.parenthesize(plan, st.Target)
			}
			s.parenthesize(plan, st.Value)
		case *ast.WhileStatement:
			s.parenthesize(plan, st.Condition)
			if st.Body != nil {
				s.parenthesizeStatements(plan, st.Body.Statements)
			}
		case *ast.BlockStatement:
			s.parenthesizeStatements(plan, st.Statements)
		case *ast.FunctionStatement:
			s.parenthesize(plan, st.Body)
		}
	}
}
