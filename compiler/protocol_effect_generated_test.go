package compiler

import (
	"fmt"
	"math/rand"
	"strings"
	"testing"
	"time"

	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// No step that name_legal admits traps in name_next (library request
// D102; docs/spec/112-protocols.md section 1, "An index is bounded by
// its line").
//
// The programs are generated, two thousand of them from one seed: a
// protocol with a record of two scalars and two arrays, and one line
// whose guard and effect are drawn from the forms a line can take:
// stores through constant, payload, record and local indexes, locals
// declared and assigned, a conditional with stores in its arms, a loop,
// a block in a right-hand side that stores, and reads of what an earlier
// statement stored. Nothing in them traps but an index out of range: the
// arithmetic is sums of small numbers.
//
// Each program is accepted, or refused at the clause under OAK-M0301: no
// other diagnostic, and none in the code the compiler generated. An
// accepted program takes, for every payload from 0 to 6, up to three
// steps that name_legal admits, and main gives 42: a trap of either
// function is no 42.
//
// Before the bound of an index was written for where the index is read,
// 37 of these programs had a legal step that trapped, and 66 were refused
// for a name the bound could not see (an undefined variable).
type effectGenerator struct {
	r      *rand.Rand
	locals []string
	next   int
}

func (g *effectGenerator) pick(options ...string) string { return options[g.r.Intn(len(options))] }

// value is a u32 expression that does not trap by itself.
func (g *effectGenerator) value(depth int) string {
	options := []string{"0", "1", "2", "3", "5", "to", "data.pos", "data.other", "data.pos + 1", "to + 1"}
	options = append(options, g.locals...)
	if depth > 0 {
		options = append(options, "data.cells["+g.index(depth-1)+"]", "data.more["+g.index(depth-1)+"]")
	}
	return g.pick(options...)
}

// index is an expression that stands as an index.
func (g *effectGenerator) index(depth int) string {
	options := []string{"0", "1", "3", "to", "to", "data.pos", "data.other", "to + 1", "data.pos + 1"}
	options = append(options, g.locals...)
	options = append(options, g.locals...)
	if depth > 0 {
		options = append(options, "data.cells["+g.index(depth-1)+"]", "data.more["+g.index(depth-1)+"]", "(to == 0 ? u32("+g.value(0)+") | u32("+g.value(0)+"))")
	}
	return g.pick(options...)
}

func (g *effectGenerator) condition() string {
	return g.pick("to == 0", "to != 3", "data.pos < 2", "data.other != 0", "to < 4 && data.pos < 3")
}

// store is one store through a path.
func (g *effectGenerator) store() string {
	switch g.r.Intn(5) {
	case 0:
		return "data.pos = " + g.value(1)
	case 1:
		return "data.other = " + g.value(1)
	case 2:
		return "data.more[" + g.index(1) + "] = " + g.value(1)
	default:
		return "data.cells[" + g.index(1) + "] = " + g.value(1)
	}
}

// statement is one statement of an effect; nested says that it stands in
// a branch, where no local is declared for the statements after it.
func (g *effectGenerator) statement(nested bool) string {
	switch choice := g.r.Intn(12); {
	case choice < 5:
		return g.store()
	case choice < 7 && !nested:
		g.next++
		name := fmt.Sprintf("k%d", g.next)
		text := name + ": u32 = " + g.value(1)
		g.locals = append(g.locals, name)
		return text
	case choice < 8 && len(g.locals) > 0:
		return g.locals[g.r.Intn(len(g.locals))] + " = " + g.value(1)
	case choice < 10 && !nested:
		return g.condition() + " ? { " + g.statement(true) + " } | { " + g.pick("", g.statement(true)) + " }"
	case choice < 11 && !nested:
		g.next++
		counter := fmt.Sprintf("i%d", g.next)
		return counter + ": u32 = 0; while " + counter + " < 2 { " + g.statement(true) + "; " + counter + " = " + counter + " + 1 }"
	case !nested:
		return "data.pos = " + g.condition() + " ? { " + g.store() + "; " + g.value(0) + " } | { " + g.value(0) + " }"
	}
	return g.store()
}

func (g *effectGenerator) program() string {
	g.locals, g.next = nil, 0
	guard := ""
	if g.r.Intn(2) == 0 {
		guard = " when " + g.pick("to < 6", "data.pos < 3", "data.cells[to] == 0", "data.other != 0", "to != 9 && data.more[to] < 4", "data.cells[data.pos] < 5")
	}
	var statements []string
	for n := 1 + g.r.Intn(4); n > 0; n-- {
		statements = append(statements, g.statement(false))
	}
	small := func() int { return g.r.Intn(6) }
	var b strings.Builder
	fmt.Fprintf(&b, "Gate: protocol = {\n  data { pos: u32, other: u32, cells: [4]u32, more: [3]u32 }\n  init { pos: %d, other: %d, cells: [4]u32{ %d, %d, %d, %d }, more: [3]u32{ %d, %d, %d } }\n  initial Idle\n", small(), small(), small(), small(), small(), small(), small(), small(), small())
	fmt.Fprintf(&b, "  set(to: u32): Idle -> Idle%s then { %s }\n}\n", guard, strings.Join(statements, "; "))
	b.WriteString("main: (): i32 {\n  store: [1]GateData\n  data: [*]GateData = span(&store)\n  s: GateState = gate_initial()\n")
	for to := 0; to <= 6; to++ {
		b.WriteString("  data[0] = gate_initial_data()\n")
		for step := 0; step < 3; step++ {
			fmt.Fprintf(&b, "  gate_legal(s, data[0], .Set(%d)) ? { s = gate_next(s, data, .Set(%d)) }\n", to, to)
		}
	}
	b.WriteString("  42\n}\n")
	return b.String()
}

func TestNoStepThatIsLegalTraps(t *testing.T) {
	g := &effectGenerator{r: rand.New(rand.NewSource(20261205))}
	const programs = 2000
	accepted, refused, otherwise, trapped := 0, 0, 0, 0
	// The first few of each kind are shown, and all are counted.
	const shown = 3
	for i := 0; i < programs; i++ {
		text := g.program()
		model, err := New().WithSource("generated.oak", text).Check().Get()
		if err != nil {
			if !strings.Contains(err.Error(), "OAK-M0301") || strings.Contains(err.Error(), "the code the compiler generated") {
				if otherwise++; otherwise <= shown {
					t.Errorf("program %d is refused, and not at the clause under OAK-M0301:\n%s\n%s", i, firstLines(err.Error(), 4), text)
				}
				continue
			}
			refused++
			continue
		}
		accepted++
		if got := mainOfTheSteps(model, 30*time.Second); got != "42" {
			if trapped++; trapped <= shown {
				t.Errorf("program %d: main gives %s, want 42: a step that name_legal admits traps, or name_legal does:\n%s", i, got, text)
			}
		}
	}
	t.Logf("%d programs: %d accepted, %d refused at the clause", programs, accepted, refused)
	if otherwise > 0 || trapped > 0 {
		t.Errorf("%d programs are refused in other words than the clause's, and in %d a step that is legal traps", otherwise, trapped)
	}
	if accepted < programs/4 || refused < programs/20 {
		t.Errorf("%d of %d programs are accepted and %d refused: the generator does not reach both", accepted, programs, refused)
	}
}

// mainOfTheSteps evaluates main in the interpreter under a time limit.
func mainOfTheSteps(model *SemanticModel, limit time.Duration) (out string) {
	defer func() {
		if r := recover(); r != nil {
			out = fmt.Sprintf("panic: %v", r)
		}
	}()
	control := &object.Control{}
	timer := time.AfterFunc(limit, control.Interrupt)
	defer timer.Stop()
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	env.SetControl(control)
	if e, isErr := evaluator.Eval(model.Tree.Root, env).(*object.Error); isErr {
		return "stopped: " + e.Message
	}
	result := evaluator.Eval(parser.New(layout.New(scanner.New("main()"))).ParseProgram(), env)
	if control.Interrupted() {
		return fmt.Sprintf("no end within %v", limit)
	}
	if e, isErr := result.(*object.Error); isErr {
		return "stopped: " + e.Message
	}
	if result == nil {
		return "nothing"
	}
	return result.Inspect()
}
