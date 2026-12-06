package zerovalues_test

import (
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strconv"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/internal/ice"
	"github.com/SCKelemen/oak/internal/zerovalues"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/prove"
	"github.com/SCKelemen/oak/scanner"
)

// envOut names a file that takes one line for each program of the table:
// its row, what `oak vet` and the provers' check say of it, what `probe()`
// gives in the interpreter and what the Go ladder says of the theorem.
// With it set the test writes the table and does not fail, so the table
// can be read on an interpreter that does not hold it yet.
const envOut = "OAK_ZEROVALUES_OUT"

// outcome is what the commands that do not compile make of one program.
type outcome struct {
	// vet is what `oak vet` says: empty where it accepts, and otherwise
	// the codes it refuses with. front is the same for the check that
	// `oak prove` and a session make.
	vet, front string
	// session is what `probe()` gives once the whole program has been
	// evaluated, as a session evaluates its declarations: a number, or
	// "stopped: " and why.
	session string
	// prover is what the Go ladder says of the theorem, as `oak prove
	// --solver go` does: its status, and why where it is not decided.
	prover string
}

var codeOf = regexp.MustCompile(`OAK-[A-Z][0-9]+`)

// refusal is the codes of a refusal, sorted, as the table records them.
func refusal(err error) string {
	found := map[string]bool{}
	for _, code := range codeOf.FindAllString(err.Error(), -1) {
		found[code] = true
	}
	codes := make([]string, 0, len(found))
	for code := range found {
		codes = append(codes, code)
	}
	sort.Strings(codes)
	if len(codes) == 0 {
		return "refused: " + strings.Join(strings.Fields(err.Error()), " ")
	}
	return strings.Join(codes, " ")
}

// run takes one program through the checks and the interpreter.
func run(dir, source string) (out outcome) {
	outer := ice.Current()
	defer func() {
		if value := recover(); value != nil {
			out.prover = "internal: " + strings.Join(strings.Fields(fmt.Sprint(value)), " ")
			ice.Resume(outer)
		}
	}()
	path := filepath.Join(dir, "main.oak")
	if err := os.MkdirAll(dir, 0o755); err != nil {
		return outcome{front: "internal: " + err.Error()}
	}
	if err := os.WriteFile(path, []byte(source), 0o644); err != nil {
		return outcome{front: "internal: " + err.Error()}
	}
	if _, err := compiler.New().WithFile(path, source).WithCodegenChecks().SemanticModel().Get(); err != nil {
		out.vet = refusal(err)
	}
	// A session evaluates the program whole.
	checked, err := compiler.New().WithFile(path, source).Check().Get()
	if err != nil {
		out.front = refusal(err)
		return out
	}
	env := object.NewEnvironment()
	env.SetCheckedTypes(checked.TypeChecker)
	if failed, isErr := evaluator.Eval(checked.Tree.Root, env).(*object.Error); isErr {
		out.session = "stopped: " + failed.Message
	} else {
		switch value := evaluator.Eval(parser.New(layout.New(scanner.New("probe()"))).ParseProgram(), env).(type) {
		case *object.Error:
			out.session = "stopped: " + value.Message
		case *object.Integer:
			out.session = strconv.FormatInt(value.Value, 10)
		default:
			out.session = "value: " + value.Inspect()
		}
	}
	// `oak prove` checks the program with its obligations and loads it
	// statement by statement (prove/environment.go).
	model, err := compiler.New().WithSyntaxRewrite(prove.Obligations).WithFile(path, source).Check().Get()
	if err != nil {
		out.prover = "refused " + refusal(err)
		return out
	}
	results, err := prove.Theorems(model, 0)
	if err != nil {
		out.prover = "stopped: " + strings.Join(strings.Fields(err.Error()), " ")
		return out
	}
	out.prover = "no theorem"
	for _, result := range results {
		if result.Name != zerovalues.Theorem {
			continue
		}
		out.prover = string(result.Status)
		if result.Status != prove.Decided {
			out.prover += ": " + strings.Join(strings.Fields(result.Detail), " ")
		}
	}
	return out
}

func (o outcome) String() string {
	accept := func(codes string) string {
		if codes == "" {
			return "accept"
		}
		return "refused " + codes
	}
	return fmt.Sprintf("vet %s\tcheck %s\tprobe %s\ttheorem %s", accept(o.vet), accept(o.front), o.session, o.prover)
}

// otherwise are the rows whose program the provers' check accepts and that
// do not give 0 with a decided theorem, each with what it gives, the
// words its theorem's row begins with, and why that is not the zero
// value's doing.
var otherwise = map[string]struct{ session, prover, why string }{
	"global-span": {
		session: "0",
		prover:  "open: evaluation failed at (no parameters): package state x is not quantified by the finite decider",
		why:     "a global span is package state, which the provers do not quantify (docs/spec/125-verification.md section 3)",
	},
}

// TestStorageDeclaredWithoutAValueIsToldWhatItsTwinIs holds every row of
// the table (docs/spec/125-verification.md section 4.4). The checks say of
// each program what they said before the interpreter was repaired. Where
// the provers' check accepts the program, `probe()` is 0 in the
// interpreter and the theorem that says so is decided; and the program's
// twin, where it has one that is accepted, gives the same and is told the
// same.
//
// A row of storage declared above its type holds on both roads: a session
// is told the types first (evaluator.BindTypes), and in the provers' load,
// which is in the file's order, the storage waits for its type and is
// given its zero value at the first read. Both provers refuted four of
// those rows.
//
// A row of storage of a sealed import's type has the same program through
// a plain import for its twin (zerovalues.Plain). Both provers left every
// one of those rows open, with the sentence of storage declared above its
// type, where the twin was decided: the fresh type has no declaration,
// and the interpreter did not ask which type it seals. Two of them are
// marked (Row.Waits): the checks say of each what they say today, and
// what a compiled lane makes of the program waits on another item.
func TestStorageDeclaredWithoutAValueIsToldWhatItsTwinIs(t *testing.T) {
	rows := zerovalues.Rows()
	if len(rows) < 200 {
		t.Fatalf("%d rows: the table lost some", len(rows))
	}
	base := t.TempDir()
	observe := os.Getenv(envOut) != ""
	failed := func(format string, args ...any) {
		if !observe {
			t.Errorf(format, args...)
		}
	}
	names := map[string]bool{}
	counts := map[string]int{}
	var lines, waits []string
	for _, row := range rows {
		if names[row.Name] {
			t.Fatalf("two rows are named %s", row.Name)
		}
		names[row.Name] = true
		got := run(filepath.Join(base, row.Name+"-bare"), row.Program())
		lines = append(lines, fmt.Sprintf("%s\t%s\tbare\t%s", row.Group, row.Name, got))

		if got.vet != row.Vet {
			failed("%s: `oak vet` says %q of the program, and said %q before the repair", row.Name, got.vet, row.Vet)
		}
		if got.front != row.Front {
			failed("%s: the provers' check says %q of the program, and said %q before the repair", row.Name, got.front, row.Front)
		}
		if row.Waits != "" {
			counts["waits on something the zero value does not decide"]++
			waits = append(waits, row.Name+": "+row.Waits)
		}
		if got.front != "" {
			counts["refused by the check"]++
			continue
		}

		wantSession, wantProver := "0", string(prove.Decided)
		class := "zero"
		if other, listed := otherwise[row.Name]; listed {
			wantSession, wantProver, class = other.session, other.prover, "otherwise: "+other.why
		}
		if got.session != wantSession {
			failed("%s: probe() is %s in the interpreter, want %s\n%s", row.Name, got.session, wantSession, row.Program())
		}
		if got.prover != wantProver && (class == "zero" || !strings.HasPrefix(got.prover, wantProver)) {
			failed("%s: the theorem is %s, want %s\n%s", row.Name, got.prover, wantProver, row.Program())
		}
		counts[class]++

		twin, has := row.TwinProgram()
		if !has {
			continue
		}
		told := run(filepath.Join(base, row.Name+"-twin"), twin)
		lines = append(lines, fmt.Sprintf("%s\t%s\ttwin\t%s", row.Group, row.Name, told))
		if told.front != "" {
			// The twin is no program: nothing writes the value, or the
			// check wants it written another way.
			counts["  of which the twin is refused by the check"]++
			continue
		}
		if got.session != told.session {
			failed("%s: probe() is %s, and %s in its twin\n%s", row.Name, got.session, told.session, row.Program())
		}
		if got.prover != told.prover && class == "zero" {
			failed("%s: the theorem is %s, and %s in its twin\n%s", row.Name, got.prover, told.prover, row.Program())
		}
		counts["  of which as the twin"]++
	}
	classes := make([]string, 0, len(counts))
	for class := range counts {
		classes = append(classes, class)
	}
	sort.Strings(classes)
	t.Logf("%d rows", len(rows))
	for _, class := range classes {
		t.Logf("  %4d  %s", counts[class], class)
	}
	for _, wait := range waits {
		t.Logf("  waits: %s", wait)
	}
	if observe {
		if err := os.WriteFile(os.Getenv(envOut), []byte(strings.Join(lines, "\n")+"\n"), 0o644); err != nil {
			t.Fatal(err)
		}
	}
}
