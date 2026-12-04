package compiler

import (
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/codegen"
)

// The body of a function literal is lowered as the same body in a
// function of the package is (library request D63).
//
// The rows are bodies and holders. A body is a few statements that the
// lowering does something for: it writes the annotation of an inferred
// local, the shape of a bare list literal, the saturation of an index,
// a slice bound or a store wider than 64 bits, the statement form of a
// match that carries statements. A holder is a way a function literal
// stands in a program: bound to a local, passed as an argument, returned,
// stored in a field or in a variant, bound at the top of the package,
// capturing a local, nested in another literal, with an expression for
// its body. Every row's program holds the body twice, in the literal and
// in a function of the package that is its twin.
//
// What the test holds is the one thing that follows from the rule and
// from nothing else: the C the backend writes for the literal's body is
// the C it writes for the twin's, but for the names the backend makes up.
// It holds every case the lowering has and every one it gains, because
// it compares what comes out and not what the lowering did. On the
// lowering before this change every row with a block body fails.

// literalBody is a body the lowering does something for.
type literalBody struct {
	name string
	// does says what the lowering does for the body.
	does string
	// body is the statements; the last is the value, an i64.
	body []string
	// gives is what a call of the body gives, as an Oak expression, or
	// "trap" where the language stops the program.
	gives string
}

// The parameters every body is written over, and the arguments every row
// passes: a 64-bit value that 32 bits cut, a variant, an array, an index
// in range, an index wider than 64 bits that is out of range and whose
// low 64 bits are in range, a float with a fraction, and an unsigned
// value that is negative as a signed one.
const (
	literalBodyParams = "q: i64, o: Opt0, v: [4]u8, j: u32, k: u128, x: f64, w: u32"
	literalBodyTypes  = "i64, Opt0, [4]u8, u32, u128, f64, u32"
	literalBodyNames  = "q, o, v, j, k, x, w"
	literalBodyArgs   = "4294967337, .Some0(3), [1, 2, 3, 4], 2, big0(), 1.25, 4000000000"
)

// literalBodyTop is what every row's program declares for its body.
var literalBodyTop = []string{
	"Opt0: type = None0 | Some0: u32",
	"big0: (): u128 = u128(18446744073709551615) + u128(2)",
}

var literalBodies = []literalBody{
	{"local-i64", "the annotation of an inferred local",
		[]string{"r := q", "r + 1"}, "4294967338"},
	{"local-u32", "the annotation of an inferred local",
		[]string{"r := w", "r < 5 ? 1 | 2"}, "2"},
	{"local-f64", "the annotation of an inferred local",
		[]string{"r := x", "i64_trunc_f64(r * 4.0)"}, "5"},
	{"local-u128", "the annotation of an inferred local",
		[]string{"r := k", "r > 5 ? 1 | 2"}, "1"},
	{"local-sum", "the annotation of an inferred local",
		[]string{"r := o", "r ? .Some0(n) => i64(n) + 2 | .None0 => 9"}, "5"},
	{"local-array", "the annotation of an inferred local",
		[]string{"r := v", "i64(r[1])"}, "2"},
	{"local-string", "the annotation of an inferred local",
		[]string{`s := "hello"`, "i64(len(s))"}, "5"},
	{"local-in-an-arm", "the annotation of an inferred local, and the hoisting of a match whose arm carries statements",
		[]string{"y: i64 = o ? .Some0(n) => {\n  t := q\n  t + 1\n} | .None0 => 0", "y"}, "4294967338"},
	{"local-in-a-branch", "the annotation of an inferred local, and the hoisting of a condition whose branch carries statements",
		[]string{"y: i64 = q > 0 ? {\n  t := q\n  t + 1\n} | {\n  0\n}", "y"}, "4294967338"},
	{"local-in-a-statement-branch", "the annotation of an inferred local, and the statement form of a condition",
		[]string{"n: i64 = 0", "q > 0 ? {\n  t := q\n  n = t + 1\n} | {\n  n = 2\n}", "n"}, "4294967338"},
	{"local-in-a-loop", "the annotation of an inferred local in the body of a loop",
		[]string{"n: i64 = 0", "m: u32 = 0", "while m < 1 {\n  t := q\n  n = t + 1\n  m = m + 1\n}", "n"}, "4294967338"},
	{"local-in-a-block", "the annotation of an inferred local in a block",
		[]string{"n: i64 = 0", "{\n  t := q\n  n = t + 1\n}", "n"}, "4294967338"},
	{"local-assigned-a-match", "the hoisting of a match assigned to a local",
		[]string{"y: i64 = 0", "y = o ? .Some0(n) => {\n  t := q\n  t + 1\n} | .None0 => 0", "y"}, "4294967338"},
	{"list-local", "the shape of a bare list literal bound to a local",
		[]string{"a := [q, q]", "a[1] + 1"}, "4294967338"},
	{"list-operand", "the shape of a bare list literal that is the operand of an index and of a length",
		[]string{"[q, q][1] + i64(len([q, q])) - 1"}, "4294967338"},
	{"index", "the lowering of an index",
		[]string{"i64(v[j])"}, "3"},
	{"index-out-of-range", "the lowering of an index",
		[]string{"i64(v[w])"}, "trap"},
	{"index-wide", "the saturation of an index wider than 64 bits",
		[]string{"i64(v[k])"}, "trap"},
	{"store", "the lowering of a store through an index",
		[]string{"a: [4]i64 = [0, 0, 0, 0]", "a[j] = q", "a[2] + 1"}, "4294967338"},
	{"store-wide", "the saturation of a store's index wider than 64 bits",
		[]string{"a: [4]u8 = [1, 2, 3, 4]", "a[k] = 9", "i64(a[1])"}, "trap"},
	{"slice", "the lowering of a slice",
		[]string{"a: [4]u8 = [1, 2, 3, 4]", "s := a[1:3]", "i64(s[0]) + i64(len(s))"}, "4"},
	{"slice-wide", "the saturation of a slice bound wider than 64 bits",
		[]string{"a: [4]u8 = [1, 2, 3, 4]", "s := a[0:k]", "i64(len(s))"}, "trap"},
	{"subslice-wide", "the saturation of a bound of subslice wider than 64 bits",
		[]string{"a: [4]u8 = [1, 2, 3, 4]", "s: []u8 = view(&a)", "i64(len(subslice(s, 0, k)))"}, "trap"},
	{"index-under-a-return", "the lowering of an index under an early return",
		[]string{"q > 5 ? {\n  return i64(v[k])\n} | {\n  r := q\n}", "7"}, "trap"},
	{"store-under-a-defer", "the lowering of a store that a defer runs",
		[]string{"a: [4]u8 = [1, 2, 3, 4]", "defer a[k] = 9", "i64(a[1])"}, "trap"},
	{"function-of-the-body", "the lowering of a function the body declares",
		[]string{"deep0: (p: i64): i64 {\n  t := p\n  t + 1\n}", "deep0(q)"}, "4294967338"},
	{"unsafe-block", "the lowering of an unsafe block",
		[]string{"n: i64 = 0", "unsafe {\n  t := q\n  n = [t, t][1] + 1\n}", "n"}, "4294967338"},
	{"record-field", "the lowering of the value of a record literal's field",
		[]string{"p := Pair0 { a: [q, q][1], b: 1 }", "p.a + p.b"}, "4294967338"},
	{"variant-payload", "the lowering of a variant's payload",
		[]string{"h: Wide0 = .Held0([q, q][1])", "h ? .Held0(n) => n + 1"}, "4294967338"},
	// A refinement declared under the name of a builtin type
	// (literalBodyDeclares): a call of the name constructs it, and where
	// a type is written the name is the builtin's (docs/spec/20-types.md
	// section 12). The annotation the lowering writes for a local of it,
	// and the element type of a list of it, is its base
	// (docs/spec/90-backend.md section 6a, library request D58), in a
	// literal's body as in a function's: spelled by the refinement's
	// name, the local was declared at the 32 bits of the builtin and cut
	// 4294967337 to 41, and without an annotation, as a literal's body
	// was left, it was an i32 and cut it the same.
	{"local-of-a-refinement-named-like-a-builtin", "the annotation of an inferred local of a refinement declared under a builtin type's name",
		[]string{"r := int(q)", "i64(r) + 1"}, "4294967338"},
	{"list-of-a-refinement-named-like-a-builtin", "the shape of a bare list literal of a refinement declared under a builtin type's name",
		[]string{"a := [int(q), int(q)]", "i64(a[1]) + 1"}, "4294967338"},
}

// literalBodyDeclares is what a body's program declares beside what every
// row declares.
var literalBodyDeclares = map[string][]string{
	"local-of-a-refinement-named-like-a-builtin": {"int: type = i64 where value > 5"},
	"list-of-a-refinement-named-like-a-builtin":  {"int: type = i64 where value > 5"},
}

// literalHolder is a way the body stands in a program: the declarations
// of the package, and the body of `row0`, which gives what the holder's
// call of the body gives.
type literalHolder struct {
	name string
	what string
	// literal reports a holder with a function literal; the others are
	// the twins a literal is read against through the commands.
	literal bool
	render  func(body string) (top []string, row string)
	// only reports the bodies the holder takes, where it does not take
	// every one.
	only func(body literalBody) bool
	// twin is the twin's parameters and body where they are not the
	// row's own: a holder that hands the body one more value.
	twin func(body string) (params, text string)
}

func literalWith(body string) string {
	return "fn(" + literalBodyParams + "): i64 " + body
}

var literalHolders = []literalHolder{
	{"function", "a function of the package", false, func(body string) ([]string, string) {
		return nil, "twin0(" + literalBodyArgs + ")"
	}, nil, nil},
	{"function-of-a-body", "a function declared in a body", false, func(body string) ([]string, string) {
		return nil, "{\n  inner0: (" + literalBodyParams + "): i64 " + indentBody(body, "  ") + "\n  inner0(" + literalBodyArgs + ")\n}"
	}, nil, nil},
	{"arm", "the block of an arm", false, func(body string) ([]string, string) {
		return []string{"Sel0: type = Off0 | On0: u32",
				"hold0: (sel: Sel0, " + literalBodyParams + "): i64 = sel ? .On0(u) => " + body + " | .Off0 => 0"},
			"hold0(.On0(1), " + literalBodyArgs + ")"
	}, nil, nil},
	{"local", "a literal bound to a local", true, func(body string) ([]string, string) {
		return nil, "{\n  g := " + indentBody(literalWith(body), "  ") + "\n  g(" + literalBodyArgs + ")\n}"
	}, nil, nil},
	{"argument", "a literal passed as an argument", true, func(body string) ([]string, string) {
		return []string{"apply0: (g: (" + literalBodyTypes + ") -> i64, " + literalBodyParams + "): i64 = g(" + literalBodyNames + ")"},
			"apply0(" + literalWith(body) + ", " + literalBodyArgs + ")"
	}, nil, nil},
	{"returned", "a literal returned from a function", true, func(body string) ([]string, string) {
		return []string{"make0: (): (" + literalBodyTypes + ") -> i64 = " + literalWith(body)},
			"{\n  g := make0()\n  g(" + literalBodyArgs + ")\n}"
	}, nil, nil},
	{"field", "a literal stored in a field", true, func(body string) ([]string, string) {
		return []string{"Box0: type = struct { run: (" + literalBodyTypes + ") -> i64 }"},
			"{\n  b: Box0 = Box0 { run: " + indentBody(literalWith(body), "  ") + " }\n  h := b.run\n  h(" + literalBodyArgs + ")\n}"
	}, nil, nil},
	{"payload", "a literal stored in a variant", true, func(body string) ([]string, string) {
		return []string{"Hold0: type = Has0: (" + literalBodyTypes + ") -> i64"},
			"{\n  h: Hold0 = .Has0(" + indentBody(literalWith(body), "  ") + ")\n  h ? .Has0(g) => g(" + literalBodyArgs + ")\n}"
	}, nil, nil},
	{"element", "a literal that is an element of a list", true, func(body string) ([]string, string) {
		literal := indentBody(literalWith(body), "  ")
		return nil, "{\n  fs := [" + literal + ", " + literal + "]\n  h := fs[1]\n  h(" + literalBodyArgs + ")\n}"
	}, nil, nil},
	{"returned-by-a-statement", "a literal that a return statement returns", true, func(body string) ([]string, string) {
		return []string{"give0: (early: Bool): (" + literalBodyTypes + ") -> i64 {\n  early ? {\n    return " + indentBody(literalWith(body), "    ") + "\n  } | {\n  }\n  twin0\n}"},
			"{\n  g := give0(true)\n  g(" + literalBodyArgs + ")\n}"
	}, nil, nil},
	{"arm-value", "a literal that is the value of an arm", true, func(body string) ([]string, string) {
		return []string{"Way0: type = Near0 | Far0"},
			"{\n  way: Way0 = .Near0\n  g: (" + literalBodyTypes + ") -> i64 = way ? .Near0 => " + indentBody(literalWith(body), "  ") + " | .Far0 => twin0\n  g(" + literalBodyArgs + ")\n}"
	}, nil, nil},
	{"assigned", "a literal assigned to a local", true, func(body string) ([]string, string) {
		return nil, "{\n  g: (" + literalBodyTypes + ") -> i64 = twin0\n  g = " + indentBody(literalWith(body), "  ") + "\n  g(" + literalBodyArgs + ")\n}"
	}, nil, nil},
	{"nested", "a literal in the body of another", true, func(body string) ([]string, string) {
		// The outer literal takes one parameter more, so that the two
		// are two types: a call through a value of the outer's own type
		// could be a call of itself (OAK-D0101).
		inner := "{\n  h := " + indentBody(literalWith(body), "  ") + "\n  h(" + literalBodyNames + ")\n}"
		outer := "fn(" + literalBodyParams + ", z: u8): i64 " + inner
		return nil, "{\n  g := " + indentBody(outer, "  ") + "\n  g(" + literalBodyArgs + ", 0)\n}"
	}, nil, nil},
	{"capturing", "a literal that captures a local of the function around it", true, func(body string) ([]string, string) {
		captured := "{\n  u: i64 = c\n" + strings.TrimPrefix(body, "{\n")
		return []string{"use0: (g: (" + literalBodyTypes + ") -> i64, " + literalBodyParams + "): i64 = g(" + literalBodyNames + ")"},
			"{\n  c: i64 = 0\n  use0(" + indentBody(literalWith(captured), "  ") + ", " + literalBodyArgs + ")\n}"
	}, nil, func(body string) (string, string) {
		return literalBodyParams + ", c: i64", "{\n  u: i64 = c\n" + strings.TrimPrefix(body, "{\n")
	}},
	{"expression", "a literal whose body is an expression", true, func(body string) ([]string, string) {
		expression := strings.TrimSuffix(strings.TrimPrefix(body, "{\n  "), "\n}")
		return nil, "{\n  g := fn(" + literalBodyParams + "): i64 = " + expression + "\n  g(" + literalBodyArgs + ")\n}"
	}, func(body literalBody) bool { return len(body.body) == 1 && !strings.Contains(body.body[0], "\n") }, nil},
}

func indentBody(text, by string) string {
	return strings.ReplaceAll(text, "\n", "\n"+by)
}

// literalRow is one row: a body in a holder.
type literalRow struct {
	body   literalBody
	holder literalHolder
}

func (r literalRow) id() string { return r.body.name + "/" + r.holder.name }

func literalRows() []literalRow {
	var rows []literalRow
	for _, body := range literalBodies {
		for _, holder := range literalHolders {
			if holder.only == nil || holder.only(body) {
				rows = append(rows, literalRow{body, holder})
			}
		}
	}
	return rows
}

// source is the row's program. `twin0` is the body in a function of the
// package and `row0` gives what the holder's call of the body gives; the
// program exits 42 where `row0` gives what the body gives, and a body
// the language stops never returns.
func (r literalRow) source() string {
	block := "{\n  " + indentBody(strings.Join(r.body.body, "\n"), "  ") + "\n}"
	top, row := r.holder.render(block)
	twinParams, twinBody := literalBodyParams, block
	if r.holder.twin != nil {
		twinParams, twinBody = r.holder.twin(block)
	}
	declarations := append([]string{}, literalBodyTop...)
	declarations = append(declarations, literalBodyDeclares[r.body.name]...)
	declarations = append(declarations,
		"Pair0: type = struct { a: i64, b: i64 }",
		"Wide0: type = Held0: i64",
		"twin0: ("+twinParams+"): i64 "+twinBody)
	declarations = append(declarations, top...)
	if strings.HasPrefix(row, "{") {
		declarations = append(declarations, "row0: (): i64 "+row)
	} else {
		declarations = append(declarations, "row0: (): i64 = "+row)
	}
	if r.body.gives == "trap" {
		declarations = append(declarations, "main: (): i32 = row0() == 0 ? 7 | 9")
	} else {
		declarations = append(declarations,
			"gives0: theorem () { row0() == "+r.body.gives+" }",
			"main: (): i32 = row0() == "+r.body.gives+" ? 42 | 7")
	}
	return strings.Join(declarations, "\n\n") + "\n"
}

// A function of the emitted C: a header at the start of a line that ends
// in `{`, and the lines to the `}` at the start of a line.
var cFunctionHeader = regexp.MustCompile(`^[A-Za-z_][^;{}]*\b(oak_[A-Za-z0-9_]+)\([^;{}]*\) \{$`)

// cFunctionBodies reads the bodies of the functions of emitted C, by
// name.
func cFunctionBodies(code string) map[string]string {
	bodies := map[string]string{}
	lines := strings.Split(code, "\n")
	for i := 0; i < len(lines); i++ {
		match := cFunctionHeader.FindStringSubmatch(lines[i])
		if match == nil {
			continue
		}
		var body []string
		for i++; i < len(lines) && lines[i] != "}"; i++ {
			body = append(body, lines[i])
		}
		bodies[match[1]] = strings.Join(body, "\n")
	}
	return bodies
}

var (
	cLineDirective = regexp.MustCompile(`(?m)^#line .*\n?`)
	cSpaces        = regexp.MustCompile(`[ \t]+`)
	// The names the backend makes up: a temporary it holds a value in,
	// a function it lifts a literal or a function of a body to.
	cMadeUpName = regexp.MustCompile(`\boak__seq_\d+\b|\boak_0lit_\d+\b|\boak_0local_\d+\b|\bdefer_result_\d+__`)
)

// butForNames is the text of a C body without what does not tell two
// bodies apart: the line directives, the runs of spaces, and the numbers
// in the names the backend makes up, which it counts across a function
// or a program.
func butForNames(body string) string {
	body = cLineDirective.ReplaceAllString(body, "")
	body = cSpaces.ReplaceAllString(body, " ")
	numbers := map[string]int{}
	body = cMadeUpName.ReplaceAllStringFunc(body, func(name string) string {
		kind := strings.TrimRight(strings.TrimRight(name, "_"), "0123456789")
		key := name
		if _, seen := numbers[key]; !seen {
			count := 0
			for other := range numbers {
				if strings.HasPrefix(other, kind) {
					count++
				}
			}
			numbers[key] = count
		}
		return fmt.Sprintf("%s#%d", kind, numbers[key])
	})
	var lines []string
	for _, line := range strings.Split(body, "\n") {
		if line = strings.TrimSpace(line); line != "" {
			lines = append(lines, line)
		}
	}
	return strings.Join(lines, "\n")
}

// literalFacts is what the compiler says of a row without building it.
type literalFacts struct {
	// vet is "accepted", or the refusal.
	vet string
	// left is what the lowering left of the program as the checker saw
	// it.
	left *loweringLeft
	// same reports that a function of the emitted C other than the
	// twin's has the twin's body, but for names; differs is the first
	// line of the nearest one that differs.
	same    bool
	differs string
	// declared counts the C texts, but for names, of the functions the
	// backend lifted functions of a body to: a function the row's body
	// declares is one of them in the twin and one in the holder.
	declared int
}

func factsOfLiteralRow(dir string, row literalRow) literalFacts {
	facts := literalFacts{left: newLoweringLeft()}
	comp := New().WithFile(filepath.Join(dir, "main.oak"), row.source())
	facts.vet = "accepted"
	if _, err := comp.WithCodegenChecks().SemanticModel().Get(); err != nil {
		facts.vet = "refused: " + firstLine(err.Error(), 2)
		return facts
	}
	lowering := comp
	lowering.options.InlineHelpers = true
	lowered, err := lowering.Lower().Get()
	if err != nil {
		facts.vet = "not lowered: " + firstLine(err.Error(), 2)
		return facts
	}
	whatTheLoweringLeft(row.id(), lowered.Model.Tree.Root, lowered.Root, lowered.Model.TypeChecker, facts.left)
	code, err := comp.EmitC().Get()
	if err != nil {
		facts.differs = "not emitted: " + firstLine(err.Error(), 2)
		return facts
	}
	bodies := cFunctionBodies(code)
	twin, found := bodies["oak_twin0"]
	if !found {
		facts.differs = "the emitted C has no function oak_twin0"
		return facts
	}
	want := butForNames(twin)
	var names []string
	lifted := map[string]bool{}
	for name := range bodies {
		if name != "oak_twin0" {
			names = append(names, name)
		}
		if strings.HasPrefix(name, "oak_0local_") {
			lifted[butForNames(bodies[name])] = true
		}
	}
	facts.declared = len(lifted)
	sort.Strings(names)
	best := -1
	for _, name := range names {
		got := butForNames(bodies[name])
		if got == want {
			facts.same = true
			return facts
		}
		// The nearest body is the one that agrees longest.
		gotLines, wantLines := strings.Split(got, "\n"), strings.Split(want, "\n")
		agree := 0
		for agree < len(gotLines) && agree < len(wantLines) && gotLines[agree] == wantLines[agree] {
			agree++
		}
		if agree > best && strings.HasPrefix(name, "oak_0lit_") {
			best = agree
			switch {
			case agree < len(gotLines) && agree < len(wantLines):
				facts.differs = fmt.Sprintf("%s has `%s` where the twin has `%s`", name, gotLines[agree], wantLines[agree])
			case agree < len(wantLines):
				facts.differs = fmt.Sprintf("%s ends where the twin has `%s`", name, wantLines[agree])
			default:
				facts.differs = fmt.Sprintf("%s has `%s` where the twin ends", name, gotLines[agree])
			}
		}
	}
	if facts.differs == "" {
		facts.differs = "the emitted C has no function a literal was lifted to"
	}
	return facts
}

func firstLine(text string, lines int) string {
	parts := strings.SplitN(text, "\n", lines+1)
	if len(parts) > lines {
		parts = parts[:lines]
	}
	text = strings.Join(parts, " ")
	if len(text) > 240 {
		text = text[:240]
	}
	return text
}

// TestALiteralsBodyIsEmittedAsItsTwins holds every row: `oak vet` accepts
// the program, the lowering leaves nothing of it as the checker saw it,
// and the emitted C holds the twin's body twice, but for names.
//
// OAK_LITERAL_BODY_WRITE names a directory the rows' programs are written
// to, for the commands; OAK_LITERAL_BODY_ROWS a pattern of the rows to
// take.
func TestALiteralsBodyIsEmittedAsItsTwins(t *testing.T) {
	rows := literalRows()
	if pattern := os.Getenv("OAK_LITERAL_BODY_ROWS"); pattern != "" {
		match := regexp.MustCompile(pattern)
		var kept []literalRow
		for _, row := range rows {
			if match.MatchString(row.id()) {
				kept = append(kept, row)
			}
		}
		rows = kept
	}
	if dir := os.Getenv("OAK_LITERAL_BODY_WRITE"); dir != "" {
		for _, row := range rows {
			name := filepath.Join(dir, strings.ReplaceAll(row.id(), "/", "__")+".oak")
			if err := os.WriteFile(name, []byte(row.source()), 0o644); err != nil {
				t.Fatal(err)
			}
		}
	}
	root := t.TempDir()
	held := 0
	for i, row := range rows {
		dir := filepath.Join(root, fmt.Sprint(i))
		if err := os.MkdirAll(dir, 0o755); err != nil {
			t.Fatal(err)
		}
		facts := factsOfLiteralRow(dir, row)
		if facts.vet != "accepted" {
			t.Errorf("%s: `oak vet` does not accept the row's program (%s)", row.id(), facts.vet)
			continue
		}
		holds := true
		if len(facts.left.declarations)+len(facts.left.literals)+len(facts.left.statements) != 0 {
			t.Errorf("%s (%s): the lowering leaves the body as the checker saw it: %s", row.id(), row.body.does, facts.left)
			holds = false
		}
		// A twin's body is the function's own: only a literal's is read
		// against it.
		if row.holder.literal && !facts.same {
			t.Errorf("%s (%s): the C of the literal's body is not the C of the same body in a function of the package: %s", row.id(), row.body.does, facts.differs)
			holds = false
		}
		// A function the body declares is lifted once for the twin and
		// once for each literal: one C text, but for names.
		if row.holder.literal && facts.declared > 1 {
			t.Errorf("%s (%s): a function the body declares is written as %d C texts, in the literal and in the function of the package", row.id(), row.body.does, facts.declared)
			holds = false
		}
		if holds {
			held++
		}
	}
	t.Logf("%d rows of %d bodies in %d holders: %d hold", len(rows), len(literalBodies), len(literalHolders), held)
}

// An untyped literal, `fn(a) { ... }`, is lifted with the signature the
// checker gave it, which the backend reads by the literal's node and, for
// a literal that is not the checker's node, by its token
// (codegen.signedFunctionLiteral). The literal a backend is handed is the
// lowering's copy now: it keeps the token, so the signature is found, and
// the C holds a lifted function and not the name the backend writes for a
// literal it cannot sign.
func TestAnUntypedLiteralKeepsItsSignatureWhenItIsLowered(t *testing.T) {
	source := "apply: (g: (i32) -> i32, v: i32): i32 = g(v)\n" +
		"main: (): i32 {\n" +
		"  g := fn(a) {\n    r := a\n    r + 1\n  }\n" +
		"  h := fn(a) { a + 2 }\n" +
		"  apply(fn(a) {\n    s := a\n    s - 2\n  }, g(41) + h(0))\n" +
		"}\n"
	comp := New().WithFile(filepath.Join(t.TempDir(), "main.oak"), source)
	code, err := comp.EmitC().Get()
	if err != nil {
		t.Fatalf("the program is not emitted: %v", err)
	}
	if name := codegen.FailClosedName(code); name != "" {
		t.Fatalf("the emitted C holds %s", name)
	}
	if lifted := len(regexp.MustCompile(`(?m)^[A-Za-z_][^;{}]*\boak_0lit_\d+\([^;{}]*\) \{$`).FindAllString(code, -1)); lifted != 3 {
		t.Fatalf("the emitted C defines %d lifted literals, want the program's three", lifted)
	}
}
