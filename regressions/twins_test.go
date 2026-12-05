package regressions

import (
	"bytes"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"sort"
	"strings"
	"testing"
)

// twinProgram is a program with one of everything the first
// transformations rewrite: a generic function and a plain one of the
// package, a function declared in a body, parameters, a local.
const twinProgram = `// A program for the twins.
pick[T]: (x: T, y: T): T = x

// sum adds.
sum: (a: u32, b: u32): u32 {
  c: u32 = a + b
  c
}

main: (): i32 {
  add5: (i: u32): u32 = i + u32(5)
  i32_bits_u32(pick(sum(u32(1), u32(2)), add5(u32(2))))
}
`

func twinOf(t *testing.T, source, transformation string) twin {
	t.Helper()
	if twinSameTree[transformation] != 0 {
		// Such a twin is built for a sample of the programs: the rewrite
		// itself is asked.
		s, err := readTwinSource(source)
		if err != nil {
			t.Fatal(err)
		}
		text, note, none := twinRewrites[transformation](s, nil)
		if none != "" {
			t.Fatalf("%s made no twin: %s", transformation, none)
		}
		return twin{Transformation: transformation, Source: text, Note: note}
	}
	twins, none := makeTwins("cases/twins/program.oak", source, DefaultTwinSeed)
	for _, twin := range twins {
		if twin.Transformation == transformation {
			return twin
		}
	}
	t.Fatalf("%s made no twin: %s", transformation, none[transformation])
	return twin{}
}

// TestTwinRewrites holds each transformation to the text it makes of one
// program.
func TestTwinRewrites(t *testing.T) {
	for transformation, want := range map[string]string{
		TwinRenameLocals: `// A program for the twins.
pick[T]: (x_tw1: T, y_tw1: T): T = x_tw1

// sum adds.
sum: (a_tw1: u32, b_tw1: u32): u32 {
  c_tw1: u32 = a_tw1 + b_tw1
  c_tw1
}

main: (): i32 {
  add5_tw1: (i_tw1: u32): u32 = i_tw1 + u32(5)
  i32_bits_u32(pick(sum(u32(1), u32(2)), add5_tw1(u32(2))))
}
`,
		TwinRenamePackage: `// A program for the twins.
pick_tw1[T]: (x: T, y: T): T = x

// sum adds.
sum_tw1: (a: u32, b: u32): u32 {
  c: u32 = a + b
  c
}

main: (): i32 {
  add5: (i: u32): u32 = i + u32(5)
  i32_bits_u32(pick_tw1(sum_tw1(u32(1), u32(2)), add5(u32(2))))
}
`,
		// A comment that stands on a declaration moves with it.
		TwinReverse: `main: (): i32 {
  add5: (i: u32): u32 = i + u32(5)
  i32_bits_u32(pick(sum(u32(1), u32(2)), add5(u32(2))))
}
// sum adds.
sum: (a: u32, b: u32): u32 {
  c: u32 = a + b
  c
}

// A program for the twins.
pick[T]: (x: T, y: T): T = x

`,
		// The function added stands after the one it is named after.
		TwinLocalFunction: strings.Replace(twinProgram, "main: ", `twin_unused_1: (): u32 {
  sum: (a: u32, b: u32): u32 = u32(93)
  u32(0)
}

main: `, 1),
		TwinLocalGeneric: strings.Replace(twinProgram, "// sum adds.", `twin_unused_1: (): u32 {
  pick[T]: (x: T, y: T): T = y
  u32(0)
}

// sum adds.`, 1),
		TwinPackageUnused: twinProgram + `
add5: (i: u32): u32 = u32(93)
`,
	} {
		if got := twinOf(t, twinProgram, transformation).Source; got != want {
			t.Errorf("%s made\n%s\nwant\n%s", transformation, got, want)
		}
	}
}

// TestTwinShuffleIsDrawnFromTheSeed holds the shuffle to an order that is
// neither the source's nor its reverse, the same in every run with one
// seed and one path.
func TestTwinShuffleIsDrawnFromTheSeed(t *testing.T) {
	var source strings.Builder
	for i := range 6 {
		fmt.Fprintf(&source, "f%d: (): u32 = u32(%d)\n\n", i, i)
	}
	source.WriteString("main: (): i32 = i32_bits_u32(f0() + f5())\n")
	first := twinOf(t, source.String(), TwinShuffle)
	if again := twinOf(t, source.String(), TwinShuffle); again != first {
		t.Errorf("two runs with one seed made two shuffles:\n%s\nand\n%s", first.Source, again.Source)
	}
	reverse := twinOf(t, source.String(), TwinReverse)
	if first.Source == reverse.Source || first.Source == source.String() {
		t.Errorf("the shuffle is the source or its reverse:\n%s", first.Source)
	}
	lines := func(text string) []string {
		lines := strings.Split(strings.TrimSpace(text), "\n")
		slices.Sort(lines)
		return slices.DeleteFunc(lines, func(line string) bool { return line == "" })
	}
	if !slices.Equal(lines(first.Source), lines(source.String())) {
		t.Errorf("the shuffle does not hold the lines of the source:\n%s", first.Source)
	}
	others := 0
	for seed := uint64(1); seed <= 8; seed++ {
		twins, _ := makeTwins("cases/twins/program.oak", source.String(), seed)
		for _, twin := range twins {
			if twin.Transformation == TwinShuffle && twin.Source != first.Source {
				others++
			}
		}
	}
	if others == 0 {
		t.Error("eight other seeds all drew the order of the default seed")
	}
	// Two declarations have two orders, and the reverse is the other one.
	_, none := makeTwins("cases/twins/program.oak", "f: (): u32 = u32(1)\n\nmain: (): i32 = i32_bits_u32(f())\n", DefaultTwinSeed)
	if why := none[TwinShuffle]; why == "" {
		t.Error("a program of two declarations was given a shuffle beside its reverse")
	}
}

// TestTwinNamesLeftAlone holds the renaming to the names it may not touch:
// each is a spelling that means something other than a declaration the
// suite sees, somewhere in the program.
func TestTwinNamesLeftAlone(t *testing.T) {
	for _, c := range []struct {
		name, source  string
		locals, whole []string
	}{
		{
			name: "a builtin's name is a call's meaning beside a binding of it (docs/spec/83-modules.md section 3.4)",
			source: `main: (): i32 {
  a: [3]u8 = [1, 2, 3]
  len: u32 = u32(40)
  min: u32 = u32(2)
  i32_bits_u32(len + min + len(a))
}
`,
			locals: []string{"a"},
		},
		{
			name: "main, a theorem, an export",
			source: `pub shown: (): u32 = u32(1)

holds: theorem () { shown() == u32(1) }

main: (): i32 = i32_bits_u32(shown())
`,
		},
		{
			name: "the label of a field, and a name after a dot",
			source: `Point: type = struct { x: u32, y: u32 }

norm: (p: Point, x: u32): u32 = p.x + p.y + x

main: (): i32 {
  y: u32 = u32(2)
  i32_bits_u32(norm(Point { x: u32(1), y: y }, u32(3)))
}
`,
			locals: []string{"p"},
			whole:  []string{"norm"},
		},
		{
			name: "a type, a variant and a type parameter",
			source: `Shape: type =
  | Circle: u32
  | Square: u32

area[T]: (s: Shape, unit: T): u32 = s ?
  | .Circle(r) -> r * r
  | .Square(side) -> side * side

main: (): i32 {
  s: Shape = .Circle(2)
  i32_bits_u32(area(s, u32(1)))
}
`,
			locals: []string{"r", "s", "side", "unit"},
			whole:  []string{"area"},
		},
		{
			name: "a name used where no declaration of a body is in scope",
			source: `first: (c: u32): u32 = c + u32(1)

second: (x: i32): i32 = c.extern("second")

main: (): i32 = i32_bits_u32(first(u32(1)))
`,
			locals: []string{"x"},
			whole:  []string{"first"},
		},
		{
			name: "a name a body declares and the package declares too is the package's to rename",
			source: `seven: (): u32 = u32(7)

use: (other: u32): u32 {
  seven: (): u32 = u32(1)
  seven() + other
}

main: (): i32 = i32_bits_u32(use(seven()))
`,
			locals: []string{"other"},
			whole:  []string{"seven", "use"},
		},
	} {
		s, err := readTwinSource(c.source)
		if err != nil {
			t.Errorf("%s: %v", c.name, err)
			continue
		}
		locals := s.renamable(func(n *twinName) bool { return n.inPackage == 0 && n.inBodies > 0 && !n.outside })
		whole := s.renamable(func(n *twinName) bool { return n.inPackage > 0 })
		if !slices.Equal(locals, c.locals) || !slices.Equal(whole, c.whole) {
			t.Errorf("%s:\n  names of bodies that may be renamed: %v, want %v\n  names of the package: %v, want %v", c.name, locals, c.locals, whole, c.whole)
		}
	}
}

// TestTwinOrderKeepsBindings holds the reordering to what the
// specification makes of the order of a file: a binding's initializer may
// read a constant declared earlier and no later one
// (docs/spec/60-effects-allocation.md section 10a), so the bindings keep
// their order among themselves while the functions around them move.
func TestTwinOrderKeepsBindings(t *testing.T) {
	const source = `ROWS: u32 = 3
first: (): u32 = ROWS
COLS: u32 = 4
CELLS: u32 = ROWS * COLS
main: (): i32 = i32_bits_u32(first() + CELLS)
`
	const want = `main: (): i32 = i32_bits_u32(first() + CELLS)
ROWS: u32 = 3
COLS: u32 = 4
first: (): u32 = ROWS
CELLS: u32 = ROWS * COLS
`
	if got := twinOf(t, source, TwinReverse).Source; got != want {
		t.Errorf("the reverse is\n%s\nwant\n%s", got, want)
	}
	// A package clause and an import stay where they are.
	const imports = `package main

bytes := import("bytes")

one: (): u32 = u32(1)

main: (): i32 = i32_bits_u32(one())
`
	if got := twinOf(t, imports, TwinReverse).Source; !strings.HasPrefix(got, "package main\n\nbytes := import(\"bytes\")\n\nmain: ") {
		t.Errorf("the reverse of a program with a package clause and an import is\n%s", got)
	}
}

// TestTwinsThatAreNotMade holds the transformations to the programs they
// do not apply to, and to saying why.
func TestTwinsThatAreNotMade(t *testing.T) {
	for _, c := range []struct {
		name, source, transformation, why string
	}{
		{"one declaration has no other order", "main: (): i32 = 0\n", TwinReverse, "fewer than two declarations"},
		{"main alone has no name of the package to rename", "main: (): i32 = 0\n", TwinRenamePackage, "no name of that kind"},
		{"main is not declared again in a body", "main: (): i32 = 0\n", TwinLocalFunction, "no function of the package"},
		{"no generic function", "one: (): u32 = u32(1)\n\nmain: (): i32 = i32_bits_u32(one())\n", TwinLocalGeneric, "no function of the package"},
		{"no function declared in a body", "one: (): u32 = u32(1)\n\nmain: (): i32 = i32_bits_u32(one())\n", TwinPackageUnused, "no name that only bodies declare"},
		{"a function of a builtin's name is not declared again", "len: (a: u32): u32 = a\n\nmain: (): i32 = i32_bits_u32(len(u32(1)))\n", TwinLocalFunction, "no function of the package"},
		{"a program the parser does not read", "main: (): i32 = (\n", TwinRenameLocals, twinUnread},
	} {
		twins, none := makeTwins("cases/twins/program.oak", c.source, DefaultTwinSeed)
		for _, twin := range twins {
			if twin.Transformation == c.transformation {
				t.Errorf("%s: %s made\n%s", c.name, c.transformation, twin.Source)
			}
		}
		if why := none[c.transformation]; !strings.Contains(why, c.why) {
			t.Errorf("%s: %s says %q, want a reason with %q", c.name, c.transformation, why, c.why)
		}
	}
}

// TestTwinAddsNoNameTheProgramDeclares holds the function a twin adds to
// names the program has not taken: a program may declare a refinement
// under the spelling of a builtin type, and there the spelling is the
// builtin where a type is written and the refinement's construction where
// it is called, so a function written `(): u32 { ... u32(0) }` is refused
// (regressions/twins/README.md, "The declaration that is added").
func TestTwinAddsNoNameTheProgramDeclares(t *testing.T) {
	const refined = "u32: type = u64 where value < 4\n\nsame: (x: u64): u64 = (x * u32(1)) + (u32(0) | x) - x\n\nmain: (): i32 = same(42) == u64(42) ? 42 | 7\n"
	added := twinOf(t, refined, TwinLocalFunction)
	if !strings.Contains(added.Source, "twin_unused_1: (): u16 {\n  same: (x: u64): u64 = u64(93)\n  u16(0)\n}\n") {
		t.Errorf("the function added beside a refinement named u32 is not written with u16:\n%s", added.Source)
	}
	if strings.Contains(added.Note, "(): u32") {
		t.Errorf("the note names the builtin the program declares a name for:\n%s", added.Note)
	}
	// A function whose result is spelled like the program's own type is
	// not copied: the constant the suite writes for it is that type's
	// construction.
	const result = "u32: type = u64 where value < 4\n\nlow: (x: u64): u32 = 1\n\nmain: (): i32 = low(7) == 1 ? 42 | 7\n"
	twins, none := makeTwins("cases/twins/program.oak", result, DefaultTwinSeed)
	for _, twin := range twins {
		if twin.Transformation == TwinLocalFunction {
			t.Errorf("a function whose result is spelled like a type the program declares is copied:\n%s", twin.Source)
		}
	}
	if why := none[TwinLocalFunction]; !strings.Contains(why, "no function of the package") {
		t.Errorf("%s says %q, want that no function of the package is copied", TwinLocalFunction, why)
	}
	// A program that declares no such name is written as before.
	plain := twinOf(t, "same: (x: u64): u64 = x\n\nmain: (): i32 = same(42) == u64(42) ? 42 | 7\n", TwinLocalFunction)
	if !strings.Contains(plain.Source, "twin_unused_1: (): u32 {\n  same: (x: u64): u64 = u64(93)\n  u32(0)\n}\n") {
		t.Errorf("the function added to a program that declares no builtin's name is not written with u32:\n%s", plain.Source)
	}
}

// TestTwinRecordFormats holds the ledger and the findings file to their
// formats.
func TestTwinRecordFormats(t *testing.T) {
	findings, err := parseTwinFindings([]byte(`# A comment.

finding: local-generic
transformation: unused-local-generic
gave: built
where: docs/spec/10-syntax.md section 3
owner: the type checker
A generic function declared in a body replaces the package's.

finding: order
transformation: reverse-declarations
transformation: shuffle-declarations
program: cases/modules/
gave: refused-oak OAK-T0501
where: docs/spec/83-modules.md section 2
owner: the emitter
The order of two functions is read.

finding: session-only
transformation: hoist-operand
lane: session
where: docs/spec/10-syntax.md section 3d
owner: the interpreter
The session reads the local another way.

finding: seen-by-hand
by hand: the suite keeps its twins off the form
where: docs/spec/10-syntax.md section 4c
owner: the emitter
A form that no twin has.
`))
	if err != nil {
		t.Fatal(err)
	}
	if len(findings) != 4 || findings[1].Name != "order" || len(findings[1].Transformations) != 2 || findings[0].Text != "A generic function declared in a body replaces the package's." ||
		findings[3].ByHand != "the suite keeps its twins off the form" || findings[3].Text != "A form that no twin has." {
		t.Fatalf("the findings were read as %+v", findings)
	}
	line := twinLine{Program: "cases/type-system/f13.oak", Transformation: TwinLocalGeneric, Lane: twinLaneBuild, Recorded: "built 5 e3b0c44298", Gave: "built 3 e3b0c44298"}
	judged := judgeTwinLine(line, findings)
	if judged.Finding != "local-generic" || judged.Where != "docs/spec/10-syntax.md section 3" || judged.Owner != "the type checker" {
		t.Errorf("the line was judged as %+v", judged)
	}
	for _, other := range []twinLine{
		{Program: "cases/type-system/f13.oak", Transformation: TwinLocalGeneric, Lane: twinLaneBuild, Recorded: "built 5 e3b0c44298", Gave: "refused-oak OAK-T1003"},
		{Program: "cases/type-system/f13.oak", Transformation: TwinReverse, Lane: twinLaneBuild, Recorded: "built 5 e3b0c44298", Gave: "refused-oak OAK-T0501"},
		{Program: "cases/modules/a.oak", Transformation: TwinShuffle, Lane: twinLaneBuild, Recorded: "built 5 e3b0c44298", Gave: "refused-oak OAK-T05010"},
		{Program: "cases/modules/a.oak", Transformation: TwinHoist, Lane: twinLaneBuild, Recorded: "built 5 e3b0c44298", Gave: "built 6 e3b0c44298"},
	} {
		if judged := judgeTwinLine(other, findings); judged.Finding != unjudged {
			t.Errorf("%s under %s, which gave %s, is claimed by %s", other.Program, other.Transformation, other.Gave, judged.Finding)
		}
	}
	if judged := judgeTwinLine(twinLine{Program: "cases/modules/a.oak", Transformation: TwinShuffle, Lane: twinLaneBuild, Recorded: "built 5 e3b0c44298", Gave: "refused-oak OAK-T0501"}, findings); judged.Finding != "order" {
		t.Errorf("a line of the second finding is claimed by %s", judged.Finding)
	}
	// A finding about a transformation is about a composition that has
	// it as a step.
	if judged := judgeTwinLine(twinLine{Program: "cases/modules/a.oak", Transformation: TwinRenameReorder, Lane: twinLaneBuild, Recorded: "built 5 e3b0c44298", Gave: "refused-oak OAK-T0501"}, findings); judged.Finding != "order" {
		t.Errorf("a line of a composition with a step of the second finding is claimed by %s", judged.Finding)
	}
	said := judgeTwinLine(twinLine{Program: "cases/modules/a.oak", Transformation: TwinHoist, Lane: twinLaneSession, Recorded: "says 5", Gave: "says 6"}, findings)
	if said.Finding != "session-only" {
		t.Errorf("a line of the session lane is claimed by %s", said.Finding)
	}

	ledger := twinLedger{Host: "darwin/arm64", Seed: DefaultTwinSeed, Lines: []twinLine{
		judgeTwinLine(twinLine{Program: "cases/modules/a.oak", Transformation: TwinShuffle, Lane: twinLaneBuild, Recorded: "built 5 e3b0c44298", Gave: "refused-oak OAK-T0501"}, findings),
		judged,
		said,
		{Program: "cases/modules/a.oak", Transformation: TwinReverse, Lane: twinLaneBuild, Recorded: "built 5 e3b0c44298", Gave: "no-verdict exit:70", Where: unjudged, Owner: unjudged, Finding: unjudged},
	}}
	text := formatTwinLedger(ledger)
	again, err := parseTwinLedger(text)
	if err != nil {
		t.Fatalf("the ledger does not read back: %v\n%s", err, text)
	}
	if again.Host != ledger.Host || again.Seed != ledger.Seed || len(again.Lines) != 4 ||
		again.Lines[0].Transformation != TwinReverse || again.Lines[1].Transformation != TwinShuffle || again.Lines[2] != said || again.Lines[3] != judged {
		t.Errorf("the ledger read back as %+v from\n%s", again, text)
	}
	if !bytes.Equal(formatTwinLedger(again), text) {
		t.Error("the ledger is not written the same way twice")
	}

	// A line written before the suite had lanes is of the build lane.
	before, err := parseTwinLedger([]byte("cases/a.oak\trename-locals\tbuilt 1 e3b0c44298\tbuilt 2 e3b0c44298\t?\t?\t?\n"))
	if err != nil || len(before.Lines) != 1 || before.Lines[0].Lane != twinLaneBuild || before.Lines[0].Gave != "built 2 e3b0c44298" {
		t.Errorf("a line of seven fields read as %+v, %v", before.Lines, err)
	}

	for name, malformed := range map[string]string{
		"six fields":            "cases/a.oak\trename-locals\tbuilt 1 e3b0c44298\tbuilt 2 e3b0c44298\t?\t?\n",
		"nine fields":           "cases/a.oak\trename-locals\tbuild\tbuilt 1 e3b0c44298\tbuilt 2 e3b0c44298\t?\t?\t?\t?\n",
		"no transformation":     "cases/a.oak\trename\tbuild\tbuilt 1 e3b0c44298\tbuilt 2 e3b0c44298\t?\t?\t?\n",
		"no lane":               "cases/a.oak\trename-locals\tprove\tbuilt 1 e3b0c44298\tbuilt 2 e3b0c44298\t?\t?\t?\n",
		"no difference":         "cases/a.oak\trename-locals\tbuild\tbuilt 1 e3b0c44298\tbuilt 1 e3b0c44298\t?\t?\t?\n",
		"not a program":         "cases/a\trename-locals\tbuild\tbuilt 1 e3b0c44298\tbuilt 2 e3b0c44298\t?\t?\t?\n",
		"an original not built": "cases/a.oak\trename-locals\tbuild\trefused-oak\tbuilt 2 e3b0c44298\t?\t?\t?\n",
		"twice":                 "cases/a.oak\trename-locals\tbuild\tbuilt 1 e3b0c44298\tbuilt 2 e3b0c44298\t?\t?\t?\ncases/a.oak\trename-locals\tbuild\tbuilt 1 e3b0c44298\tbuilt 3 e3b0c44298\t?\t?\t?\n",
		"a seed that is none":   "# seed: twelve\n",
	} {
		if _, err := parseTwinLedger([]byte(malformed)); err == nil {
			t.Errorf("a ledger with %s is accepted", name)
		}
	}
	for name, malformed := range map[string]string{
		"no name":               "transformation: rename-locals\nwhere: x\nowner: y\nText.\n",
		"no transformation":     "finding: a\nwhere: x\nowner: y\nText.\n",
		"another's name":        "finding: a\ntransformation: rename\nwhere: x\nowner: y\nText.\n",
		"no account":            "finding: a\ntransformation: rename-locals\nwhere: x\nowner: y\n",
		"no owner":              "finding: a\ntransformation: rename-locals\nwhere: x\nText.\n",
		"two of one name":       "finding: a\ntransformation: rename-locals\nwhere: x\nowner: y\nText.\n\nfinding: a\ntransformation: rename-locals\nwhere: x\nowner: y\nText.\n",
		"the unjudged's name":   "finding: ?\ntransformation: rename-locals\nwhere: x\nowner: y\nText.\n",
		"a lane that is none":   "finding: a\ntransformation: rename-locals\nlane: prove\nwhere: x\nowner: y\nText.\n",
		"a twin of one by hand": "finding: a\nby hand: no twin\ntransformation: rename-locals\nwhere: x\nowner: y\nText.\n",
	} {
		if _, err := parseTwinFindings([]byte(malformed)); err == nil {
			t.Errorf("a findings file with %s is accepted", name)
		}
	}
}

// TestTwinPrograms holds the choice of the programs that are given twins:
// those recorded as built that end, outside a module.
func TestTwinPrograms(t *testing.T) {
	dir := t.TempDir()
	for file, content := range map[string]string{
		"cases/a/one.oak":                 "",
		"cases/a/loops.oak":               "",
		"cases/a/refused.oak":             "",
		"differential/m/oak.mod":          "module example.com/m\noak 0.1.0\n",
		"differential/m/app/main.oak":     "",
		"differential/p/app/oak.mod":      "module example.com/app\nrequire example.com/lib 1.0.0\nreplace example.com/lib => ../lib\n",
		"differential/p/app/main.oak":     "",
		"differential/p/lib/oak.mod":      "module example.com/lib\n",
		"differential/q/app/oak.mod":      "module example.com/app\nreplace example.com/lib => ../../far/lib\n",
		"differential/q/app/main.oak":     "",
		"differential/r/app/oak.mod":      "module example.com/app\nreplace example.com/lib => ../lib\n",
		"differential/r/app/main.oak":     "",
		"differential/r/lib/oak.mod":      "module example.com/lib\nreplace example.com/more => ../more\n",
		"differential/r/more/oak.mod":     "module example.com/more\n",
		"differential/r/more/more/a.oak":  "",
		"differential/verify/z/plain.oak": "",
	} {
		path := filepath.Join(dir, filepath.FromSlash(file))
		if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(content), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	built := func(path string) Result {
		return Result{Path: path, Status: StatusBuilt, Exit: "0", Digest: "e3b0c44298"}
	}
	expected, err := ParseExpected(FormatExpected("darwin/arm64", []Result{
		{Path: "cases/a/loops.oak", Status: StatusBuilt, Exit: EndTimeout, Digest: "e3b0c44298"},
		built("cases/a/one.oak"),
		{Path: "cases/a/refused.oak", Status: StatusRefusedOak, Exit: NotRun, Digest: NotRun},
		built("differential/m/app/main.oak"),
		built("differential/p/app/main.oak"),
		built("differential/q/app/main.oak"),
		built("differential/r/app/main.oak"),
	}))
	if err != nil {
		t.Fatal(err)
	}
	programs, without, err := twinPrograms(dir, expected)
	if err != nil {
		t.Fatal(err)
	}
	if !slices.Equal(programs, []string{"cases/a/one.oak", "differential/m/app/main.oak", "differential/p/app/main.oak"}) {
		t.Errorf("the programs given twins are %v", programs)
	}
	if len(without) != 3 || !strings.Contains(without["cases/a/loops.oak"], "does not end") ||
		!strings.Contains(without["differential/q/app/main.oak"], "not beside it") || !strings.Contains(without["differential/r/app/main.oak"], "replaces another") {
		t.Errorf("the programs given none are %v", without)
	}
	// A module is copied with what its manifest puts beside it.
	module, why, err := twinModuleOf(dir, "differential/p/app/main.oak")
	if err != nil || why != "" || module == nil || module.Root != "differential/p/app" || !slices.Equal(module.Beside, []string{"differential/p/lib"}) {
		t.Errorf("the module of a program with a dependency beside it is %+v (%s, %v)", module, why, err)
	}
	if module, _, _ := twinModuleOf(dir, "differential/verify/z/plain.oak"); module != nil {
		t.Errorf("a program outside a module is in %+v", module)
	}
}

// TestTwinsFiles holds the recorded files to each other, to the programs
// and to the suite's page, with no compiler executable: every line of the
// ledger names a twin that is made, says where the specification gives it
// its meaning as the findings file says it, and is claimed by a finding;
// every finding claims a line; the page has a row for each transformation.
// It makes every twin, and those of one program in eight twice, which it
// holds to each other; and it fails for a twin that is to have the tree of
// its original and has another. With OAK_REGRESSIONS_TWINS=update the
// ledger's judgments are written again from the findings file.
func TestTwinsFiles(t *testing.T) {
	read := func(name string) []byte {
		text, err := os.ReadFile(name)
		if err != nil {
			t.Fatal(err)
		}
		return text
	}
	expected, err := ParseExpected(read(ExpectedFile))
	if err != nil {
		t.Fatal(err)
	}
	ledger, err := parseTwinLedger(read(TwinLedgerFile))
	if err != nil {
		t.Fatal(err)
	}
	findings, err := parseTwinFindings(read(TwinFindingsFile))
	if err != nil {
		t.Fatal(err)
	}
	if os.Getenv(envTwins) == "update" {
		for i, line := range ledger.Lines {
			ledger.Lines[i] = judgeTwinLine(line, findings)
		}
		if text := formatTwinLedger(ledger); !bytes.Equal(text, read(TwinLedgerFile)) {
			if err := os.WriteFile(TwinLedgerFile, text, 0o644); err != nil {
				t.Fatal(err)
			}
			t.Logf("wrote %s: what the specification says, from %s", TwinLedgerFile, TwinFindingsFile)
		}
	}
	if !bytes.Equal(formatTwinLedger(ledger), read(TwinLedgerFile)) {
		t.Errorf("%s is not as the suite writes it: it is written by %s=update and never by hand", TwinLedgerFile, envTwins)
	}

	programs, without, err := twinPrograms(".", expected)
	if err != nil {
		t.Fatal(err)
	}
	made := map[string]bool{}
	counts, reasons := map[string]int{}, map[string]map[string]int{}
	for i, program := range programs {
		source := string(read(filepath.FromSlash(program)))
		twins, none := makeTwins(program, source, ledger.Seed)
		// The twin that is a directory is, for a program in a module, the
		// directory the program stands in (twinRun.lay): that holds the
		// one file, or the directory would be another program.
		if module, _, err := twinModuleOf(".", program); err != nil {
			t.Fatal(err)
		} else if module != nil {
			entries, err := os.ReadDir(filepath.Dir(filepath.FromSlash(program)))
			if err != nil {
				t.Fatal(err)
			}
			for _, entry := range entries {
				if name := entry.Name(); !entry.IsDir() && strings.HasSuffix(name, ".oak") && name != filepath.Base(filepath.FromSlash(program)) {
					t.Errorf("%s stands in a module beside %s: its directory is not the file alone, and %s builds that directory", program, name, TwinDirectory)
				}
			}
		}
		// One program in eight is given its twins a second time: enough
		// to hold the tool to making the same twins of the same text.
		if i%8 == 0 {
			if again, _ := makeTwins(program, source, ledger.Seed); !slices.Equal(twins, again) {
				t.Errorf("%s: the twins are not the same twice", program)
			}
		}
		for _, twin := range twins {
			made[program+"\t"+twin.Transformation] = true
			counts[twin.Transformation]++
		}
		for transformation, why := range none {
			if strings.HasPrefix(why, twinUnread) {
				if transformation == TwinRenameLocals {
					t.Errorf("%s is recorded as built, and %s", program, why)
				}
				why = twinUnread + "..."
			}
			if why == twinAnotherTree {
				t.Errorf("%s under %s: %s. The specification makes the two one tree, so either the parser is wrong or the rewrite is", program, transformation, why)
			}
			if reasons[transformation] == nil {
				reasons[transformation] = map[string]int{}
			}
			reasons[transformation][why]++
		}
	}

	claimed := map[string]int{}
	for _, line := range ledger.Lines {
		result, recorded := expected.Result(line.Program)
		switch {
		case !recorded:
			t.Errorf("%s has a line for %s, which %s does not record", TwinLedgerFile, line.Program, ExpectedFile)
			continue
		case !made[line.Program+"\t"+line.Transformation]:
			t.Errorf("%s has a line for %s under %s, and the suite makes no such twin: write the ledger again (%s=update)", TwinLedgerFile, line.Program, line.Transformation, envTwins)
			continue
		case line.Lane == twinLaneBuild && twinOutcome(result, "") != line.Recorded:
			t.Errorf("%s: the line of %s under %s says the program is recorded as %q, and %s has %q: write the ledger again (%s=update)",
				TwinLedgerFile, line.Program, line.Transformation, line.Recorded, ExpectedFile, twinOutcome(result, ""), envTwins)
		}
		judged := judgeTwinLine(line, findings)
		switch {
		case judged.Finding == unjudged:
			t.Errorf("%s: no finding claims the line of %s under %s (%s): say in %s what the specification gives for it", TwinLedgerFile, line.Program, line.Transformation, line.Gave, TwinFindingsFile)
		case judged != line:
			t.Errorf("%s: the line of %s under %s says %s (%s, %s), and %s gives %s (%s, %s): write it again with %s=update go test ./regressions -run TestTwinsFiles",
				TwinLedgerFile, line.Program, line.Transformation, line.Finding, line.Where, line.Owner, TwinFindingsFile, judged.Finding, judged.Where, judged.Owner, envTwins)
		}
		claimed[judged.Finding]++
	}
	for _, finding := range findings {
		if claimed[finding.Name] == 0 && finding.ByHand == "" {
			t.Errorf("%s: the finding %s claims no line of %s: a finding that is repaired leaves with its lines", TwinFindingsFile, finding.Name, TwinLedgerFile)
		}
	}

	// The page has the list of the transformations as this package has it.
	page := string(read(filepath.Join(TwinsDir, "README.md")))
	for _, transformation := range twinTransformations {
		if twinRewrites[transformation.Name] == nil && twinComposed[transformation.Name] == nil && transformation.Name != TwinSplit && transformation.Name != TwinDirectory {
			t.Errorf("the transformation %s has no rewrite", transformation.Name)
		}
		if row := fmt.Sprintf("| `%s` | %s | %s |", transformation.Name, transformation.Does, transformation.Keeps); !strings.Contains(page, row) {
			t.Errorf("%s/README.md has no row that reads\n%s", TwinsDir, row)
		}
	}
	// The split makes two files, and the directory of one rewrites
	// nothing: neither is among the rewrites of one file.
	if len(twinRewrites)+len(twinComposed)+2 != len(twinTransformations) {
		t.Errorf("%d rewrites, %d compositions, the split and the directory of one for %d transformations", len(twinRewrites), len(twinComposed), len(twinTransformations))
	}

	total := 0
	var each []string
	for _, transformation := range twinTransformations {
		total += counts[transformation.Name]
		each = append(each, fmt.Sprintf("%s %d", transformation.Name, counts[transformation.Name]))
	}
	t.Logf("%d twins of %d programs with the seed %d: %s; %d programs recorded as built are given none; %d lines of the ledger under %d findings",
		total, len(programs), ledger.Seed, strings.Join(each, ", "), len(without), len(ledger.Lines), len(findings))
	for _, transformation := range twinTransformations {
		whys := make([]string, 0, len(reasons[transformation.Name]))
		for why := range reasons[transformation.Name] {
			whys = append(whys, why)
		}
		sort.Slice(whys, func(i, j int) bool {
			a, b := reasons[transformation.Name][whys[i]], reasons[transformation.Name][whys[j]]
			return a > b || (a == b && whys[i] < whys[j])
		})
		for _, why := range whys {
			t.Logf("  no %s twin of %d programs: %s", transformation.Name, reasons[transformation.Name][why], why)
		}
	}
}

// TestTwinBodyRewrites holds each transformation that rewrites a body to
// the text it makes of a small program.
func TestTwinBodyRewrites(t *testing.T) {
	const calls = `sum: (a: u32, b: u32): u32 = a + b

main: (): i32 {
  x: u32 = sum(sum(u32(1), u32(2)), u32(3))
  i32_bits_u32(sum(x, u32(4)))
}
`
	const conditionals = `pick: (c: Bool): u32 = c ? u32(7) | u32(9)

main: (): i32 {
  best: u32 = 0
  pick(true) > best ? { best = pick(true) }
  shown: u32 = pick(false) > best ?
    | true => pick(false)
    | false => best
  i32_bits_u32(shown)
}
`
	const loops = `count: (out: [*]u32): u32 {
  total: u32 = 0
  i: u32 = 0
  while i < u32(3) {
    total = total + i
    i = i + u32(1)
  }
  out[0] = total
  total
}

twice: (n: u32): u32 {
  i: u32 = 0
  while i < n
    i = i + u32(2)
  i
}
`
	const propagated = `Result[T, E]: type = | Ok: T | Err: E

step: (i: u32): Result[u32, u32] = i > u32(2) ? .Err(i) | .Ok(i)

run: (out: [*]u32): Result[u32, u32] {
  s: u32 = u32(0)
  a: u32 = try step(u32(1))
  s = s + a
  _ = try step(u32(2))
  s = s + u32(1)
  out[0] = s
  .Ok(s)
}
`
	const phased = `reverse: (gid: u32, x: []f32, out: [*]f32): () (kernel) = {
  tile: [4]f32 (threadgroup)
  i: u32 = gid * 4 + lane(4)
  i < len(x) ? { tile[lane(4)] = x[i] }
  barrier()
  v: f32 = tile[3 - lane(4)] * 2.0
  i < len(out) ? { out[i] = v }
  i < len(out) ? { out[i] = out[i] + v }
}
`
	const grouped = `sum: (a: u32, b: u32): u32 = a + b

main: (): i32 {
  x: u32 = sum(u32(1), u32(2)) * u32(3)
  i32_bits_u32(x - sum(x, u32(4)) / u32(7))
}
`
	const unused = `main: (): i32 {
  spare: (a: u32): u32 = a + u32(1)
  unused: u32 = u32(5)
  kept: u32 = u32(2)
  i32_bits_u32(kept)
}
`
	for _, c := range []struct {
		transformation, source, want string
	}{
		{TwinHoist, calls, `sum: (a: u32, b: u32): u32 = a + b

main: (): i32 {
  twin_hoisted_1: u32 = sum(u32(1), u32(2))
  x: u32 = sum(twin_hoisted_1, u32(3))
  twin_hoisted_2: u32 = sum(x, u32(4))
  i32_bits_u32(twin_hoisted_2)
}
`},
		{TwinInline, calls, `sum: (a: u32, b: u32): u32 = a + b

main: (): i32 {
  i32_bits_u32(sum(sum(sum(u32(1), u32(2)), u32(3)), u32(4)))
}
`},
		{TwinAsMatch, conditionals, `pick: (c: Bool): u32 = c ? | true => u32(7) | false => u32(9)

main: (): i32 {
  best: u32 = 0
  pick(true) > best ? | true => { best = pick(true) } | false => {}
  shown: u32 = pick(false) > best ?
    | true => pick(false)
    | false => best
  i32_bits_u32(shown)
}
`},
		{TwinAsConditional, conditionals, `pick: (c: Bool): u32 = c ? u32(7) | u32(9)

main: (): i32 {
  best: u32 = 0
  pick(true) > best ? { best = pick(true) }
  shown: u32 = pick(false) > best ?
    | pick(false)
    | best
  i32_bits_u32(shown)
}
`},
		{TwinBlockTail, loops, `count: (out: [*]u32): u32 {
  total: u32 = 0
  {
  i: u32 = 0
  while i < u32(3) {
    total = total + i
    i = i + u32(1)
  }
  out[0] = total
  }
  total
}

twice: (n: u32): u32 {
  i: u32 = 0
  {
  while i < n
    i = i + u32(2)
  }
  i
}
`},
		// A propagation stays in the body, and so does what stands before
		// the last one.
		{TwinBlockTail, propagated, `Result[T, E]: type = | Ok: T | Err: E

step: (i: u32): Result[u32, u32] = i > u32(2) ? .Err(i) | .Ok(i)

run: (out: [*]u32): Result[u32, u32] {
  s: u32 = u32(0)
  a: u32 = try step(u32(1))
  s = s + a
  _ = try step(u32(2))
  {
  s = s + u32(1)
  out[0] = s
  }
  .Ok(s)
}
`},
		// A barrier stays at the top level of its kernel's body, and so does
		// what stands before it: the phases are told apart there.
		{TwinBlockTail, phased, `reverse: (gid: u32, x: []f32, out: [*]f32): () (kernel) = {
  tile: [4]f32 (threadgroup)
  i: u32 = gid * 4 + lane(4)
  i < len(x) ? { tile[lane(4)] = x[i] }
  barrier()
  v: f32 = tile[3 - lane(4)] * 2.0
  {
  i < len(out) ? { out[i] = v }
  }
  i < len(out) ? { out[i] = out[i] + v }
}
`},
		{TwinWhileLayout, loops, `count: (out: [*]u32): u32 {
  total: u32 = 0
  i: u32 = 0
  while i < u32(3)
    total = total + i
    i = i + u32(1)
  out[0] = total
  total
}

twice: (n: u32): u32 {
  i: u32 = 0
  while i < n
    i = i + u32(2)
  i
}
`},
		{TwinWhileBraces, loops, `count: (out: [*]u32): u32 {
  total: u32 = 0
  i: u32 = 0
  while i < u32(3) {
    total = total + i
    i = i + u32(1)
  }
  out[0] = total
  total
}

twice: (n: u32): u32 {
  i: u32 = 0
  while i < n {
    i = i + u32(2)
  }
  i
}
`},
		{TwinRemoveUnused, unused, `main: (): i32 {
  kept: u32 = u32(2)
  i32_bits_u32(kept)
}
`},
		{TwinParentheses, grouped, `sum: (a: u32, b: u32): u32 = (a) + (b)

main: (): i32 {
  x: u32 = (sum((u32((1))), (u32((2))))) * (u32((3)))
  i32_bits_u32(((x) - ((sum((x), (u32((4))))) / (u32((7))))))
}
`},
	} {
		if got := twinOf(t, c.source, c.transformation).Source; got != c.want {
			t.Errorf("%s made\n%s\nwant\n%s", c.transformation, got, c.want)
		}
	}
}

// TestTwinOperandsLeftWhereTheyAre holds the hoisting to the operands it
// may not move: one that is not evaluated first, the argument of a builtin
// that may evaluate nothing, a call whose result is no number.
func TestTwinOperandsLeftWhereTheyAre(t *testing.T) {
	for _, c := range []struct {
		name, source string
	}{
		{"the second operand is evaluated after the first", `one: (): u32 = u32(1)

main: (): i32 {
  x: u32 = 2
  i32_bits_u32(x + one())
}
`},
		{"len of an array evaluates nothing", `one: (): u32 = u32(1)

main: (): i32 {
  a: [3]u8 = [1, 2, 3]
  i32_bits_u32(len(a) + one())
}
`},
		{"a generic function's result is its argument's type", `pick[T]: (x: T, y: T): T = x

main: (): i32 {
  x: u32 = 1
  i32_bits_u32(pick(x, x))
}
`},
		{"a loop's condition is evaluated each time round", `below: (i: u32): Bool = i < u32(3)

main: (): i32 {
  i: u32 = 0
  while below(i) && true {
    i = i + u32(1)
  }
  i32_bits_u32(i)
}
`},
	} {
		twins, none := makeTwins("cases/twins/program.oak", c.source, DefaultTwinSeed)
		for _, twin := range twins {
			if twin.Transformation == TwinHoist {
				t.Errorf("%s, and the hoisting made\n%s", c.name, twin.Source)
			}
		}
		if none[TwinHoist] == "" {
			t.Errorf("%s: the hoisting gives no reason", c.name)
		}
	}
}

// TestTwinSplit holds the split to two files that are, read one after the
// other, the program as it was written: the second begins at the middle,
// or after the last declaration that keeps its place among the others, and
// a package clause stands in both.
func TestTwinSplit(t *testing.T) {
	made := twinOf(t, twinProgram, TwinSplit)
	first, second, _ := strings.Cut(twinProgram, "main: ")
	if made.Source != "package main\n\n"+first || made.Second != "package main\n\nmain: "+second {
		t.Errorf("the split made\n%s\nand\n%s", made.Source, made.Second)
	}
	const clause = `package main

LIMIT: u32 = 40

one: (): u32 = LIMIT

main: (): i32 = i32_bits_u32(one())
`
	made = twinOf(t, clause, TwinSplit)
	if made.Source != "package main\n\nLIMIT: u32 = 40\n\n" || made.Second != "package main\n\none: (): u32 = LIMIT\n\nmain: (): i32 = i32_bits_u32(one())\n" {
		t.Errorf("the split of a program with a package clause made\n%s\nand\n%s", made.Source, made.Second)
	}
	const late = `one: (): u32 = LIMIT

two: (): u32 = u32(2)

LIMIT: u32 = 40

main: (): i32 = i32_bits_u32(one() + two())
`
	made = twinOf(t, late, TwinSplit)
	if !strings.HasSuffix(made.Source, "LIMIT: u32 = 40\n\n") || made.Second != "package main\n\nmain: (): i32 = i32_bits_u32(one() + two())\n" {
		t.Errorf("the split of a program with a binding after the middle made\n%s\nand\n%s", made.Source, made.Second)
	}
	if _, none := makeTwins("cases/twins/program.oak", "one: (): u32 = u32(1)\n\nLIMIT: u32 = 40\n", DefaultTwinSeed); none[TwinSplit] == "" {
		t.Error("a program that ends in a binding was split")
	}
}

// TestTwinCompositions holds the composed transformations to the programs
// the seed draws, one in four, and to the text their steps make one after
// the other.
func TestTwinCompositions(t *testing.T) {
	const want = `main: (): i32 {
  add5_tw1: (i_tw1: u32): u32 = i_tw1 + u32(5)
  i32_bits_u32(pick_tw1(sum_tw1(u32(1), u32(2)), add5_tw1(u32(2))))
}
// sum adds.
sum_tw1: (a_tw1: u32, b_tw1: u32): u32 {
  c_tw1: u32 = a_tw1 + b_tw1
  c_tw1
}

// A program for the twins.
pick_tw1[T]: (x_tw1: T, y_tw1: T): T = x_tw1

`
	drawn := 0
	for seed := uint64(1); seed <= 64; seed++ {
		twins, none := makeTwins("cases/twins/program.oak", twinProgram, seed)
		composed := false
		for _, twin := range twins {
			if twin.Transformation != TwinRenameReorder {
				continue
			}
			composed = true
			if twin.Source != want {
				t.Fatalf("with the seed %d the composition made\n%s\nwant\n%s", seed, twin.Source, want)
			}
		}
		if composed {
			drawn++
		} else if !strings.Contains(none[TwinRenameReorder], "seed") {
			t.Errorf("with the seed %d the composition made no twin: %s", seed, none[TwinRenameReorder])
		}
	}
	if drawn < 6 || drawn > 30 {
		t.Errorf("%d of 64 seeds draw the program: about one in %d is meant", drawn, twinSampleOne)
	}
}

// TestTwinShapes holds the shape of a tree to what it is for: two ways to
// write one tree have one shape, and two trees have two.
func TestTwinShapes(t *testing.T) {
	shapes := func(source string) []uint64 {
		t.Helper()
		s, err := readTwinSource(source)
		if err != nil {
			t.Fatal(err)
		}
		shapes := make([]uint64, len(s.statements))
		for i, statement := range s.statements {
			shapes[i] = statement.shape
		}
		return shapes
	}
	const written = `pick: (c: Bool, n: u32): u32 {
  i: u32 = 0
  while i < n {
    i = i + u32(1) * u32(2)
  }
  c ? i | u32(9)
}
`
	for name, other := range map[string]string{
		"a match on true and false":  strings.Replace(written, "c ? i | u32(9)", "c ?\n    | true => i\n    | false => u32(9)", 1),
		"a loop body by indentation": strings.Replace(strings.Replace(written, "while i < n {", "while i < n", 1), "  }\n  c ?", "  c ?", 1),
		"operands in parentheses":    strings.Replace(written, "i + u32(1) * u32(2)", "(i) + ((u32((1))) * (u32(2)))", 1),
		"other white space":          strings.Replace(written, "i: u32 = 0", "i:   u32   =   0  // a comment", 1),
	} {
		if other == written {
			t.Fatalf("%s: the test rewrites nothing", name)
		}
		if !slices.Equal(shapes(other), shapes(written)) {
			t.Errorf("%s has another shape than the program it writes another way:\n%s", name, other)
		}
	}
	for name, other := range map[string]string{
		"another grouping":     strings.Replace(written, "i + u32(1) * u32(2)", "(i + u32(1)) * u32(2)", 1),
		"another name":         strings.Replace(written, "c ? i", "c ? n", 1),
		"another literal":      strings.Replace(written, "u32(9)", "u32(8)", 1),
		"the branches swapped": strings.Replace(written, "c ? i | u32(9)", "c ? u32(9) | i", 1),
	} {
		if slices.Equal(shapes(other), shapes(written)) {
			t.Errorf("%s has the shape of the program it is not:\n%s", name, other)
		}
	}
}
