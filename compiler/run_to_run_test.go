package compiler

import (
	"fmt"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
	"testing"
)

// What a compilation says and writes is a function of its source (library
// request D109, docs/spec/90-backend.md section 17a).
//
// A walk by reflection that reads a map in Go's own order is at the fields
// of a record literal in an order that is another on every run: Go starts
// a map's iteration at a place it draws. Such a walk went through the
// literal's map before it went through the written order, so whatever it
// did at its first visit it did in that order. Four things followed, each
// in a program whose record has six fields:
//
//   - The instances of a generic refinement were made, listed by `oak vet`
//     and emitted in the order a walk first met them: six texts of `oak
//     vet` and six different files of C in twenty runs of one compiler.
//   - Six refused claims were said in six orders.
//   - A refusal of the effect analysis named the first call through a
//     function value it met: one of six names, by the run.
//   - The bounds a protocol's line takes from its effect's index
//     expressions stood in the guard and in the step in the order a walk
//     met them: eighteen different files of C in twenty runs.
//
// Each such walk goes through the written order now and leaves the map
// out (ast.MapRepeatsOrder).

// runToRunPrograms are the four programs.
var runToRunPrograms = []struct{ name, source string }{
	{"six instances of a refinement under the fields of a record type", `Under[L: u8]: type = u64 where value != L
Six: type = struct { f: Table[6], e: Table[5], d: Table[4], c2: Table[3], b: Table[2], a: Table[1] }
Table[M: u8]: type = struct { slot: Under[M], n: u8 }
held: (): u32 {
  s: Six = Six { f: Table { slot: Under[6](40), n: 2 }, e: Table { slot: Under[5](0), n: 0 }, d: Table { slot: Under[4](0), n: 0 }, c2: Table { slot: Under[3](0), n: 0 }, b: Table { slot: Under[2](0), n: 0 }, a: Table { slot: Under[1](0), n: 0 } }
  u32(s.f.n) + u32_trunc_u64(u64(s.f.slot))
}
main: (): i32 = i32_bits_u32(held())
`},
	{"six refused claims in the fields of a literal", `Six: type = struct { f: u32, e: u32, d: u32, c2: u32, b: u32, a: u32 }
sum: (v: u32): u32 {
  s: Six = Six{ f: (true ? { static_assert(size_of[u64]() <= u32(1)); v } | { v }), e: (true ? { static_assert(size_of[u64]() <= u32(2)); v } | { v }), d: (true ? { static_assert(size_of[u64]() <= u32(3)); v } | { v }), c2: (true ? { static_assert(size_of[u64]() <= u32(4)); v } | { v }), b: (true ? { static_assert(size_of[u64]() <= u32(5)); v } | { v }), a: (true ? { static_assert(size_of[u64]() <= u32(6)); v } | { v }) }
  s.f + s.e + s.d + s.c2 + s.b + s.a
}
main: (): i32 = sum(u32(7)) == u32(42) ? 42 | 7
`},
	{"six bounds of a protocol's effect in the fields of a literal", `Six: type = struct { f: u32, e: u32, d: u32, c2: u32, b: u32, a: u32 }
sum: (s: Six): u32 = s.f + s.e + s.d + s.c2 + s.b + s.a
Gate: protocol = {
  data { p1: u32, p2: u32, p3: u32, p4: u32, p5: u32, p6: u32, total: u32, cells: [4]u32 }
  init { p1: 0, p2: 0, p3: 0, p4: 0, p5: 0, p6: 0, total: 0, cells: [4]u32{ 7, 0, 0, 0 } }
  initial Idle
  set(to: u32): Idle -> Idle then { data.total = sum(Six{ f: data.cells[data.p1], e: data.cells[data.p2], d: data.cells[data.p3], c2: data.cells[data.p4], b: data.cells[data.p5], a: data.cells[data.p6] }) }
}
main: (): i32 {
  store: [1]GateData
  data: [*]GateData = span(&store)
  data[0] = gate_initial_data()
  s: GateState = gate_initial()
  gate_legal(s, data[0], .Set(1)) ? { s = gate_next(s, data, .Set(1)) }
  data[0].total == 42 ? 42 | 7
}
`},
	{"six calls through function values under a forbids clause", `Six: type = struct { f: i32, e: i32, d: i32, c2: i32, b: i32, a: i32 }
hot: (g1: (i32) -> i32, g2: (i32) -> i32, g3: (i32) -> i32, g4: (i32) -> i32, g5: (i32) -> i32, g6: (i32) -> i32): i32 forbids { Os.Syscall } = {
  s: Six = Six{ f: g1(1), e: g2(2), d: g3(3), c2: g4(4), b: g5(5), a: g6(6) }
  s.f
}
one: (v: i32): i32 = v
main: (): i32 = hot(one, one, one, one, one, one) == 1 ? 42 | 7
`},
}

// saidAndWritten is what one compilation says and writes that a command
// prints or a build keeps: the refusal's text where the program is
// refused, and otherwise the specializations of generic refinements that
// `oak vet` lists and the emitted C.
func saidAndWritten(comp Compilation) string {
	checked := comp
	checked.codegenChecks = true
	model, err := checked.Check().Get()
	if err != nil {
		return "the check refuses:\n" + err.Error() + "\n"
	}
	var out strings.Builder
	templates := model.TypeChecker.RefinementTemplates()
	names := make([]string, 0, len(templates))
	for name := range templates {
		names = append(names, name)
	}
	sort.Strings(names)
	for _, name := range names {
		fmt.Fprintf(&out, "refinement %s: specialized as %s\n", name, strings.Join(templates[name], ", "))
	}
	emitted, err := comp.EmitC().Get()
	if err != nil {
		return out.String() + "the build refuses:\n" + err.Error() + "\n"
	}
	return out.String() + emitted
}

// firstLineThatDiffers shows the first line two texts differ in.
func firstLineThatDiffers(first, again string) string {
	a, b := strings.Split(first, "\n"), strings.Split(again, "\n")
	for i := 0; i < len(a) || i < len(b); i++ {
		var x, y string
		if i < len(a) {
			x = a[i]
		}
		if i < len(b) {
			y = b[i]
		}
		if x != y {
			return fmt.Sprintf("line %d of %d and of %d:\n  first: %s\n  again: %s", i+1, len(a), len(b), x, y)
		}
	}
	return "no line differs"
}

const (
	// envRunToRun set to 1 compiles every directory and file of Oak
	// sources of the repository three times, where the default is a
	// sample.
	envRunToRun = "OAK_RUN_TO_RUN"
	// envCompiledOnce is set by TestTheOutputIsAFunctionOfTheSource for the
	// processes it starts: the number of the program each compiles once.
	envCompiledOnce   = "OAK_COMPILED_ONCE"
	compiledOnceStart = "-----BEGIN ONE COMPILATION-----\n"
	compiledOnceEnd   = "-----END ONE COMPILATION-----\n"
)

// TestCompiledOnceInAProcessOfItsOwn is the process
// TestTheOutputIsAFunctionOfTheSource starts: it compiles one of the
// programs once and prints what the compilation says and writes.
func TestCompiledOnceInAProcessOfItsOwn(t *testing.T) {
	number, err := strconv.Atoi(os.Getenv(envCompiledOnce))
	if err != nil || number < 0 || number >= len(runToRunPrograms) {
		t.Skip("run by TestTheOutputIsAFunctionOfTheSource, in a process of its own")
	}
	fmt.Print(compiledOnceStart + saidAndWritten(New().WithSource("main.oak", runToRunPrograms[number].source)) + compiledOnceEnd)
}

// TestTheOutputIsAFunctionOfTheSource compiles each of the four programs
// twelve times in this process and once in each of six processes: every
// compilation says and writes the same text. Go draws the start of a
// map's iteration anew each time, so one process shows a difference as
// several do.
func TestTheOutputIsAFunctionOfTheSource(t *testing.T) {
	for number, program := range runToRunPrograms {
		t.Run(program.name, func(t *testing.T) {
			t.Parallel()
			first := saidAndWritten(New().WithSource("main.oak", program.source))
			for run := 2; run <= 12; run++ {
				if again := saidAndWritten(New().WithSource("main.oak", program.source)); again != first {
					t.Fatalf("compilation %d of the program in one process says or writes another text than the first; %s", run, firstLineThatDiffers(first, again))
				}
			}
			for run := 1; run <= 6; run++ {
				process := exec.Command(os.Args[0], "-test.run=^TestCompiledOnceInAProcessOfItsOwn$", "-test.count=1")
				process.Env = append(os.Environ(), envCompiledOnce+"="+strconv.Itoa(number))
				printed, err := process.Output()
				if err != nil {
					t.Fatalf("the process of compilation %d: %v", run, err)
				}
				text := string(printed)
				start, end := strings.Index(text, compiledOnceStart), strings.LastIndex(text, compiledOnceEnd)
				if start < 0 || end < start {
					t.Fatalf("the process of compilation %d printed no compilation:\n%s", run, text)
				}
				if again := text[start+len(compiledOnceStart) : end]; again != first {
					t.Fatalf("the compilation of the program in process %d says or writes another text than the one in this process; %s", run, firstLineThatDiffers(first, again))
				}
			}
		})
	}
}

// recordFieldsPrograms lists the programs of the tree as a sweep of the
// commands takes them: every directory that holds Oak sources, and every
// Oak file, from the root of the repository.
func recordFieldsPrograms(t *testing.T) []string {
	t.Helper()
	var files []string
	dirs := map[string]bool{}
	err := filepath.WalkDir("..", func(path string, entry fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if entry.IsDir() {
			if name := entry.Name(); name != ".." && strings.HasPrefix(name, ".") {
				return filepath.SkipDir
			}
			return nil
		}
		if strings.HasSuffix(path, ".oak") {
			files = append(files, path)
			dirs[filepath.Dir(path)] = true
		}
		return nil
	})
	if err != nil {
		t.Fatal(err)
	}
	programs := make([]string, 0, len(files)+len(dirs))
	for dir := range dirs {
		programs = append(programs, dir)
	}
	sort.Strings(programs)
	sort.Strings(files)
	return append(programs, files...)
}

// TestEveryProgramIsCompiledTheSameEachTime compiles the programs of the
// tree three times each, and fails for a program whose compilations do not
// all say and write the same: a sample by default, every directory and
// file of the repository with OAK_RUN_TO_RUN=1.
func TestEveryProgramIsCompiledTheSameEachTime(t *testing.T) {
	programs := recordFieldsPrograms(t)
	if os.Getenv(envRunToRun) != "1" {
		var sample []string
		for i, program := range programs {
			if i%40 == 0 || strings.Contains(program, "post-review/d109-") {
				sample = append(sample, program)
			}
		}
		programs = sample
	}
	const parts = 16
	t.Run("programs", func(t *testing.T) {
		for part := 0; part < parts; part++ {
			t.Run(fmt.Sprintf("part%02d", part), func(t *testing.T) {
				t.Parallel()
				for i := part; i < len(programs); i += parts {
					program := programs[i]
					var first string
					for run := 1; run <= 3; run++ {
						comp, err := libraryMarkCompilation(program)
						if err != nil {
							t.Errorf("%s: %v", program, err)
							break
						}
						text := saidAndWritten(comp)
						if run == 1 {
							first = text
						} else if text != first {
							t.Errorf("%s: compilation %d says or writes another text than the first; %s", strings.TrimPrefix(program, "../"), run, firstLineThatDiffers(first, text))
							break
						}
					}
				}
			})
		}
	})
	t.Logf("%d programs, each compiled three times", len(programs))
}
