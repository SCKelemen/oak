package compiler

import (
	"fmt"
	"hash/fnv"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/stdlib"
)

// OAK_NATIVE_ONLY names the functions the native backend lowers, the rest
// staying with the C backend (nativeBodySelection). A unit has two names:
// the one its function is compiled under, which is the unit's and the key
// of the lane's tables, and the one the program wrote, which is what the
// log prints (ast.SourceSpelling). They differ for an instance of a generic
// function (`0spec_pick_u32`, `pick_u32`) and for a function declared under
// a builtin's or a layout query's name (`0fn_offset_of`, `offset_of`). A
// value of the switch selects a unit by either, and the line of the log
// for a function the switch leaves out says both where they differ.

// selectionProgram has an instance at two types, a function with a body
// under a layout query's name, and a function under a plain name.
const selectionProgram = `pick[T]: (x: T, n: u32): u32 = n * u32(8) + u32(2)

offset_of: (n: u32): u32 = n * u32(4) + u32(2)

plain: (n: u32): u32 = n + u32(2)

main: (): i32 {
  r: u32 = pick(u32(5), u32(2)) + pick(u64(5), u32(1)) + offset_of(u32(2)) + plain(u32(2))
  r == u32(42) ? 42 | 1
}
`

// selectionOf checks the program under a value of OAK_NATIVE_ONLY and
// returns the names of the units that were lowered, sorted, the lines of
// the native log that say a function was left to the C backend, and what
// the model has for each such function.
func selectionOf(t *testing.T, source, only string) (units, left []string, model *SemanticModel) {
	t.Helper()
	t.Setenv("OAK_NATIVE_ONLY", only)
	var log []string
	model, err := New().WithSource("selection.oak", source).WithTarget(nativeLanes[0]).
		WithNativeBodies().WithNativeAsm().WithVerifyFresh().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
		if d != nil && d.Source == "native" {
			log = append(log, d.Message)
		}
	}).Check().Get()
	if err != nil {
		t.Fatalf("OAK_NATIVE_ONLY=%s: %v\n%s", only, err, strings.Join(log, "\n"))
	}
	for _, fn := range model.AsmFunctions {
		units = append(units, fn.Name)
	}
	sort.Strings(units)
	for _, line := range log {
		if strings.Contains(line, " left to the C backend ") {
			left = append(left, line)
		}
	}
	sort.Strings(left)
	return units, left, model
}

// The line for a function the switch leaves out.
func leftOut(spelling, internal string) string {
	names := spelling
	if internal != spelling {
		names += ", internal name " + internal
	}
	return fmt.Sprintf("native backend: %s left to the C backend (OAK_NATIVE_ONLY names other functions; this one is %s)", spelling, names)
}

func TestNativeSelectionTakesEitherName(t *testing.T) {
	pick32, pick64, offset := ast.InstanceName("pick_u32"), ast.InstanceName("pick_u64"), ast.BuiltinShadowName("offset_of")
	// Without the switch every function is a unit.
	if units, left, _ := selectionOf(t, selectionProgram, ""); strings.Join(units, " ") != strings.Join([]string{offset, pick32, pick64, "main", "plain"}, " ") || len(left) != 0 {
		t.Fatalf("without the switch: units %v, left %v", units, left)
	}
	cases := []struct {
		name, only string
		units      []string
		left       []string
	}{
		{name: "the spelling of an instance", only: "pick_u32", units: []string{pick32},
			left: []string{leftOut("main", "main"), leftOut("offset_of", offset), leftOut("pick_u64", pick64), leftOut("plain", "plain")}},
		{name: "the internal name of an instance", only: pick32, units: []string{pick32},
			left: []string{leftOut("main", "main"), leftOut("offset_of", offset), leftOut("pick_u64", pick64), leftOut("plain", "plain")}},
		{name: "the spelling of a function under a layout query's name", only: "offset_of", units: []string{offset},
			left: []string{leftOut("main", "main"), leftOut("pick_u32", pick32), leftOut("pick_u64", pick64), leftOut("plain", "plain")}},
		{name: "the internal name of that function", only: offset, units: []string{offset},
			left: []string{leftOut("main", "main"), leftOut("pick_u32", pick32), leftOut("pick_u64", pick64), leftOut("plain", "plain")}},
		{name: "a spelling, an internal name and a plain name", only: "pick_u64, " + offset + ",plain", units: []string{offset, pick64, "plain"},
			left: []string{leftOut("main", "main"), leftOut("pick_u32", pick32)}},
		// A name no function has: nothing is lowered, and the line of each
		// function says the switch names other functions and what this one
		// is called, by both names where it has two.
		{name: "a name no function has", only: "nosuch", units: nil,
			left: []string{leftOut("main", "main"), leftOut("offset_of", offset), leftOut("pick_u32", pick32), leftOut("pick_u64", pick64), leftOut("plain", "plain")}},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			units, left, model := selectionOf(t, selectionProgram, c.only)
			if strings.Join(units, " ") != strings.Join(c.units, " ") {
				t.Errorf("OAK_NATIVE_ONLY=%s lowers %v, want %v", c.only, units, c.units)
			}
			if strings.Join(left, "\n") != strings.Join(c.left, "\n") {
				t.Errorf("OAK_NATIVE_ONLY=%s, the log:\n%s\nwant:\n%s", c.only, strings.Join(left, "\n"), strings.Join(c.left, "\n"))
			}
			// The model keeps each function it left under the name the
			// function is compiled under, with the switch's reason first:
			// that is how a shard's own leavings are told from the lane's
			// (asm/census).
			if len(model.NativeFallbacks) != len(c.left) {
				t.Errorf("OAK_NATIVE_ONLY=%s: %d functions left in the model, want %d: %v", c.only, len(model.NativeFallbacks), len(c.left), model.NativeFallbacks)
			}
			for name, reason := range model.NativeFallbacks {
				if !strings.HasPrefix(reason, "OAK_NATIVE_ONLY names other functions; this one is ") {
					t.Errorf("%s: left for %q", name, reason)
				}
			}
		})
	}
}

// A spelling that several units have selects each of them, and the internal
// name selects the one. Two units of one build have one spelling when two
// bodies each declare a generic function of the same name: each instance is
// a function of its body's own (`0in1_pick_u32`, `0in2_pick_u32`), and a
// message prints both as `pick_u32`. The selection is asked about names
// here, as the lowering asks it.
func TestNativeSelectionOfASharedSpelling(t *testing.T) {
	first, second := ast.LocalTemplateName(1, "pick")+"_u32", ast.LocalTemplateName(2, "pick")+"_u32"
	ofThePackage, other := ast.InstanceName("pick_u32"), ast.InstanceName("pick_u64")
	for _, name := range []string{first, second, ofThePackage} {
		if spelling := ast.SourceSpelling(name); spelling != "pick_u32" {
			t.Fatalf("%s is printed as %s, want pick_u32", name, spelling)
		}
	}
	selects := func(raw string) func(string) bool {
		selected, err := nativeBodySelection(raw)
		if err != nil || selected == nil {
			t.Fatalf("OAK_NATIVE_ONLY=%s: %v", raw, err)
		}
		return selected
	}
	shared := selects("pick_u32")
	for _, name := range []string{first, second, ofThePackage, "pick_u32"} {
		if !shared(name) {
			t.Errorf("OAK_NATIVE_ONLY=pick_u32 does not select %s", name)
		}
	}
	if shared(other) || shared("main") {
		t.Errorf("OAK_NATIVE_ONLY=pick_u32 selects a function of another spelling")
	}
	// The internal name narrows to the one unit.
	for _, name := range []string{first, second, ofThePackage} {
		narrowed := selects(name)
		for _, candidate := range []string{first, second, ofThePackage, "pick_u32", other} {
			if narrowed(candidate) != (candidate == name) {
				t.Errorf("OAK_NATIVE_ONLY=%s: selects(%s) = %v", name, candidate, narrowed(candidate))
			}
		}
	}
}

// libraryFunctions are the functions of the program that imports the whole
// library, the bootstrap module, the testing module and every package, as
// the instruction-form census lowers it in shards (asm/census): the names
// the native backend would ask the selection about.
func libraryFunctions(t *testing.T) []string {
	t.Helper()
	paths := make([]string, 0, len(stdlib.Packages))
	for path := range stdlib.Packages {
		paths = append(paths, path)
	}
	sort.Strings(paths)
	var source strings.Builder
	source.WriteString("import(std)\nimport(testing)\n")
	for i, path := range paths {
		fmt.Fprintf(&source, "p%d := import(%q)\n", i, path)
	}
	model, err := New().WithSessionSources(t.TempDir(), map[string]string{"main.oak": source.String()}).WithImportsBeforeUse().WithTarget(nativeLanes[0]).Check().Get()
	if err != nil {
		t.Fatalf("the program that imports the whole library: %v", err)
	}
	var names []string
	for _, statement := range model.Tree.Root.Statements {
		fn, isFunction := statement.(*ast.FunctionStatement)
		if !isFunction || fn.Name == nil || fn.Body == nil || fn.AsmBacked || fn.ExternSymbol != "" || fn.Receiver != nil || len(fn.TypeParams) > 0 {
			continue
		}
		names = append(names, fn.Name.Value)
	}
	sort.Strings(names)
	return names
}

// OAK_NATIVE_ONLY=shard:I/N names the functions whose name hashes to I of
// N, so that the shards partition a program and each function is lowered
// in one. The name that is hashed is the one the function is compiled
// under: the shard a function falls in does not change with how a message
// prints it, and is what it was before a list of names took spellings too.
// The reference here is that rule as it was written, FNV-1a of the internal
// name; the program is the whole library, in the census's four shards and
// in thirty-two.
//
// OAK_NATIVE_SHARD_LIST=<file> writes the functions of each shard out, to
// compare two compilers.
func TestNativeShardsHashTheInternalName(t *testing.T) {
	names := libraryFunctions(t)
	if len(names) < 1000 {
		t.Fatalf("%d functions in the library, want the whole of it", len(names))
	}
	shardOf := func(name string, count uint32) uint32 {
		h := fnv.New32a()
		h.Write([]byte(name))
		return h.Sum32() % count
	}
	var list strings.Builder
	twoNames, moved := 0, 0
	for _, count := range []uint32{4, 32} {
		sizes := make([]int, count)
		for index := uint32(0); index < count; index++ {
			raw := fmt.Sprintf("shard:%d/%d", index, count)
			selected, err := nativeBodySelection(raw)
			if err != nil || selected == nil {
				t.Fatalf("OAK_NATIVE_ONLY=%s: %v", raw, err)
			}
			for _, name := range names {
				in := selected(name)
				if in != (shardOf(name, count) == index) {
					t.Errorf("OAK_NATIVE_ONLY=%s: selects(%s) = %v, and the name hashes to shard %d", raw, name, in, shardOf(name, count))
				}
				if in {
					sizes[index]++
					fmt.Fprintf(&list, "%s\t%s\n", raw, name)
				}
			}
		}
		total := 0
		for _, size := range sizes {
			total += size
		}
		if total != len(names) {
			t.Errorf("the %d shards hold %d functions, and the library has %d: each belongs to one", count, total, len(names))
		}
		t.Logf("%d functions in %d shards: %v", len(names), count, sizes)
	}
	// The functions of the library that have two names, and the shard
	// each would be in by its spelling.
	for _, name := range names {
		if spelling := ast.SourceSpelling(name); spelling != name {
			twoNames++
			if shardOf(spelling, 32) != shardOf(name, 32) {
				moved++
			}
			t.Logf("%s is spelled %s: shard %d of 32 by its name, %d by its spelling", name, spelling, shardOf(name, 32), shardOf(spelling, 32))
		}
	}
	t.Logf("%d functions of the library have a spelling that is not their name, and %d of them would be in another of 32 shards by it", twoNames, moved)
	// The library has few such functions, and they tell nothing apart: the
	// state of FNV-1a after `0spec_` has the low six bits it started
	// with, so an instance of the package is in one shard by either name
	// for every count that is a power of two up to 64, the census's 4 and
	// 32 among them. So the rule is held on names that tell the two
	// hashes apart as well, a function under a builtin's name and an
	// instance of a body's generic function, and at a count that is no
	// power of two: each is in the shard of its internal name and in no
	// other.
	told := 0
	for _, name := range []string{
		ast.InstanceName("pick_u32"), ast.InstanceName("pick_u64"), ast.InstanceName("same_u8"),
		ast.BuiltinShadowName("offset_of"), ast.BuiltinShadowName("size_of"), ast.BuiltinShadowName("len"),
		ast.LocalTemplateName(0, "pick") + "_u32", ast.LocalTemplateName(1, "pick") + "_u32",
	} {
		spelling := ast.SourceSpelling(name)
		for _, count := range []uint32{4, 32, 7} {
			own, other := shardOf(name, count), shardOf(spelling, count)
			for index := uint32(0); index < count; index++ {
				selected, err := nativeBodySelection(fmt.Sprintf("shard:%d/%d", index, count))
				if err != nil {
					t.Fatal(err)
				}
				if selected(name) != (index == own) {
					t.Errorf("shard:%d/%d: selects(%s) = %v, and the name hashes to shard %d (its spelling %s to %d)", index, count, name, selected(name), own, spelling, other)
				}
			}
			if own != other {
				told++
			}
		}
	}
	if told == 0 {
		t.Errorf("no name of the test hashes to another shard than its spelling: the test compares nothing")
	}
	if path := os.Getenv("OAK_NATIVE_SHARD_LIST"); path != "" {
		if err := os.WriteFile(path, []byte(list.String()), 0o644); err != nil {
			t.Fatal(err)
		}
	}
}

// Two units of one build have one spelling when two bodies each declare a
// generic function of one name and call it at one type: each instance is a
// function of its body's own, `0in0_pick_u32` and `0in1_pick_u32`, and the
// spelling takes that part of the name off. So has the instance of a body's
// generic function beside the package's instance of the same spelling,
// `0in0_pick_u32` and `0spec_pick_u32`. The bodies that declare the
// functions stay with the C backend, which is the lane's.
const twoBodiesProgram = `first: (): u32 {
  pick[T]: (x: T, n: u32): u32 = n + u32(1)
  pick(u32(5), u32(20))
}

second: (): u32 {
  pick[T]: (x: T, n: u32): u32 = n + u32(2)
  pick(u32(5), u32(18))
}

main: (): i32 {
  r: u32 = first() + second()
  r == u32(41) ? 42 | 1
}
`

const bodyAndPackageProgram = `pick[T]: (x: T, n: u32): u32 = n + u32(3)

first: (): u32 {
  pick[T]: (x: T, n: u32): u32 = n + u32(1)
  pick(u32(5), u32(20))
}

main: (): i32 {
  r: u32 = first() + pick(u32(5), u32(17))
  r == u32(41) ? 42 | 1
}
`

// A spelling that several units have selects each of them, and the internal
// name selects the one; the line of the other says its internal name, which
// is how a person narrows to it.
func TestNativeSelectionOfUnitsOfOneSpelling(t *testing.T) {
	inFirst, inSecond := ast.LocalTemplateName(0, "pick")+"_u32", ast.LocalTemplateName(1, "pick")+"_u32"
	ofThePackage := ast.InstanceName("pick_u32")
	cases := []struct {
		name, source, only string
		units, left        []string
	}{
		{name: "two bodies, without the switch", source: twoBodiesProgram, only: "", units: []string{inFirst, inSecond, "main"}},
		{name: "two bodies, the spelling", source: twoBodiesProgram, only: "pick_u32", units: []string{inFirst, inSecond},
			left: []string{leftOut("first", "first"), leftOut("main", "main"), leftOut("second", "second")}},
		{name: "two bodies, the internal name of the first", source: twoBodiesProgram, only: inFirst, units: []string{inFirst},
			left: []string{leftOut("first", "first"), leftOut("main", "main"), leftOut("pick_u32", inSecond), leftOut("second", "second")}},
		{name: "two bodies, the internal name of the second", source: twoBodiesProgram, only: inSecond, units: []string{inSecond},
			left: []string{leftOut("first", "first"), leftOut("main", "main"), leftOut("pick_u32", inFirst), leftOut("second", "second")}},
		{name: "two bodies, a name no function has", source: twoBodiesProgram, only: "nosuch", units: nil,
			left: []string{leftOut("first", "first"), leftOut("main", "main"), leftOut("pick_u32", inFirst), leftOut("pick_u32", inSecond), leftOut("second", "second")}},
		{name: "a body and the package, without the switch", source: bodyAndPackageProgram, only: "", units: []string{inFirst, ofThePackage, "main"}},
		{name: "a body and the package, the spelling", source: bodyAndPackageProgram, only: "pick_u32", units: []string{inFirst, ofThePackage},
			left: []string{leftOut("first", "first"), leftOut("main", "main")}},
		{name: "a body and the package, the internal name of the body's", source: bodyAndPackageProgram, only: inFirst, units: []string{inFirst},
			left: []string{leftOut("first", "first"), leftOut("main", "main"), leftOut("pick_u32", ofThePackage)}},
		{name: "a body and the package, the internal name of the package's", source: bodyAndPackageProgram, only: ofThePackage, units: []string{ofThePackage},
			left: []string{leftOut("first", "first"), leftOut("main", "main"), leftOut("pick_u32", inFirst)}},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			units, left, _ := selectionOf(t, c.source, c.only)
			if strings.Join(units, " ") != strings.Join(c.units, " ") {
				t.Errorf("OAK_NATIVE_ONLY=%s lowers %v, want %v", c.only, units, c.units)
			}
			if c.only == "" {
				// The bodies that declare the functions are left for the
				// lane's own reason, which is not this test's.
				return
			}
			if strings.Join(left, "\n") != strings.Join(c.left, "\n") {
				t.Errorf("OAK_NATIVE_ONLY=%s, the log:\n%s\nwant:\n%s", c.only, strings.Join(left, "\n"), strings.Join(c.left, "\n"))
			}
		})
	}
}

// The three texts that are no diagnostics and name a function themselves
// tell two units of one spelling apart: each is named with its internal
// name beside the spelling (printedNames). They printed the internal names
// alone before they were spelled as the program writes them, and both as
// `held_u32` after.
func TestTextsTellUnitsOfOneSpellingApart(t *testing.T) {
	// Every path of each instance traps, which is a trusted verdict
	// (verifiedProfileHeldProgram).
	const held = `  held[T]: (n: T, k: u32): u32 {
    zero: u32 = u32(0)
    k / zero
  }
`
	programs := []struct {
		name, source string
		// units are the two that have one spelling, as each text names
		// them, in the order of those names.
		units []string
	}{
		{name: "two bodies", units: []string{"held_u32 (0in0_held_u32)", "held_u32 (0in1_held_u32)"}, source: "first: (d: u32): u32 {\n" + held + "  held(u32(1), d)\n}\n\n" +
			"second: (d: u32): u32 {\n" + held + "  held(u32(1), d)\n}\n\n" +
			"main: (): i32 {\n  u32(6) == u32(6) ? i32_bits_u32(u32(6) - u32(6)) | i32_bits_u32(first(u32(1)) + second(u32(2)))\n}\n"},
		{name: "a body and the package", units: []string{"held_u32 (0in0_held_u32)", "held_u32 (0spec_held_u32)"}, source: "held[T]: (n: T, k: u32): u32 {\n  zero: u32 = u32(0)\n  k / zero\n}\n\n" +
			"first: (d: u32): u32 {\n" + held + "  held(u32(1), d)\n}\n\n" +
			"main: (): i32 {\n  u32(6) == u32(6) ? i32_bits_u32(u32(6) - u32(6)) | i32_bits_u32(first(u32(1)) + held(u32(1), u32(2)))\n}\n"},
	}
	for _, program := range programs {
		t.Run(program.name, func(t *testing.T) {
			both := strings.Join(program.units, ", ")
			comp := New().WithSource("alike.oak", program.source).WithTarget(nativeLanes[0]).WithNativeBodies().WithNativeAsm().WithVerifyFresh()

			// The refusal of the verified profile.
			model, err := comp.Check().Get()
			if err != nil {
				t.Fatal(err)
			}
			refusal := New().WithVerifiedProfile().verifiedProfile(&LoweredProgram{Model: model})
			if refusal == nil {
				t.Fatal("the verified profile accepts two bodies that trap on every path")
			}
			t.Logf("%s", refusal)
			if want := "trusted: every path traps (2): " + both; !strings.Contains(refusal.Error(), want) {
				t.Errorf("the verified profile's refusal lacks %q:\n%s", want, refusal)
			}

			// The refusal of the native link, for a program none of whose
			// functions was lowered.
			t.Setenv("OAK_NATIVE_ONLY", "a name no function has")
			lowered, err := comp.Lower().Get()
			t.Setenv("OAK_NATIVE_ONLY", "")
			if err != nil {
				t.Fatal(err)
			}
			link := comp.allNative(lowered, true)
			if link == nil {
				t.Fatal("the native link accepts a program whose bodies stayed with the C backend")
			}
			t.Logf("%s", link)
			if !strings.Contains(link.Error(), both) || !strings.Contains(link.Error(), " stayed with the C backend") {
				t.Errorf("the native link's refusal lacks %q:\n%s", both, link)
			}

			// The optimization report the lane prints.
			printed, err := os.Create(filepath.Join(t.TempDir(), "report.txt"))
			if err != nil {
				t.Fatal(err)
			}
			saved := os.Stderr
			os.Stderr = printed
			_, checkErr := comp.WithOptReport().Check().Get()
			os.Stderr = saved
			printed.Close()
			if checkErr != nil {
				t.Fatal(checkErr)
			}
			text, err := os.ReadFile(printed.Name())
			if err != nil {
				t.Fatal(err)
			}
			var heads []string
			for _, line := range strings.Split(string(text), "\n") {
				if line != "" && !strings.HasPrefix(line, " ") {
					heads = append(heads, line)
				}
			}
			t.Logf("the report is headed %s", strings.Join(heads, " "))
			for _, unit := range program.units {
				if !strings.Contains(string(text), "\n"+unit+":\n") && !strings.HasPrefix(string(text), unit+":\n") {
					t.Errorf("the printed report has no part headed %q:\n%s", unit+":", text)
				}
			}
		})
	}
}

// The lines of the native log about a unit that shares its spelling with
// another of the build say its internal name beside the spelling, so that
// a reader can tell which unit a line is for: `asm unit pick_u32
// (0in0_pick_u32): proven`. A unit whose spelling no other has is named as
// it was. The text is made where the lowering makes its diagnostics
// (tellUnitApart), not in the assembler.
func TestNativeLogTellsUnitsOfOneSpellingApart(t *testing.T) {
	inFirst, inSecond := ast.LocalTemplateName(0, "pick")+"_u32", ast.LocalTemplateName(1, "pick")+"_u32"
	ofThePackage := ast.InstanceName("pick_u32")
	const proven = "): proven equal to its Oak body (linear normal form 1*n + %d (mod 2^32))"
	programs := []struct {
		name, source string
		// units are the two of one spelling, and added what each adds to
		// its argument, which is how the verdict of each is told from the
		// other's on the AArch64 lane.
		units []string
		added []int
	}{
		{name: "two bodies", source: twoBodiesProgram, units: []string{inFirst, inSecond}, added: []int{1, 2}},
		{name: "a body and the package", source: bodyAndPackageProgram, units: []string{inFirst, ofThePackage}, added: []int{1, 3}},
	}
	for _, program := range programs {
		for _, lane := range nativeLanes {
			t.Run(program.name+"/"+lane.Arch, func(t *testing.T) {
				units, log, _ := unitsAndLog(t, New().WithSource("alike.oak", program.source).WithTarget(lane))
				t.Logf("units: %s\n%s", strings.Join(units, ", "), strings.Join(log, "\n"))
				verdicts := unitsOfLog(log)
				for i, unit := range program.units {
					named := "pick_u32 (" + unit + ")"
					if verdicts[named] != 1 {
						t.Errorf("the log has %d verdicts for %s, want one", verdicts[named], named)
					}
					if lane.Arch != nativeLanes[0].Arch {
						continue
					}
					want := "native backend: asm unit pick_u32 (" + unit + fmt.Sprintf(proven, program.added[i])
					found := false
					for _, line := range log {
						found = found || line == want
					}
					if !found {
						t.Errorf("the log lacks the line %q", want)
					}
				}
				// No line names a unit `pick_u32` alone, and the unit whose
				// spelling no other has is named as it was.
				if verdicts["pick_u32"] != 0 {
					t.Errorf("the log has %d verdicts for pick_u32 alone", verdicts["pick_u32"])
				}
				ofMain := 0
				for _, line := range log {
					if strings.HasPrefix(line, "native backend: asm unit main: ") {
						ofMain++
					}
					if strings.Contains(line, "main (") {
						t.Errorf("a function of one spelling is named with another name: %s", line)
					}
				}
				if ofMain != 1 {
					t.Errorf("the log has %d verdicts for main, want one", ofMain)
				}
			})
		}
	}
}

// The line of the call graph that lists the functions no entry point
// reaches names two units of one spelling apart too (listLine): it listed
// them as `pick_u32, pick_u32`.
func TestCallGraphListsUnitsOfOneSpellingApart(t *testing.T) {
	inFirst, inSecond := ast.LocalTemplateName(0, "pick")+"_u32", ast.LocalTemplateName(1, "pick")+"_u32"
	ofThePackage := ast.InstanceName("pick_u32")
	const reaches = "native backend: call graph: 4 function(s) no entry point reaches after helper expansion: "
	for _, program := range []struct{ name, source, want string }{
		{name: "two bodies", want: reaches + "pick_u32 (" + inFirst + "), pick_u32 (" + inSecond + "), first, second", source: `first: (): u32 {
  pick[T]: (x: T, n: u32): u32 = n + u32(1)
  pick(u32(5), u32(20))
}

second: (): u32 {
  pick[T]: (x: T, n: u32): u32 = n + u32(2)
  pick(u32(5), u32(18))
}

main: (): i32 {
  42
}
`},
		{name: "a body and the package", want: reaches + "pick_u32 (" + inFirst + "), pick_u32 (" + ofThePackage + "), first, other", source: `pick[T]: (x: T, n: u32): u32 = n + u32(3)

first: (): u32 {
  pick[T]: (x: T, n: u32): u32 = n + u32(1)
  pick(u32(5), u32(20))
}

other: (): u32 = pick(u32(5), u32(17))

main: (): i32 {
  42
}
`},
	} {
		for _, lane := range nativeLanes {
			t.Run(program.name+"/"+lane.Arch, func(t *testing.T) {
				_, log, _ := unitsAndLog(t, New().WithSource("unreached.oak", program.source).WithTarget(lane))
				found := false
				for _, line := range log {
					found = found || line == program.want
				}
				if !found {
					t.Errorf("the log lacks the line %q:\n%s", program.want, strings.Join(log, "\n"))
				}
			})
		}
	}
}
