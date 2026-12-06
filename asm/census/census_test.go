package census

import (
	"bytes"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strconv"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/internal/pkgargs"
	"github.com/SCKelemen/oak/regressions"
	"github.com/SCKelemen/oak/stdlib"
	"github.com/SCKelemen/oak/target"
)

// envCensus turns the census on: 1 lowers the library and the corpus and
// holds the forms to the lists, update writes the lists again.
const envCensus = "OAK_CENSUS"

// The corpus and the validator's sources, from this directory.
const (
	corpusDir    = "../../regressions/cases"
	validatorDir = ".."
)

// shown bounds how many forms a failure spells out.
const shown = 40

// slowProgram is how long one program's lowering takes before the log
// names it.
const slowProgram = 10 * time.Second

// libraryShards is how many parts the library is lowered in.
const libraryShards = 4

// longArray is the longest array a program of the corpus may name and
// still be lowered here. The lane's lowering is linear in the length of an
// array where it zeroes a local, one instruction for every sixteen bytes,
// and where it lays a global out as a table, byte for byte: a program with
// an array of 2^32 elements is not lowered in the time or the memory a
// test has (README.md, "What the census does not see").
const longArray = 1 << 20

// bracketed matches a number between brackets: the length of an array
// type, or an index, which is below a length, or the value argument of
// an application.
var bracketed = regexp.MustCompile(`\[\s*([0-9][0-9_]*)\s*\]`)

// longestArray is the largest number a source writes between brackets
// that open a type or follow another pair (`[4]u8`, `[2][4]u8`). A pair
// that follows a name or a closing parenthesis is an index, which is
// below a length the source also writes, or the value argument of an
// application (`Tag[18446744073709551615]`, `count[41]()`), which is no
// length: six cases that give a value parameter a number of 2^63 and
// above were left out as if each named an array of that many elements.
func longestArray(source []byte) uint64 {
	longest := uint64(0)
	for _, at := range bracketed.FindAllSubmatchIndex(source, -1) {
		if open := at[0]; open > 0 {
			before := source[open-1]
			if before == '_' || before == ')' || before >= '0' && before <= '9' || before >= 'a' && before <= 'z' || before >= 'A' && before <= 'Z' {
				continue
			}
		}
		length, err := strconv.ParseUint(strings.ReplaceAll(string(source[at[2]:at[3]]), "_", ""), 10, 64)
		if err != nil {
			// More than 64 bits: longer than anything lowered here.
			return ^uint64(0)
		}
		longest = max(longest, length)
	}
	return longest
}

// librarySource is the program that imports the whole library: the
// bootstrap module, the testing module, and every package of
// stdlib.Packages under a name of its own, since two packages may end in
// the same word.
func librarySource() (source string, packages int) {
	paths := make([]string, 0, len(stdlib.Packages))
	for path := range stdlib.Packages {
		paths = append(paths, path)
	}
	sort.Strings(paths)
	var text strings.Builder
	text.WriteString("import(std)\nimport(testing)\n")
	for i, path := range paths {
		fmt.Fprintf(&text, "p%d := import(%q)\n", i, path)
	}
	return text.String(), len(paths)
}

// A tally is what the census saw of one form.
type tally struct {
	stage string
	model string
	count int
	// where names the first bodies the form was seen in, for the log.
	where []string
}

// A take is what the census saw of a target.
type take struct {
	validator *Validator

	mu    sync.Mutex
	forms map[Form]*tally
	// from labels the program being lowered, for where.
	from string
	// functions are the bodies' names, and bodies, refused and
	// instructions the counts: the bodies the seam checker admitted, the
	// ones it refused, and the instructions of the first.
	functions                     map[string]bool
	bodies, refused, instructions int
	// unread are the condition codes seen that the validator does not
	// read, each with the first body it was seen in.
	unread map[string]string
}

// see records the forms of one function.
func (k *take) see(fn *asm.Function) {
	labels := map[string]bool{}
	for _, item := range fn.Items {
		if label, isLabel := item.(asm.Label); isLabel {
			labels[label.Name] = true
		}
	}
	k.mu.Lock()
	defer k.mu.Unlock()
	k.bodies++
	k.functions[fn.Name] = true
	for _, item := range fn.Items {
		instruction, isInstruction := item.(asm.Instruction)
		if !isInstruction {
			continue
		}
		k.instructions++
		if code := k.validator.UnreadCondition(instruction); code != "" && k.unread[code] == "" {
			k.unread[code] = fmt.Sprintf("%s (%s: %s)", instruction.String(), k.from, fn.Name)
		}
		form := FormOf(instruction, labels)
		seen := k.forms[form]
		if seen == nil {
			seen = &tally{}
			seen.stage, seen.model = k.validator.Model(instruction)
			k.forms[form] = seen
		}
		seen.count++
		if where := k.from + ": " + fn.Name; len(seen.where) < 3 && (len(seen.where) == 0 || seen.where[len(seen.where)-1] != where) {
			seen.where = append(seen.where, where)
		}
	}
}

// newTake is a take that has seen nothing.
func newTake(validator *Validator) *take {
	return &take{validator: validator, forms: map[Form]*tally{}, functions: map[string]bool{}, unread: map[string]string{}}
}

// observe has the take see every body the seam checker admits, and count
// the ones it refuses, until stop is called (asm.ObserveChecked).
func (k *take) observe() (stop func()) {
	return asm.ObserveChecked(func(fn *asm.Function, admitted bool) {
		if !admitted {
			k.mu.Lock()
			k.refused++
			k.mu.Unlock()
			return
		}
		k.see(fn)
	})
}

// lines are the take as a list holds it.
func (k *take) lines() []Line {
	lines := make([]Line, 0, len(k.forms))
	for form, seen := range k.forms {
		lines = append(lines, Line{Form: form, Stage: seen.stage, Model: seen.model, Count: seen.count})
	}
	sort.Slice(lines, func(i, j int) bool { return lines[i].Form.Less(lines[j].Form) })
	return lines
}

// functionNames are the functions of a checked program that the native
// lane lowers when it is asked for all of them (compiler/native_bodies.go):
// the ones with a body of their own that is not a unit's, an extern's, a
// method's, a generic's or a dispatch's.
func functionNames(program *ast.Program) []string {
	var names []string
	for _, statement := range program.Statements {
		fn, isFunction := statement.(*ast.FunctionStatement)
		if !isFunction || fn.Name == nil || fn.Body == nil || fn.AsmBacked || fn.ExternSymbol != "" || fn.Receiver != nil || len(fn.TypeParams) > 0 || len(fn.Dispatch) > 0 {
			continue
		}
		names = append(names, fn.Name.Value)
	}
	return names
}

// said is the first lines of an error.
func said(err error) string {
	lines := strings.Split(strings.TrimSpace(err.Error()), "\n")
	for i := range lines {
		lines[i] = strings.TrimSpace(lines[i])
	}
	if len(lines) > 3 {
		lines = lines[:3]
	}
	return strings.Join(lines, " | ")
}

// laneSwitches are the variables of the environment that change what the
// lane lowers or which candidates its search proposes
// (compiler/native_bodies.go, native_search.go, native_realize.go).
var laneSwitches = []string{
	"OAK_NATIVE_ONLY", "OAK_NATIVE_REALIZE", "OAK_NATIVE_LOOP_RESULT_HOMES", "OAK_NATIVE_UNROLL_SMALL",
	"OAK_OPT_SKIP", "OAK_OPT_BEAM", "OAK_NATIVE_DUMP", "OAK_VERIFY_ONLY", "OAK_VERIFY_OFF", "OAK_VERIFY_BUDGET",
}

// defaultLane holds the lane to what a build does when nothing is asked of
// it: no switch of the environment is set for the rest of the test. The
// lists are then the same whatever the shell that runs the census has
// set. The two transforms a build leaves off unless it is asked
// (OAK_NATIVE_LOOP_RESULT_HOMES, OAK_NATIVE_UNROLL_SMALL) are off here
// too.
func defaultLane(t *testing.T) {
	for _, name := range laneSwitches {
		t.Setenv(name, "")
	}
}

// takeCensus lowers the standard library, the regression corpus and the
// target's start stub, and returns what the seam checker admitted.
//
// The verifier is not asked: OAK_VERIFY_ONLY names no function, so every
// body is trusted without a look (asm/verify.go). The lane's search then
// lowers and checks every candidate as it always does and keeps the plain
// lowering, and the realization search lowers and checks each instruction
// it proposes and keeps none. The census reads them all as they pass the
// seam checker (asm.ObserveChecked).
func takeCensus(t *testing.T, name string, validator *Validator) *take {
	tgt, err := target.Parse(name)
	if err != nil {
		t.Fatal(err)
	}
	defaultLane(t)
	t.Setenv("OAK_VERIFY_ONLY", "census: no function has this name")
	k := newTake(validator)
	defer k.observe()()

	// The library: one program that imports the bootstrap module, the
	// testing module and every package. It is lowered in shards, so that no
	// lowering holds every body of the library at once:
	// OAK_NATIVE_ONLY=shard:i/n names the functions whose name hashes to i
	// of n (compiler/native_bodies.go). The shards partition the functions,
	// so each is lowered once, and the realizations proposed for it once.
	started := time.Now()
	source, packages := librarySource()
	libraryProgram := compiler.New().WithSessionSources(t.TempDir(), map[string]string{"main.oak": source}).WithImportsBeforeUse().WithTarget(tgt).WithNativeBodies()
	k.from = "the library"
	asked := 0
	// left are the functions the lane leaves to the C backend, each with
	// the lane's reason: they have no forms.
	left := map[string]string{}
	for shard := range libraryShards {
		t.Setenv("OAK_NATIVE_ONLY", fmt.Sprintf("shard:%d/%d", shard, libraryShards))
		model, err := libraryProgram.Check().Get()
		if err != nil {
			t.Fatalf("%s: the program that imports the whole library was not lowered (shard %d of %d), so the census has no forms for it: %s", name, shard, libraryShards, said(err))
		}
		asked = len(functionNames(model.Tree.Root))
		for function, reason := range model.NativeFallbacks {
			// A function of another shard is left with the reason that
			// OAK_NATIVE_ONLY names other functions: that is the shard's
			// doing, not the lane's.
			if !strings.HasPrefix(reason, "OAK_NATIVE_ONLY") {
				left[function] = reason
			}
		}
	}
	t.Setenv("OAK_NATIVE_ONLY", "")
	library := time.Since(started)
	libraryBodies := k.bodies
	var slow []string

	// The corpus: each program the front end is to accept, lowered as an
	// executable is: the bodies its entry point reaches.
	started = time.Now()
	cases, err := regressions.LoadCases(corpusDir)
	if err != nil {
		t.Fatal(err)
	}
	tried, accepted, refusedCases, long := 0, 0, []string(nil), []string(nil)
	for _, c := range cases {
		if !c.Frontend.Accept {
			continue
		}
		tried++
		length, err := tooLong(c)
		if err != nil {
			t.Fatal(err)
		}
		if length != 0 {
			long = append(long, fmt.Sprintf("%s (%d)", c.Name, length))
			continue
		}
		comp, err := pkgargs.Compilation(c.Path)
		if err != nil {
			t.Fatal(err)
		}
		k.from = c.Name
		begun := time.Now()
		_, err = comp.WithTarget(tgt).WithNativeBodies().WithEntryReachable().Check().Get()
		if took := time.Since(begun); took > slowProgram {
			slow = append(slow, fmt.Sprintf("%s (%s)", c.Name, took.Round(time.Second)))
		}
		if err != nil {
			refusedCases = append(refusedCases, c.Name+": "+said(err))
			continue
		}
		accepted++
	}
	corpus := time.Since(started)

	// The start stub: Linux has one, and darwin's entry is called by the
	// loader (asm/executable.go).
	stub := 0
	if tgt.OS == target.OSLinux {
		start, err := asm.StartFunction(asm.ExecutableOptions{OS: asm.OSLinux, Arch: asm.ArchArm64, Entry: "main"})
		if err != nil {
			t.Fatal(err)
		}
		k.from = "the start stub"
		before := k.instructions
		k.see(start)
		stub = k.instructions - before
	}
	t.Logf("%s: the library, %d packages and the two modules in one program, %d functions with a body of their own, %d of them left to the C backend, %d bodies in %s; the corpus, %d cases, %d of the %d the front end accepts lowered, %d not, and %d not tried for an array of more than %d elements, %d bodies in %s; the start stub, %d instructions; the seam checker refused %d bodies, which are not counted",
		name, packages, asked, len(left), libraryBodies, library.Round(time.Second),
		len(cases), accepted, tried, len(refusedCases), len(long), longArray, k.bodies-libraryBodies-min(stub, 1), corpus.Round(time.Second), stub, k.refused)
	if len(left) != 0 {
		t.Logf("%s: why the lane leaves functions of the library to the C backend, the commonest reasons first:\n  %s", name, strings.Join(reasons(left), "\n  "))
	}
	if len(slow) != 0 {
		t.Logf("%s: the programs that took more than %s: %s", name, slowProgram, strings.Join(slow, "; "))
	}
	if len(long) != 0 {
		t.Logf("%s: the cases that were not tried, each with the longest array it names: %s", name, strings.Join(long, "; "))
	}
	if len(refusedCases) != 0 {
		t.Logf("%s: the cases that were not lowered (the front end accepts them, and a later gate or the lane does not):\n  %s", name, strings.Join(refusedCases, "\n  "))
	}
	// The shape of a form says that an instruction has a condition, not
	// which: a code the validator does not read is held here.
	for code, where := range k.unread {
		t.Errorf("%s: the lane emits the condition %s, which the validator does not read (asm.verifiableConditions): %s. A form with a condition is listed as one form, so this instruction is not modeled although its form may say so; it is a finding for the owner of the validator", name, code, where)
	}
	return k
}

// tooLong is the longest array a case of the corpus names when the census
// leaves the case out for it (longArray), and 0 when it lowers the case.
func tooLong(c regressions.Case) (uint64, error) {
	text, err := os.ReadFile(c.Path)
	if err != nil {
		return 0, err
	}
	if length := longestArray(text); length > longArray {
		return length, nil
	}
	return 0, nil
}

// reasons groups the functions the lane left to the C backend by the
// lane's reason, the commonest first, each with one function it was given
// for, and at most shown of them.
func reasons(left map[string]string) []string {
	type group struct {
		reason, example string
		count           int
	}
	groups := map[string]*group{}
	for function, reason := range left {
		// A reason may name the function or a line of it: the part before
		// that is what the functions share.
		kind, _, _ := strings.Cut(reason, ":")
		kind, _, _ = strings.Cut(kind, " (")
		g := groups[kind]
		if g == nil {
			g = &group{reason: kind, example: function}
			groups[kind] = g
		}
		g.count++
		if function < g.example {
			g.example = function
		}
	}
	sorted := make([]*group, 0, len(groups))
	for _, g := range groups {
		sorted = append(sorted, g)
	}
	sort.Slice(sorted, func(i, j int) bool {
		if sorted[i].count != sorted[j].count {
			return sorted[i].count > sorted[j].count
		}
		return sorted[i].reason < sorted[j].reason
	})
	var lines []string
	for i, g := range sorted {
		if i == shown {
			lines = append(lines, fmt.Sprintf("and %d more reasons", len(sorted)-shown))
			break
		}
		lines = append(lines, fmt.Sprintf("%d: %s (%s)", g.count, g.reason, g.example))
	}
	return lines
}

// listFile is the file of a target's list.
func listFile(name string) string { return strings.ReplaceAll(name, "/", "-") + ".txt" }

// TestCensus lowers the standard library and the regression corpus for
// each target and holds the instruction forms the native lane emits to the
// target's list: a form that is not in the list, a form of the list that
// is no longer emitted, and a form the validator models otherwise than the
// list says each fail it. It takes minutes, so it runs on request:
//
//	OAK_CENSUS=1 go test ./asm/census -run '^TestCensus$' -count=1 -timeout 30m
//
// With OAK_CENSUS=update it writes the lists instead.
func TestCensus(t *testing.T) {
	mode := os.Getenv(envCensus)
	switch mode {
	case "":
		t.Skipf("the census lowers the library and the corpus for two targets and runs on request: set %s=1 (README.md)", envCensus)
	case "1", "update":
	default:
		t.Fatalf("%s=%q: 1 holds the forms to the lists, and update writes the lists again", envCensus, mode)
	}
	validator, err := ReadValidator(validatorDir)
	if err != nil {
		t.Fatal(err)
	}
	takes := map[string]*take{}
	for _, name := range Targets {
		t.Run(strings.ReplaceAll(name, "/", "-"), func(t *testing.T) {
			k := takeCensus(t, name, validator)
			takes[name] = k
			lines := k.lines()
			mnemonics := map[string]bool{}
			var only []string
			for _, line := range lines {
				mnemonics[line.Form.Mnemonic] = true
				if line.Model == EmittedOnly {
					only = append(only, fmt.Sprintf("%s (taken by the %s stage; %d instructions; in %s)", line.Form, line.Stage, line.Count, strings.Join(k.forms[line.Form].where, ", ")))
				}
			}
			t.Logf("%s: %d forms of %d mnemonics in %d instructions of %d bodies; %d forms are %s", name, len(lines), len(mnemonics), k.instructions, k.bodies, len(only), EmittedOnly)
			if len(only) != 0 {
				t.Logf("%s: emitted and not modeled:\n  %s", name, strings.Join(only, "\n  "))
			}
			text := Format(name, lines)
			if mode == "update" {
				if old, err := os.ReadFile(listFile(name)); err == nil && bytes.Equal(withoutCounts(old), withoutCounts(text)) {
					t.Logf("%s is up to date", listFile(name))
					return
				}
				if err := os.WriteFile(listFile(name), text, 0o644); err != nil {
					t.Fatal(err)
				}
				t.Logf("wrote %s", listFile(name))
				return
			}
			recorded, err := readList(name)
			if err != nil {
				t.Fatal(err)
			}
			if difference := compareLists(recorded, lines); difference != "" {
				t.Errorf("the native lane's instruction forms for %s are not those of %s:\n%s\nA form that is new is a form the description of the instruction set owes an entry for (README.md, \"When the lists change\"). If the change is meant, record it and say in the pull request which forms it adds and removes:\n  %s=update go test ./asm/census -run '^TestCensus$' -count=1 -timeout 30m",
					name, listFile(name), difference, envCensus)
			}
		})
	}
	if len(takes) == len(Targets) {
		t.Logf("forms that one target has and the other does not:\n%s", oneTargetOnly(takes[Targets[0]].lines(), takes[Targets[1]].lines()))
	}
}

// readList reads a target's list.
func readList(name string) ([]Line, error) {
	text, err := os.ReadFile(listFile(name))
	if err != nil {
		return nil, err
	}
	return Parse(listFile(name), text)
}

// withoutCounts is a list's text without its last column: the counts move
// with every change to the library and are not what a list records.
func withoutCounts(text []byte) []byte {
	var out bytes.Buffer
	for _, row := range bytes.Split(text, []byte("\n")) {
		if cut := bytes.LastIndexByte(row, '\t'); cut >= 0 && !bytes.HasPrefix(row, []byte("#")) {
			row = row[:cut]
		}
		out.Write(row)
		out.WriteByte('\n')
	}
	return out.Bytes()
}

// compareLists says how the forms emitted differ from the forms recorded:
// the forms added, the forms removed, and the forms whose stage or model
// changed. It is empty when they are the same; the counts are not looked
// at.
func compareLists(recorded, emitted []Line) string {
	was := map[Form]Line{}
	for _, line := range recorded {
		was[line.Form] = line
	}
	var added, removed, changed []string
	is := map[Form]bool{}
	for _, line := range emitted {
		is[line.Form] = true
		old, listed := was[line.Form]
		switch {
		case !listed:
			added = append(added, fmt.Sprintf("%s (%s, %s)", line.Form, line.Stage, line.Model))
		case old.Stage != line.Stage || old.Model != line.Model:
			changed = append(changed, fmt.Sprintf("%s: %s, %s; the list says %s, %s", line.Form, line.Stage, line.Model, old.Stage, old.Model))
		}
	}
	for _, line := range recorded {
		if !is[line.Form] {
			removed = append(removed, line.Form.String())
		}
	}
	var text strings.Builder
	list := func(title string, forms []string) {
		if len(forms) == 0 {
			return
		}
		fmt.Fprintf(&text, "  %s (%d):\n", title, len(forms))
		for i, form := range forms {
			if i == shown {
				fmt.Fprintf(&text, "    and %d more\n", len(forms)-shown)
				break
			}
			fmt.Fprintf(&text, "    %s\n", form)
		}
	}
	list("emitted and not in the list", added)
	list("in the list and no longer emitted", removed)
	list("taken or modeled otherwise than the list says", changed)
	return strings.TrimRight(text.String(), "\n")
}

// oneTargetOnly lists the forms of each of two lists that the other does
// not have.
func oneTargetOnly(first, second []Line) string {
	has := func(lines []Line) map[Form]bool {
		forms := map[Form]bool{}
		for _, line := range lines {
			forms[line.Form] = true
		}
		return forms
	}
	inFirst, inSecond := has(first), has(second)
	var text strings.Builder
	for i, lines := range [][]Line{first, second} {
		other := inSecond
		if i == 1 {
			other = inFirst
		}
		var only []string
		for _, line := range lines {
			if !other[line.Form] {
				only = append(only, line.Form.String())
			}
		}
		fmt.Fprintf(&text, "  %s only (%d): %s\n", Targets[i], len(only), strings.Join(only, "; "))
	}
	return strings.TrimRight(text.String(), "\n")
}

// TestLeftOut holds the README to the corpus: it names each case the
// census leaves out for a long array, and no case the census lowers. The
// gap is then in the file a reader of the lists has open, and a case that
// joins it or leaves it is seen.
func TestLeftOut(t *testing.T) {
	cases, err := regressions.LoadCases(corpusDir)
	if err != nil {
		t.Fatal(err)
	}
	readme, err := os.ReadFile("README.md")
	if err != nil {
		t.Fatal(err)
	}
	left := 0
	for _, c := range cases {
		if !c.Frontend.Accept {
			continue
		}
		length, err := tooLong(c)
		if err != nil {
			t.Fatal(err)
		}
		named := bytes.Contains(readme, []byte("`"+c.Name+"`"))
		switch {
		case length != 0 && !named:
			t.Errorf("the census leaves out %s, which names an array of %d elements, and README.md does not name the case (\"What the census does not see\")", c.Name, length)
		case length == 0 && named:
			t.Errorf("README.md names %s, and the census lowers it: no array it names has more than %d elements", c.Name, longArray)
		}
		if length != 0 {
			left++
		}
	}
	t.Logf("%d cases of the corpus are left out of the census for an array of more than %d elements, and README.md names them", left, longArray)
}

// TestCensusFiles holds the lists as they are committed, without lowering
// anything: each is well formed and sorted, and says of every form what
// the validator's sources say today. A case the validator gains or loses
// for an emitted mnemonic fails here until the lists are written again.
func TestCensusFiles(t *testing.T) {
	validator, err := ReadValidator(validatorDir)
	if err != nil {
		t.Fatal(err)
	}
	lists := map[string][]Line{}
	for _, name := range Targets {
		lines, err := readList(name)
		if err != nil {
			t.Fatal(err)
		}
		if len(lines) == 0 {
			t.Fatalf("%s lists no form", listFile(name))
		}
		lists[name] = lines
		text, err := os.ReadFile(listFile(name))
		if err != nil {
			t.Fatal(err)
		}
		if again := Format(name, lines); !bytes.Equal(again, text) {
			t.Errorf("%s is not as the census writes it: it is written by %s=update and never by hand", listFile(name), envCensus)
		}
		mnemonics := map[string]bool{}
		only := 0
		for _, line := range lines {
			mnemonics[line.Form.Mnemonic] = true
			if line.Model == EmittedOnly {
				only++
			}
			if !validator.Has(line.Stage) {
				t.Errorf("%s: %s is taken by the stage %q, which is not one (%s)", listFile(name), line.Form, line.Stage, strings.Join(Stages, ", "))
				continue
			}
			if model := validator.ModelAt(line.Stage, line.Form.Mnemonic); model != line.Model {
				t.Errorf("%s: %s is listed as %s, and the validator's %s stage says %s now: write the lists again (%s=update go test ./asm/census -run '^TestCensus$' -count=1 -timeout 30m) and say in the pull request which case changed",
					listFile(name), line.Form, line.Model, line.Stage, model, envCensus)
			}
		}
		t.Logf("%s: %d forms of %d mnemonics, %d of them %s", listFile(name), len(lines), len(mnemonics), only, EmittedOnly)
	}
	t.Logf("forms that one target has and the other does not:\n%s", oneTargetOnly(lists[Targets[0]], lists[Targets[1]]))
	// Nothing else lives beside the lists.
	entries, err := os.ReadDir(".")
	if err != nil {
		t.Fatal(err)
	}
	known := map[string]bool{"README.md": true}
	for _, name := range Targets {
		known[listFile(name)] = true
		// The catalog programs' list for the target (catalog_test.go), and
		// the value programs' (values_test.go).
		known[catalogFile(name)] = true
		known[valuesFile(name)] = true
	}
	for _, entry := range entries {
		if name := entry.Name(); !known[name] && !strings.HasSuffix(name, ".go") && filepath.Ext(name) != "" {
			t.Errorf("%s is neither a list of a target (%s), nor the catalog programs' or the value programs' list for one, nor the README", name, strings.Join(Targets, ", "))
		}
	}
}

// A number in brackets is a length where the brackets open a type or
// follow another pair; after a name or a closing parenthesis it is an
// index or the value argument of an application.
func TestLongestArrayReadsAnApplicationAsOne(t *testing.T) {
	for _, c := range []struct {
		source string
		want   uint64
	}{
		{"big: [4294967296]u8", 4294967296},
		{"rows: [2][4294967296]u8", 4294967296},
		{"first: (a: [1073741823][1073741825]u8): u8 = 3", 1073741825},
		{"t: Tag[18446744073709551615] = Tag { x: 42 }", 0},
		{"probe: (): u64 = count[18446744073709551615]()", 0},
		{"x: u8 = (pick())[9000000]", 0},
		{"a: [ 1_048_577 ]u8", 1048577},
		{"big: [33554432]u8\nmain: (): i32 = i32(big[33554431]) + 42", 33554432},
	} {
		if got := longestArray([]byte(c.source)); got != c.want {
			t.Errorf("%q: got %d, want %d", c.source, got, c.want)
		}
	}
}
