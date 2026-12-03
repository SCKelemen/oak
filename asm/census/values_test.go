package census

import (
	"bytes"
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"testing"
	"time"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/internal/pkgargs"
	"github.com/SCKelemen/oak/regressions"
	"github.com/SCKelemen/oak/target"
)

// The fourth part of the census (README.md, "The builtin operations").
// The library, the corpus and the catalog programs reach the builtin
// operations on scalars that they happen to use: the operators, the
// conversions, the checked arithmetic and the floating-point intrinsics
// of docs/spec/20-types.md section 11. The value differential
// (regressions/values/README.md) holds every one of them alone in a
// function of a generated program, as its native lane is given it; this
// file lowers those programs as the census lowers the corpus and holds
// the forms they emit that neither the census list nor the catalog list
// of a target has to a list of their own for the target.

// valuesDir is the value differential, from this directory.
const valuesDir = "../../regressions/values"

// valuesHeader is the first lines of a list of the value programs. Its
// lines are those of a catalog list (CatalogLine).
const valuesHeader = `# The instruction forms the native lane emits for %s when it lowers the
# programs of the value differential (regressions/values), which hold
# every builtin operation on scalars alone in a function, and that neither
# %s nor %s holds
# (asm/census/README.md, "The builtin operations"). Written by
#   OAK_CENSUS=update go test ./asm/census -run '^TestValues$' -count=1
# and never by hand. The fifth column counts the instructions seen and the
# last is one of them; neither is compared.
#
# mnemonic	operands	taken by	validator	instructions	instruction model	an instruction
`

// valuesFile is the file of a target's list of the value programs.
func valuesFile(name string) string { return "values-" + listFile(name) }

// formatValues is the text of a target's list of the value programs.
func formatValues(target string, lines []CatalogLine) []byte {
	return formatUnder(fmt.Sprintf(valuesHeader, target, listFile(target), catalogFile(target)), lines)
}

// readValues reads a target's list of the value programs.
func readValues(name string) ([]CatalogLine, error) {
	text, err := os.ReadFile(valuesFile(name))
	if err != nil {
		return nil, err
	}
	return parseCatalog(valuesFile(name), text)
}

// The other two lists of a target, which the list of the value programs
// is beside: the forms of its census list, the forms of its catalog list,
// and the mnemonics of both.
type otherLists struct {
	census, catalog map[Form]bool
	mnemonics       map[string]bool
}

// has reports a form that one of the two lists holds.
func (o otherLists) has(form Form) bool { return o.census[form] || o.catalog[form] }

// forms are the forms of both lists.
func (o otherLists) forms() map[Form]bool {
	forms := map[Form]bool{}
	for form := range o.census {
		forms[form] = true
	}
	for form := range o.catalog {
		forms[form] = true
	}
	return forms
}

// readOthers reads the census list and the catalog list of a target.
func readOthers(name string) (otherLists, error) {
	others := otherLists{census: map[Form]bool{}, catalog: map[Form]bool{}, mnemonics: map[string]bool{}}
	census, err := readList(name)
	if err != nil {
		return others, err
	}
	for _, line := range census {
		others.census[line.Form], others.mnemonics[line.Form.Mnemonic] = true, true
	}
	catalog, err := readCatalog(name)
	if err != nil {
		return others, err
	}
	for _, line := range catalog {
		others.catalog[line.Form], others.mnemonics[line.Form.Mnemonic] = true, true
	}
	return others, nil
}

// newMnemonics are the mnemonics of some lines that a set does not hold,
// sorted.
func newMnemonics(lines []CatalogLine, known map[string]bool) []string {
	seen := map[string]bool{}
	var mnemonics []string
	for _, line := range lines {
		if mnemonic := line.Form.Mnemonic; !known[mnemonic] && !seen[mnemonic] {
			seen[mnemonic] = true
			mnemonics = append(mnemonics, mnemonic)
		}
	}
	sort.Strings(mnemonics)
	return mnemonics
}

// A valuesTake is what the census saw of the value programs for a target.
type valuesTake struct {
	*catalogTake
	// given are the programs that were lowered.
	given []regressions.ValueProgram
	// left are the operations no kernel body of which was read, each with
	// the lane's reason for leaving the kernel to the C backend.
	left map[string]string
}

// takeValues lowers every program of the value differential for a target,
// each as an executable is: the bodies its entry point reaches. It is the
// corpus's part of takeCensus for generated programs, with the same
// switches: the lane at its defaults and the verifier not asked.
//
// The differential's native lane builds the same programs, and its
// record says which operations the native backend lowers a body of
// (regressions/values/coverage.tsv). The lowering here is held to that
// record: a program that does not lower, an operation the lane is
// recorded to run and whose kernel is not read here, and an operation the
// lane is recorded to leave to the C backend and whose kernel is read
// here each fail the test.
func takeValues(t *testing.T, name string, validator *Validator) *valuesTake {
	tgt, err := target.Parse(name)
	if err != nil {
		t.Fatal(err)
	}
	defaultLane(t)
	t.Setenv("OAK_VERIFY_ONLY", "census: no function has this name")
	programs, err := regressions.ValuePrograms(valuesDir)
	if err != nil {
		t.Fatal(err)
	}
	if len(programs) == 0 {
		t.Fatalf("%s gives no program", valuesDir)
	}
	k := &valuesTake{catalogTake: newCatalogTake(validator), given: programs, left: map[string]string{}}
	// A kernel of the program being lowered counts under its operation,
	// which no other program holds.
	var kernels map[string]string
	k.kernelOf = func(function string) string { return kernels[function] }
	stop := asm.ObserveChecked(func(fn *asm.Function, admitted bool) {
		if !admitted {
			k.mu.Lock()
			k.refused++
			k.mu.Unlock()
			return
		}
		k.seeProgram(fn)
	})
	defer stop()
	dir := t.TempDir()
	started := time.Now()
	var slow []string
	for _, program := range programs {
		// The program stands in a file of its own, as the differential
		// gives it to `oak build`.
		path := filepath.Join(dir, filepath.FromSlash(program.Name), "main.oak")
		if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(program.Source), 0o644); err != nil {
			t.Fatal(err)
		}
		comp, err := pkgargs.Compilation(path)
		if err != nil {
			t.Fatal(err)
		}
		kernels = map[string]string{}
		for _, operation := range program.Operations {
			kernels[operation.Kernel] = operation.Name
		}
		k.from, k.program = program.Name, program.Name
		begun := time.Now()
		model, err := comp.WithTarget(tgt).WithNativeBodies().WithEntryReachable().Check().Get()
		if took := time.Since(begun); took > slowProgram {
			slow = append(slow, fmt.Sprintf("%s (%s)", program.Name, took.Round(time.Second)))
		}
		if err != nil {
			// A program of the differential is one the front end accepts
			// and the differential's native lane builds.
			t.Errorf("%s: the program %s of the value differential was not lowered: %s. The native lane of the differential builds its programs, so a program the lane refuses here is a finding (regressions/values/README.md, \"When the lanes disagree\")", name, program.Name, said(err))
			continue
		}
		for _, operation := range program.Operations {
			read := k.bodiesOf[operation.Name] != 0
			reason := model.NativeFallbacks[operation.Kernel]
			if !read {
				if reason == "" {
					reason = "the lane gives no reason"
				}
				k.left[operation.Name] = reason
				// The lane names the builtin function a kernel calls and
				// it does not lower: those kernels are one group of the
				// log, whatever the function.
				if callee, isCall := strings.CutPrefix(reason, "a call to "); isCall {
					k.left[operation.Name] = "a call to a builtin function the lane does not lower (" + callee + ")"
				}
			}
			switch {
			case operation.Native == "" && !read:
				t.Errorf("%s: %s: the lane lowers no body of %s, the kernel of %s (%s), and the native lane of the value differential is recorded as running the operation: %s has no entry for it. The two lower one program, so this is a finding (regressions/values/README.md, \"When the lanes disagree\")",
					name, program.Name, operation.Kernel, operation.Name, reason, regressions.ValueCoverageFile)
			case operation.Native == regressions.ValueNativeLeftToC && read:
				t.Errorf("%s: %s: the lane lowers a body of %s, the kernel of %s, and the native lane of the value differential is recorded as leaving the operation to the C backend (%s). When the lane has learned the operation, the differential records that first (regressions/values/README.md, \"When a line changes\") and the forms follow here; when it has not, the two lower one program in two ways, and that is a finding",
					name, program.Name, operation.Kernel, operation.Name, regressions.ValueCoverageFile)
			}
		}
	}
	t.Logf("%s: the value differential, %d programs, %d bodies and %d instructions in %s; the seam checker refused %d bodies, which are not counted",
		name, len(programs), k.bodies, k.instructions, time.Since(started).Round(time.Millisecond), k.refused)
	if len(slow) != 0 {
		t.Logf("%s: the programs that took more than %s: %s", name, slowProgram, strings.Join(slow, "; "))
	}
	for code, where := range k.unread {
		t.Errorf("%s: the lane emits the condition %s, which the validator does not read (asm.verifiableConditions): %s", name, code, where)
	}
	return k
}

// families says, family by family in the order of the programs, how many
// programs and operations the take holds, of how many operations a kernel
// body was read, and how many the lane leaves to the C backend.
func (k *valuesTake) families() (lines []string, operations, lowered int) {
	type count struct{ programs, operations, lowered int }
	counts := map[string]*count{}
	var order []string
	for _, program := range k.given {
		c := counts[program.Family]
		if c == nil {
			c = &count{}
			counts[program.Family] = c
			order = append(order, program.Family)
		}
		c.programs++
		for _, operation := range program.Operations {
			c.operations++
			operations++
			if k.bodiesOf[operation.Name] != 0 {
				c.lowered++
				lowered++
			}
		}
	}
	for _, family := range order {
		c := counts[family]
		lines = append(lines, fmt.Sprintf("%s: programs %d, operations %d, a body lowered %d, left to the C backend %d", family, c.programs, c.operations, c.lowered, c.operations-c.lowered))
	}
	return lines, operations, lowered
}

// TestValues lowers the programs of the value differential for each
// target and holds the instruction forms they emit that neither the
// target's census list nor its catalog list has to the target's list of
// the value programs: a form that is in none of the three, a form of the
// list that is no longer emitted or that one of the other two holds now,
// and a form the validator or the instruction model takes otherwise than
// the list says each fail it. So does a program or an operation that the
// lane lowers otherwise than the native lane of the differential is
// recorded to (takeValues). The lowering takes more than a minute for
// each target, so it runs on request, as the census does:
//
//	OAK_CENSUS=1 go test ./asm/census -run '^TestValues$' -count=1
//
// With OAK_CENSUS=update it writes the lists of the value programs
// instead, and no other list.
func TestValues(t *testing.T) {
	mode := os.Getenv(envCensus)
	switch mode {
	case "":
		t.Skipf("lowering the programs of the value differential for two targets takes minutes and runs on request: set %s=1 (README.md, \"The builtin operations\")", envCensus)
	case "1", "update":
	default:
		t.Fatalf("%s=%q: 1 holds the forms to the lists, and update writes the lists again", envCensus, mode)
	}
	validator, err := ReadValidator(validatorDir)
	if err != nil {
		t.Fatal(err)
	}
	for _, name := range Targets {
		t.Run(strings.ReplaceAll(name, "/", "-"), func(t *testing.T) {
			others, err := readOthers(name)
			if err != nil {
				t.Fatal(err)
			}
			k := takeValues(t, name, validator)
			all := k.lines()
			outsideCensus := 0
			for _, line := range all {
				if !others.census[line.Form] {
					outsideCensus++
				}
			}
			lines, lacks := k.outside(others.forms())
			only, lacking, both := 0, 0, 0
			for _, line := range lines {
				if line.Model == EmittedOnly {
					only++
				}
				if line.Entry == NoEntry {
					lacking++
				}
				if line.Model == EmittedOnly && line.Entry == NoEntry {
					both++
				}
			}
			byFamily, operations, lowered := k.families()
			t.Logf("%s: of %d operations in %d programs, the lane lowers a body of %d and leaves %d to the C backend, by family:\n  %s", name, operations, len(k.given), lowered, operations-lowered, strings.Join(byFamily, "\n  "))
			if len(k.left) != 0 {
				t.Logf("%s: why the lane leaves operations to the C backend, the commonest reasons first, each with one operation:\n  %s", name, strings.Join(reasons(k.left), "\n  "))
			}
			fresh := newMnemonics(lines, others.mnemonics)
			t.Logf("%s: the value programs emit %d forms; %d of them are not in %s, and %d are in neither it nor %s; of those, the validator has no model for %d, the instruction model has no entry for %d, and neither has one for %d; %d of their mnemonics are in neither list (%s)",
				name, len(all), outsideCensus, listFile(name), len(lines), catalogFile(name), only, lacking, both, len(fresh), strings.Join(fresh, " "))
			for _, line := range lines {
				held := "the kernel of " + names(k.kernels[line.Form])
				if len(k.kernels[line.Form]) == 0 {
					held = "no kernel: what drives the operations, in " + names(k.programs[line.Form])
				}
				why := ""
				if reason := lacks[line.Form]; reason != "" {
					why = "; " + reason
				}
				t.Logf("%s: %s (%s, %s; %s%s): %s", name, line.Form, line.Model, line.Entry, line.Sample, why, held)
			}
			text := formatValues(name, lines)
			if mode == "update" {
				if old, err := os.ReadFile(valuesFile(name)); err == nil && bytes.Equal(withoutVolatile(old), withoutVolatile(text)) {
					t.Logf("%s is up to date", valuesFile(name))
					return
				}
				if err := os.WriteFile(valuesFile(name), text, 0o644); err != nil {
					t.Fatal(err)
				}
				t.Logf("wrote %s", valuesFile(name))
				return
			}
			recorded, err := readValues(name)
			if err != nil {
				t.Fatal(err)
			}
			if difference := compareCatalogs(recorded, lines); difference != "" {
				t.Errorf("the forms the value programs emit for %s outside %s and %s are not those of %s:\n%s\nA form that is new is one more form the description of the instruction set owes an entry for, and one that left is in another list now or is no longer emitted (README.md, \"The builtin operations\"). If the change is meant, record it and say in the pull request which forms it adds and removes:\n  %s=update go test ./asm/census -run '^TestValues$' -count=1",
					name, listFile(name), catalogFile(name), valuesFile(name), difference, envCensus)
			}
		})
	}
}

// TestValuesFiles holds the lists of the value programs as they are
// committed, without lowering anything: each is well formed and sorted,
// holds no form of the target's census list or of its catalog list, says
// of every form what the validator's sources and the instruction model
// say today, and shows for it an instruction of the form.
func TestValuesFiles(t *testing.T) {
	validator, err := ReadValidator(validatorDir)
	if err != nil {
		t.Fatal(err)
	}
	for _, name := range Targets {
		others, err := readOthers(name)
		if err != nil {
			t.Fatal(err)
		}
		lines, err := readValues(name)
		if err != nil {
			t.Fatal(err)
		}
		text, err := os.ReadFile(valuesFile(name))
		if err != nil {
			t.Fatal(err)
		}
		if again := formatValues(name, lines); !bytes.Equal(again, text) {
			t.Errorf("%s is not as the census writes it: it is written by %s=update and never by hand", valuesFile(name), envCensus)
		}
		mnemonics := map[string]bool{}
		for mnemonic := range others.mnemonics {
			mnemonics[mnemonic] = true
		}
		for _, line := range lines {
			mnemonics[line.Form.Mnemonic] = true
			for file, forms := range map[string]map[Form]bool{listFile(name): others.census, catalogFile(name): others.catalog} {
				if forms[line.Form] {
					t.Errorf("%s: %s is a form of %s now: write the lists of the value programs again (%s=update go test ./asm/census -run '^TestValues$' -count=1)", valuesFile(name), line.Form, file, envCensus)
				}
			}
		}
		only, lacking := holdColumns(t, valuesFile(name), "TestValues", lines, validator)
		fresh := newMnemonics(lines, others.mnemonics)
		t.Logf("%s: %d forms that neither %s nor %s holds; the validator has no model for %d of them and the instruction model no entry for %d; %d of their mnemonics are in neither list (%s)",
			valuesFile(name), len(lines), listFile(name), catalogFile(name), only, lacking, len(fresh), strings.Join(fresh, " "))
		t.Logf("%s: the three lists together hold %d forms of %d mnemonics: %d of %s, %d of %s and %d of %s",
			name, len(others.census)+len(others.catalog)+len(lines), len(mnemonics), len(others.census), listFile(name), len(others.catalog), catalogFile(name), len(lines), valuesFile(name))
	}
}

// TestValuesLists holds the format of a list of the value programs: its
// lines are those of a catalog list under first lines of its own, which
// name the two lists it is beside and the command that writes it.
func TestValuesLists(t *testing.T) {
	lines := []CatalogLine{
		{Line: Line{Form: Form{Mnemonic: "frintm", Operands: "d, d"}, Stage: StageVector, Model: EmittedOnly, Count: 4}, Entry: NoEntry, Sample: "frintm d0, d0"},
		{Line: Line{Form: Form{Mnemonic: "fmin", Operands: "s, s, s"}, Stage: StageVector, Model: Modeled, Count: 2}, Entry: NoEntry, Sample: "fmin s0, s0, s1"},
	}
	text := formatValues("linux/arm64", lines)
	read, err := parseCatalog("list", text)
	if err != nil {
		t.Fatal(err)
	}
	if len(read) != 2 || read[0].Form.String() != "fmin s, s, s" || read[0].Model != Modeled || read[1].Form.String() != "frintm d, d" || read[1].Model != EmittedOnly || read[1].Entry != NoEntry || read[1].Sample != "frintm d0, d0" {
		t.Errorf("the list reads back as %+v", read)
	}
	if again := formatValues("linux/arm64", read); string(again) != string(text) {
		t.Errorf("the list is not written again as it was:\n%s", again)
	}
	if !strings.Contains(string(text), "frintm\td, d\tvector\temitted-only\t4\tno-entry\tfrintm d0, d0\n") {
		t.Errorf("a line is not a line of a catalog list:\n%s", text)
	}
	for _, want := range []string{"linux/arm64", "linux-arm64.txt nor catalog-linux-arm64.txt", "regressions/values", "-run '^TestValues$'"} {
		if !strings.Contains(string(text), want) {
			t.Errorf("the first lines of the list do not say %q:\n%s", want, text)
		}
	}
	// Under the first lines of a catalog list the same lines are a
	// catalog list: the two differ in nothing else.
	if catalog := formatCatalog("linux/arm64", lines); string(withoutComments(catalog)) != string(withoutComments(text)) {
		t.Errorf("the lines of a list of the value programs are not those of a catalog list:\n%s", text)
	}
	if valuesFile("linux/arm64") != "values-linux-arm64.txt" {
		t.Errorf("the list of linux/arm64 is %s", valuesFile("linux/arm64"))
	}
	// A sample is an instruction of its form.
	for _, line := range lines {
		if _, err := sampleOf(line); err != nil {
			t.Error(err)
		}
	}
}

// withoutComments is a list's text without its first lines.
func withoutComments(text []byte) []byte {
	var out bytes.Buffer
	for _, row := range bytes.Split(text, []byte("\n")) {
		if !bytes.HasPrefix(row, []byte("#")) {
			out.Write(row)
			out.WriteByte('\n')
		}
	}
	return out.Bytes()
}
