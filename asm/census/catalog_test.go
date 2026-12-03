package census

import (
	"bytes"
	"fmt"
	"os"
	"sort"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/internal/pkgargs"
	arm64model "github.com/SCKelemen/oak/isa/arm64"
	"github.com/SCKelemen/oak/regressions"
	"github.com/SCKelemen/oak/target"
)

// The third part of the census (README.md, "The catalogs"). The library
// and the corpus reach the members of the `simd` and `arm64` catalogs that
// they happen to call, so the two lists are as wide as that. The catalog
// sweep (regressions/catalog/README.md) holds one generated program for
// every member of both catalogs; this file lowers those programs as the
// census lowers the corpus and holds the forms they emit that the two
// lists do not have to a list of their own for each target.

// catalogDir is the catalog sweep, from this directory.
const catalogDir = "../../regressions/catalog"

// kernelPrefix starts the name of a function of a catalog program that
// calls the member the program is for (regressions/catalog/README.md, "A
// program"). Every other body of a program is what drives the member.
const kernelPrefix = regressions.CatalogKernelPrefix

// The two things a catalog list says of the instruction model
// (isa/arm64) for a form.
const (
	// HasEntry: the model names the mnemonic with a meaning of its own, and
	// decodes and encodes again every instruction of the form the census
	// saw.
	HasEntry = "entry"
	// NoEntry: the model does not.
	NoEntry = "no-entry"
)

// A CatalogLine is one form of a catalog list: a line of a census list,
// and after it what the instruction model says of the form and one
// instruction of the form that the census saw.
type CatalogLine struct {
	Line
	// Entry is HasEntry or NoEntry.
	Entry string
	// Sample is an instruction of the form, as `.oakasm` spells it: one
	// the instruction model does not take when it takes not all of them,
	// and of those the one that sorts first.
	Sample string
}

// catalogHeader is the first lines of a catalog list.
const catalogHeader = `# The instruction forms the native lane emits for %s when it lowers the
# programs of the catalog sweep (regressions/catalog), one for each member
# of the simd and arm64 catalogs, and that %s does not hold
# (asm/census/README.md, "The catalogs"). Written by
#   OAK_CENSUS=update go test ./asm/census -run '^TestCatalog$' -count=1
# and never by hand. The fifth column counts the instructions seen and the
# last is one of them; neither is compared.
#
# mnemonic	operands	taken by	validator	instructions	instruction model	an instruction
`

// catalogFile is the file of a target's catalog list.
func catalogFile(name string) string { return "catalog-" + listFile(name) }

// formatCatalog is the text of a target's catalog list: the lines sorted
// by form, each a line of a census list and two fields more.
func formatCatalog(target string, lines []CatalogLine) []byte {
	return formatUnder(fmt.Sprintf(catalogHeader, target, listFile(target)), lines)
}

// formatUnder is the text of a list of such lines under its first lines:
// a catalog list, or the list of the value programs (values_test.go).
func formatUnder(header string, lines []CatalogLine) []byte {
	sorted := append([]CatalogLine(nil), lines...)
	sort.Slice(sorted, func(i, j int) bool { return sorted[i].Form.Less(sorted[j].Form) })
	var text bytes.Buffer
	text.WriteString(header)
	for _, line := range sorted {
		operands := line.Form.Operands
		if operands == "" {
			operands = "-"
		}
		fmt.Fprintf(&text, "%s\t%s\t%s\t%s\t%d\t%s\t%s\n", line.Form.Mnemonic, operands, line.Stage, line.Model, line.Count, line.Entry, line.Sample)
	}
	return text.Bytes()
}

// parseCatalog reads a catalog list: the first five fields of a line are a
// line of a census list (Parse), and the two after them the instruction
// model's word and an instruction.
func parseCatalog(name string, text []byte) ([]CatalogLine, error) {
	var lines []CatalogLine
	var census bytes.Buffer
	for number, row := range strings.Split(string(text), "\n") {
		if row == "" || strings.HasPrefix(row, "#") {
			census.WriteString(row + "\n")
			continue
		}
		fields := strings.Split(row, "\t")
		if len(fields) != 7 {
			return nil, fmt.Errorf("%s:%d: want mnemonic, operands, stage, validator, instructions, instruction model and an instruction, separated by tabs", name, number+1)
		}
		if fields[5] != HasEntry && fields[5] != NoEntry {
			return nil, fmt.Errorf("%s:%d: the instruction model column is %q, want %s or %s", name, number+1, fields[5], HasEntry, NoEntry)
		}
		if fields[6] == "" {
			return nil, fmt.Errorf("%s:%d: no instruction of the form", name, number+1)
		}
		lines = append(lines, CatalogLine{Entry: fields[5], Sample: fields[6]})
		census.WriteString(strings.Join(fields[:5], "\t") + "\n")
	}
	parsed, err := Parse(name, census.Bytes())
	if err != nil {
		return nil, err
	}
	for i := range lines {
		lines[i].Line = parsed[i]
	}
	return lines, nil
}

// readCatalog reads a target's catalog list.
func readCatalog(name string) ([]CatalogLine, error) {
	text, err := os.ReadFile(catalogFile(name))
	if err != nil {
		return nil, err
	}
	return parseCatalog(catalogFile(name), text)
}

// The instruction model's exported interface (isa/arm64/model.go): the
// mnemonics it models, each with the Oak function that is its meaning; the
// model's declarations; a decoder of a machine word and the encoder of
// what it decoded. The model has no question "is this form yours", so the
// census asks the three it has of the instructions of a form.
var (
	instructionModel     sync.Once
	instructionMnemonics map[string]arm64model.ModeledMnemonicEntry
	instructionSpec      *arm64model.Spec
	instructionModelErr  error
)

// modelLacks says why the instruction model has no entry for the
// instruction, and "" when it has one: the model names its mnemonic with a
// function of the model, and decodes the instruction's encoding to a class
// that encodes to the same word. An instruction the assembler does not
// encode alone (one that needs a symbol's address) is asked by its
// mnemonic only.
func modelLacks(instruction asm.Instruction) string {
	instructionModel.Do(func() {
		instructionSpec, instructionModelErr = arm64model.Model()
		instructionMnemonics = arm64model.ModeledMnemonics()
	})
	if instructionModelErr != nil {
		return "the instruction model does not load: " + instructionModelErr.Error()
	}
	mnemonic := instruction.Mnemonic
	if mnemonic == conditionalBranch {
		mnemonic = conditionalBranchForm
	}
	entry, named := instructionMnemonics[mnemonic]
	if !named {
		return "the model names no mnemonic " + mnemonic
	}
	if _, declared := instructionSpec.Funcs[entry.OakSemantics]; !declared {
		return "the model names " + mnemonic + " with the meaning " + entry.OakSemantics + ", which it does not declare"
	}
	// Every symbol the instruction names is a label sixteen bytes on, so
	// that a branch encodes without a relocation.
	labels := map[string]int64{}
	for _, operand := range instruction.Operands {
		if symbol, isSymbol := operand.(asm.Symbol); isSymbol {
			labels[symbol.Name] = 16
		}
	}
	word, relocation, err := asm.EncodeInstruction(instruction, 0, labels)
	if err != nil || relocation != nil {
		return ""
	}
	decoded, known := arm64model.DecodeWord(word)
	if !known {
		return fmt.Sprintf("the model does not decode %#08x", word)
	}
	if again, encodes := arm64model.EncodeInsn(decoded); !encodes || again != word {
		return fmt.Sprintf("the model decodes %#08x as %s and does not encode it again", word, decoded.Class)
	}
	return ""
}

// A catalogTake is what the census saw of the catalog programs for a
// target: the take, and for each form the instructions of it, the
// programs it was seen in and whether a kernel holds it.
type catalogTake struct {
	*take
	// own guards the fields below; the take has a lock of its own.
	own sync.Mutex
	// instances are the distinct instructions of each form, as text.
	instances map[Form]map[string]asm.Instruction
	// programs are the programs each form was seen in, and kernels the
	// programs in whose kernel it was seen: the function that calls the
	// member.
	programs, kernels map[Form]map[string]bool
	// program names the program being lowered.
	program string
	// bodiesOf counts the kernel bodies seen of each program: a program
	// with none is one whose member the lane leaves to the C backend.
	bodiesOf map[string]int
	// kernelOf names what a body of the program being lowered counts
	// under in kernels and bodiesOf when it is a kernel, and is "" for any
	// other body. A catalog program is one member, and its kernels count
	// under the program; a value program holds many operations, and a
	// kernel counts under its operation (values_test.go).
	kernelOf func(function string) string
}

func newCatalogTake(validator *Validator) *catalogTake {
	k := &catalogTake{
		take:      newTake(validator),
		instances: map[Form]map[string]asm.Instruction{},
		programs:  map[Form]map[string]bool{},
		kernels:   map[Form]map[string]bool{},
		bodiesOf:  map[string]int{},
	}
	k.kernelOf = func(function string) string {
		if isKernel(function) {
			return k.program
		}
		return ""
	}
	return k
}

// isKernel reports a body that calls the member of its program: a function
// named op, or op and a suffix, with the suffix the lane gives the entry
// of a function whose signature carries a vector.
func isKernel(function string) bool {
	return strings.HasPrefix(function, kernelPrefix)
}

// seeProgram records the forms of one body of the program being lowered.
func (k *catalogTake) seeProgram(fn *asm.Function) {
	k.see(fn)
	labels := map[string]bool{}
	for _, item := range fn.Items {
		if label, isLabel := item.(asm.Label); isLabel {
			labels[label.Name] = true
		}
	}
	k.own.Lock()
	defer k.own.Unlock()
	kernel := k.kernelOf(fn.Name)
	if kernel != "" {
		k.bodiesOf[kernel]++
	}
	for _, item := range fn.Items {
		instruction, isInstruction := item.(asm.Instruction)
		if !isInstruction {
			continue
		}
		form := FormOf(instruction, labels)
		if k.instances[form] == nil {
			k.instances[form] = map[string]asm.Instruction{}
			k.programs[form] = map[string]bool{}
			k.kernels[form] = map[string]bool{}
		}
		k.instances[form][instruction.String()] = instruction
		k.programs[form][k.program] = true
		if kernel != "" {
			k.kernels[form][kernel] = true
		}
	}
}

// entry says what the instruction model has for a form: HasEntry when it
// has every instruction of the form the census saw, and NoEntry otherwise.
// sample is the instruction a list shows for the form and why the first
// reason the model lacks one.
func (k *catalogTake) entry(form Form) (entry, sample, why string) {
	texts := make([]string, 0, len(k.instances[form]))
	for text := range k.instances[form] {
		texts = append(texts, text)
	}
	sort.Strings(texts)
	for _, text := range texts {
		if reason := modelLacks(k.instances[form][text]); reason != "" {
			return NoEntry, text, reason
		}
	}
	return HasEntry, texts[0], ""
}

// takeCatalog lowers every program of the catalog sweep for a target, each
// as an executable is: the bodies its entry point reaches. It is the
// corpus's part of takeCensus for another directory, with the same
// switches: the lane at its defaults and the verifier not asked.
func takeCatalog(t *testing.T, name string, validator *Validator) *catalogTake {
	tgt, err := target.Parse(name)
	if err != nil {
		t.Fatal(err)
	}
	defaultLane(t)
	t.Setenv("OAK_VERIFY_ONLY", "census: no function has this name")
	programs, err := regressions.CatalogPrograms(catalogDir)
	if err != nil {
		t.Fatal(err)
	}
	if len(programs) == 0 {
		t.Fatalf("%s holds no program", catalogDir)
	}
	k := newCatalogTake(validator)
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
	// The sweep's ledger lists the members whose program the native build
	// is known to refuse (regressions/catalog/README.md, "The ledger"):
	// the lowering of such a program fails here too, after the bodies the
	// seam checker admitted were read.
	ledger, err := regressions.LoadCatalogLedger(catalogDir)
	if err != nil {
		t.Fatal(err)
	}
	known := map[string]regressions.CatalogKnown{}
	for _, line := range ledger {
		if line.Lane == regressions.CatalogLaneNative {
			known[line.Member] = line
		}
	}
	started := time.Now()
	var refused, none []string
	for _, program := range programs {
		comp, err := pkgargs.Compilation(program.Path)
		if err != nil {
			t.Fatal(err)
		}
		k.from, k.program = program.Name, program.Name
		k.own.Lock()
		k.bodiesOf[program.Name] += 0
		k.own.Unlock()
		member := program.Key()
		line, listed := known[member]
		_, err = comp.WithTarget(tgt).WithNativeBodies().WithEntryReachable().Check().Get()
		switch {
		case err != nil && listed:
			refused = append(refused, program.Name)
		case err != nil:
			// A program of the sweep is one the front end accepts and
			// both compiled lanes build.
			t.Errorf("%s: a program of the catalog sweep was not lowered, and the sweep's ledger does not list the native lane of %s: %s. A program the lane refuses is a finding (regressions/catalog/README.md, \"When a lane differs\")", name, member, said(err))
		case listed:
			t.Errorf("%s: the program of %s lowers now, and the sweep's ledger lists its native lane as differing (%s): when the change is the repair, take the line out of the ledger (regressions/catalog/README.md, \"The ledger\")", name, member, line.Says)
		}
		if err == nil && k.bodiesOf[program.Name] == 0 {
			none = append(none, program.Name)
		}
	}
	t.Logf("%s: the catalog sweep, %d programs, %d bodies and %d instructions in %s; the seam checker refused %d bodies, which are not counted",
		name, len(programs), k.bodies, k.instructions, time.Since(started).Round(time.Millisecond), k.refused)
	if len(refused) != 0 {
		t.Logf("%s: %d programs whose lowering the lane refuses, as the sweep's ledger says; the bodies admitted before the refusal were read: %s", name, len(refused), strings.Join(refused, " "))
	}
	if len(none) != 0 {
		t.Logf("%s: %d programs that lower and none of whose kernels the lane lowers (it leaves the member to the C backend, and the member has no forms here): %s", name, len(none), strings.Join(none, " "))
	}
	for code, where := range k.unread {
		t.Errorf("%s: the lane emits the condition %s, which the validator does not read (asm.verifiableConditions): %s", name, code, where)
	}
	return k
}

// outside are the forms of the take that the target's census list does not
// hold, as a catalog list holds them.
func (k *catalogTake) outside(listed map[Form]bool) (lines []CatalogLine, reasons map[Form]string) {
	reasons = map[Form]string{}
	for _, line := range k.lines() {
		if listed[line.Form] {
			continue
		}
		entry, sample, why := k.entry(line.Form)
		lines = append(lines, CatalogLine{Line: line, Entry: entry, Sample: sample})
		if why != "" {
			reasons[line.Form] = why
		}
	}
	return lines, reasons
}

// names lists the keys of a set, sorted, and at most shown of them.
func names(set map[string]bool) string {
	sorted := make([]string, 0, len(set))
	for name := range set {
		sorted = append(sorted, name)
	}
	sort.Strings(sorted)
	if len(sorted) > shown {
		return strings.Join(sorted[:shown], " ") + fmt.Sprintf(" and %d more", len(sorted)-shown)
	}
	return strings.Join(sorted, " ")
}

// compareCatalogs says how the forms the catalog programs emit outside the
// census list differ from the catalog list: the forms added and removed,
// and the forms the validator or the instruction model takes otherwise.
// The counts and the instructions shown are not looked at.
func compareCatalogs(recorded, emitted []CatalogLine) string {
	plain := func(lines []CatalogLine) []Line {
		out := make([]Line, len(lines))
		for i, line := range lines {
			out[i] = line.Line
		}
		return out
	}
	difference := compareLists(plain(recorded), plain(emitted))
	was := map[Form]string{}
	for _, line := range recorded {
		was[line.Form] = line.Entry
	}
	var changed []string
	for _, line := range emitted {
		if old, listed := was[line.Form]; listed && old != line.Entry {
			changed = append(changed, fmt.Sprintf("    %s: %s (%s); the list says %s", line.Form, line.Entry, line.Sample, old))
		}
	}
	if len(changed) != 0 {
		if difference != "" {
			difference += "\n"
		}
		difference += fmt.Sprintf("  the instruction model has otherwise than the list says (%d):\n%s", len(changed), strings.Join(changed, "\n"))
	}
	return difference
}

// TestCatalog lowers the programs of the catalog sweep for each target
// and holds the instruction forms they emit that the target's census list
// does not have to the target's catalog list: a form that is in neither
// list, a form of the catalog list that is no longer emitted or that the
// census list holds now, and a form the validator or the instruction model
// takes otherwise than the catalog list says each fail it.
//
// With OAK_CENSUS=update it writes the catalog lists instead; it never
// writes the two lists of the census. It needs no switch: the programs
// are small, and the verifier is not asked.
func TestCatalog(t *testing.T) {
	mode := os.Getenv(envCensus)
	switch mode {
	case "", "1", "update":
	default:
		t.Fatalf("%s=%q: 1 holds the forms to the lists, and update writes the lists again", envCensus, mode)
	}
	validator, err := ReadValidator(validatorDir)
	if err != nil {
		t.Fatal(err)
	}
	for _, name := range Targets {
		t.Run(strings.ReplaceAll(name, "/", "-"), func(t *testing.T) {
			census, err := readList(name)
			if err != nil {
				t.Fatal(err)
			}
			listed := map[Form]bool{}
			for _, line := range census {
				listed[line.Form] = true
			}
			k := takeCatalog(t, name, validator)
			all := k.lines()
			lines, reasons := k.outside(listed)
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
			t.Logf("%s: the catalog programs emit %d forms; %d of them are not in %s; of those, the validator has no model for %d, the instruction model has no entry for %d, and neither has one for %d",
				name, len(all), len(lines), listFile(name), only, lacking, both)
			// What the census lists say of a member: its kernels emit
			// only forms the list holds, or a form outside it, or the
			// lane lowers none of them.
			outside := map[string]bool{}
			for _, line := range lines {
				for program := range k.kernels[line.Form] {
					outside[program] = true
				}
			}
			within, beyond, none := 0, 0, 0
			for program, bodies := range k.bodiesOf {
				switch {
				case bodies == 0:
					none++
				case outside[program]:
					beyond++
				default:
					within++
				}
			}
			t.Logf("%s: of %d programs, the kernels of %d emit only forms of %s, the kernels of %d emit a form outside it, and no kernel of %d is read: the lane leaves it to the C backend, or the seam checker refuses it", name, len(k.bodiesOf), within, listFile(name), beyond, none)
			for _, line := range lines {
				held := "the kernel of " + names(k.kernels[line.Form])
				if len(k.kernels[line.Form]) == 0 {
					held = "no kernel: what drives the member, in " + names(k.programs[line.Form])
				}
				why := ""
				if reason := reasons[line.Form]; reason != "" {
					why = "; " + reason
				}
				t.Logf("%s: %s (%s, %s; %s%s): %s", name, line.Form, line.Model, line.Entry, line.Sample, why, held)
			}
			text := formatCatalog(name, lines)
			if mode == "update" {
				if old, err := os.ReadFile(catalogFile(name)); err == nil && bytes.Equal(withoutVolatile(old), withoutVolatile(text)) {
					t.Logf("%s is up to date", catalogFile(name))
					return
				}
				if err := os.WriteFile(catalogFile(name), text, 0o644); err != nil {
					t.Fatal(err)
				}
				t.Logf("wrote %s", catalogFile(name))
				return
			}
			recorded, err := readCatalog(name)
			if err != nil {
				t.Fatal(err)
			}
			if difference := compareCatalogs(recorded, lines); difference != "" {
				t.Errorf("the forms the catalog programs emit for %s outside %s are not those of %s:\n%s\nA form that is new is one more form the description of the instruction set owes an entry for, and one that left is in the census list now or is no longer emitted (README.md, \"The catalogs\"). If the change is meant, record it and say in the pull request which forms it adds and removes:\n  %s=update go test ./asm/census -run '^TestCatalog$' -count=1",
					name, listFile(name), catalogFile(name), difference, envCensus)
			}
		})
	}
}

// withoutVolatile is a catalog list's text without its count and its
// instruction: neither is what a list records.
func withoutVolatile(text []byte) []byte {
	var out bytes.Buffer
	for _, row := range bytes.Split(text, []byte("\n")) {
		if fields := bytes.Split(row, []byte("\t")); len(fields) == 7 && !bytes.HasPrefix(row, []byte("#")) {
			row = bytes.Join([][]byte{fields[0], fields[1], fields[2], fields[3], fields[5]}, []byte("\t"))
		}
		out.Write(row)
		out.WriteByte('\n')
	}
	return out.Bytes()
}

// TestCatalogFiles holds the catalog lists as they are committed, without
// lowering anything: each is well formed and sorted, holds no form of the
// target's census list, says of every form what the validator's sources
// and the instruction model say today, and shows for it an instruction of
// the form.
func TestCatalogFiles(t *testing.T) {
	validator, err := ReadValidator(validatorDir)
	if err != nil {
		t.Fatal(err)
	}
	for _, name := range Targets {
		census, err := readList(name)
		if err != nil {
			t.Fatal(err)
		}
		listed := map[Form]bool{}
		for _, line := range census {
			listed[line.Form] = true
		}
		lines, err := readCatalog(name)
		if err != nil {
			t.Fatal(err)
		}
		text, err := os.ReadFile(catalogFile(name))
		if err != nil {
			t.Fatal(err)
		}
		if again := formatCatalog(name, lines); !bytes.Equal(again, text) {
			t.Errorf("%s is not as the census writes it: it is written by %s=update and never by hand", catalogFile(name), envCensus)
		}
		for _, line := range lines {
			if listed[line.Form] {
				t.Errorf("%s: %s is a form of %s now: write the catalog lists again (%s=update go test ./asm/census -run '^TestCatalog$' -count=1)", catalogFile(name), line.Form, listFile(name), envCensus)
			}
		}
		only, lacking := holdColumns(t, catalogFile(name), "TestCatalog", lines, validator)
		t.Logf("%s: %d forms that %s does not hold; the validator has no model for %d of them and the instruction model no entry for %d", catalogFile(name), len(lines), listFile(name), only, lacking)
	}
}

// holdColumns holds the lines of a list of programs' forms, as the file
// has them, to the validator's sources and to the instruction model: the
// stage is one, the validator's column says what that stage says of the
// mnemonic today, the instruction a line shows is of the line's form, and
// the instruction model's column says what the model says of it. file is
// the list and test the test that writes it again. It returns how many
// of the lines the validator has no model for, and how many the
// instruction model has no entry for.
func holdColumns(t *testing.T, file, test string, lines []CatalogLine, validator *Validator) (only, lacking int) {
	again := fmt.Sprintf("write the list again (%s=update go test ./asm/census -run '^%s$' -count=1)", envCensus, test)
	for _, line := range lines {
		if line.Model == EmittedOnly {
			only++
		}
		if line.Entry == NoEntry {
			lacking++
		}
		if !validator.Has(line.Stage) {
			t.Errorf("%s: %s is taken by the stage %q, which is not one (%s)", file, line.Form, line.Stage, strings.Join(Stages, ", "))
			continue
		}
		if model := validator.ModelAt(line.Stage, line.Form.Mnemonic); model != line.Model {
			t.Errorf("%s: %s is listed as %s, and the validator's %s stage says %s now: %s and say in the pull request which case changed",
				file, line.Form, line.Model, line.Stage, model, again)
		}
		instruction, err := sampleOf(line)
		if err != nil {
			t.Errorf("%s: %v", file, err)
			continue
		}
		entry := HasEntry
		if modelLacks(instruction) != "" {
			entry = NoEntry
		}
		if entry != line.Entry {
			t.Errorf("%s: %s is listed as %s, and the instruction model (isa/arm64) says %s of %s now: %s and say in the pull request which entry changed",
				file, line.Form, line.Entry, entry, line.Sample, again)
		}
	}
	return only, lacking
}

// sampleOf reads the instruction a catalog line shows and holds that it is
// of the line's form. A symbol of the instruction is read as a label of
// the body and as a symbol of the program: the form says which.
func sampleOf(line CatalogLine) (asm.Instruction, error) {
	instruction, err := asm.ParseInstructionLine(asm.ArchArm64, line.Sample, 1)
	if err != nil {
		return asm.Instruction{}, fmt.Errorf("%s: the instruction %q does not parse: %v", line.Form, line.Sample, err)
	}
	labels := map[string]bool{}
	for _, operand := range instruction.Operands {
		if symbol, isSymbol := operand.(asm.Symbol); isSymbol {
			labels[symbol.Name] = true
		}
	}
	if FormOf(instruction, labels) != line.Form && FormOf(instruction, nil) != line.Form {
		return asm.Instruction{}, fmt.Errorf("%s: the instruction %q is of the form %s", line.Form, line.Sample, FormOf(instruction, nil))
	}
	return instruction, nil
}

// TestCatalogLists holds the format of a catalog list: it reads back as
// it was written, and a line that is not one is refused.
func TestCatalogLists(t *testing.T) {
	lines := []CatalogLine{
		{Line: Line{Form: Form{Mnemonic: "isb"}, Stage: StageSystem, Model: Modeled, Count: 2}, Entry: NoEntry, Sample: "isb"},
		{Line: Line{Form: Form{Mnemonic: "add", Operands: "v.4s, v.4s, v.4s"}, Stage: StageVector, Model: Modeled, Count: 9}, Entry: HasEntry, Sample: "add v16.4s, v0.4s, v1.4s"},
	}
	text := formatCatalog("linux/arm64", lines)
	read, err := parseCatalog("list", text)
	if err != nil {
		t.Fatal(err)
	}
	if len(read) != 2 || read[0].Form.String() != "add v.4s, v.4s, v.4s" || read[0].Entry != HasEntry || read[1].Form.String() != "isb" || read[1].Entry != NoEntry || read[1].Sample != "isb" || read[0].Count != 9 {
		t.Errorf("the list reads back as %+v", read)
	}
	if again := formatCatalog("linux/arm64", read); string(again) != string(text) {
		t.Errorf("the list is not written again as it was:\n%s", again)
	}
	if !strings.Contains(string(text), "isb\t-\tsystem\tmodeled\t2\tno-entry\tisb\n") {
		t.Errorf("a line is not the census's line and two fields more:\n%s", text)
	}
	for _, bad := range []string{
		"isb\t-\tsystem\tmodeled\t2\n",                                                           // a line of a census list
		"isb\t-\tsystem\tmodeled\t2\tsometimes\tisb\n",                                           // not a word of the instruction model
		"isb\t-\tsystem\tmodeled\t2\tno-entry\t\n",                                               // no instruction
		"isb\t-\tsystem\tmodeled\tmany\tno-entry\tisb\n",                                         // not a count
		"isb\t-\tsystem\tsometimes\t2\tno-entry\tisb\n",                                          // not a model
		"isb\t-\tsystem\tmodeled\t2\tno-entry\tisb\tx\n",                                         // eight fields
		"wfi\t-\tsystem\tmodeled\t1\tno-entry\twfi\nisb\t-\tsystem\tmodeled\t1\tno-entry\tisb\n", // not sorted
	} {
		if _, err := parseCatalog("list", []byte(bad)); err == nil {
			t.Errorf("this list is accepted:\n%s", bad)
		}
	}
	// What only the counts and the instructions tell apart is one list.
	more := append([]CatalogLine(nil), lines...)
	more[0].Count, more[1].Sample = 99, "add v17.4s, v2.4s, v3.4s"
	if string(withoutVolatile(formatCatalog("linux/arm64", more))) != string(withoutVolatile(text)) {
		t.Error("two lists that differ in their counts and their instructions are told apart")
	}
	if difference := compareCatalogs(lines, more); difference != "" {
		t.Errorf("two lists that differ in their counts and their instructions differ: %s", difference)
	}
	more[0].Entry = HasEntry
	if difference := compareCatalogs(lines, more); !strings.Contains(difference, "the instruction model has otherwise than the list says (1)") || !strings.Contains(difference, "isb: entry") {
		t.Errorf("a form the instruction model gained is reported as:\n%s", difference)
	}
	// The sample of a line is an instruction of its form.
	if _, err := sampleOf(lines[1]); err != nil {
		t.Error(err)
	}
	if _, err := sampleOf(CatalogLine{Line: lines[1].Line, Sample: "add v16.2d, v0.2d, v1.2d"}); err == nil {
		t.Error("an instruction of another form is taken as a line's instruction")
	}
}
