package regressions

import (
	"fmt"
	"slices"
	"strings"
)

// The programs of the catalog sweep (catalog/README.md, "A program"). One
// program is one member of a catalog: the member stands alone in a
// function of the program, its kernel, which the native backend lowers by
// itself; the function `value` calls the kernel on rows of boundary
// operands and folds every result into one 64-bit number; a theorem
// states that number, another denies it, and `main` gives the exit status
// 42 when `value` yields it. So one file is what every lane is given: the
// two compiled lanes run `main`, the interpreter evaluates `value`, and the
// provers decide the two theorems.
//
// The number is computed here, from the models of catalog_models.go, in
// the order the program folds. Nothing of the compiler is asked.

// The kinds of member, by which the suite counts them.
const (
	KindFixedInteger       = "simd-fixed-integer"
	KindFixedFloat         = "simd-fixed-float"
	KindScalable           = "simd-scalable"
	KindMaskScalar         = "simd-mask-scalar"
	KindInstruction        = "arm64-instruction-function"
	KindVectorInstruction  = "arm64-vector-instruction-function"
	KindBarrier            = "arm64-barrier"
	KindEventControl       = "arm64-event-control"
	KindControlTransfer    = "arm64-control-transfer"
	KindSysRegRead         = "arm64-system-register-read"
	KindSysRegWrite        = "arm64-system-register-write"
	KindTranslationControl = "arm64-translation-maintenance"
	KindMmioConstruct      = "arm64-mmio-construct"
	KindMmioRead           = "arm64-mmio-read"
	KindMmioWrite          = "arm64-mmio-write"
)

// CatalogKinds lists the kinds in the order the suite reports them.
var CatalogKinds = []string{
	KindFixedInteger, KindFixedFloat, KindScalable, KindMaskScalar,
	KindInstruction, KindVectorInstruction, KindBarrier, KindEventControl, KindControlTransfer,
	KindSysRegRead, KindSysRegWrite, KindTranslationControl, KindMmioConstruct, KindMmioRead, KindMmioWrite,
}

// catalogMachineValue is the value of a program whose member is a machine
// operation: the operation has no value of its own, so the program's does
// not depend on what the machine holds.
const catalogMachineValue = 42

// catalogExit is the exit status of a program whose `value` yields the
// number its theorem states.
const catalogExit = 42

// CatalogKernelPrefix starts the name of every kernel: a function of a
// program that calls the program's member. The census reads it to tell a
// form the member emits from a form of what drives it.
const CatalogKernelPrefix = "op"

// A CatalogPlan is what the suite does with one member: its program, the
// value the program gives, and whether the program is run.
type CatalogPlan struct {
	Member CatalogMember
	// Kind is one of CatalogKinds, and Section where the specification
	// gives the member.
	Kind, Section string
	// Machine marks a member that is a machine operation: it has no
	// meaning outside an AArch64 processor, so the interpreter refuses it
	// and a prover settles nothing about it
	// (docs/spec/95-aarch64-barriers.md section 6 and the chapters after
	// it).
	Machine bool
	// NotRun is why the built program is not run, and "" when it is: an
	// instruction a user process cannot execute, or cannot execute
	// without the kernel's leave.
	NotRun string
	// Source is the program, and Value what its `value` yields.
	Source string
	Value  uint64
	// Kernels names the program's kernels, and Rows counts the calls
	// `value` makes of them.
	Kernels []string
	Rows    int
	// Other is "" for the program of a member. A member can have a second
	// program, which gives it an operand in a way the first does not; Other
	// names the way.
	Other string
}

// Name is the program's name under the programs directory.
func (p CatalogPlan) Name() string {
	return strings.Replace(p.Key(), ".", "/", 1)
}

// Key is the program as the suite's tables name it (CatalogProgram.Key).
func (p CatalogPlan) Key() string { return catalogKey(p.Member.Library, p.Member.Name, p.Other) }

// catalogSweepHeader is the first lines of the table of the sweep.
const catalogSweepHeader = `# What the catalog sweep does with each member of the simd and arm64
# catalogs (regressions/catalog/README.md): its kind, where the
# specification gives it, how many kernels its program has and how many
# calls of them the program makes, whether the built program is run, and
# the value the program gives or why it is not run. A member's second
# program is named after the member and, after a dash, what it does
# otherwise. Written by
#   OAK_REGRESSIONS_CATALOG=update go test ./regressions -run '^TestCatalogFiles$' -count=1
# and never by hand.
#
# member	kind	specification	kernels	calls	run	value or reason
`

// FormatCatalogSweep is the text of the table of the sweep.
func FormatCatalogSweep(plans []CatalogPlan) []byte {
	var text strings.Builder
	text.WriteString(catalogSweepHeader)
	for _, plan := range plans {
		run, last := "run", fmt.Sprintf("0x%016x", plan.Value)
		if plan.NotRun != "" {
			run, last = "not-run", plan.NotRun
		}
		fmt.Fprintf(&text, "%s\t%s\t%s\t%d\t%d\t%s\t%s\n", plan.Key(), plan.Kind, plan.Section, len(plan.Kernels), plan.Rows, run, last)
	}
	return []byte(text.String())
}

// PlanCatalog makes the plan of every member of the table, in the table's
// order, each followed by the plans of its second programs. A member the
// suite has no program for is an error: the suite covers the catalogs, and
// one that grows is to grow the suite.
func PlanCatalog(members []CatalogMember) ([]CatalogPlan, error) {
	plans := make([]CatalogPlan, 0, len(members))
	for _, member := range members {
		plan, err := planMember(member)
		if err != nil {
			return nil, fmt.Errorf("%s: %s: %w", member.Qualified(), member.Signature(), err)
		}
		plans = append(plans, plan)
		others, err := planOthers(member)
		if err != nil {
			return nil, fmt.Errorf("%s: %s: %w", member.Qualified(), member.Signature(), err)
		}
		plans = append(plans, others...)
	}
	return plans, nil
}

// planOthers makes the second programs of a member: the programs that
// give the member an operand in a way its first program does not. Today
// they are the loads of the fixed vectors through a part of a view
// (planLoadPart).
func planOthers(member CatalogMember) ([]CatalogPlan, error) {
	if member.Library != LibrarySimd {
		return nil, nil
	}
	operation, shape, isVector := shapeOf(member.Name)
	if !isVector || shape.Scalable || operation != "load" {
		return nil, nil
	}
	plan, err := planLoadPart(member, shape)
	if err != nil {
		return nil, err
	}
	return []CatalogPlan{plan}, nil
}

// FNV-1a over 64-bit words: the fold of a program and of the number the
// suite computes for it. A multiplication mixes every bit of a result into
// the number, so two results that differ in one lane do not cancel.
const (
	foldBasis = 0xcbf29ce484222325
	foldPrime = 0x100000001b3
)

// A sweepProgram is the text of one program as it is put together, and the
// number its `value` yields.
type sweepProgram struct {
	member CatalogMember
	plan   CatalogPlan
	// header are the sentences of the program's first comment after the
	// member's signature.
	header []string
	// kernels and tables are the declarations before `value`, and locals
	// and body the lines of `value`.
	kernels, tables []string
	locals, body    []string
	declared        map[string]bool
	// effects are the effect classes the kernels perform, which `value`
	// and `main` declare.
	effects []string
	digest  uint64
}

func newProgram(member CatalogMember, kind, section string) *sweepProgram {
	return &sweepProgram{
		member:   member,
		plan:     CatalogPlan{Member: member, Kind: kind, Section: section},
		declared: map[string]bool{},
		digest:   foldBasis,
	}
}

// fold takes one word into the number, as the program's `fold` does.
func (p *sweepProgram) fold(word uint64) { p.digest = (p.digest ^ word) * foldPrime }

// call is the member called on the arguments.
func (p *sweepProgram) call(arguments ...string) string {
	return p.member.Qualified() + "(" + strings.Join(arguments, ", ") + ")"
}

// kernel declares a kernel whose body is one expression. Its effect
// clause keeps it a function of its own: the compiler puts the body of a
// small helper where it is called, and never that of a function that
// declares its effects (docs/spec/90-backend.md section 12).
func (p *sweepProgram) kernel(name, parameters, result, expression string) {
	p.kernels = append(p.kernels, fmt.Sprintf("%s: (%s): %s effects { %s} = %s", name, parameters, result, p.effectList(), expression))
	p.plan.Kernels = append(p.plan.Kernels, name)
}

// kernelBlock declares a kernel whose body is a block of statements.
func (p *sweepProgram) kernelBlock(name, parameters, result string, statements ...string) {
	p.kernels = append(p.kernels, fmt.Sprintf("%s: (%s): %s effects { %s} {\n  %s\n}", name, parameters, result, p.effectList(), strings.Join(statements, "\n  ")))
	p.plan.Kernels = append(p.plan.Kernels, name)
}

// effectList is the classes of an effect clause, and nothing for none.
func (p *sweepProgram) effectList() string {
	if len(p.effects) == 0 {
		return ""
	}
	return strings.Join(p.effects, ", ") + " "
}

// table declares a global array of bit patterns.
func (p *sweepProgram) table(name, carrier string, values []uint64) {
	cells := make([]string, len(values))
	for i, value := range values {
		cells[i] = fmt.Sprintf("%s(%#x)", carrier, value)
	}
	p.tables = append(p.tables, fmt.Sprintf("%s: [%d]%s = [%s]", name, len(values), carrier, strings.Join(cells, ", ")))
}

// local declares a local of `value` once.
func (p *sweepProgram) local(declaration string) {
	if !p.declared[declaration] {
		p.declared[declaration] = true
		p.locals = append(p.locals, declaration)
	}
}

// lines adds statements to `value`.
func (p *sweepProgram) lines(format string, arguments ...any) {
	p.body = append(p.body, strings.Split(fmt.Sprintf(format, arguments...), "\n")...)
}

// laneWord spells a lane of a vector's element type as a 64-bit word. A
// floating-point lane is its bit pattern; with some, a NaN is read as the
// one quiet NaN, since which NaN an operation yields is the
// implementation's (docs/spec/20-types.md section 11.3.3).
func (s catalogShape) laneWord(lane string, some bool) string {
	switch {
	case !s.Float && s.Bits == 64:
		return lane
	case !s.Float:
		return "u64(" + lane + ")"
	}
	pattern := "u64_bits_f64(" + lane + ")"
	if s.Bits == 32 {
		pattern = "u64(u32_bits_f32(" + lane + "))"
	}
	if some {
		return fmt.Sprintf("(is_nan(%s) ? u64(%#x) | %s)", lane, s.format().quiet(), pattern)
	}
	return pattern
}

// element spells a value of the element type from a cell of a table of bit
// patterns.
func (s catalogShape) element(cell string) string {
	if s.Float {
		return s.Elem + "_bits_" + s.carrier() + "(" + cell + ")"
	}
	return cell
}

// vectorType is the vector as a type of the program.
func (s catalogShape) vectorType() string { return "simd." + s.Type }

// operation is the library's operation of a name for the shape.
func (s catalogShape) operation(name string) string { return "simd." + name + "_" + s.Suffix }

// values is a table of lanes as `value` reads it. The lanes of an integer
// vector are a global array, read through a view. Those of a
// floating-point vector are a global array of bit patterns, from which
// `value` fills a local array of the element type before it reads it: a
// pattern is then a copy on every lane, whatever a lane does with a
// floating-point literal.
func (p *sweepProgram) values(name string, s catalogShape, lanes []uint64) (array string) {
	if !s.Float {
		p.table(name, s.Elem, lanes)
		return name
	}
	p.table(name+"_bits", s.carrier(), lanes)
	p.local(fmt.Sprintf("%s: [%d]%s", name, len(lanes), s.Elem))
	p.lines("i = u32(0)\nwhile i < u32(%d) {\n  %s[i] = %s\n  i = i + u32(1)\n}", len(lanes), name, s.element(name+"_bits[i]"))
	return name
}

// row is the lanes of row r of a table of rows.
func row(lanes []uint64, r, width int) []uint64 { return lanes[r*width : (r+1)*width] }

// flatten is the rows of a table one after another.
func flatten(rows [][]uint64) []uint64 {
	var lanes []uint64
	for _, r := range rows {
		lanes = append(lanes, r...)
	}
	return lanes
}

// load spells the vector of row `row` of a table.
func (s catalogShape) load(array string) string {
	return fmt.Sprintf("%s(view(&%s), row * u32(%d))", s.operation("load"), array, s.Lanes)
}

// vectorRows runs a pass of `value` whose kernel yields a vector: on each
// row the result is stored into a local array and its lanes are folded in
// order. result gives the lanes the model yields for a row.
func (p *sweepProgram) vectorRows(s catalogShape, rows int, call string, some bool, result func(r int) []uint64) {
	out := "out_" + s.Suffix
	p.local(fmt.Sprintf("%s: [%d]%s", out, s.Lanes, s.Elem))
	p.lines(`row = u32(0)
while row < u32(%d) {
  %s(span(&%s), u32(0), %s)
  i = u32(0)
  while i < u32(%d) {
    h = fold(h, %s)
    i = i + u32(1)
  }
  row = row + u32(1)
}`, rows, s.operation("store"), out, call, s.Lanes, s.laneWord(out+"[i]", some))
	for r := range rows {
		lanes := result(r)
		if len(lanes) != s.Lanes {
			panic(fmt.Sprintf("%s: a row of %d lanes for %s", p.member.Qualified(), len(lanes), s.Type))
		}
		for _, lane := range lanes {
			p.foldLane(s, lane, some)
		}
	}
	p.plan.Rows += rows
}

// foldLane folds a lane the model yields as the program reads it.
func (p *sweepProgram) foldLane(s catalogShape, lane uint64, some bool) {
	if s.Float && some && s.format().nan(lane) {
		lane = s.format().quiet()
	}
	p.fold(lane)
}

// wordRows runs a pass whose kernel yields one word a row: word spells the
// result as a 64-bit word, and result gives the word the model yields.
func (p *sweepProgram) wordRows(rows int, word string, result func(r int) uint64) {
	p.lines(`row = u32(0)
while row < u32(%d) {
  h = fold(h, %s)
  row = row + u32(1)
}`, rows, word)
	for r := range rows {
		p.fold(result(r))
	}
	p.plan.Rows += rows
}

// arrayRows runs a pass whose kernel writes through a span: on each row
// the array is filled with one pattern, the kernel is called, and every
// element of the array is folded, so that what the kernel leaves alone is
// seen as well as what it writes. result gives the elements the model
// leaves in the array.
func (p *sweepProgram) arrayRows(s catalogShape, array string, length, rows int, call string, result func(r int) []uint64) {
	p.local(fmt.Sprintf("%s: [%d]%s", array, length, s.Elem))
	p.lines(`row = u32(0)
while row < u32(%d) {
  i = u32(0)
  while i < u32(%d) {
    %s[i] = %s
    i = i + u32(1)
  }
  %s
  i = u32(0)
  while i < u32(%d) {
    h = fold(h, %s)
    i = i + u32(1)
  }
  row = row + u32(1)
}`, rows, length, array, s.element(fmt.Sprintf("%s(%#x)", s.carrier(), s.untouched())), call, length, s.laneWord(array+"[i]", false))
	for r := range rows {
		cells := result(r)
		if len(cells) != length {
			panic(fmt.Sprintf("%s: %d elements for an array of %d", p.member.Qualified(), len(cells), length))
		}
		for _, cell := range cells {
			p.fold(cell)
		}
	}
	p.plan.Rows += rows
}

// untouched is the pattern an array holds before a kernel writes into it.
func (s catalogShape) untouched() uint64 { return 0x5a5a5a5a5a5a5a5a & s.mask() }

// filled is an array of the pattern.
func (s catalogShape) filled(length int) []uint64 {
	cells := make([]uint64, length)
	for i := range cells {
		cells[i] = s.untouched()
	}
	return cells
}

// source puts the program together.
func (p *sweepProgram) source(notRun string) CatalogPlan {
	var text strings.Builder
	fmt.Fprintf(&text, "// %s: %s\n", p.member.Qualified(), p.member.Signature())
	sentences := slices.Clone(p.header)
	value := p.digest
	if p.plan.Machine {
		value = catalogMachineValue
	}
	if p.plan.Machine {
		sentences = append(sentences, fmt.Sprintf("`value` yields %d whatever the machine holds, which `agrees` states and `differs` denies; `main` gives %d when `value` yields it.", value, catalogExit))
	} else {
		sentences = append(sentences, fmt.Sprintf("`value` folds every result of %d calls into one number, 0x%016x, which `agrees` states and `differs` denies; `main` gives %d when `value` yields it.", p.plan.Rows, value, catalogExit))
	}
	if notRun != "" {
		sentences = append(sentences, "The built program is not run: "+notRun+".")
	}
	sentences = append(sentences, "Generated by the catalog sweep (regressions/catalog/README.md) and never written by hand.")
	for _, line := range wrap(strings.Join(sentences, " "), 76) {
		text.WriteString("// " + line + "\n")
	}
	for _, kernel := range p.kernels {
		text.WriteString(kernel + "\n\n")
	}
	for _, table := range p.tables {
		text.WriteString(table + "\n")
	}
	if len(p.tables) != 0 {
		text.WriteString("\n")
	}
	clause := ""
	if len(p.effects) != 0 {
		clause = " effects { " + strings.Join(p.effects, ", ") + " }"
	}
	if !p.plan.Machine {
		text.WriteString("fold: (h: u64, word: u64): u64 = (h ^ word) * u64(" + fmt.Sprintf("%#x", uint64(foldPrime)) + ")\n\n")
		fmt.Fprintf(&text, "value: (): u64%s {\n  h: u64 = u64(%#x)\n  row: u32 = u32(0)\n  i: u32 = u32(0)\n", clause, uint64(foldBasis))
		for _, local := range p.locals {
			text.WriteString("  " + local + "\n")
		}
		for _, line := range p.body {
			text.WriteString("  " + line + "\n")
		}
		text.WriteString("  h\n}\n\n")
	} else {
		fmt.Fprintf(&text, "value: (): u64%s {\n", clause)
		for _, line := range p.body {
			text.WriteString("  " + line + "\n")
		}
		text.WriteString("}\n\n")
	}
	fmt.Fprintf(&text, "agrees: theorem () { value() == u64(%#x) }\n\n", value)
	fmt.Fprintf(&text, "differs: theorem () { value() != u64(%#x) }\n\n", value)
	fmt.Fprintf(&text, "main: (): i32%s = value() == u64(%#x) ? %d | 1\n", clause, value, catalogExit)
	p.plan.Source = text.String()
	p.plan.Value = value
	p.plan.NotRun = notRun
	return p.plan
}

// wrap breaks a text into lines of at most width characters at its
// spaces.
func wrap(text string, width int) []string {
	var lines []string
	line := ""
	for _, word := range strings.Fields(text) {
		switch {
		case line == "":
			line = word
		case len(line)+1+len(word) > width:
			lines = append(lines, line)
			line = word
		default:
			line += " " + word
		}
	}
	if line != "" {
		lines = append(lines, line)
	}
	return lines
}

// planMember makes the plan of one member.
func planMember(member CatalogMember) (CatalogPlan, error) {
	switch member.Library {
	case LibrarySimd:
		return planSimd(member)
	case LibraryArm64:
		return planArm64(member)
	}
	return CatalogPlan{}, fmt.Errorf("the suite has no programs for the library %s", member.Library)
}

// shapeOf splits the name of an operation of `simd` into the operation
// and the shape its suffix names: "add_u32x4" is add at U32x4,
// "load_masked_active_u8" is load_masked at ScalableU8, and "active_u8"
// is the extent of ScalableU8, with no operation before it.
func shapeOf(name string) (operation string, shape catalogShape, known bool) {
	// The scalable suffixes end in the name of a lane type, so they are
	// tried first.
	for _, scalable := range []bool{true, false} {
		for _, s := range catalogShapes {
			if s.Scalable != scalable {
				continue
			}
			if name == s.Suffix {
				return "", s, true
			}
			if before, found := strings.CutSuffix(name, "_"+s.Suffix); found {
				return before, s, true
			}
		}
	}
	return "", catalogShape{}, false
}

// signatureIs holds a member to the signature the suite's program gives
// its call: the suite calls a member by its name, and a member whose
// types changed is to be read again.
func signatureIs(member CatalogMember, parameters []string, result string) error {
	if !slices.Equal(member.Parameters, parameters) || member.Result != result {
		return fmt.Errorf("the suite calls it as (%s) -> %s", strings.Join(parameters, ", "), result)
	}
	return nil
}

// planSimd makes the plan of an operation of the portable vector library.
func planSimd(member CatalogMember) (CatalogPlan, error) {
	if member.Name == "count" {
		return planCount(member)
	}
	operation, shape, isVector := shapeOf(member.Name)
	switch {
	case !isVector:
		return planMaskScalar(member)
	case shape.Scalable:
		return planScalable(member, operation, shape)
	case shape.Float:
		return planFloat(member, operation, shape)
	}
	return planInteger(member, operation, shape)
}

// noProgram is the error of a member the suite does not know how to call.
func noProgram(member CatalogMember) error {
	return fmt.Errorf("the suite has no program for this member: a member that is new is to be given one in regressions/catalog_programs.go, with what it computes in catalog_models.go")
}
