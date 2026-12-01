// Package census defines an instruction form of the native AArch64 lane
// and reads and writes the lists of the forms the lane emits
// (asm/census/README.md). The lists are road map row N1
// (docs/notes/v1-roadmap-2026-12/instruction-models.md): the scope of the
// description of the instruction set in Oak, row E3.
package census

import (
	"bytes"
	"fmt"
	"sort"
	"strconv"
	"strings"

	"github.com/SCKelemen/oak/asm"
)

// Targets are the targets the census is taken for: the two tier-1 targets
// of the AArch64 lane.
var Targets = []string{"darwin/arm64", "linux/arm64"}

// A Form is a mnemonic with the shape of its operands: what kind each
// operand is, and nothing of which register it names or which value it
// holds (README.md, "A form").
type Form struct {
	// Mnemonic is the instruction's, a conditional branch as `b.cond`.
	Mnemonic string
	// Operands is the shape: one token for each operand, joined by ", ".
	Operands string
}

func (f Form) String() string {
	if f.Operands == "" {
		return f.Mnemonic
	}
	return f.Mnemonic + " " + f.Operands
}

// Less orders forms by mnemonic and then by shape, as a list holds them.
func (f Form) Less(g Form) bool {
	if f.Mnemonic != g.Mnemonic {
		return f.Mnemonic < g.Mnemonic
	}
	return f.Operands < g.Operands
}

// A conditional branch's mnemonic as an instruction holds it, with the
// condition beside it, and as a form spells it.
const (
	conditionalBranch     = "b."
	conditionalBranchForm = "b.cond"
)

// FormsOf are the forms of a function's instructions, in the order of the
// instructions. A symbol is a label when the function defines it and a
// symbol of the program otherwise: a branch to the first stays in the
// body, and a branch to the second leaves it.
func FormsOf(fn *asm.Function) []Form {
	labels := map[string]bool{}
	for _, item := range fn.Items {
		if label, isLabel := item.(asm.Label); isLabel {
			labels[label.Name] = true
		}
	}
	var forms []Form
	for _, item := range fn.Items {
		if instruction, isInstruction := item.(asm.Instruction); isInstruction {
			forms = append(forms, FormOf(instruction, labels))
		}
	}
	return forms
}

// FormOf is the form of one instruction of a function with the labels
// given.
func FormOf(instruction asm.Instruction, labels map[string]bool) Form {
	form := Form{Mnemonic: instruction.Mnemonic}
	if form.Mnemonic == conditionalBranch {
		// The condition of a conditional branch is part of its spelling
		// and not an operand: the form says that there is one.
		form.Mnemonic = conditionalBranchForm
	}
	shapes := make([]string, len(instruction.Operands))
	for i, operand := range instruction.Operands {
		shapes[i] = operandShape(operand, labels)
	}
	form.Operands = strings.Join(shapes, ", ")
	return form
}

// operandShape is the token of one operand.
func operandShape(operand asm.Operand, labels map[string]bool) string {
	switch o := operand.(type) {
	case asm.Register:
		return registerShape(o)
	case asm.Immediate:
		switch {
		case o.MSL:
			return "#imm msl #s"
		case o.Shift != 0:
			return "#imm lsl #s"
		}
		return "#imm"
	case asm.FloatImmediate:
		return "#fimm"
	case asm.Shifted:
		return registerShape(o.Reg) + " " + o.Kind + " #s"
	case asm.Extended:
		if o.Amount != 0 {
			return registerShape(o.Reg) + " " + o.Kind + " #s"
		}
		return registerShape(o.Reg) + " " + o.Kind
	case asm.Memory:
		return memoryShape(o)
	case asm.Symbol:
		switch {
		case o.Lo12:
			return ":lo12:sym"
		case labels[o.Name]:
			return "label"
		}
		return "sym"
	case asm.Condition:
		return "cond"
	case asm.Option:
		// A barrier's option is which barrier it is: the validator's
		// event for `dmb ish` is not its event for `dmb sy`.
		if o.Mul != 0 {
			return o.Name + " mul #imm"
		}
		return o.Name
	case asm.SysReg:
		return "sysreg"
	case asm.RegisterList:
		shapes := make([]string, len(o.Regs))
		for i, reg := range o.Regs {
			shapes[i] = registerShape(reg)
		}
		return "{" + strings.Join(shapes, ", ") + "}"
	case asm.TileSlice:
		return "tile slice"
	}
	return fmt.Sprintf("%T", operand)
}

// arrangements are the views of a vector register as lanes.
var arrangements = map[string]bool{"8b": true, "16b": true, "2h": true, "4h": true, "8h": true, "2s": true, "4s": true, "1d": true, "2d": true, "1q": true}

// registerShape is a register's class and view: `x` and `w` for the
// general registers, `xzr` and `wzr` for the zero register, `sp`; for a
// vector register its scalar view (`b`, `h`, `s`, `d`, `q`), its
// arrangement (`v.4s`), one of its lanes (`v.s[i]`), or the whole of it
// (`v`).
func registerShape(reg asm.Register) string {
	switch reg.Class {
	case asm.ClassX:
		if reg.Num == 31 {
			return "xzr"
		}
		return "x"
	case asm.ClassW:
		if reg.Num == 31 {
			return "wzr"
		}
		return "w"
	case asm.ClassSP:
		return "sp"
	case asm.ClassV:
		switch {
		case reg.Lane >= 0:
			return "v." + reg.Vec + "[i]"
		case reg.Vec == "":
			return "v"
		case arrangements[reg.Vec]:
			return "v." + reg.Vec
		}
		return reg.Vec
	}
	// A class the lane does not use (the scalable files, another
	// architecture's): named whole, so that it is seen if it appears.
	return reg.Class.String()
}

// memoryShape is the addressing mode of a memory operand: the base alone,
// the base and an offset, the two indexed modes that write the base back,
// and the base with an index register, how the index is extended and
// whether it is scaled.
func memoryShape(mem asm.Memory) string {
	base := registerShape(mem.Base)
	switch {
	case mem.Index != nil:
		index := registerShape(*mem.Index)
		if mem.Extend != "" {
			index += ", " + mem.Extend
		}
		if mem.Shift != 0 {
			index += " #s"
		}
		return "[" + base + ", " + index + "]"
	case mem.Mode == asm.MemPreIndex:
		return "[" + base + ", #imm]!"
	case mem.Mode == asm.MemPostIndex:
		return "[" + base + "], #imm"
	case mem.MulVL:
		return "[" + base + ", #imm, mul vl]"
	case mem.Offset != 0:
		return "[" + base + ", #imm]"
	}
	return "[" + base + "]"
}

// The two things a list says of the validator for a form.
const (
	// Modeled: the validator's path executor has a case for the mnemonic
	// where it takes an instruction of this shape.
	Modeled = "modeled"
	// EmittedOnly: the lane emits the form and the validator has no case
	// for it. A body that holds one is never proven.
	EmittedOnly = "emitted-only"
)

// A Line is one form of a list: the stage of the validator that takes it
// (model.go), whether that stage models it, and how many instructions of
// the form the census saw. The count is information: it moves with every
// change to the library, and nothing compares it.
type Line struct {
	Form  Form
	Stage string
	Model string
	Count int
}

// header is the first lines of a list.
const header = `# The instruction forms the native lane emits for %s, as the census
# found them in the standard library and the regression corpus
# (asm/census/README.md). Written by
#   OAK_CENSUS=update go test ./asm/census -run '^TestCensus$' -count=1 -timeout 30m
# and never by hand. The last column counts the instructions seen and is
# not compared.
#
# mnemonic	operands	taken by	validator	instructions
`

// Format is the text of a target's list: the lines sorted by form.
func Format(target string, lines []Line) []byte {
	sorted := append([]Line(nil), lines...)
	sort.Slice(sorted, func(i, j int) bool { return sorted[i].Form.Less(sorted[j].Form) })
	var text bytes.Buffer
	fmt.Fprintf(&text, header, target)
	for _, line := range sorted {
		operands := line.Form.Operands
		if operands == "" {
			operands = "-"
		}
		fmt.Fprintf(&text, "%s\t%s\t%s\t%s\t%d\n", line.Form.Mnemonic, operands, line.Stage, line.Model, line.Count)
	}
	return text.Bytes()
}

// Parse reads a list. It refuses a line that is not five fields, a form
// that is listed twice, a model that is not one of the two, and lines
// that are not in order: a list is only ever written by Format.
func Parse(name string, text []byte) ([]Line, error) {
	var lines []Line
	for number, row := range strings.Split(string(text), "\n") {
		if row == "" || strings.HasPrefix(row, "#") {
			continue
		}
		fields := strings.Split(row, "\t")
		if len(fields) != 5 {
			return nil, fmt.Errorf("%s:%d: want mnemonic, operands, stage, validator and instructions, separated by tabs", name, number+1)
		}
		line := Line{Form: Form{Mnemonic: fields[0], Operands: fields[1]}, Stage: fields[2], Model: fields[3]}
		if line.Form.Operands == "-" {
			line.Form.Operands = ""
		}
		if line.Form.Mnemonic == "" {
			return nil, fmt.Errorf("%s:%d: a form without a mnemonic", name, number+1)
		}
		if line.Model != Modeled && line.Model != EmittedOnly {
			return nil, fmt.Errorf("%s:%d: the validator column is %q, want %s or %s", name, number+1, line.Model, Modeled, EmittedOnly)
		}
		count, err := strconv.Atoi(fields[4])
		if err != nil || count < 1 {
			return nil, fmt.Errorf("%s:%d: the count %q is not a positive number", name, number+1, fields[4])
		}
		line.Count = count
		if n := len(lines); n > 0 && !lines[n-1].Form.Less(line.Form) {
			return nil, fmt.Errorf("%s:%d: %s does not come after %s: the forms are sorted and each is listed once", name, number+1, line.Form, lines[n-1].Form)
		}
		lines = append(lines, line)
	}
	return lines, nil
}
