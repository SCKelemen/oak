package regressions

import (
	"fmt"
	"strings"

	"github.com/SCKelemen/oak/semir"
)

// The programs of the architecture library: the instruction functions,
// which have a value on every lane (docs/spec/92-ffi.md section 3,
// 93-simd.md section 2), and the machine operations, which have a meaning
// on an AArch64 processor and nowhere else
// (docs/spec/95-aarch64-barriers.md to 100-aarch64-control-transfer.md).

const (
	sectionInstruction     = "docs/spec/92-ffi.md section 3.2"
	sectionVectorFunction  = "docs/spec/93-simd.md section 2"
	sectionBarrier         = "docs/spec/95-aarch64-barriers.md section 1"
	sectionTranslation     = "docs/spec/95-aarch64-barriers.md section 3.4"
	sectionMmio            = "docs/spec/96-aarch64-mmio.md sections 2 and 3"
	sectionSysReg          = "docs/spec/97-aarch64-system-registers.md section 1"
	sectionEventControl    = "docs/spec/98-aarch64-event-control.md section 1"
	sectionControlTransfer = "docs/spec/100-aarch64-control-transfer.md"
)

// planArm64 makes the plan of a member of the architecture library. The
// kinds of machine operation are the semantic catalog's (package semir),
// which is where the type checker has them from.
func planArm64(member CatalogMember) (CatalogPlan, error) {
	name := member.Name
	if spec, isBarrier := semir.LookupArm64Barrier(name); isBarrier {
		return planBarrier(member, spec)
	}
	if spec, isEvent := semir.LookupArm64EventControl(name); isEvent {
		return planEventControl(member, spec)
	}
	if spec, isTransfer := semir.LookupArm64ControlTransfer(name); isTransfer {
		return planControlTransfer(member, spec)
	}
	if spec, isRegister, writes := semir.LookupArm64SysRegMember(name); isRegister {
		return planSysReg(member, spec, writes)
	}
	if spec, isMaintenance := semir.LookupArm64TLBI(name); isMaintenance {
		return planTranslation(member, spec)
	}
	if spec, isMmio := semir.LookupArm64Mmio(name); isMmio {
		return planMmio(member, spec)
	}
	if _, _, isVector := shapeOf(name); isVector {
		return planVectorInstruction(member)
	}
	return planInstruction(member)
}

// planInstruction makes the program of a scalar instruction function.
func planInstruction(member CatalogMember) (CatalogPlan, error) {
	p := newProgram(member, KindInstruction, sectionInstruction)
	if _, known := scalarInstruction(member.Name, 0, 0); !known {
		return CatalogPlan{}, noProgram(member)
	}
	width, word := 64, "u64"
	if member.Result == "u32" {
		width, word = 32, "u32"
	}
	wide := func(result string) string {
		if width == 64 {
			return result
		}
		return "u64(" + result + ")"
	}
	switch len(member.Parameters) {
	case 1:
		if err := signatureIs(member, []string{word}, word); err != nil {
			return CatalogPlan{}, err
		}
		operands := wordOperands(width)
		p.header = append(p.header, fmt.Sprintf("An instruction function of one %s (%s): of the edge values, of every value with one bit set, and of patterns whose bytes and bits all differ.", word, sectionInstruction))
		p.kernel("op", "x: "+word, word, p.call("x"))
		p.table("xs", word, operands)
		p.wordRows(len(operands), wide("op(xs[row])"), func(r int) uint64 {
			result, _ := scalarInstruction(member.Name, operands[r], 0)
			return result
		})
	case 2:
		if err := signatureIs(member, []string{word, word}, word); err != nil {
			return CatalogPlan{}, err
		}
		pairs := productOperands()
		what := "The high word of the product of two 64-bit words: of every pair of the edge values, and of pairs whose product carries across the middle"
		if strings.HasPrefix(member.Name, "rorv") {
			pairs = rotationOperands(width)
			what = "A rotation toward the low end by a count taken modulo the width: at the counts zero, one, the width less one, the width, the width plus one, twice the width and the largest count"
		}
		p.header = append(p.header, fmt.Sprintf("%s (%s).", what, sectionInstruction))
		p.kernel("op", "x: "+word+", y: "+word, word, p.call("x", "y"))
		x, y := make([]uint64, len(pairs)), make([]uint64, len(pairs))
		for i, pair := range pairs {
			x[i], y[i] = pair[0], pair[1]
		}
		p.table("xs", word, x)
		p.table("ys", word, y)
		p.wordRows(len(pairs), wide("op(xs[row], ys[row])"), func(r int) uint64 {
			result, _ := scalarInstruction(member.Name, x[r], y[r])
			return result
		})
	default:
		return CatalogPlan{}, noProgram(member)
	}
	return p.source(""), nil
}

// planVectorInstruction makes the program of a horizontal vector
// instruction function (docs/spec/93-simd.md section 2).
func planVectorInstruction(member CatalogMember) (CatalogPlan, error) {
	operation, s, _ := shapeOf(member.Name)
	p := newProgram(member, KindVectorInstruction, sectionVectorFunction)
	vector := s.vectorType()
	rows := integerRows(s)
	p.table("rows_a", s.Elem, flatten(rows))
	p.header = append(p.header, fmt.Sprintf("A vector instruction function (%s): of the uniform rows, of mixes of the edge values of a %s, and of rows that differ from a uniform row in one lane, for each lane.", sectionVectorFunction, s.Elem))
	switch operation {
	case "uaddlv":
		if err := signatureIs(member, []string{vector}, "u32"); err != nil {
			return CatalogPlan{}, err
		}
		p.kernel("op", "a: "+vector, "u32", p.call("a"))
		p.wordRows(len(rows), "u64(op("+s.load("rows_a")+"))", func(r int) uint64 {
			sum := uint64(0)
			for _, lane := range rows[r] {
				sum += lane
			}
			return sum
		})
	case "umaxv", "uminv":
		if err := signatureIs(member, []string{vector}, s.Elem); err != nil {
			return CatalogPlan{}, err
		}
		p.kernel("op", "a: "+vector, s.Elem, p.call("a"))
		p.wordRows(len(rows), "u64(op("+s.load("rows_a")+"))", func(r int) uint64 {
			result := rows[r][0]
			for _, lane := range rows[r] {
				if operation == "umaxv" {
					result = max(result, lane)
				} else {
					result = min(result, lane)
				}
			}
			return result
		})
	case "cnt":
		if err := signatureIs(member, []string{vector}, vector); err != nil {
			return CatalogPlan{}, err
		}
		p.kernel("op", "a: "+vector, vector, p.call("a"))
		p.vectorRows(s, len(rows), "op("+s.load("rows_a")+")", false, func(r int) []uint64 {
			lanes := make([]uint64, s.Lanes)
			for i, lane := range rows[r] {
				lanes[i] = populationCount(lane)
			}
			return lanes
		})
	default:
		return CatalogPlan{}, noProgram(member)
	}
	return p.source(""), nil
}

// machine starts the program of a machine operation: the operation has no
// value, so the program's does not depend on what the machine holds, and
// its kernel performs the operation's effect.
func machine(member CatalogMember, kind, section string, effects ...string) *sweepProgram {
	p := newProgram(member, kind, section)
	p.plan.Machine = true
	p.effects = effects
	return p
}

// around is the `value` of a machine operation that yields nothing: the
// operation between two halves of a sum.
func (p *sweepProgram) around(call string) {
	p.lines("before: u64 = u64(%d)\n%s\nbefore + u64(%d)", catalogMachineValue/2, call, catalogMachineValue-catalogMachineValue/2)
	p.plan.Rows++
}

// planBarrier makes the program of a barrier. DMB, DSB and ISB are
// instructions of every exception level, so the built program is run.
func planBarrier(member CatalogMember, spec semir.Arm64BarrierSpec) (CatalogPlan, error) {
	if err := signatureIs(member, nil, "()"); err != nil {
		return CatalogPlan{}, err
	}
	p := machine(member, KindBarrier, sectionBarrier, "Machine.Barrier")
	p.header = append(p.header, fmt.Sprintf("The barrier `%s` (%s), between two halves of a sum. A barrier is an instruction of every exception level and changes no value: the built program runs, and no other lane has a meaning for it.", spec.Instruction(), sectionBarrier))
	p.kernelBlock("op", "", "()", p.call())
	p.around("op()")
	return p.source(""), nil
}

// planEventControl makes the program of an event or interrupt-control
// instruction.
func planEventControl(member CatalogMember, spec semir.Arm64EventControlSpec) (CatalogPlan, error) {
	if err := signatureIs(member, nil, "()"); err != nil {
		return CatalogPlan{}, err
	}
	p := machine(member, KindEventControl, sectionEventControl, "Machine.EventControl")
	what, notRun := fmt.Sprintf("`%s` (%s), between two halves of a sum.", spec.Instruction, sectionEventControl), ""
	switch spec.Operation {
	case semir.EventSEV:
		what += " SEV is a hint of every exception level and changes no value: the built program runs, and no other lane has a meaning for it."
	case semir.EventWFI, semir.EventWFE:
		notRun = "`" + spec.Instruction + "` suspends the processor until an interrupt or an event, and whether a user process may execute it is its kernel's choice (SCTLR_EL1.nTWI, nTWE)"
	case semir.EventDAIFSet, semir.EventDAIFClr:
		notRun = "`" + spec.Instruction + "` changes the interrupt mask, which a user process may do only where its kernel grants it (SCTLR_EL1.UMA): elsewhere the instruction is undefined at EL0"
	default:
		return CatalogPlan{}, noProgram(member)
	}
	p.header = append(p.header, what)
	p.kernelBlock("op", "", "()", p.call())
	p.around("op()")
	return p.source(notRun), nil
}

// planControlTransfer makes the program of an exception return, which
// does not come back: `value` takes it on a branch.
func planControlTransfer(member CatalogMember, spec semir.Arm64ControlTransferSpec) (CatalogPlan, error) {
	parameters := make([]string, spec.Arity())
	for i := range parameters {
		parameters[i] = "u64"
	}
	if err := signatureIs(member, parameters, "never"); err != nil {
		return CatalogPlan{}, err
	}
	p := machine(member, KindControlTransfer, sectionControlTransfer, "Machine.ControlTransfer")
	p.header = append(p.header, fmt.Sprintf("The exception return `%s` (%s), on a branch `value` takes.", spec.Instruction, sectionControlTransfer))
	arguments, declared := make([]string, spec.Arity()), make([]string, spec.Arity())
	for i := range arguments {
		arguments[i] = fmt.Sprintf("x%d", i)
		declared[i] = arguments[i] + ": u64"
	}
	p.kernelBlock("op", strings.Join(declared, ", "), "never", p.call(arguments...))
	for i := range arguments {
		arguments[i] = fmt.Sprintf("u64(%d)", i)
	}
	p.lines("leaves: u64 = u64(%d)\nleaves == u64(%d) ? op(%s) | {}\nleaves", catalogMachineValue, catalogMachineValue, strings.Join(arguments, ", "))
	p.plan.Rows++
	return p.source("`" + spec.Instruction + "` is an exception return: it is undefined at EL0, and it does not return"), nil
}

// planSysReg makes the program of a read or a write of a system register.
func planSysReg(member CatalogMember, spec semir.SysRegSpec, writes bool) (CatalogPlan, error) {
	notRun := sysRegNotRun(spec)
	if writes {
		if err := signatureIs(member, []string{"u64"}, "()"); err != nil {
			return CatalogPlan{}, err
		}
		p := machine(member, KindSysRegWrite, sectionSysReg, "Machine.SysRegWrite")
		p.header = append(p.header, fmt.Sprintf("A write of the system register %s (%s), between two halves of a sum.", spec.Asm, sectionSysReg))
		p.kernelBlock("op", "x: u64", "()", p.call("x"))
		p.around("op(u64(0))")
		return p.source(notRun), nil
	}
	if err := signatureIs(member, nil, "u64"); err != nil {
		return CatalogPlan{}, err
	}
	p := machine(member, KindSysRegRead, sectionSysReg, "Machine.SysRegRead")
	p.header = append(p.header, fmt.Sprintf("A read of the system register %s (%s): `value` reads it and yields a number that does not depend on what it read.", spec.Asm, sectionSysReg))
	p.kernel("op", "", "u64", p.call())
	p.lines("read: u64 = op()\n(read ^ read) + u64(%d)", catalogMachineValue)
	p.plan.Rows++
	return p.source(notRun), nil
}

// sysRegNotRun is why a program that names a system register is not run.
// Every register of the catalog is one of EL1 or EL2 but the counters and
// the virtual timer, which a kernel may grant to a user process, and
// SP_EL0, which is the stack pointer of EL0 and is named from EL1.
func sysRegNotRun(spec semir.SysRegSpec) string {
	switch spec.Name {
	case "cntvct_el0", "cntpct_el0", "cntfrq_el0":
		return spec.Asm + " is readable at EL0 only where the kernel grants it (CNTKCTL_EL1), and what it holds is the machine's and not the program's"
	case "cntv_ctl_el0", "cntv_cval_el0":
		return spec.Asm + " is the virtual timer, which a user process reaches only where its kernel grants it (CNTKCTL_EL1.EL0VTEN): elsewhere the instruction is undefined at EL0, and a write would arm a timer the process does not own"
	case "sp_el0":
		return spec.Asm + " is named from EL1 and above: the instruction is undefined at EL0"
	case "currentel":
		return spec.Asm + " is not readable at EL0: the instruction is undefined there"
	}
	level := "EL1"
	if strings.HasSuffix(spec.Name, "_el2") {
		level = "EL2"
	}
	return spec.Asm + " is a register of " + level + ": the instruction is undefined at EL0"
}

// planTranslation makes the program of a translation-maintenance
// instruction.
func planTranslation(member CatalogMember, spec semir.Arm64TLBISpec) (CatalogPlan, error) {
	if err := signatureIs(member, nil, "()"); err != nil {
		return CatalogPlan{}, err
	}
	p := machine(member, KindTranslationControl, sectionTranslation, "Machine.TranslationMaintenance")
	p.header = append(p.header, fmt.Sprintf("`%s` (%s), between two halves of a sum.", spec.Instruction, sectionTranslation))
	p.kernelBlock("op", "", "()", p.call())
	p.around("op()")
	return p.source("`" + spec.Instruction + "` invalidates translations of another exception level: it is an instruction of EL2, undefined at EL0"), nil
}

// mmioAddresses are addresses aligned to every access width: zero, the
// first aligned address after it, a device's, and the last of the address
// space. A register is made from an address on trust, inside an unsafe
// block, and making one reads and writes nothing
// (docs/spec/96-aarch64-mmio.md section 2).
var mmioAddresses = []uint64{0, 8, 0x09000000, 0xfffffffffffffff8}

// planMmio makes the program of a register constructor, a read or a write.
// A register has no type a program can write (section 1), so a read and a
// write are given the register where it is made.
func planMmio(member CatalogMember, spec semir.MmioSpec) (CatalogPlan, error) {
	carrier := spec.Width.Carrier()
	access := map[semir.MmioAccess]string{semir.MmioReadOnly: "ro", semir.MmioWriteOnly: "wo", semir.MmioReadWrite: "rw"}[spec.Access]
	register := fmt.Sprintf("arm64.MMIO[%s,%s]", carrier, spec.Access)
	constructor := fmt.Sprintf("arm64.mmio_unsafe_%s_%s(address)", access, carrier)
	switch spec.Operation {
	case semir.MmioConstruct:
		if err := signatureIs(member, []string{"u64"}, register); err != nil {
			return CatalogPlan{}, err
		}
		p := machine(member, KindMmioConstruct, sectionMmio, "Machine.AssumeMmioRegister")
		p.header = append(p.header, fmt.Sprintf("A %s %s register made from an address (%s): from addresses aligned to the access, the first and the last of the address space among them. Making a register reads and writes nothing, so the built program runs; an address that is not aligned traps.", spec.Access, carrier, sectionMmio))
		p.kernelBlock("op", "address: u64", "()", "unsafe {\n    register := "+constructor+"\n  }")
		p.lines("made: u64 = u64(0)")
		for _, address := range mmioAddresses {
			p.lines("op(u64(%#x))\nmade = made + u64(1)", address)
			p.plan.Rows++
		}
		p.lines("made + u64(%d)", catalogMachineValue-len(mmioAddresses))
		return p.source(""), nil

	case semir.MmioRead:
		if err := signatureIs(member, []string{register}, carrier); err != nil {
			return CatalogPlan{}, err
		}
		p := machine(member, KindMmioRead, sectionMmio, "Machine.AssumeMmioRegister", "Memory.MMIORead")
		p.header = append(p.header, fmt.Sprintf("A read of %s through a %s register (%s): `value` reads it and yields a number that does not depend on what it read.", carrier, spec.Access, sectionMmio))
		p.kernelBlock("op", "address: u64", carrier, "read: "+carrier+" = "+carrier+"(0)", "unsafe {\n    read = "+p.call(constructor)+"\n  }", "read")
		nothing := "u64(read ^ read)"
		if carrier == "u64" {
			nothing = "(read ^ read)"
		}
		p.lines("read: %s = op(u64(%#x))\n%s + u64(%d)", carrier, mmioAddresses[2], nothing, catalogMachineValue)
		p.plan.Rows++
		return p.source("it reads memory at an address the program makes up, where a user process has no device register"), nil

	case semir.MmioWrite:
		if err := signatureIs(member, []string{register, carrier}, "()"); err != nil {
			return CatalogPlan{}, err
		}
		p := machine(member, KindMmioWrite, sectionMmio, "Machine.AssumeMmioRegister", "Memory.MMIOWrite")
		p.header = append(p.header, fmt.Sprintf("A write of %s through a %s register (%s), between two halves of a sum.", carrier, spec.Access, sectionMmio))
		p.kernelBlock("op", "address: u64, x: "+carrier, "()", "unsafe {\n    "+p.call(constructor, "x")+"\n  }")
		p.around(fmt.Sprintf("op(u64(%#x), %s(1))", mmioAddresses[2], carrier))
		return p.source("it writes memory at an address the program makes up, where a user process has no device register"), nil
	}
	return CatalogPlan{}, noProgram(member)
}
