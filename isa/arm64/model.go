package arm64

import (
	_ "embed"
	"fmt"
	"sync"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

//go:embed state.oak
var stateOakSource string

//go:embed encode.oak
var encodeOakSource string

//go:embed decode.oak
var decodeOakSource string

//go:embed step.oak
var stepOakSource string

//go:embed fp_neon.oak
var fpNeonOakSource string

// EmbeddedSources returns a copy of the five embedded Oak specification files
// that define isa/arm64's architectural state, encodings, decoder, and semantics.
func EmbeddedSources() map[string]string {
	return map[string]string{
		"state.oak":   stateOakSource,
		"encode.oak":  encodeOakSource,
		"decode.oak":  decodeOakSource,
		"step.oak":    stepOakSource,
		"fp_neon.oak": fpNeonOakSource,
	}
}

// Spec holds the parsed Oak AST of the isa/arm64 specification.
type Spec struct {
	Funcs   map[string]*ast.FunctionStatement
	Consts  map[string]ast.Expression
	Sources map[string]string
}

var (
	modelOnce sync.Once
	modelSpec *Spec
	modelErr  error
)

// Model parses the embedded isa/arm64 Oak specification files once and returns
// the reusable immutable Spec.
func Model() (*Spec, error) {
	modelOnce.Do(func() {
		modelSpec, modelErr = ParseSpec(EmbeddedSources())
	})
	return modelSpec, modelErr
}

// ParseSpec parses a map of Oak source files (filename -> source text) into a
// Spec. Callers can pass a mutated copy of EmbeddedSources() for single-source
// negative mutation testing without altering the shared Model() singleton.
func ParseSpec(sources map[string]string) (*Spec, error) {
	order := []string{"state.oak", "encode.oak", "decode.oak", "step.oak", "fp_neon.oak"}
	spec := &Spec{
		Funcs:   make(map[string]*ast.FunctionStatement, 256),
		Consts:  make(map[string]ast.Expression, 128),
		Sources: make(map[string]string, len(sources)),
	}
	for k, v := range sources {
		spec.Sources[k] = v
	}
	for _, name := range order {
		src, ok := sources[name]
		if !ok {
			return nil, fmt.Errorf("isa/arm64: missing required specification file %q", name)
		}
		p := parser.New(layout.New(scanner.New(src)))
		prog := p.ParseProgram()
		if errs := p.Errors(); len(errs) != 0 {
			return nil, fmt.Errorf("isa/arm64: parse %s: %v", name, errs)
		}
		for _, stmt := range prog.Statements {
			switch s := stmt.(type) {
			case *ast.FunctionStatement:
				if s.Name != nil && !s.Theorem {
					spec.Funcs[s.Name.Value] = s
				}
			case *ast.VariableDeclaration:
				if s.Name != nil && s.Value != nil {
					spec.Consts[s.Name.Value] = s.Value
				}
			}
		}
	}
	for _, need := range []string{
		"eval_add64", "eval_sub64", "eval_udiv64", "eval_sdiv64",
		"eval_udiv32", "eval_sdiv32", "eval_rorv64", "eval_umulh64",
		"eval_fadd64", "eval_cnt64", "add_with_carry_64", "cond_holds",
		"decode", "encode", "step_scalar", "step_word",
	} {
		if _, ok := spec.Funcs[need]; !ok {
			return nil, fmt.Errorf("isa/arm64: parsed specification missing required Oak function %q", need)
		}
	}
	return spec, nil
}

// InsnClass identifies one of the 43 pairwise-disjoint ARMv8-A A64 encoding
// classes defined in isa/arm64/state.oak and isa/arm64/decode.oak.
type InsnClass uint8

const (
	ClassUnknown InsnClass = iota
	ClassAddSubReg
	ClassAddSubExt
	ClassLogicalReg
	ClassDp2Src
	ClassDp1Src
	ClassDp3Src
	ClassAddSubImm
	ClassLogicalImm
	ClassMoveWide
	ClassBitfield
	ClassExtract
	ClassCondSel
	ClassCondCmp
	ClassPcRel
	ClassBranchImm
	ClassBranchCond
	ClassCompareBranch
	ClassTestBranch
	ClassBranchReg
	ClassException
	ClassNop
	ClassBarrier
	ClassLoadStoreUoff
	ClassLoadStoreImm9
	ClassLoadStoreReg
	ClassLoadStorePair
	ClassLoadStoreExcl
	ClassSimdThreeSame
	ClassSimdTwoMisc
	ClassSimdPairwise
	ClassSimdAcross
	ClassSimdCopy
	ClassSimdExt
	ClassSimdTbl
	ClassSimdModImm
	ClassSimdShiftImm
	ClassFp1Src
	ClassFp2Src
	ClassFpCmp
	ClassFpIntConv
	ClassLoadStoreFpUoff
	ClassLoadStoreFpReg
	ClassLoadStoreFpPair
)

// AllClasses lists all 43 pairwise-disjoint instruction classes in decode order.
var AllClasses = []InsnClass{
	ClassAddSubReg,
	ClassAddSubExt,
	ClassLogicalReg,
	ClassDp2Src,
	ClassDp1Src,
	ClassDp3Src,
	ClassAddSubImm,
	ClassLogicalImm,
	ClassMoveWide,
	ClassBitfield,
	ClassExtract,
	ClassCondSel,
	ClassCondCmp,
	ClassPcRel,
	ClassBranchImm,
	ClassBranchCond,
	ClassCompareBranch,
	ClassTestBranch,
	ClassBranchReg,
	ClassException,
	ClassNop,
	ClassBarrier,
	ClassLoadStoreUoff,
	ClassLoadStoreImm9,
	ClassLoadStoreReg,
	ClassLoadStorePair,
	ClassLoadStoreExcl,
	ClassSimdThreeSame,
	ClassSimdTwoMisc,
	ClassSimdPairwise,
	ClassSimdAcross,
	ClassSimdCopy,
	ClassSimdExt,
	ClassSimdTbl,
	ClassSimdModImm,
	ClassSimdShiftImm,
	ClassFp1Src,
	ClassFp2Src,
	ClassFpCmp,
	ClassFpIntConv,
	ClassLoadStoreFpUoff,
	ClassLoadStoreFpReg,
	ClassLoadStoreFpPair,
}

func (c InsnClass) String() string {
	switch c {
	case ClassAddSubReg:
		return "AddSubReg"
	case ClassAddSubExt:
		return "AddSubExt"
	case ClassLogicalReg:
		return "LogicalReg"
	case ClassDp2Src:
		return "Dp2Src"
	case ClassDp1Src:
		return "Dp1Src"
	case ClassDp3Src:
		return "Dp3Src"
	case ClassAddSubImm:
		return "AddSubImm"
	case ClassLogicalImm:
		return "LogicalImm"
	case ClassMoveWide:
		return "MoveWide"
	case ClassBitfield:
		return "Bitfield"
	case ClassExtract:
		return "Extract"
	case ClassCondSel:
		return "CondSel"
	case ClassCondCmp:
		return "CondCmp"
	case ClassPcRel:
		return "PcRel"
	case ClassBranchImm:
		return "BranchImm"
	case ClassBranchCond:
		return "BranchCond"
	case ClassCompareBranch:
		return "CompareBranch"
	case ClassTestBranch:
		return "TestBranch"
	case ClassBranchReg:
		return "BranchReg"
	case ClassException:
		return "Exception"
	case ClassNop:
		return "Nop"
	case ClassBarrier:
		return "Barrier"
	case ClassLoadStoreUoff:
		return "LoadStoreUoff"
	case ClassLoadStoreImm9:
		return "LoadStoreImm9"
	case ClassLoadStoreReg:
		return "LoadStoreReg"
	case ClassLoadStorePair:
		return "LoadStorePair"
	case ClassLoadStoreExcl:
		return "LoadStoreExcl"
	case ClassSimdThreeSame:
		return "SimdThreeSame"
	case ClassSimdTwoMisc:
		return "SimdTwoMisc"
	case ClassSimdPairwise:
		return "SimdPairwise"
	case ClassSimdAcross:
		return "SimdAcross"
	case ClassSimdCopy:
		return "SimdCopy"
	case ClassSimdExt:
		return "SimdExt"
	case ClassSimdTbl:
		return "SimdTbl"
	case ClassSimdModImm:
		return "SimdModImm"
	case ClassSimdShiftImm:
		return "SimdShiftImm"
	case ClassFp1Src:
		return "Fp1Src"
	case ClassFp2Src:
		return "Fp2Src"
	case ClassFpCmp:
		return "FpCmp"
	case ClassFpIntConv:
		return "FpIntConv"
	case ClassLoadStoreFpUoff:
		return "LoadStoreFpUoff"
	case ClassLoadStoreFpReg:
		return "LoadStoreFpReg"
	case ClassLoadStoreFpPair:
		return "LoadStoreFpPair"
	default:
		return "Unknown"
	}
}

// DecodedInsn represents one 32-bit A64 machine word decoded through the exact
// 43-class bit layout of isa/arm64/decode.oak.
type DecodedInsn struct {
	Class    InsnClass
	Word     uint32
	Mnemonic string

	SF     uint8
	Op     uint8
	S      uint8
	Sh     uint8
	Opc    uint8
	Op2    uint8
	Op31   uint8
	O0     uint8
	O2     uint8
	N      uint8
	Shift  uint8
	Option uint8
	HW     uint8
	Immr   uint8
	Imms   uint8
	Imm3   uint8
	Imm4   uint8
	Imm5   uint8
	Imm6   uint8
	Imm7   uint8
	Imm8   uint8
	Imm9   uint16
	Imm12  uint16
	Imm14  uint16
	Imm16  uint16
	Imm19  uint32
	Imm21  uint32
	Imm26  uint32
	Rd     uint8
	Rn     uint8
	Rm     uint8
	Ra     uint8
	Rt     uint8
	Rt2    uint8
	Rs     uint8
	Cond   uint8
	NZCV   uint8
	IsImm  uint8
	RmImm5 uint8
	IsPage uint8
	IsLink uint8
	IsNZ   uint8
	BitPos uint8
	IsBrk  uint8
	CRm    uint8
	Size   uint8
	Mode   uint8
	Scale  uint8
	IsLoad uint8
	Q      uint8
	U      uint8
	Len    uint8
	CMode  uint8
	Immh   uint8
	Immb   uint8
	FType  uint8
	RMode  uint8
	IsZero uint8
}

func bitU8(w uint32, pos uint) uint8   { return uint8((w >> pos) & 1) }
func bits2U8(w uint32, pos uint) uint8 { return uint8((w >> pos) & 3) }
func bits3U8(w uint32, pos uint) uint8 { return uint8((w >> pos) & 7) }
func bits4U8(w uint32, pos uint) uint8 { return uint8((w >> pos) & 15) }
func bits5U8(w uint32, pos uint) uint8 { return uint8((w >> pos) & 31) }
func bits6U8(w uint32, pos uint) uint8 { return uint8((w >> pos) & 63) }

// DecodeWord decodes a 32-bit ARMv8-A A64 machine word using the exact
// pairwise-disjoint predicates and field extractions of isa/arm64/decode.oak.
// Checked against the compiled Oak decode.oak over all 43 classes, all census
// forms, and PRNG words in TestDecodeWordMatchesCompiledOakDecoder.
func DecodeWord(word uint32) (DecodedInsn, bool) {
	// 1. AddSubReg
	if (word&0x1F200000) == 0x0B000000 && bits2U8(word, 22) < 3 && (bitU8(word, 31) == 1 || bitU8(word, 15) == 0) {
		op, s, rd, rn := bitU8(word, 30), bitU8(word, 29), bits5U8(word, 0), bits5U8(word, 5)
		mn := "add"
		switch {
		case op == 0 && s == 1 && rd == 31:
			mn = "cmn"
		case op == 0 && s == 1:
			mn = "adds"
		case op == 1 && s == 1 && rd == 31:
			mn = "cmp"
		case op == 1 && s == 1 && rn == 31:
			mn = "negs"
		case op == 1 && s == 1:
			mn = "subs"
		case op == 1 && rn == 31:
			mn = "neg"
		case op == 1:
			mn = "sub"
		}
		return DecodedInsn{
			Class: ClassAddSubReg, Word: word, Mnemonic: mn,
			SF: bitU8(word, 31), Op: op, S: s,
			Shift: bits2U8(word, 22), Rm: bits5U8(word, 16),
			Imm6: bits6U8(word, 10), Rn: rn, Rd: rd,
		}, true
	}

	// 2. AddSubExt
	if (word&0x1FE00000) == 0x0B200000 && bits3U8(word, 10) <= 4 {
		op, s, rd := bitU8(word, 30), bitU8(word, 29), bits5U8(word, 0)
		mn := "add"
		switch {
		case op == 0 && s == 1 && rd == 31:
			mn = "cmn"
		case op == 0 && s == 1:
			mn = "adds"
		case op == 1 && s == 1 && rd == 31:
			mn = "cmp"
		case op == 1 && s == 1:
			mn = "subs"
		case op == 1:
			mn = "sub"
		}
		return DecodedInsn{
			Class: ClassAddSubExt, Word: word, Mnemonic: mn,
			SF: bitU8(word, 31), Op: op, S: s,
			Rm: bits5U8(word, 16), Option: bits3U8(word, 13),
			Imm3: bits3U8(word, 10), Rn: bits5U8(word, 5), Rd: rd,
		}, true
	}

	// 3. LogicalReg
	if (word&0x1F000000) == 0x0A000000 && (bitU8(word, 31) == 1 || bitU8(word, 15) == 0) {
		opc, n, rn, rd := bits2U8(word, 29), bitU8(word, 21), bits5U8(word, 5), bits5U8(word, 0)
		mnTable := [4][2]string{
			{"and", "bic"},
			{"orr", "orn"},
			{"eor", "eon"},
			{"ands", "bics"},
		}
		mn := mnTable[opc][n]
		if opc == 1 && n == 0 && rn == 31 && bits2U8(word, 22) == 0 && bits6U8(word, 10) == 0 {
			mn = "mov"
		} else if opc == 1 && n == 1 && rn == 31 {
			mn = "mvn"
		} else if opc == 3 && n == 0 && rd == 31 {
			mn = "tst"
		}
		return DecodedInsn{
			Class: ClassLogicalReg, Word: word, Mnemonic: mn,
			SF: bitU8(word, 31), Opc: opc, Shift: bits2U8(word, 22), N: n,
			Rm: bits5U8(word, 16), Imm6: bits6U8(word, 10), Rn: rn, Rd: rd,
		}, true
	}

	// 4. Dp2Src
	if opc := bits6U8(word, 10); (word&0x7FE00000) == 0x1AC00000 && (opc == 2 || opc == 3 || (opc >= 8 && opc <= 11)) {
		mn := map[uint8]string{2: "udiv", 3: "sdiv", 8: "lsl", 9: "lsr", 10: "asr", 11: "ror"}[opc]
		return DecodedInsn{
			Class: ClassDp2Src, Word: word, Mnemonic: mn,
			SF: bitU8(word, 31), Opc: opc,
			Rm: bits5U8(word, 16), Rn: bits5U8(word, 5), Rd: bits5U8(word, 0),
		}, true
	}

	// 5. Dp1Src
	if sf, opc := bitU8(word, 31), bits6U8(word, 10); (word&0x7FFF0000) == 0x5AC00000 && opc <= 5 && !(sf == 0 && opc == 3) {
		mn := []string{"rbit", "rev16", "rev32", "rev", "clz", "cls"}[opc]
		if sf == 0 && opc == 2 {
			mn = "rev"
		}
		return DecodedInsn{
			Class: ClassDp1Src, Word: word, Mnemonic: mn,
			SF: sf, Opc: opc, Rn: bits5U8(word, 5), Rd: bits5U8(word, 0),
		}, true
	}

	// 6. Dp3Src
	if sf, op31, o0, ra := bitU8(word, 31), bits3U8(word, 21), bitU8(word, 15), bits5U8(word, 10); (word&0x7F000000) == 0x1B000000 &&
		(op31 == 0 || ((op31 == 1 || op31 == 5) && sf == 1) || ((op31 == 2 || op31 == 6) && sf == 1 && o0 == 0 && ra == 31)) {
		mn := "madd"
		switch op31 {
		case 0:
			if ra == 31 && o0 == 0 {
				mn = "mul"
			} else if ra == 31 && o0 == 1 {
				mn = "mneg"
			} else if o0 == 1 {
				mn = "msub"
			}
		case 1:
			if o0 == 1 {
				mn = "smsubl"
			} else if ra == 31 {
				mn = "smull"
			} else {
				mn = "smaddl"
			}
		case 2:
			mn = "smulh"
		case 5:
			if o0 == 1 {
				mn = "umsubl"
			} else if ra == 31 {
				mn = "umull"
			} else {
				mn = "umaddl"
			}
		case 6:
			mn = "umulh"
		}
		return DecodedInsn{
			Class: ClassDp3Src, Word: word, Mnemonic: mn,
			SF: sf, Op31: op31, O0: o0,
			Rm: bits5U8(word, 16), Ra: ra, Rn: bits5U8(word, 5), Rd: bits5U8(word, 0),
		}, true
	}

	// 7. AddSubImm
	if (word & 0x1F800000) == 0x11000000 {
		op, s, rd := bitU8(word, 30), bitU8(word, 29), bits5U8(word, 0)
		mn := "add"
		switch {
		case op == 0 && s == 1 && rd == 31:
			mn = "cmn"
		case op == 0 && s == 1:
			mn = "adds"
		case op == 1 && s == 1 && rd == 31:
			mn = "cmp"
		case op == 1 && s == 1:
			mn = "subs"
		case op == 1:
			mn = "sub"
		}
		return DecodedInsn{
			Class: ClassAddSubImm, Word: word, Mnemonic: mn,
			SF: bitU8(word, 31), Op: op, S: s, Sh: bitU8(word, 22),
			Imm12: uint16((word >> 10) & 0xFFF), Rn: bits5U8(word, 5), Rd: rd,
		}, true
	}

	// 8. LogicalImm
	if (word&0x1F800000) == 0x12000000 && !(bitU8(word, 31) == 0 && bitU8(word, 22) == 1) {
		opc, rd := bits2U8(word, 29), bits5U8(word, 0)
		mn := []string{"and", "orr", "eor", "ands"}[opc]
		if opc == 3 && rd == 31 {
			mn = "tst"
		}
		return DecodedInsn{
			Class: ClassLogicalImm, Word: word, Mnemonic: mn,
			SF: bitU8(word, 31), Opc: opc, N: bitU8(word, 22),
			Immr: bits6U8(word, 16), Imms: bits6U8(word, 10),
			Rn: bits5U8(word, 5), Rd: rd,
		}, true
	}

	// 9. MoveWide
	if sf, opc, hw := bitU8(word, 31), bits2U8(word, 29), bits2U8(word, 21); (word&0x1F800000) == 0x12800000 && opc != 1 && (sf == 1 || hw < 2) {
		mn := map[uint8]string{0: "movn", 2: "movz", 3: "movk"}[opc]
		return DecodedInsn{
			Class: ClassMoveWide, Word: word, Mnemonic: mn,
			SF: sf, Opc: opc, HW: hw,
			Imm16: uint16((word >> 5) & 0xFFFF), Rd: bits5U8(word, 0),
		}, true
	}

	// 10. Bitfield
	if sf, opc, nBit, immr, imms := bitU8(word, 31), bits2U8(word, 29), bitU8(word, 22), bits6U8(word, 16), bits6U8(word, 10); (word&0x1F800000) == 0x13000000 &&
		opc < 3 && nBit == sf && (sf == 1 || (immr < 32 && imms < 32)) {
		mn := []string{"sbfm", "bfm", "ubfm"}[opc]
		maxBit := uint8(31)
		if sf == 1 {
			maxBit = 63
		}
		switch opc {
		case 0:
			switch {
			case immr == 0 && imms == 7:
				mn = "sxtb"
			case immr == 0 && imms == 15:
				mn = "sxth"
			case sf == 1 && immr == 0 && imms == 31:
				mn = "sxtw"
			case imms == maxBit:
				mn = "asr"
			case imms >= immr:
				mn = "sbfx"
			default:
				mn = "sbfiz"
			}
		case 1:
			if bits5U8(word, 5) == 31 {
				mn = "bfc"
			} else if imms >= immr {
				mn = "bfxil"
			} else {
				mn = "bfi"
			}
		case 2:
			switch {
			case immr == 0 && imms == 7:
				mn = "uxtb"
			case immr == 0 && imms == 15:
				mn = "uxth"
			case imms == maxBit:
				mn = "lsr"
			case imms+1 == immr:
				mn = "lsl"
			case imms >= immr:
				mn = "ubfx"
			default:
				mn = "ubfiz"
			}
		}
		return DecodedInsn{
			Class: ClassBitfield, Word: word, Mnemonic: mn,
			SF: sf, Opc: opc, Immr: immr, Imms: imms,
			Rn: bits5U8(word, 5), Rd: bits5U8(word, 0),
		}, true
	}

	// 11. Extract
	if sf, nBit, imms := bitU8(word, 31), bitU8(word, 22), bits6U8(word, 10); (word&0x7FA00000) == 0x13800000 &&
		nBit == sf && (sf == 1 || imms < 32) {
		rn, rm := bits5U8(word, 5), bits5U8(word, 16)
		mn := "extr"
		if rn == rm {
			mn = "ror"
		}
		return DecodedInsn{
			Class: ClassExtract, Word: word, Mnemonic: mn,
			SF: sf, Rm: rm, Imms: imms, Rn: rn, Rd: bits5U8(word, 0),
		}, true
	}

	// 12. CondSel
	if (word & 0x3FE00800) == 0x1A800000 {
		op, op2 := bitU8(word, 30), bitU8(word, 10)
		mn := [2][2]string{{"csel", "csinc"}, {"csinv", "csneg"}}[op][op2]
		return DecodedInsn{
			Class: ClassCondSel, Word: word, Mnemonic: mn,
			SF: bitU8(word, 31), Op: op, Op2: op2,
			Rm: bits5U8(word, 16), Cond: bits4U8(word, 12),
			Rn: bits5U8(word, 5), Rd: bits5U8(word, 0),
		}, true
	}

	// 13. CondCmp
	if (word & 0x3FE00410) == 0x3A400000 {
		op := bitU8(word, 30)
		mn := "ccmn"
		if op == 1 {
			mn = "ccmp"
		}
		return DecodedInsn{
			Class: ClassCondCmp, Word: word, Mnemonic: mn,
			SF: bitU8(word, 31), Op: op, IsImm: bitU8(word, 11),
			RmImm5: bits5U8(word, 16), Cond: bits4U8(word, 12),
			Rn: bits5U8(word, 5), NZCV: bits4U8(word, 0),
		}, true
	}

	// 14. PcRel
	if (word & 0x1F000000) == 0x10000000 {
		isPage := bitU8(word, 31)
		mn := "adr"
		if isPage == 1 {
			mn = "adrp"
		}
		imm21 := (((word >> 5) & 0x7FFFF) << 2) | ((word >> 29) & 3)
		return DecodedInsn{
			Class: ClassPcRel, Word: word, Mnemonic: mn,
			IsPage: isPage, Imm21: imm21, Rd: bits5U8(word, 0),
		}, true
	}

	// 15. BranchImm
	if (word & 0x7C000000) == 0x14000000 {
		isLink := bitU8(word, 31)
		mn := "b"
		if isLink == 1 {
			mn = "bl"
		}
		return DecodedInsn{
			Class: ClassBranchImm, Word: word, Mnemonic: mn,
			IsLink: isLink, Imm26: word & 0x03FFFFFF,
		}, true
	}

	// 16. BranchCond
	if (word & 0xFF000010) == 0x54000000 {
		return DecodedInsn{
			Class: ClassBranchCond, Word: word, Mnemonic: "b.cond",
			Imm19: (word >> 5) & 0x7FFFF, Cond: bits4U8(word, 0),
		}, true
	}

	// 17. CompareBranch
	if (word & 0x7E000000) == 0x34000000 {
		isNZ := bitU8(word, 24)
		mn := "cbz"
		if isNZ == 1 {
			mn = "cbnz"
		}
		return DecodedInsn{
			Class: ClassCompareBranch, Word: word, Mnemonic: mn,
			SF: bitU8(word, 31), IsNZ: isNZ,
			Imm19: (word >> 5) & 0x7FFFF, Rt: bits5U8(word, 0),
		}, true
	}

	// 18. TestBranch
	if (word & 0x7E000000) == 0x36000000 {
		isNZ := bitU8(word, 24)
		mn := "tbz"
		if isNZ == 1 {
			mn = "tbnz"
		}
		return DecodedInsn{
			Class: ClassTestBranch, Word: word, Mnemonic: mn,
			IsNZ: isNZ, BitPos: (bitU8(word, 31) << 5) | bits5U8(word, 19),
			Imm14: uint16((word >> 5) & 0x3FFF), Rt: bits5U8(word, 0),
		}, true
	}

	// 19. BranchReg
	if (word&0xFF9FFC1F) == 0xD61F0000 && bits2U8(word, 21) < 3 {
		opc := bits2U8(word, 21)
		mn := []string{"br", "blr", "ret"}[opc]
		return DecodedInsn{
			Class: ClassBranchReg, Word: word, Mnemonic: mn,
			Opc: opc, Rn: bits5U8(word, 5),
		}, true
	}

	// 20. Exception
	if (word&0xFFE0001F) == 0xD4000001 || (word&0xFFE0001F) == 0xD4200000 {
		isBrk := bitU8(word, 21)
		mn := "svc"
		if isBrk == 1 {
			mn = "brk"
		}
		return DecodedInsn{
			Class: ClassException, Word: word, Mnemonic: mn,
			IsBrk: isBrk, Imm16: uint16((word >> 5) & 0xFFFF),
		}, true
	}

	// 21. Nop
	if word == 0xD503201F {
		return DecodedInsn{Class: ClassNop, Word: word, Mnemonic: "nop"}, true
	}

	// 22. Barrier
	if (word & 0xFFFFF0FF) == 0xD50330BF {
		return DecodedInsn{
			Class: ClassBarrier, Word: word, Mnemonic: "dmb",
			CRm: bits4U8(word, 8),
		}, true
	}

	// 23. LoadStoreUoff
	if sz, opc := bits2U8(word, 30), bits2U8(word, 22); (word&0x3F000000) == 0x39000000 &&
		(sz <= 1 || (sz == 2 && opc <= 2) || (sz == 3 && opc <= 1)) {
		mn := lsMnemonic(sz, opc)
		return DecodedInsn{
			Class: ClassLoadStoreUoff, Word: word, Mnemonic: mn,
			Size: sz, Opc: opc, Imm12: uint16((word >> 10) & 0xFFF),
			Rn: bits5U8(word, 5), Rt: bits5U8(word, 0),
		}, true
	}

	// 24. LoadStoreImm9
	if mode := bits2U8(word, 10); (word&0x3FA00000) == 0x38000000 && (mode == 0 || mode == 1 || mode == 3) {
		sz, opc := bits2U8(word, 30), bitU8(word, 22)
		mn := lsMnemonic(sz, opc)
		if mode == 0 {
			if opc == 0 {
				mn = []string{"sturb", "sturh", "stur", "stur"}[sz]
			} else {
				mn = []string{"ldurb", "ldurh", "ldur", "ldur"}[sz]
			}
		}
		return DecodedInsn{
			Class: ClassLoadStoreImm9, Word: word, Mnemonic: mn,
			Size: sz, Opc: opc, Mode: mode,
			Imm9: uint16((word >> 12) & 0x1FF), Rn: bits5U8(word, 5), Rt: bits5U8(word, 0),
		}, true
	}

	// 25. LoadStoreReg
	if (word & 0x3FA04C00) == 0x38204800 {
		sz, opc := bits2U8(word, 30), bitU8(word, 22)
		return DecodedInsn{
			Class: ClassLoadStoreReg, Word: word, Mnemonic: lsMnemonic(sz, opc),
			Size: sz, Opc: opc, Rm: bits5U8(word, 16),
			Option: bits3U8(word, 13), Scale: bitU8(word, 12),
			Rn: bits5U8(word, 5), Rt: bits5U8(word, 0),
		}, true
	}

	// 26. LoadStorePair
	if (word & 0x7F800000) == 0x29000000 {
		isLoad := bitU8(word, 22)
		mn := "stp"
		if isLoad == 1 {
			mn = "ldp"
		}
		return DecodedInsn{
			Class: ClassLoadStorePair, Word: word, Mnemonic: mn,
			SF: bitU8(word, 31), IsLoad: isLoad,
			Imm7: uint8((word >> 15) & 127), Rt2: bits5U8(word, 10),
			Rn: bits5U8(word, 5), Rt: bits5U8(word, 0),
		}, true
	}

	// 27. LoadStoreExcl
	if o2, isLoad, rs, o0 := bitU8(word, 23), bitU8(word, 22), bits5U8(word, 16), bitU8(word, 15); (word&0xBF207C00) == 0x88007C00 &&
		((o2 == 0 && isLoad == 0) || (o2 == 0 && isLoad == 1 && rs == 31) || (o2 == 1 && o0 == 1 && rs == 31)) {
		mn := "stxr"
		switch {
		case o2 == 1 && isLoad == 1:
			mn = "ldar"
		case o2 == 1 && isLoad == 0:
			mn = "stlr"
		case o2 == 0 && isLoad == 1 && o0 == 1:
			mn = "ldaxr"
		case o2 == 0 && isLoad == 1 && o0 == 0:
			mn = "ldxr"
		case o2 == 0 && isLoad == 0 && o0 == 1:
			mn = "stlxr"
		}
		return DecodedInsn{
			Class: ClassLoadStoreExcl, Word: word, Mnemonic: mn,
			SF: bitU8(word, 30), O2: o2, IsLoad: isLoad, O0: o0,
			Rs: rs, Rn: bits5U8(word, 5), Rt: bits5U8(word, 0),
		}, true
	}

	// 28. SimdThreeSame
	if q, u, sz, opc := bitU8(word, 30), bitU8(word, 29), bits2U8(word, 22), bits5U8(word, 11); (word&0x9F200400) == 0x0E200400 &&
		((opc == 3 && (u == 0 || sz == 0)) ||
			(opc == 16 && (sz < 3 || q == 1)) ||
			(opc == 17 && u == 1 && (sz < 3 || q == 1)) ||
			((opc == 13 || opc == 12) && u == 1 && sz < 3) ||
			((opc == 5 || opc == 1) && u == 1 && (sz < 3 || q == 1))) {
		mn := "add"
		switch opc {
		case 3:
			if u == 1 {
				mn = "eor"
			} else {
				mn = []string{"and", "bic", "orr", "orn"}[sz]
			}
		case 16:
			if u == 1 {
				mn = "sub"
			}
		case 17:
			mn = "cmeq"
		case 13:
			mn = "umin"
		case 12:
			mn = "umax"
		case 5:
			mn = "uqsub"
		case 1:
			mn = "uqadd"
		}
		return DecodedInsn{
			Class: ClassSimdThreeSame, Word: word, Mnemonic: mn,
			Q: q, U: u, Size: sz, Rm: bits5U8(word, 16), Opc: opc,
			Rn: bits5U8(word, 5), Rd: bits5U8(word, 0),
		}, true
	}

	// 29. SimdTwoMisc
	if u, sz, opc := bitU8(word, 29), bits2U8(word, 22), bits5U8(word, 12); (word&0x9F3E0C00) == 0x0E200800 && u == 0 && sz == 0 && opc == 5 {
		return DecodedInsn{
			Class: ClassSimdTwoMisc, Word: word, Mnemonic: "cnt",
			Q: bitU8(word, 30), U: u, Size: sz, Opc: opc,
			Rn: bits5U8(word, 5), Rd: bits5U8(word, 0),
		}, true
	}

	// 30. SimdPairwise
	if (word&0xDF3FFC00) == 0x5E31B800 && bitU8(word, 29) == 0 && bits2U8(word, 22) == 3 {
		return DecodedInsn{
			Class: ClassSimdPairwise, Word: word, Mnemonic: "addp",
			U: 0, Size: 3, Rn: bits5U8(word, 5), Rd: bits5U8(word, 0),
		}, true
	}

	// 31. SimdAcross
	if q, u, sz, opc := bitU8(word, 30), bitU8(word, 29), bits2U8(word, 22), bits5U8(word, 12); (word&0x9F3E0C00) == 0x0E300800 &&
		sz < 3 && !(sz == 2 && q == 0) && ((u == 0 && opc == 27) || (u == 1 && (opc == 10 || opc == 26 || opc == 3))) {
		mn := map[uint8]string{27: "addv", 10: "umaxv", 26: "uminv", 3: "uaddlv"}[opc]
		return DecodedInsn{
			Class: ClassSimdAcross, Word: word, Mnemonic: mn,
			Q: q, U: u, Size: sz, Opc: opc,
			Rn: bits5U8(word, 5), Rd: bits5U8(word, 0),
		}, true
	}

	// 32. SimdCopy
	if q, imm5, imm4 := bitU8(word, 30), bits5U8(word, 16), bits4U8(word, 11); (word & 0xBFE08400) == 0x0E000400 {
		isDup := imm4 == 1 && (imm5 == 1 || imm5 == 2 || imm5 == 4 || (imm5 == 8 && q == 1))
		isUmov := imm4 == 7 &&
			(((imm5&1) == 1 && q == 0) ||
				((imm5&3) == 2 && q == 0) ||
				((imm5&7) == 4 && q == 0) ||
				((imm5&15) == 8 && q == 1))
		isSmov := imm4 == 5 &&
			((imm5&1) == 1 || (imm5&3) == 2 || ((imm5&7) == 4 && q == 1))
		if isDup || isUmov || isSmov {
			mn := "dup"
			if isUmov {
				mn = "umov"
			} else if isSmov {
				mn = "smov"
			}
			return DecodedInsn{
				Class: ClassSimdCopy, Word: word, Mnemonic: mn,
				Q: q, Imm5: imm5, Imm4: imm4,
				Rn: bits5U8(word, 5), Rd: bits5U8(word, 0),
			}, true
		}
	}

	// 33. SimdExt
	if q, imm4 := bitU8(word, 30), bits4U8(word, 11); (word&0xBFE08400) == 0x2E000000 && (q == 1 || imm4 < 8) {
		return DecodedInsn{
			Class: ClassSimdExt, Word: word, Mnemonic: "ext",
			Q: q, Rm: bits5U8(word, 16), Imm4: imm4,
			Rn: bits5U8(word, 5), Rd: bits5U8(word, 0),
		}, true
	}

	// 34. SimdTbl
	if (word&0xBFE09C00) == 0x0E000000 && bits2U8(word, 13) == 0 {
		return DecodedInsn{
			Class: ClassSimdTbl, Word: word, Mnemonic: "tbl",
			Q: bitU8(word, 30), Rm: bits5U8(word, 16), Len: 0,
			Rn: bits5U8(word, 5), Rd: bits5U8(word, 0),
		}, true
	}

	// 35. SimdModImm
	if op, cmode := bitU8(word, 29), bits4U8(word, 12); (word&0x9FF80C00) == 0x0F000400 &&
		(cmode == 14 || (op == 0 && ((cmode&9) == 0 || (cmode&13) == 8 || cmode == 12 || cmode == 13))) {
		return DecodedInsn{
			Class: ClassSimdModImm, Word: word, Mnemonic: "movi",
			Q: bitU8(word, 30), Op: op, CMode: cmode,
			Imm8: (bits3U8(word, 16) << 5) | bits5U8(word, 5),
			Rd:   bits5U8(word, 0),
		}, true
	}

	// 36. SimdShiftImm
	if q, u, immh, opc := bitU8(word, 30), bitU8(word, 29), bits4U8(word, 19), bits5U8(word, 11); (word&0x9F800400) == 0x0F000400 &&
		immh != 0 && (immh < 8 || q == 1) && (opc == 0 || (opc == 10 && u == 0)) {
		mn := "sshr"
		if opc == 10 {
			mn = "shl"
		} else if u == 1 {
			mn = "ushr"
		}
		return DecodedInsn{
			Class: ClassSimdShiftImm, Word: word, Mnemonic: mn,
			Q: q, U: u, Immh: immh, Immb: bits3U8(word, 16), Opc: opc,
			Rn: bits5U8(word, 5), Rd: bits5U8(word, 0),
		}, true
	}

	// 37. Fp1Src
	if ftype, opc := bits2U8(word, 22), bits6U8(word, 15); (word&0xFF207C00) == 0x1E204000 &&
		ftype <= 1 && (opc <= 3 || (opc == 4 && ftype == 1) || (opc == 5 && ftype == 0)) {
		mn := []string{"fmov", "fabs", "fneg", "fsqrt", "fcvt", "fcvt"}[opc]
		return DecodedInsn{
			Class: ClassFp1Src, Word: word, Mnemonic: mn,
			FType: ftype, Opc: opc, Rn: bits5U8(word, 5), Rd: bits5U8(word, 0),
		}, true
	}

	// 38. Fp2Src
	if ftype, opc := bits2U8(word, 22), bits4U8(word, 12); (word&0xFF200C00) == 0x1E200800 && ftype <= 1 && opc <= 3 {
		mn := []string{"fmul", "fdiv", "fadd", "fsub"}[opc]
		return DecodedInsn{
			Class: ClassFp2Src, Word: word, Mnemonic: mn,
			FType: ftype, Rm: bits5U8(word, 16), Opc: opc,
			Rn: bits5U8(word, 5), Rd: bits5U8(word, 0),
		}, true
	}

	// 39. FpCmp
	if ftype, rm, isZ := bits2U8(word, 22), bits5U8(word, 16), bitU8(word, 3); (word&0xFF20FC17) == 0x1E202000 &&
		ftype <= 1 && (isZ == 0 || rm == 0) {
		return DecodedInsn{
			Class: ClassFpCmp, Word: word, Mnemonic: "fcmp",
			FType: ftype, Rm: rm, Rn: bits5U8(word, 5), IsZero: isZ,
		}, true
	}

	// 40. FpIntConv
	if sf, ftype, rmode, opc := bitU8(word, 31), bits2U8(word, 22), bits2U8(word, 19), bits3U8(word, 16); (word&0x7F20FC00) == 0x1E200000 &&
		ftype <= 1 &&
		((rmode == 3 && (opc == 0 || opc == 1)) ||
			(rmode == 0 && (opc == 2 || opc == 3)) ||
			(rmode == 0 && (opc == 6 || opc == 7) && sf == ftype)) {
		mn := "fmov"
		switch opc {
		case 0:
			mn = "fcvtzs"
		case 1:
			mn = "fcvtzu"
		case 2:
			mn = "scvtf"
		case 3:
			mn = "ucvtf"
		}
		return DecodedInsn{
			Class: ClassFpIntConv, Word: word, Mnemonic: mn,
			SF: sf, FType: ftype, RMode: rmode, Opc: opc,
			Rn: bits5U8(word, 5), Rd: bits5U8(word, 0),
		}, true
	}

	// 41. LoadStoreFpUoff
	if sz, opc := bits2U8(word, 30), bits2U8(word, 22); (word&0x3F000000) == 0x3D000000 && (opc <= 1 || sz == 0) {
		mn := "str"
		if (opc & 1) == 1 {
			mn = "ldr"
		}
		return DecodedInsn{
			Class: ClassLoadStoreFpUoff, Word: word, Mnemonic: mn,
			Size: sz, Opc: opc, Imm12: uint16((word >> 10) & 0xFFF),
			Rn: bits5U8(word, 5), Rt: bits5U8(word, 0),
		}, true
	}

	// 42. LoadStoreFpReg
	if sz, opc := bits2U8(word, 30), bits2U8(word, 22); (word&0x3F204C00) == 0x3C204800 && (opc <= 1 || sz == 0) {
		mn := "str"
		if (opc & 1) == 1 {
			mn = "ldr"
		}
		return DecodedInsn{
			Class: ClassLoadStoreFpReg, Word: word, Mnemonic: mn,
			Size: sz, Opc: opc, Rm: bits5U8(word, 16),
			Option: bits3U8(word, 13), Scale: bitU8(word, 12),
			Rn: bits5U8(word, 5), Rt: bits5U8(word, 0),
		}, true
	}

	// 43. LoadStoreFpPair
	if opc := bits2U8(word, 30); (word&0x3F800000) == 0x2D000000 && opc < 3 {
		isLoad := bitU8(word, 22)
		mn := "stp"
		if isLoad == 1 {
			mn = "ldp"
		}
		return DecodedInsn{
			Class: ClassLoadStoreFpPair, Word: word, Mnemonic: mn,
			Opc: opc, IsLoad: isLoad, Imm7: uint8((word >> 15) & 127),
			Rt2: bits5U8(word, 10), Rn: bits5U8(word, 5), Rt: bits5U8(word, 0),
		}, true
	}

	return DecodedInsn{Class: ClassUnknown, Word: word}, false
}

func lsMnemonic(sz, opc uint8) string {
	switch sz {
	case 0:
		switch opc {
		case 0:
			return "strb"
		case 1:
			return "ldrb"
		default:
			return "ldrsb"
		}
	case 1:
		switch opc {
		case 0:
			return "strh"
		case 1:
			return "ldrh"
		default:
			return "ldrsh"
		}
	case 2:
		switch opc {
		case 0:
			return "str"
		case 1:
			return "ldr"
		default:
			return "ldrsw"
		}
	default:
		if opc == 0 {
			return "str"
		}
		return "ldr"
	}
}

// EncodeInsn re-encodes a DecodedInsn into a 32-bit A64 machine word using the
// exact bit layouts of isa/arm64/encode.oak.
func EncodeInsn(d DecodedInsn) (uint32, bool) {
	switch d.Class {
	case ClassAddSubReg:
		sf := uint32(d.SF & 1)
		imMask := uint8(31)
		if sf == 1 {
			imMask = 63
		}
		return 0x0B000000 | (sf << 31) | (uint32(d.Op&1) << 30) | (uint32(d.S&1) << 29) |
			(uint32(d.Shift&3) << 22) | (uint32(d.Rm&31) << 16) | (uint32(d.Imm6&imMask) << 10) |
			(uint32(d.Rn&31) << 5) | uint32(d.Rd&31), true
	case ClassAddSubExt:
		return 0x0B200000 | (uint32(d.SF&1) << 31) | (uint32(d.Op&1) << 30) | (uint32(d.S&1) << 29) |
			(uint32(d.Rm&31) << 16) | (uint32(d.Option&7) << 13) | (uint32(d.Imm3&7) << 10) |
			(uint32(d.Rn&31) << 5) | uint32(d.Rd&31), true
	case ClassLogicalReg:
		sf := uint32(d.SF & 1)
		imMask := uint8(31)
		if sf == 1 {
			imMask = 63
		}
		return 0x0A000000 | (sf << 31) | (uint32(d.Opc&3) << 29) | (uint32(d.Shift&3) << 22) |
			(uint32(d.N&1) << 21) | (uint32(d.Rm&31) << 16) | (uint32(d.Imm6&imMask) << 10) |
			(uint32(d.Rn&31) << 5) | uint32(d.Rd&31), true
	case ClassDp2Src:
		return 0x1AC00000 | (uint32(d.SF&1) << 31) | (uint32(d.Rm&31) << 16) |
			(uint32(d.Opc&63) << 10) | (uint32(d.Rn&31) << 5) | uint32(d.Rd&31), true
	case ClassDp1Src:
		return 0x5AC00000 | (uint32(d.SF&1) << 31) | (uint32(d.Opc&63) << 10) |
			(uint32(d.Rn&31) << 5) | uint32(d.Rd&31), true
	case ClassDp3Src:
		return 0x1B000000 | (uint32(d.SF&1) << 31) | (uint32(d.Op31&7) << 21) |
			(uint32(d.Rm&31) << 16) | (uint32(d.O0&1) << 15) | (uint32(d.Ra&31) << 10) |
			(uint32(d.Rn&31) << 5) | uint32(d.Rd&31), true
	case ClassAddSubImm:
		return 0x11000000 | (uint32(d.SF&1) << 31) | (uint32(d.Op&1) << 30) | (uint32(d.S&1) << 29) |
			(uint32(d.Sh&1) << 22) | (uint32(d.Imm12&0xFFF) << 10) | (uint32(d.Rn&31) << 5) | uint32(d.Rd&31), true
	case ClassLogicalImm:
		sf := uint32(d.SF & 1)
		nBit := uint32(0)
		if sf == 1 {
			nBit = uint32(d.N & 1)
		}
		return 0x12000000 | (sf << 31) | (uint32(d.Opc&3) << 29) | (nBit << 22) |
			(uint32(d.Immr&63) << 16) | (uint32(d.Imms&63) << 10) | (uint32(d.Rn&31) << 5) | uint32(d.Rd&31), true
	case ClassMoveWide:
		sf := uint32(d.SF & 1)
		hwMask := uint8(1)
		if sf == 1 {
			hwMask = 3
		}
		return 0x12800000 | (sf << 31) | (uint32(d.Opc&3) << 29) | (uint32(d.HW&hwMask) << 21) |
			(uint32(d.Imm16) << 5) | uint32(d.Rd&31), true
	case ClassBitfield:
		sf := uint32(d.SF & 1)
		imMask := uint8(31)
		if sf == 1 {
			imMask = 63
		}
		return 0x13000000 | (sf << 31) | (uint32(d.Opc&3) << 29) | (sf << 22) |
			(uint32(d.Immr&imMask) << 16) | (uint32(d.Imms&imMask) << 10) | (uint32(d.Rn&31) << 5) | uint32(d.Rd&31), true
	case ClassExtract:
		sf := uint32(d.SF & 1)
		imMask := uint8(31)
		if sf == 1 {
			imMask = 63
		}
		return 0x13800000 | (sf << 31) | (sf << 22) | (uint32(d.Rm&31) << 16) |
			(uint32(d.Imms&imMask) << 10) | (uint32(d.Rn&31) << 5) | uint32(d.Rd&31), true
	case ClassCondSel:
		return 0x1A800000 | (uint32(d.SF&1) << 31) | (uint32(d.Op&1) << 30) | (uint32(d.Rm&31) << 16) |
			(uint32(d.Cond&15) << 12) | (uint32(d.Op2&1) << 10) | (uint32(d.Rn&31) << 5) | uint32(d.Rd&31), true
	case ClassCondCmp:
		return 0x3A400000 | (uint32(d.SF&1) << 31) | (uint32(d.Op&1) << 30) | (uint32(d.RmImm5&31) << 16) |
			(uint32(d.Cond&15) << 12) | (uint32(d.IsImm&1) << 11) | (uint32(d.Rn&31) << 5) | uint32(d.NZCV&15), true
	case ClassPcRel:
		immlo := d.Imm21 & 3
		immhi := (d.Imm21 >> 2) & 0x7FFFF
		return 0x10000000 | (uint32(d.IsPage&1) << 31) | (immlo << 29) | (immhi << 5) | uint32(d.Rd&31), true
	case ClassBranchImm:
		return 0x14000000 | (uint32(d.IsLink&1) << 31) | (d.Imm26 & 0x03FFFFFF), true
	case ClassBranchCond:
		return 0x54000000 | ((d.Imm19 & 0x7FFFF) << 5) | uint32(d.Cond&15), true
	case ClassCompareBranch:
		return 0x34000000 | (uint32(d.SF&1) << 31) | (uint32(d.IsNZ&1) << 24) |
			((d.Imm19 & 0x7FFFF) << 5) | uint32(d.Rt&31), true
	case ClassTestBranch:
		b5 := uint32((d.BitPos >> 5) & 1)
		b40 := uint32(d.BitPos & 31)
		return 0x36000000 | (b5 << 31) | (uint32(d.IsNZ&1) << 24) | (b40 << 19) |
			(uint32(d.Imm14&0x3FFF) << 5) | uint32(d.Rt&31), true
	case ClassBranchReg:
		return 0xD61F0000 | (uint32(d.Opc&3) << 21) | (uint32(d.Rn&31) << 5), true
	case ClassException:
		base := uint32(0xD4000001)
		if (d.IsBrk & 1) == 1 {
			base = 0xD4200000
		}
		return base | (uint32(d.Imm16) << 5), true
	case ClassNop:
		return 0xD503201F, true
	case ClassBarrier:
		return 0xD50330BF | (uint32(d.CRm&15) << 8), true
	case ClassLoadStoreUoff:
		return 0x39000000 | (uint32(d.Size&3) << 30) | (uint32(d.Opc&3) << 22) |
			(uint32(d.Imm12&0xFFF) << 10) | (uint32(d.Rn&31) << 5) | uint32(d.Rt&31), true
	case ClassLoadStoreImm9:
		return 0x38000000 | (uint32(d.Size&3) << 30) | (uint32(d.Opc&1) << 22) |
			(uint32(d.Imm9&0x1FF) << 12) | (uint32(d.Mode&3) << 10) | (uint32(d.Rn&31) << 5) | uint32(d.Rt&31), true
	case ClassLoadStoreReg:
		return 0x38200800 | (uint32(d.Size&3) << 30) | (uint32(d.Opc&1) << 22) |
			(uint32(d.Rm&31) << 16) | (uint32(d.Option&7) << 13) | (uint32(d.Scale&1) << 12) |
			(uint32(d.Rn&31) << 5) | uint32(d.Rt&31), true
	case ClassLoadStorePair:
		return 0x29000000 | (uint32(d.SF&1) << 31) | (uint32(d.IsLoad&1) << 22) |
			(uint32(d.Imm7&127) << 15) | (uint32(d.Rt2&31) << 10) | (uint32(d.Rn&31) << 5) | uint32(d.Rt&31), true
	case ClassLoadStoreExcl:
		return 0x88007C00 | (uint32(d.SF&1) << 30) | (uint32(d.O2&1) << 23) | (uint32(d.IsLoad&1) << 22) |
			(uint32(d.Rs&31) << 16) | (uint32(d.O0&1) << 15) | (uint32(d.Rn&31) << 5) | uint32(d.Rt&31), true
	case ClassSimdThreeSame:
		return 0x0E200400 | (uint32(d.Q&1) << 30) | (uint32(d.U&1) << 29) | (uint32(d.Size&3) << 22) |
			(uint32(d.Rm&31) << 16) | (uint32(d.Opc&31) << 11) | (uint32(d.Rn&31) << 5) | uint32(d.Rd&31), true
	case ClassSimdTwoMisc:
		return 0x0E200800 | (uint32(d.Q&1) << 30) | (uint32(d.U&1) << 29) | (uint32(d.Size&3) << 22) |
			(uint32(d.Opc&31) << 12) | (uint32(d.Rn&31) << 5) | uint32(d.Rd&31), true
	case ClassSimdPairwise:
		return 0x5E31B800 | (uint32(d.U&1) << 29) | (uint32(d.Size&3) << 22) |
			(uint32(d.Rn&31) << 5) | uint32(d.Rd&31), true
	case ClassSimdAcross:
		return 0x0E300800 | (uint32(d.Q&1) << 30) | (uint32(d.U&1) << 29) | (uint32(d.Size&3) << 22) |
			(uint32(d.Opc&31) << 12) | (uint32(d.Rn&31) << 5) | uint32(d.Rd&31), true
	case ClassSimdCopy:
		return 0x0E000400 | (uint32(d.Q&1) << 30) | (uint32(d.Imm5&31) << 16) | (uint32(d.Imm4&15) << 11) |
			(uint32(d.Rn&31) << 5) | uint32(d.Rd&31), true
	case ClassSimdExt:
		q1 := d.Q & 1
		im4 := d.Imm4 & 7
		if q1 == 1 {
			im4 = d.Imm4 & 15
		}
		return 0x2E000000 | (uint32(q1) << 30) | (uint32(d.Rm&31) << 16) | (uint32(im4) << 11) |
			(uint32(d.Rn&31) << 5) | uint32(d.Rd&31), true
	case ClassSimdTbl:
		return 0x0E000000 | (uint32(d.Q&1) << 30) | (uint32(d.Rm&31) << 16) | (uint32(d.Len&3) << 13) |
			(uint32(d.Rn&31) << 5) | uint32(d.Rd&31), true
	case ClassSimdModImm:
		abc := uint32((d.Imm8 >> 5) & 7)
		defgh := uint32(d.Imm8 & 31)
		return 0x0F000400 | (uint32(d.Q&1) << 30) | (uint32(d.Op&1) << 29) | (abc << 16) |
			(uint32(d.CMode&15) << 12) | (defgh << 5) | uint32(d.Rd&31), true
	case ClassSimdShiftImm:
		return 0x0F000400 | (uint32(d.Q&1) << 30) | (uint32(d.U&1) << 29) | (uint32(d.Immh&15) << 19) |
			(uint32(d.Immb&7) << 16) | (uint32(d.Opc&31) << 11) | (uint32(d.Rn&31) << 5) | uint32(d.Rd&31), true
	case ClassFp1Src:
		return 0x1E204000 | (uint32(d.FType&3) << 22) | (uint32(d.Opc&63) << 15) |
			(uint32(d.Rn&31) << 5) | uint32(d.Rd&31), true
	case ClassFp2Src:
		return 0x1E200800 | (uint32(d.FType&3) << 22) | (uint32(d.Rm&31) << 16) |
			(uint32(d.Opc&15) << 12) | (uint32(d.Rn&31) << 5) | uint32(d.Rd&31), true
	case ClassFpCmp:
		z1 := d.IsZero & 1
		rmEnc := uint32(d.Rm & 31)
		if z1 == 1 {
			rmEnc = 0
		}
		return 0x1E202000 | (uint32(d.FType&3) << 22) | (rmEnc << 16) |
			(uint32(d.Rn&31) << 5) | (uint32(z1) << 3), true
	case ClassFpIntConv:
		return 0x1E200000 | (uint32(d.SF&1) << 31) | (uint32(d.FType&3) << 22) |
			(uint32(d.RMode&3) << 19) | (uint32(d.Opc&7) << 16) | (uint32(d.Rn&31) << 5) | uint32(d.Rd&31), true
	case ClassLoadStoreFpUoff:
		return 0x3D000000 | (uint32(d.Size&3) << 30) | (uint32(d.Opc&3) << 22) |
			(uint32(d.Imm12&0xFFF) << 10) | (uint32(d.Rn&31) << 5) | uint32(d.Rt&31), true
	case ClassLoadStoreFpReg:
		return 0x3C200800 | (uint32(d.Size&3) << 30) | (uint32(d.Opc&3) << 22) |
			(uint32(d.Rm&31) << 16) | (uint32(d.Option&7) << 13) | (uint32(d.Scale&1) << 12) |
			(uint32(d.Rn&31) << 5) | uint32(d.Rt&31), true
	case ClassLoadStoreFpPair:
		return 0x2D000000 | (uint32(d.Opc&3) << 30) | (uint32(d.IsLoad&1) << 22) |
			(uint32(d.Imm7&127) << 15) | (uint32(d.Rt2&31) << 10) | (uint32(d.Rn&31) << 5) | uint32(d.Rt&31), true
	default:
		return 0, false
	}
}

// ModeledMnemonicEntry describes how an A64 mnemonic (or canonical alias) is
// modeled in isa/arm64 across decode, encode, and semantics.
type ModeledMnemonicEntry struct {
	Class        InsnClass
	OakSemantics string // Oak function name in state.oak / step.oak / fp_neon.oak
}

// ModeledMnemonics returns every A64 mnemonic (including standard aliases and
// pseudo-instructions like `adrl` = `adrp`+`add`) modeled by isa/arm64 across
// decode, encode, and semantics.
func ModeledMnemonics() map[string]ModeledMnemonicEntry {
	return map[string]ModeledMnemonicEntry{
		// Integer arithmetic & logic
		"add":    {ClassAddSubReg, "step_add_sub_reg"},
		"adds":   {ClassAddSubReg, "step_add_sub_reg"},
		"sub":    {ClassAddSubReg, "step_add_sub_reg"},
		"subs":   {ClassAddSubReg, "step_add_sub_reg"},
		"cmp":    {ClassAddSubReg, "step_add_sub_reg"},
		"cmn":    {ClassAddSubReg, "step_add_sub_reg"},
		"neg":    {ClassAddSubReg, "eval_neg64"},
		"negs":   {ClassAddSubReg, "step_add_sub_reg"},
		"and":    {ClassLogicalReg, "step_logical_reg"},
		"ands":   {ClassLogicalReg, "step_logical_reg"},
		"bic":    {ClassLogicalReg, "eval_bic64"},
		"bics":   {ClassLogicalReg, "step_logical_reg"},
		"orr":    {ClassLogicalReg, "step_logical_reg"},
		"orn":    {ClassLogicalReg, "eval_orn64"},
		"eor":    {ClassLogicalReg, "step_logical_reg"},
		"eon":    {ClassLogicalReg, "eval_eon64"},
		"mov":    {ClassLogicalReg, "step_logical_reg"},
		"mvn":    {ClassLogicalReg, "eval_mvn64"},
		"tst":    {ClassLogicalReg, "step_logical_reg"},
		"movz":   {ClassMoveWide, "eval_movz64"},
		"movn":   {ClassMoveWide, "eval_movn64"},
		"movk":   {ClassMoveWide, "eval_movk64"},
		"lsl":    {ClassDp2Src, "eval_lslv64"},
		"lsr":    {ClassDp2Src, "eval_lsrv64"},
		"asr":    {ClassDp2Src, "eval_asrv64"},
		"ror":    {ClassDp2Src, "eval_rorv64"},
		"udiv":   {ClassDp2Src, "eval_udiv64"},
		"sdiv":   {ClassDp2Src, "eval_sdiv64"},
		"rbit":   {ClassDp1Src, "eval_rbit64"},
		"rev16":  {ClassDp1Src, "eval_rev16_64"},
		"rev32":  {ClassDp1Src, "eval_rev32_64"},
		"rev":    {ClassDp1Src, "eval_rev64"},
		"clz":    {ClassDp1Src, "eval_clz64"},
		"cls":    {ClassDp1Src, "eval_cls64"},
		"madd":   {ClassDp3Src, "eval_madd64"},
		"msub":   {ClassDp3Src, "eval_msub64"},
		"mul":    {ClassDp3Src, "eval_mul64"},
		"mneg":   {ClassDp3Src, "eval_mneg64"},
		"umaddl": {ClassDp3Src, "eval_umaddl64"},
		"umsubl": {ClassDp3Src, "step_dp3src"},
		"umull":  {ClassDp3Src, "step_dp3src"},
		"smaddl": {ClassDp3Src, "eval_smaddl64"},
		"smsubl": {ClassDp3Src, "step_dp3src"},
		"smull":  {ClassDp3Src, "step_dp3src"},
		"umulh":  {ClassDp3Src, "eval_umulh64"},
		"smulh":  {ClassDp3Src, "eval_smulh64"},
		"sbfm":   {ClassBitfield, "step_bitfield"},
		"bfm":    {ClassBitfield, "step_bitfield"},
		"ubfm":   {ClassBitfield, "step_bitfield"},
		"sxtb":   {ClassBitfield, "eval_sxtb64"},
		"sxth":   {ClassBitfield, "eval_sxth64"},
		"sxtw":   {ClassBitfield, "eval_sxtw64"},
		"uxtb":   {ClassBitfield, "eval_uxtb64"},
		"uxth":   {ClassBitfield, "eval_uxth64"},
		"ubfx":   {ClassBitfield, "step_bitfield"},
		"ubfiz":  {ClassBitfield, "step_bitfield"},
		"sbfx":   {ClassBitfield, "step_bitfield"},
		"sbfiz":  {ClassBitfield, "step_bitfield"},
		"bfi":    {ClassBitfield, "step_bitfield"},
		"bfxil":  {ClassBitfield, "step_bitfield"},
		"bfc":    {ClassBitfield, "step_bitfield"},
		"extr":   {ClassExtract, "eval_extr64"},
		// Conditional select & compare
		"csel":  {ClassCondSel, "eval_csel64"},
		"csinc": {ClassCondSel, "eval_csinc64"},
		"csinv": {ClassCondSel, "eval_csinv64"},
		"csneg": {ClassCondSel, "eval_csneg64"},
		"cset":  {ClassCondSel, "eval_csinc64"},
		"csetm": {ClassCondSel, "eval_csinv64"},
		"cinc":  {ClassCondSel, "eval_csinc64"},
		"cinv":  {ClassCondSel, "eval_csinv64"},
		"cneg":  {ClassCondSel, "eval_csneg64"},
		"ccmp":  {ClassCondCmp, "step_cond_cmp"},
		"ccmn":  {ClassCondCmp, "step_cond_cmp"},
		// Control, PC-relative, barriers, exceptions
		"adr":    {ClassPcRel, "eval_adr"},
		"adrp":   {ClassPcRel, "eval_adrp"},
		"adrl":   {ClassPcRel, "eval_adrp"},
		"b":      {ClassBranchImm, "step_scalar"},
		"bl":     {ClassBranchImm, "step_scalar"},
		"b.cond": {ClassBranchCond, "eval_b_cond"},
		"cbz":    {ClassCompareBranch, "eval_cbz"},
		"cbnz":   {ClassCompareBranch, "eval_cbnz"},
		"tbz":    {ClassTestBranch, "eval_tbz"},
		"tbnz":   {ClassTestBranch, "eval_tbnz"},
		"br":     {ClassBranchReg, "step_scalar"},
		"blr":    {ClassBranchReg, "step_scalar"},
		"ret":    {ClassBranchReg, "step_scalar"},
		"brk":    {ClassException, "step_scalar"},
		"svc":    {ClassException, "step_scalar"},
		"nop":    {ClassNop, "step_scalar"},
		"dmb":    {ClassBarrier, "step_scalar"},
		// Memory & ordered/exclusive accesses
		"ldr":   {ClassLoadStoreUoff, "effective_addr"},
		"str":   {ClassLoadStoreUoff, "effective_addr"},
		"ldrb":  {ClassLoadStoreUoff, "effective_addr"},
		"strb":  {ClassLoadStoreUoff, "effective_addr"},
		"ldrh":  {ClassLoadStoreUoff, "effective_addr"},
		"strh":  {ClassLoadStoreUoff, "effective_addr"},
		"ldrsb": {ClassLoadStoreUoff, "effective_addr"},
		"ldrsh": {ClassLoadStoreUoff, "effective_addr"},
		"ldrsw": {ClassLoadStoreUoff, "effective_addr"},
		"ldur":  {ClassLoadStoreImm9, "effective_addr"},
		"stur":  {ClassLoadStoreImm9, "effective_addr"},
		"ldp":   {ClassLoadStorePair, "effective_addr"},
		"stp":   {ClassLoadStorePair, "effective_addr"},
		"ldar":  {ClassLoadStoreExcl, "effective_addr"},
		"stlr":  {ClassLoadStoreExcl, "effective_addr"},
		"ldxr":  {ClassLoadStoreExcl, "effective_addr"},
		"ldaxr": {ClassLoadStoreExcl, "effective_addr"},
		"stxr":  {ClassLoadStoreExcl, "effective_addr"},
		"stlxr": {ClassLoadStoreExcl, "effective_addr"},
		// NEON SIMD
		"cmeq":   {ClassSimdThreeSame, "eval_vec_cmeq16b"},
		"umin":   {ClassSimdThreeSame, "eval_vec_umin16b"},
		"umax":   {ClassSimdThreeSame, "eval_vec_umax16b"},
		"uqsub":  {ClassSimdThreeSame, "eval_vec_uqsub16b"},
		"uqadd":  {ClassSimdThreeSame, "step_simd_three_same"},
		"cnt":    {ClassSimdTwoMisc, "eval_vec_cnt16b"},
		"addp":   {ClassSimdPairwise, "eval_vec_addp2d"},
		"addv":   {ClassSimdAcross, "eval_vec_addv8b"},
		"umaxv":  {ClassSimdAcross, "eval_vec_umaxv16b"},
		"uminv":  {ClassSimdAcross, "eval_vec_uminv16b"},
		"uaddlv": {ClassSimdAcross, "eval_vec_uaddlv16b"},
		"dup":    {ClassSimdCopy, "eval_vec_dup16b"},
		"umov":   {ClassSimdCopy, "eval_vec_umov_b"},
		"smov":   {ClassSimdCopy, "step_simd_copy"},
		"ext":    {ClassSimdExt, "eval_vec_ext16b"},
		"tbl":    {ClassSimdTbl, "eval_vec_tbl16b"},
		"movi":   {ClassSimdModImm, "eval_vec_movi16b"},
		"ushr":   {ClassSimdShiftImm, "eval_vec_ushr16b"},
		"sshr":   {ClassSimdShiftImm, "eval_vec_sshr16b"},
		"shl":    {ClassSimdShiftImm, "step_simd_shift_imm"},
		// Scalar Floating-Point
		"fmov":   {ClassFp1Src, "eval_fmov64"},
		"fabs":   {ClassFp1Src, "eval_fabs64"},
		"fneg":   {ClassFp1Src, "eval_fneg64"},
		"fsqrt":  {ClassFp1Src, "eval_fsqrt64"},
		"fcvt":   {ClassFp1Src, "eval_fcvt_s_to_d"},
		"fadd":   {ClassFp2Src, "eval_fadd64"},
		"fsub":   {ClassFp2Src, "eval_fsub64"},
		"fmul":   {ClassFp2Src, "eval_fmul64"},
		"fdiv":   {ClassFp2Src, "eval_fdiv64"},
		"fcmp":   {ClassFpCmp, "eval_fcmp64"},
		"fcvtzs": {ClassFpIntConv, "eval_fcvtzs_d_to_x"},
		"fcvtzu": {ClassFpIntConv, "eval_fcvtzu_d_to_x"},
		"scvtf":  {ClassFpIntConv, "eval_scvtf_x_to_d"},
		"ucvtf":  {ClassFpIntConv, "eval_ucvtf_x_to_d"},
	}
}
