package optir

// Stable target-independent operation names. Backends may select many machine
// implementations for one operation; these names describe Oak semantics, not
// an instruction set.
const (
	OpConstBool = "const.bool"
	OpConstInt  = "const.integer"
	OpConstUnit = "const.unit"
	OpCopy      = "copy"
	// OpCastInt is Oak's value-preserving primitive constructor widening,
	// including an unsigned value into a strictly wider signed carrier. It is
	// never a truncating or saturating conversion.
	OpCastInt = "integer.cast"
	// The explicit named conversions {target}_{op}_{source} of
	// docs/spec/20-types.md section 11.1, each total with two's-complement
	// semantics. OpIntTrunc keeps the low bits of a strictly narrower target
	// of the same signedness (wrapping mod 2^N); OpIntSaturate clamps to that
	// target's range; OpIntBits reinterprets the bit pattern between the two
	// signednesses of one width. The checked form returns an ADT and stays
	// outside this scalar vocabulary.
	OpIntTrunc    = "integer.trunc"
	OpIntSaturate = "integer.saturate"
	OpIntBits     = "integer.bits"

	OpBoolNot = "bool.not"
	OpIntNeg  = "integer.neg"
	OpIntAdd  = "integer.add"
	OpIntSub  = "integer.sub"
	OpIntMul  = "integer.mul"
	OpIntDiv  = "integer.div"
	OpIntRem  = "integer.rem"
	OpIntAnd  = "integer.and"
	OpIntOr   = "integer.or"
	OpIntXor  = "integer.xor"
	OpIntShl  = "integer.shl"
	OpIntShr  = "integer.shr"

	OpEqual        = "compare.equal"
	OpNotEqual     = "compare.not-equal"
	OpLess         = "compare.less"
	OpLessEqual    = "compare.less-equal"
	OpGreater      = "compare.greater"
	OpGreaterEqual = "compare.greater-equal"

	// OpLoadRegion reads one complete checked semantic memory region. Its
	// opaque MemoryAccessID must resolve against separate checked authority.
	OpLoadRegion = "memory.region-load"

	// Checked linear-memory byte views use a wasm32 byte offset and length.
	OpViewCheck = "memory.view-check"
	OpViewRead8 = "memory.view-read-u8"

	// OpStoreRegion replaces one complete checked semantic memory region with
	// its sole operand. Region identity and exactness live in
	// RegionMemoryMetadata; partial stores remain extension operations until
	// their address semantics join the closed OptIR vocabulary.
	OpStoreRegion = "memory.region-store"

	// OpCall remains effectful even when MemoryCallID resolves to a checked
	// NoModRef summary. The ID describes only memory behavior; it never permits
	// DCE, constant folding, or removal of the call itself.
	OpCall = "call"

	// OpAssert is Oak's always-on assert builtin (docs/spec/85-discipline.md
	// section 5): it stops the program exactly when its sole Bool operand is
	// false and otherwise yields Unit. It carries exactly the Control.Trap
	// effect, so no pass may remove it because its result is unused or
	// because a constant operand predicts that it passes.
	OpAssert = "control.assert"
)

const (
	AttributeValue  = "value"
	AttributeCallee = "callee"
)
