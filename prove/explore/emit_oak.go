package explore

import (
	"fmt"
	"math"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
)

// explorerPlan describes the exact properties and configuration compiled into
// one generated Oak explorer program.
type explorerPlan struct {
	Spec                       *protocolSpec
	Prefix                     string // unique generated identifier prefix (no "__")
	EntryName                  string
	MaxStates                  uint32
	MaxBranching               uint32
	Invariants                 []string
	CheckDeadlock              bool
	TerminalStateIndices       []int
	TerminalPredicate          string
	Reachability               []resolvedReachTarget
	RecordEdges                bool
	LivenessEntries            []resolvedLivenessEntry
	StopOnFirstSafetyViolation bool
}

type resolvedReachTarget struct {
	Name          string
	StateIdx      int // >= 0 if targeting a control state
	StateName     string
	PredicateName string // non-empty if targeting a Bool function/theorem
}

type resolvedLivenessEntry struct {
	Name       string
	HasFrom    bool
	FromState  int // >= 0 if control state
	FromStateN string
	FromPred   string // function name
	ToState    int    // >= 0 if control state
	ToStateN   string
	ToPred     string // function name
	Fairness   []FairnessRule
}

// chooseUniquePrefix picks a single-underscore prefix unused in root so
// generated explorer functions never collide with user declarations or
// compiler-reserved double-underscore names.
func chooseUniquePrefix(root *ast.Program) string {
	used := make(map[string]bool)
	var walk func(node ast.Node)
	// Walk top-level declaration names and identifiers defensively.
	_ = walk
	for _, stmt := range root.Statements {
		switch s := stmt.(type) {
		case *ast.FunctionStatement:
			if s.Name != nil {
				used[s.Name.Value] = true
			}
		case *ast.VariableDeclaration:
			if s.Name != nil {
				used[s.Name.Value] = true
			}
		case *ast.ADTType:
			if s.Name != nil {
				used[s.Name.Value] = true
			}
		case *ast.ProtocolDeclaration:
			if s.Name != nil {
				used[s.Name.Value] = true
			}
		}
	}
	for attempt := 0; ; attempt++ {
		prefix := "pexp_"
		if attempt > 0 {
			prefix = fmt.Sprintf("pexp%d_", attempt)
		}
		conflict := false
		for name := range used {
			if strings.HasPrefix(name, prefix) || strings.HasPrefix(strings.ToLower(name), prefix) {
				conflict = true
				break
			}
		}
		if !conflict {
			return prefix
		}
	}
}

// generateOakExplorer emits a self-contained Oak explorer driver that appends
// to the protocol's checked AST and drives the protocol's own compiled
// projections (<prefix>_initial, <prefix>_initial_data, <prefix>_legal,
// <prefix>_next, invariants, reachability & liveness predicates).
func generateOakExplorer(plan *explorerPlan) string {
	g := &oakEmitter{
		plan: plan,
		spec: plan.Spec,
		p:    plan.Prefix,
	}
	return g.emit()
}

type oakEmitter struct {
	plan *explorerPlan
	spec *protocolSpec
	p    string
	b    strings.Builder
}

func (g *oakEmitter) w(format string, args ...any) {
	fmt.Fprintf(&g.b, format, args...)
}

// program spells a declaration of the program in the driver's text
// (compiler.DriverName): a projection of the protocol the driver calls, an
// invariant or a predicate it evaluates, a refinement it constructs. The
// name keeps the program's spelling whatever binder of the driver is
// spelled the same, and it is never a builtin's call.
func program(name string) string { return compiler.DriverName(name) }

func (g *oakEmitter) stateStructType() string {
	// Capitalized struct type name derived from unique prefix.
	return strings.ToUpper(g.p[:1]) + g.p[1:] + "Run"
}

func (g *oakEmitter) livenessWordsPerState() int {
	if !g.plan.RecordEdges || len(g.plan.LivenessEntries) == 0 {
		return 0
	}
	bits := len(g.plan.LivenessEntries) * 2
	return (bits + 31) / 32
}

func (g *oakEmitter) emit() string {
	g.emitExternsAndIO()
	g.emitHashAndPack()
	g.emitPayloadTables()
	g.emitPredicates()
	g.emitRunStruct()
	g.emitInsertAndEval()
	g.emitStateExpanders()
	g.emitBFSBatch()
	g.emitGrowHelpers()
	g.emitTraceOutput()
	g.emitEntry()
	return g.b.String()
}

func (g *oakEmitter) emitExternsAndIO() {
	p := g.p
	g.w("// Generated compiled packed-state Oak protocol explorer for %s\n", g.spec.Name)
	g.w("%scalloc: (n: c.Size, width: c.Size): c.Ptr = c.extern(\"calloc\")\n", p)
	g.w("%sfree: (ptr: c.Ptr): () = c.extern(\"free\")\n", p)
	g.w("%shost_write: (fd: c.Int64, data: c.Ptr, count: c.Size): c.Int64 = c.extern(\"oak_host_write_call\")\n", p)
	g.w("%smonotonic_nanos: (): c.Int64 = c.extern(\"oak_time_native_monotonic_nanos\")\n\n", p)

	g.w("%sNONE: u32 = u32(4294967295)\n", p)
	g.w("%sWORDS: u32 = u32(%d)\n\n", p, g.spec.WordsPerState)

	// Buffered stdout binary writer (zero mutable global state).
	g.w("%sflush: (buf: [*]u8, pos: [*]u32): () {\n", p)
	g.w("  total: u32 = pos[u32(0)]\n")
	g.w("  at: u32 = u32(0)\n")
	g.w("  while at < total {\n")
	g.w("    part: [*]u8 = subslice(buf, at, total - at)\n")
	g.w("    got: i64 = i64(%shost_write(c.Int64(i64(1)), c.span_mut_of(part)))\n", p)
	g.w("    got <= i64(0) ? { break } | { at = at + u32_trunc_u64(u64_bits_i64(got)) }\n")
	g.w("  }\n")
	g.w("  pos[u32(0)] = u32(0)\n")
	g.w("}\n\n")

	g.w("%sput_u32: (buf: [*]u8, pos: [*]u32, val: u32): () {\n", p)
	g.w("  at: u32 = pos[u32(0)]\n")
	g.w("  at + u32(4) > u32(4096) ? {\n")
	g.w("    %sflush(buf, pos)\n", p)
	g.w("    at = u32(0)\n")
	g.w("  } | { }\n")
	g.w("  buf[at] = u8_trunc_u32(val & u32(255))\n")
	g.w("  buf[at + u32(1)] = u8_trunc_u32((val >> u32(8)) & u32(255))\n")
	g.w("  buf[at + u32(2)] = u8_trunc_u32((val >> u32(16)) & u32(255))\n")
	g.w("  buf[at + u32(3)] = u8_trunc_u32((val >> u32(24)) & u32(255))\n")
	g.w("  pos[u32(0)] = at + u32(4)\n")
	g.w("}\n\n")

	g.w("%sput_u64: (buf: [*]u8, pos: [*]u32, val: u64): () {\n", p)
	g.w("  %sput_u32(buf, pos, u32_trunc_u64(val & u64(0xFFFFFFFF)))\n", p)
	g.w("  %sput_u32(buf, pos, u32_trunc_u64(val >> u64(32)))\n", p)
	g.w("}\n\n")

	g.w("%snext_pow2: (n: u32): u32 {\n", p)
	g.w("  pw: u32 = u32(16)\n")
	g.w("  while pw < n && pw < u32(2147483648) {\n")
	g.w("    pw = pw << u32(1)\n")
	g.w("  }\n")
	g.w("  pw\n")
	g.w("}\n\n")
}

func (g *oakEmitter) emitHashAndPack() {
	p := g.p
	spec := g.spec
	W := spec.WordsPerState

	// SplitMix64 mixer.
	g.w("%smix64: (x: u64): u64 {\n", p)
	g.w("  z: u64 = x + u64(0x9E3779B97F4A7C15)\n")
	g.w("  z = (z ^ (z >> u64(30))) * u64(0xBF58476D1CE4E5B9)\n")
	g.w("  z = (z ^ (z >> u64(27))) * u64(0x94D049BB133111EB)\n")
	g.w("  z ^ (z >> u64(31))\n")
	g.w("}\n\n")

	// Hash function over packed W-word state.
	if W == 1 {
		g.w("%shash_state: (w: []u64): u64 = %smix64(w[u32(0)])\n\n", p, p)
	} else if W == 2 {
		g.w("%shash_state: (w: []u64): u64 = %smix64(%smix64(w[u32(0)]) ^ w[u32(1)])\n\n", p, p, p)
	} else {
		g.w("%shash_state: (w: []u64): u64 {\n", p)
		g.w("  h: u64 = u64(0xCBF29CE484222325)\n")
		g.w("  k: u32 = u32(0)\n")
		g.w("  while k < u32(%d) {\n", W)
		g.w("    h = %smix64(h ^ w[k])\n", p)
		g.w("    k = k + u32(1)\n")
		g.w("  }\n")
		g.w("  h\n")
		g.w("}\n\n")
	}

	// Exact full-state equality check (guarantees zero false hash collisions).
	if W == 1 {
		g.w("%seq_state: (states: [*]u64, idx: u32, w: []u64): Bool = states[idx] == w[u32(0)]\n\n", p)
	} else if W == 2 {
		g.w("%seq_state: (states: [*]u64, idx: u32, w: []u64): Bool {\n", p)
		g.w("  base: u32 = idx * u32(2)\n")
		g.w("  states[base] == w[u32(0)] && states[base + u32(1)] == w[u32(1)]\n")
		g.w("}\n\n")
	} else {
		g.w("%seq_state: (states: [*]u64, idx: u32, w: []u64): Bool {\n", p)
		g.w("  base: u32 = idx * u32(%d)\n", W)
		g.w("  ok: Bool = true\n")
		g.w("  k: u32 = u32(0)\n")
		g.w("  while k < u32(%d) && ok {\n", W)
		g.w("    states[base + k] != w[k] ? { ok = false } | { }\n")
		g.w("    k = k + u32(1)\n")
		g.w("  }\n")
		g.w("  ok\n")
		g.w("}\n\n")
	}

	// State tag <-> control state conversions.
	if len(spec.States) == 1 {
		g.w("%sstate_tag: (s: %s): u64 = u64(0)\n", p, spec.StateType)
		g.w("%stag_state: (t: u64): %s = %s.%s\n\n", p, spec.StateType, spec.StateType, spec.States[0])
	} else {
		g.w("%sstate_tag: (s: %s): u64 = s ?", p, spec.StateType)
		for i, st := range spec.States {
			g.w(" | .%s => u64(%d)", st, i)
		}
		g.w("\n")
		g.w("%stag_state: (t: u64): %s = ", p, spec.StateType)
		for i, st := range spec.States {
			if i < len(spec.States)-1 {
				g.w("t == u64(%d) ? { %s.%s } | { ", i, spec.StateType, st)
			} else {
				g.w("%s.%s", spec.StateType, st)
			}
		}
		for i := 0; i < len(spec.States)-1; i++ {
			g.w(" }")
		}
		g.w("\n\n")
	}

	// Emit enum conversion helpers for any enum data fields or enum payload dimensions.
	emittedEnums := map[string]bool{}
	emitEnumHelpers := func(typeName string, variants []string) {
		if emittedEnums[typeName] {
			return
		}
		emittedEnums[typeName] = true
		if len(variants) == 1 {
			g.w("%senum_to_u64_%s: (v: %s): u64 = u64(0)\n", p, typeName, typeName)
			g.w("%su64_to_enum_%s: (t: u64): %s = %s.%s\n\n", p, typeName, typeName, typeName, variants[0])
			return
		}
		g.w("%senum_to_u64_%s: (v: %s): u64 = v ?", p, typeName, typeName)
		for i, vn := range variants {
			g.w(" | .%s => u64(%d)", vn, i)
		}
		g.w("\n")
		g.w("%su64_to_enum_%s: (t: u64): %s = ", p, typeName, typeName)
		for i, vn := range variants {
			if i < len(variants)-1 {
				g.w("t == u64(%d) ? { %s.%s } | { ", i, typeName, vn)
			} else {
				g.w("%s.%s", typeName, vn)
			}
		}
		for i := 0; i < len(variants)-1; i++ {
			g.w(" }")
		}
		g.w("\n\n")
	}
	for _, f := range spec.PackFields {
		if f.Kind == packEnum {
			emitEnumHelpers(f.EnumType, f.Variants)
		}
	}
	for _, sv := range spec.StepVariants {
		for _, dim := range sv.PayloadDims {
			if dim.Kind == dimEnum {
				emitEnumHelpers(dim.TypeName, dim.Variants)
			}
		}
	}

	// Pack function: (state[, data], out: [*]u64) -> ()
	if spec.WithData {
		g.w("%spack: (s: %s, d: %s, out: [*]u64): () {\n", p, spec.StateType, spec.DataType)
	} else {
		g.w("%spack: (s: %s, out: [*]u64): () {\n", p, spec.StateType)
	}
	for wi := 0; wi < W; wi++ {
		g.w("  w%d: u64 = u64(0)\n", wi)
	}
	if spec.StateBits > 0 {
		g.w("  w0 = %sstate_tag(s)\n", p)
	}
	tmpIdx := 0
	for _, f := range spec.PackFields {
		if f.Bits == 0 {
			continue
		}
		valExpr := g.packFieldExpr(f)
		wi := f.BitOffset / 64
		bi := f.BitOffset % 64
		if bi == 0 {
			g.w("  w%d = w%d | (%s)\n", wi, wi, valExpr)
		} else if bi+f.Bits <= 64 {
			g.w("  w%d = w%d | ((%s) << u64(%d))\n", wi, wi, valExpr, bi)
		} else {
			lo := 64 - bi
			g.w("  pv%d: u64 = %s\n", tmpIdx, valExpr)
			g.w("  w%d = w%d | (pv%d << u64(%d))\n", wi, wi, tmpIdx, bi)
			g.w("  w%d = w%d | (pv%d >> u64(%d))\n", wi+1, wi+1, tmpIdx, lo)
			tmpIdx++
		}
	}
	for wi := 0; wi < W; wi++ {
		g.w("  out[u32(%d)] = w%d\n", wi, wi)
	}
	g.w("}\n\n")

	// Extract state tag directly from states[idx * W].
	if spec.StateBits == 0 {
		g.w("%sunpack_tag: (states: [*]u64, idx: u32): u64 = u64(0)\n\n", p)
	} else {
		mask := (uint64(1) << spec.StateBits) - 1
		if W == 1 {
			g.w("%sunpack_tag: (states: [*]u64, idx: u32): u64 = states[idx] & u64(%d)\n\n", p, mask)
		} else {
			g.w("%sunpack_tag: (states: [*]u64, idx: u32): u64 = states[idx * u32(%d)] & u64(%d)\n\n", p, W, mask)
		}
	}

	// Unpack data record from states[idx * W ..].
	if spec.WithData {
		g.w("%sunpack_data: (states: [*]u64, idx: u32): %s {\n", p, spec.DataType)
		if W == 1 {
			g.w("  w0: u64 = states[idx]\n")
		} else {
			g.w("  base: u32 = idx * u32(%d)\n", W)
			for wi := 0; wi < W; wi++ {
				if wi == 0 {
					g.w("  w0: u64 = states[base]\n")
				} else {
					g.w("  w%d: u64 = states[base + u32(%d)]\n", wi, wi)
				}
			}
		}
		g.w("  d: %s = %s()\n", spec.DataType, program(spec.Prefix+"_initial_data"))
		for _, f := range spec.PackFields {
			if f.Bits == 0 {
				if f.Kind == packEnum {
					g.w("  %s = %s.%s\n", f.Path, f.EnumType, f.Variants[0])
				}
				continue
			}
			rawExpr := g.extractBitsExpr(f.BitOffset, f.Bits)
			typedExpr := g.unpackFieldExpr(f, rawExpr)
			g.w("  %s = %s\n", f.Path, typedExpr)
		}
		g.w("  d\n")
		g.w("}\n\n")
	}
}

func (g *oakEmitter) packFieldExpr(f packField) string {
	e := f.Path
	switch f.Kind {
	case packBool:
		return fmt.Sprintf("(%s ? { u64(1) } | { u64(0) })", e)
	case packU8:
		if f.Refinement != "" {
			return fmt.Sprintf("u64(u8(%s))", e)
		}
		return fmt.Sprintf("u64(%s)", e)
	case packI8:
		if f.Refinement != "" {
			return fmt.Sprintf("u64(u8_bits_i8(i8(%s)))", e)
		}
		return fmt.Sprintf("u64(u8_bits_i8(%s))", e)
	case packU16:
		if f.Refinement != "" {
			return fmt.Sprintf("u64(u16(%s))", e)
		}
		return fmt.Sprintf("u64(%s)", e)
	case packI16:
		if f.Refinement != "" {
			return fmt.Sprintf("u64(u16_bits_i16(i16(%s)))", e)
		}
		return fmt.Sprintf("u64(u16_bits_i16(%s))", e)
	case packU32:
		if f.Refinement != "" {
			return fmt.Sprintf("u64(u32(%s))", e)
		}
		return fmt.Sprintf("u64(%s)", e)
	case packI32:
		if f.Refinement != "" {
			return fmt.Sprintf("u64(u32_bits_i32(i32(%s)))", e)
		}
		return fmt.Sprintf("u64(u32_bits_i32(%s))", e)
	case packU64:
		if f.Refinement != "" {
			return fmt.Sprintf("u64(%s)", e)
		}
		return e
	case packI64:
		if f.Refinement != "" {
			return fmt.Sprintf("u64_bits_i64(i64(%s))", e)
		}
		return fmt.Sprintf("u64_bits_i64(%s)", e)
	case packF32:
		return fmt.Sprintf("u64(u32_bits_f32(%s))", e)
	case packF64:
		return fmt.Sprintf("u64_bits_f64(%s)", e)
	case packEnum:
		return fmt.Sprintf("%senum_to_u64_%s(%s)", g.p, f.EnumType, e)
	default:
		return "u64(0)"
	}
}

func (g *oakEmitter) extractBitsExpr(bitOff, width int) string {
	wi := bitOff / 64
	bi := bitOff % 64
	var mask uint64
	if width == 64 {
		mask = math.MaxUint64
	} else {
		mask = (uint64(1) << width) - 1
	}
	if bi == 0 && width == 64 {
		return fmt.Sprintf("w%d", wi)
	}
	if bi == 0 {
		return fmt.Sprintf("(w%d & u64(0x%X))", wi, mask)
	}
	if bi+width <= 64 {
		return fmt.Sprintf("((w%d >> u64(%d)) & u64(0x%X))", wi, bi, mask)
	}
	lo := 64 - bi
	hiBits := width - lo
	hiMask := (uint64(1) << hiBits) - 1
	return fmt.Sprintf("((w%d >> u64(%d)) | ((w%d & u64(0x%X)) << u64(%d)))", wi, bi, wi+1, hiMask, lo)
}

func (g *oakEmitter) unpackFieldExpr(f packField, raw string) string {
	var base string
	switch f.Kind {
	case packBool:
		return fmt.Sprintf("(%s != u64(0))", raw)
	case packU8:
		base = fmt.Sprintf("u8_trunc_u64(%s)", raw)
	case packI8:
		base = fmt.Sprintf("i8_bits_u8(u8_trunc_u64(%s))", raw)
	case packU16:
		base = fmt.Sprintf("u16_trunc_u64(%s)", raw)
	case packI16:
		base = fmt.Sprintf("i16_bits_u16(u16_trunc_u64(%s))", raw)
	case packU32:
		base = fmt.Sprintf("u32_trunc_u64(%s)", raw)
	case packI32:
		base = fmt.Sprintf("i32_bits_u32(u32_trunc_u64(%s))", raw)
	case packU64:
		base = raw
	case packI64:
		base = fmt.Sprintf("i64_bits_u64(%s)", raw)
	case packF32:
		base = fmt.Sprintf("f32_bits_u32(u32_trunc_u64(%s))", raw)
	case packF64:
		base = fmt.Sprintf("f64_bits_u64(%s)", raw)
	case packEnum:
		return fmt.Sprintf("%su64_to_enum_%s(%s)", g.p, f.EnumType, raw)
	default:
		base = raw
	}
	if f.Refinement != "" {
		return fmt.Sprintf("%s(%s)", program(f.Refinement), base)
	}
	return base
}

func (g *oakEmitter) emitPayloadTables() {
	p := g.p
	for vi, sv := range g.spec.StepVariants {
		for di, dim := range sv.PayloadDims {
			if dim.Kind != dimInt || dim.Contiguous || len(dim.IntValues) == 0 {
				continue
			}
			// Emit non-contiguous admitted integer lookup helper.
			g.w("%spayload_v%d_d%d: (idx: u32): %s {\n", p, vi, di, dim.BaseType)
			g.w("  tbl: [%d]%s = [%d]%s{ ", len(dim.IntValues), dim.BaseType, len(dim.IntValues), dim.BaseType)
			for k, val := range dim.IntValues {
				if k > 0 {
					g.w(", ")
				}
				g.w("%s(%d)", dim.BaseType, val)
			}
			g.w(" }\n")
			g.w("  tbl[idx]\n")
			g.w("}\n\n")
		}
	}
}

func (g *oakEmitter) emitPredicates() {
	p := g.p
	spec := g.spec
	params := fmt.Sprintf("s: %s", spec.StateType)
	callArgs := "s"
	if spec.WithData {
		params = fmt.Sprintf("s: %s, d: %s", spec.StateType, spec.DataType)
		callArgs = "s, d"
	}

	// Terminal state check for deadlock exemption.
	if g.plan.CheckDeadlock {
		g.w("%sis_terminal: (%s): Bool {\n", p, params)
		var conds []string
		for _, si := range g.plan.TerminalStateIndices {
			conds = append(conds, fmt.Sprintf("s == %s.%s", spec.StateType, spec.States[si]))
		}
		if g.plan.TerminalPredicate != "" {
			conds = append(conds, fmt.Sprintf("%s(%s)", program(g.plan.TerminalPredicate), callArgs))
		}
		if len(conds) == 0 {
			g.w("  false\n")
		} else {
			g.w("  %s\n", strings.Join(conds, " || "))
		}
		g.w("}\n\n")
	}

	// Evaluate all safety invariants, reachability targets, and liveness predicates
	// for a newly discovered state `id`.
	lwords := g.livenessWordsPerState()
	g.w("%seval_state: (%s, id: u32, inv_fail: [*]u32, reach_hit: [*]u32", p, params)
	if lwords > 0 {
		g.w(", live_bits: [*]u32")
	}
	g.w(", run: [*]%s): () {\n", g.stateStructType())

	for k, invName := range g.plan.Invariants {
		g.w("  inv_fail[u32(%d)] == %sNONE ? {\n", k, p)
		g.w("    %s(%s) ? { } | {\n", program(invName), callArgs)
		g.w("      inv_fail[u32(%d)] = id\n", k)
		if g.plan.StopOnFirstSafetyViolation {
			g.w("      run[u32(0)].stop_now = true\n")
		}
		g.w("    }\n")
		g.w("  } | { }\n")
	}

	for k, rt := range g.plan.Reachability {
		g.w("  reach_hit[u32(%d)] == %sNONE ? {\n", k, p)
		var cond string
		if rt.StateIdx >= 0 {
			cond = fmt.Sprintf("s == %s.%s", spec.StateType, rt.StateName)
		} else {
			cond = fmt.Sprintf("%s(%s)", program(rt.PredicateName), callArgs)
		}
		g.w("    %s ? { reach_hit[u32(%d)] = id } | { }\n", cond, k)
		g.w("  } | { }\n")
	}

	if lwords > 0 {
		for w := 0; w < lwords; w++ {
			g.w("  lw%d: u32 = u32(0)\n", w)
		}
		for k, le := range g.plan.LivenessEntries {
			fromBit := 2 * k
			toBit := 2*k + 1
			if le.HasFrom {
				var fcond string
				if le.FromState >= 0 {
					fcond = fmt.Sprintf("s == %s.%s", spec.StateType, le.FromStateN)
				} else {
					fcond = fmt.Sprintf("%s(%s)", program(le.FromPred), callArgs)
				}
				g.w("  %s ? { lw%d = lw%d | u32(%d) } | { }\n", fcond, fromBit/32, fromBit/32, uint32(1)<<(fromBit%32))
			}
			var tcond string
			if le.ToState >= 0 {
				tcond = fmt.Sprintf("s == %s.%s", spec.StateType, le.ToStateN)
			} else {
				tcond = fmt.Sprintf("%s(%s)", program(le.ToPred), callArgs)
			}
			g.w("  %s ? { lw%d = lw%d | u32(%d) } | { }\n", tcond, toBit/32, toBit/32, uint32(1)<<(toBit%32))
		}
		for w := 0; w < lwords; w++ {
			if lwords == 1 {
				g.w("  live_bits[id] = lw0\n")
			} else {
				g.w("  live_bits[id * u32(%d) + u32(%d)] = lw%d\n", lwords, w, w)
			}
		}
	}
	// Keep unused parameter references valid if no checks were emitted.
	if len(g.plan.Invariants) == 0 && len(g.plan.Reachability) == 0 && lwords == 0 {
		g.w("  _ = id\n")
		g.w("  _ = inv_fail\n")
		g.w("  _ = reach_hit\n")
		g.w("  _ = run\n")
		g.w("  _ = s\n")
		if spec.WithData {
			g.w("  _ = d\n")
		}
	}
	g.w("}\n\n")
}

func (g *oakEmitter) emitRunStruct() {
	g.w("%s: type = struct {\n", g.stateStructType())
	g.w("  head: u32,\n")
	g.w("  n_states: u32,\n")
	g.w("  n_transitions: u64,\n")
	g.w("  max_depth: u32,\n")
	g.w("  truncated: Bool,\n")
	g.w("  digest_xor: u64,\n")
	g.w("  digest_sum: u64,\n")
	g.w("  n_edges: u32,\n")
	g.w("  deadlock_state: u32,\n")
	g.w("  stop_now: Bool,\n")
	g.w("  need_grow: u32\n")
	g.w("}\n\n")
}

func (g *oakEmitter) emitInsertAndEval() {
	p := g.p
	spec := g.spec
	W := spec.WordsPerState
	lwords := g.livenessWordsPerState()

	stateParams := fmt.Sprintf("ns: %s", spec.StateType)
	packCall := fmt.Sprintf("%spack(ns, span(&packed))", p)
	evalCallArgs := "ns"
	if spec.WithData {
		stateParams = fmt.Sprintf("ns: %s, nd: %s", spec.StateType, spec.DataType)
		packCall = fmt.Sprintf("%spack(ns, nd, span(&packed))", p)
		evalCallArgs = "ns, nd"
	}

	g.w("%srecord_succ: (cur_id: u32, cur_depth: u32, rank: u32, %s, max_states: u32, states: [*]u64, parent: [*]u32, action: [*]u32, depth: [*]u32, ht: [*]u64, ht_mask: u32, inv_fail: [*]u32, reach_hit: [*]u32",
		p, stateParams)
	if lwords > 0 {
		g.w(", live_bits: [*]u32")
	}
	if g.plan.RecordEdges {
		g.w(", edge_from: [*]u32, edge_to: [*]u32, edge_act: [*]u32")
	}
	g.w(", run: [*]%s): () {\n", g.stateStructType())

	g.w("  run[u32(0)].n_transitions = run[u32(0)].n_transitions + u64(1)\n")
	g.w("  packed: [%d]u64\n", W)
	g.w("  %s\n", packCall)
	g.w("  pv: []u64 = view(&packed)\n")
	g.w("  h: u64 = %shash_state(pv)\n", p)
	g.w("  fp: u64 = h >> u64(32)\n")
	g.w("  pos: u32 = u32_trunc_u64(h) & ht_mask\n")
	g.w("  found: u32 = %sNONE\n", p)
	g.w("  while true {\n")
	g.w("    slot: u64 = ht[pos]\n")
	g.w("    slot == u64(0) ? { break } | { }\n")
	g.w("    (slot >> u64(32)) == fp ? {\n")
	g.w("      cand: u32 = u32_trunc_u64(slot) - u32(1)\n")
	g.w("      %seq_state(states, cand, pv) ? {\n", p)
	g.w("        found = cand\n")
	g.w("        break\n")
	g.w("      } | { }\n")
	g.w("    } | { }\n")
	g.w("    pos = (pos + u32(1)) & ht_mask\n")
	g.w("  }\n")

	g.w("  found == %sNONE ? {\n", p)
	g.w("    run[u32(0)].n_states >= max_states ? {\n")
	g.w("      run[u32(0)].truncated = true\n")
	g.w("    } | {\n")
	g.w("      new_id: u32 = run[u32(0)].n_states\n")
	g.w("      run[u32(0)].n_states = new_id + u32(1)\n")
	if W == 1 {
		g.w("      states[new_id] = packed[u32(0)]\n")
	} else {
		g.w("      sbase: u32 = new_id * u32(%d)\n", W)
		for wi := 0; wi < W; wi++ {
			if wi == 0 {
				g.w("      states[sbase] = packed[u32(0)]\n")
			} else {
				g.w("      states[sbase + u32(%d)] = packed[u32(%d)]\n", wi, wi)
			}
		}
	}
	g.w("      parent[new_id] = cur_id\n")
	g.w("      action[new_id] = rank\n")
	g.w("      ndepth: u32 = cur_depth + u32(1)\n")
	g.w("      depth[new_id] = ndepth\n")
	g.w("      ndepth > run[u32(0)].max_depth ? { run[u32(0)].max_depth = ndepth } | { }\n")
	g.w("      run[u32(0)].digest_xor = run[u32(0)].digest_xor ^ h\n")
	g.w("      run[u32(0)].digest_sum = run[u32(0)].digest_sum + h\n")
	g.w("      ht[pos] = (fp << u64(32)) | u64(new_id + u32(1))\n")
	if lwords > 0 {
		g.w("      %seval_state(%s, new_id, inv_fail, reach_hit, live_bits, run)\n", p, evalCallArgs)
	} else {
		g.w("      %seval_state(%s, new_id, inv_fail, reach_hit, run)\n", p, evalCallArgs)
	}
	if g.plan.RecordEdges {
		g.w("      ei: u32 = run[u32(0)].n_edges\n")
		g.w("      edge_from[ei] = cur_id\n")
		g.w("      edge_to[ei] = new_id\n")
		g.w("      edge_act[ei] = rank\n")
		g.w("      run[u32(0)].n_edges = ei + u32(1)\n")
	}
	g.w("    }\n")
	g.w("  } | {\n")
	if g.plan.RecordEdges {
		g.w("    ei2: u32 = run[u32(0)].n_edges\n")
		g.w("    edge_from[ei2] = cur_id\n")
		g.w("    edge_to[ei2] = found\n")
		g.w("    edge_act[ei2] = rank\n")
		g.w("    run[u32(0)].n_edges = ei2 + u32(1)\n")
	}
	g.w("  }\n")
	g.w("}\n\n")
}

func (g *oakEmitter) emitStateExpanders() {
	p := g.p
	spec := g.spec
	lwords := g.livenessWordsPerState()
	legal := program(spec.Prefix + "_legal")
	next := program(spec.Prefix + "_next")

	extraParams := ""
	extraArgs := ""
	if lwords > 0 {
		extraParams += ", live_bits: [*]u32"
		extraArgs += ", live_bits"
	}
	if g.plan.RecordEdges {
		extraParams += ", edge_from: [*]u32, edge_to: [*]u32, edge_act: [*]u32"
		extraArgs += ", edge_from, edge_to, edge_act"
	}

	for si, stName := range spec.States {
		stateLit := fmt.Sprintf("%s.%s", spec.StateType, stName)
		if spec.WithData {
			g.w("%sexpand_s%d: (cur_id: u32, cur_depth: u32, cur_d: %s, max_states: u32, states: [*]u64, parent: [*]u32, action: [*]u32, depth: [*]u32, ht: [*]u64, ht_mask: u32, inv_fail: [*]u32, reach_hit: [*]u32%s, run: [*]%s): u32 {\n",
				p, si, spec.DataType, extraParams, g.stateStructType())
		} else {
			g.w("%sexpand_s%d: (cur_id: u32, cur_depth: u32, max_states: u32, states: [*]u64, parent: [*]u32, action: [*]u32, depth: [*]u32, ht: [*]u64, ht_mask: u32, inv_fail: [*]u32, reach_hit: [*]u32%s, run: [*]%s): u32 {\n",
				p, si, extraParams, g.stateStructType())
		}
		g.w("  enabled: u32 = u32(0)\n")
		if spec.WithData {
			g.w("  nbuf: [1]%s = [1]%s{ cur_d }\n", spec.DataType, spec.DataType)
		}

		allowed := spec.AllowedByState[si]
		if len(allowed) == 0 {
			// Prevent unused param warnings/checks if a state has no outgoing transitions.
			g.w("  _ = cur_id\n  _ = cur_depth\n  _ = max_states\n  _ = states\n  _ = parent\n  _ = action\n  _ = depth\n  _ = ht\n  _ = ht_mask\n  _ = inv_fail\n  _ = reach_hit\n  _ = run\n")
			if spec.WithData {
				g.w("  _ = nbuf\n")
			}
			if lwords > 0 {
				g.w("  _ = live_bits\n")
			}
			if g.plan.RecordEdges {
				g.w("  _ = edge_from\n  _ = edge_to\n  _ = edge_act\n")
			}
		}

		for _, vi := range allowed {
			sv := spec.StepVariants[vi]
			if sv.Count == 0 {
				continue
			}
			stepVar := fmt.Sprintf("step_v%d", vi)
			rankVar := fmt.Sprintf("rank_v%d", vi)
			nsVar := fmt.Sprintf("ns_v%d", vi)

			if sv.PayloadType == nil {
				g.w("  (!run[u32(0)].truncated && !run[u32(0)].stop_now) ? {\n")
				g.w("    %s: %s = %s.%s\n", stepVar, spec.StepType, spec.StepType, sv.VariantName)
				if spec.WithData {
					g.w("    %s(%s, cur_d, %s) ? {\n", legal, stateLit, stepVar)
					g.w("      enabled = enabled + u32(1)\n")
					g.w("      nbuf[u32(0)] = cur_d\n")
					g.w("      %s: %s = %s(%s, span(&nbuf), %s)\n", nsVar, spec.StateType, next, stateLit, stepVar)
					g.w("      %srecord_succ(cur_id, cur_depth, u32(%d), %s, nbuf[u32(0)], max_states, states, parent, action, depth, ht, ht_mask, inv_fail, reach_hit%s, run)\n",
						p, sv.StartRank, nsVar, extraArgs)
					g.w("    } | { }\n")
				} else {
					g.w("    %s(%s, %s) ? {\n", legal, stateLit, stepVar)
					g.w("      enabled = enabled + u32(1)\n")
					g.w("      %s: %s = %s(%s, %s)\n", nsVar, spec.StateType, next, stateLit, stepVar)
					g.w("      %srecord_succ(cur_id, cur_depth, u32(%d), %s, max_states, states, parent, action, depth, ht, ht_mask, inv_fail, reach_hit%s, run)\n",
						p, sv.StartRank, nsVar, extraArgs)
					g.w("    } | { }\n")
				}
				g.w("  } | { }\n")
				continue
			}

			// Variant with scalar or record payload: emit nested while loops matching
			// prove/domains.go rank order (last dimension varies fastest).
			g.w("  %s: u32 = u32(%d)\n", rankVar, sv.StartRank)
			indent := "  "
			var dimExprs []string
			for di, dim := range sv.PayloadDims {
				idxVar := fmt.Sprintf("i_v%d_d%d", vi, di)
				g.w("%s%s: u32 = u32(0)\n", indent, idxVar)
				g.w("%swhile %s < u32(%d) && !run[u32(0)].truncated && !run[u32(0)].stop_now {\n", indent, idxVar, dim.Count)
				indent += "  "
				dimExprs = append(dimExprs, g.dimValueOakExpr(vi, di, dim, idxVar))
			}

			var payloadExpr string
			if sv.IsRecord {
				parts := make([]string, len(sv.FieldNames))
				for di, fn := range sv.FieldNames {
					parts[di] = fmt.Sprintf("%s: %s", fn, dimExprs[di])
				}
				payloadExpr = fmt.Sprintf("%s { %s }", sv.RecordName, strings.Join(parts, ", "))
			} else {
				payloadExpr = dimExprs[0]
			}
			g.w("%s%s: %s = %s.%s(%s)\n", indent, stepVar, spec.StepType, spec.StepType, sv.VariantName, payloadExpr)
			if spec.WithData {
				g.w("%s%s(%s, cur_d, %s) ? {\n", indent, legal, stateLit, stepVar)
				g.w("%s  enabled = enabled + u32(1)\n", indent)
				g.w("%s  nbuf[u32(0)] = cur_d\n", indent)
				g.w("%s  %s: %s = %s(%s, span(&nbuf), %s)\n", indent, nsVar, spec.StateType, next, stateLit, stepVar)
				g.w("%s  %srecord_succ(cur_id, cur_depth, %s, %s, nbuf[u32(0)], max_states, states, parent, action, depth, ht, ht_mask, inv_fail, reach_hit%s, run)\n",
					indent, p, rankVar, nsVar, extraArgs)
				g.w("%s} | { }\n", indent)
			} else {
				g.w("%s%s(%s, %s) ? {\n", indent, legal, stateLit, stepVar)
				g.w("%s  enabled = enabled + u32(1)\n", indent)
				g.w("%s  %s: %s = %s(%s, %s)\n", indent, nsVar, spec.StateType, next, stateLit, stepVar)
				g.w("%s  %srecord_succ(cur_id, cur_depth, %s, %s, max_states, states, parent, action, depth, ht, ht_mask, inv_fail, reach_hit%s, run)\n",
					indent, p, rankVar, nsVar, extraArgs)
				g.w("%s} | { }\n", indent)
			}
			g.w("%s%s = %s + u32(1)\n", indent, rankVar, rankVar)

			for di := len(sv.PayloadDims) - 1; di >= 0; di-- {
				idxVar := fmt.Sprintf("i_v%d_d%d", vi, di)
				g.w("%s%s = %s + u32(1)\n", indent, idxVar, idxVar)
				indent = indent[:len(indent)-2]
				g.w("%s}\n", indent)
			}
		}

		g.w("  enabled\n")
		g.w("}\n\n")
	}
}

func (g *oakEmitter) dimValueOakExpr(vi, di int, dim domainDim, idxVar string) string {
	switch dim.Kind {
	case dimUnit:
		return "()"
	case dimBool:
		return fmt.Sprintf("(%s == u32(1))", idxVar)
	case dimEnum:
		return fmt.Sprintf("%su64_to_enum_%s(u64(%s))", g.p, dim.TypeName, idxVar)
	case dimInt:
		var base string
		if dim.Contiguous {
			switch dim.BaseType {
			case "u8":
				if dim.Start == 0 {
					base = fmt.Sprintf("u8_trunc_u32(%s)", idxVar)
				} else {
					base = fmt.Sprintf("u8_trunc_u32(%s + u32(%d))", idxVar, dim.Start)
				}
			case "u16":
				if dim.Start == 0 {
					base = fmt.Sprintf("u16_trunc_u32(%s)", idxVar)
				} else {
					base = fmt.Sprintf("u16_trunc_u32(%s + u32(%d))", idxVar, dim.Start)
				}
			case "i8":
				startBits := uint32(uint8(int8(dim.Start)))
				base = fmt.Sprintf("i8_bits_u8(u8_trunc_u32(%s + u32(%d)))", idxVar, startBits)
			case "i16":
				startBits := uint32(uint16(int16(dim.Start)))
				base = fmt.Sprintf("i16_bits_u16(u16_trunc_u32(%s + u32(%d)))", idxVar, startBits)
			default:
				base = fmt.Sprintf("u8_trunc_u32(%s)", idxVar)
			}
		} else {
			base = fmt.Sprintf("%spayload_v%d_d%d(%s)", g.p, vi, di, idxVar)
		}
		if dim.Refinement != "" {
			return fmt.Sprintf("%s(%s)", program(dim.Refinement), base)
		}
		return base
	default:
		return "()"
	}
}

func (g *oakEmitter) emitBFSBatch() {
	p := g.p
	spec := g.spec
	W := spec.WordsPerState
	lwords := g.livenessWordsPerState()

	g.w("%sbfs_batch: (states_ptr: c.Ptr, parent_ptr: c.Ptr, action_ptr: c.Ptr, depth_ptr: c.Ptr, ht_ptr: c.Ptr, cap: u32, ht_cap: u32, max_states: u32, inv_fail: [*]u32, reach_hit: [*]u32", p)
	if lwords > 0 {
		g.w(", live_ptr: c.Ptr")
	}
	if g.plan.RecordEdges {
		g.w(", ef_ptr: c.Ptr, et_ptr: c.Ptr, ea_ptr: c.Ptr, edge_cap: u32")
	}
	g.w(", run: [*]%s): () {\n", g.stateStructType())

	g.w("  unsafe {\n")
	g.w("    states_buf: Buffer[u64] = c.own[u64](states_ptr, cap * u32(%d))\n", W)
	g.w("    parent_buf: Buffer[u32] = c.own[u32](parent_ptr, cap)\n")
	g.w("    action_buf: Buffer[u32] = c.own[u32](action_ptr, cap)\n")
	g.w("    depth_buf: Buffer[u32] = c.own[u32](depth_ptr, cap)\n")
	g.w("    ht_buf: Buffer[u64] = c.own[u64](ht_ptr, ht_cap)\n")
	if lwords > 0 {
		g.w("    live_buf: Buffer[u32] = c.own[u32](live_ptr, cap * u32(%d))\n", lwords)
	}
	if g.plan.RecordEdges {
		g.w("    ef_buf: Buffer[u32] = c.own[u32](ef_ptr, edge_cap)\n")
		g.w("    et_buf: Buffer[u32] = c.own[u32](et_ptr, edge_cap)\n")
		g.w("    ea_buf: Buffer[u32] = c.own[u32](ea_ptr, edge_cap)\n")
	}

	g.w("    {\n")
	g.w("    states: [*]u64 = span(&states_buf)\n")
	g.w("    parent: [*]u32 = span(&parent_buf)\n")
	g.w("    action: [*]u32 = span(&action_buf)\n")
	g.w("    depth: [*]u32 = span(&depth_buf)\n")
	g.w("    ht: [*]u64 = span(&ht_buf)\n")
	g.w("    ht_mask: u32 = ht_cap - u32(1)\n")
	if lwords > 0 {
		g.w("    live_bits: [*]u32 = span(&live_buf)\n")
	}
	if g.plan.RecordEdges {
		g.w("    edge_from: [*]u32 = span(&ef_buf)\n")
		g.w("    edge_to: [*]u32 = span(&et_buf)\n")
		g.w("    edge_act: [*]u32 = span(&ea_buf)\n")
	}

	// Insert initial state on very first call (`n_states == 0`).
	g.w("    run[u32(0)].n_states == u32(0) ? {\n")
	g.w("      max_states == u32(0) ? {\n")
	g.w("        run[u32(0)].truncated = true\n")
	g.w("      } | {\n")
	g.w("        s0: %s = %s()\n", spec.StateType, program(spec.Prefix+"_initial"))
	if spec.WithData {
		g.w("        d0: %s = %s()\n", spec.DataType, program(spec.Prefix+"_initial_data"))
	}
	g.w("        p0: [%d]u64\n", W)
	if spec.WithData {
		g.w("        %spack(s0, d0, span(&p0))\n", p)
	} else {
		g.w("        %spack(s0, span(&p0))\n", p)
	}
	g.w("        pv0: []u64 = view(&p0)\n")
	g.w("        h0: u64 = %shash_state(pv0)\n", p)
	g.w("        fp0: u64 = h0 >> u64(32)\n")
	g.w("        pos0: u32 = u32_trunc_u64(h0) & ht_mask\n")
	for wi := 0; wi < W; wi++ {
		g.w("        states[u32(%d)] = p0[u32(%d)]\n", wi, wi)
	}
	g.w("        parent[u32(0)] = %sNONE\n", p)
	g.w("        action[u32(0)] = %sNONE\n", p)
	g.w("        depth[u32(0)] = u32(0)\n")
	g.w("        ht[pos0] = (fp0 << u64(32)) | u64(1)\n")
	g.w("        run[u32(0)].n_states = u32(1)\n")
	g.w("        run[u32(0)].digest_xor = h0\n")
	g.w("        run[u32(0)].digest_sum = h0\n")
	initEvalArgs := "s0"
	if spec.WithData {
		initEvalArgs = "s0, d0"
	}
	if lwords > 0 {
		g.w("        %seval_state(%s, u32(0), inv_fail, reach_hit, live_bits, run)\n", p, initEvalArgs)
	} else {
		g.w("        %seval_state(%s, u32(0), inv_fail, reach_hit, run)\n", p, initEvalArgs)
	}
	g.w("      }\n")
	g.w("    } | { }\n")

	// Main BFS loop.
	extraArgs := ""
	if lwords > 0 {
		extraArgs += ", live_bits"
	}
	if g.plan.RecordEdges {
		extraArgs += ", edge_from, edge_to, edge_act"
	}

	g.w("    run[u32(0)].need_grow = u32(0)\n")
	g.w("    while run[u32(0)].head < run[u32(0)].n_states && !run[u32(0)].truncated && !run[u32(0)].stop_now {\n")
	g.w("      (cap < max_states && (cap - run[u32(0)].n_states) < u32(%d)) ? {\n", g.plan.MaxBranching)
	g.w("        run[u32(0)].need_grow = u32(1)\n")
	g.w("        break\n")
	g.w("      } | { }\n")
	if g.plan.RecordEdges {
		g.w("      (edge_cap - run[u32(0)].n_edges) < u32(%d) ? {\n", g.plan.MaxBranching)
		g.w("        run[u32(0)].need_grow = u32(2)\n")
		g.w("        break\n")
		g.w("      } | { }\n")
	}
	g.w("      cur_id: u32 = run[u32(0)].head\n")
	g.w("      cur_depth: u32 = depth[cur_id]\n")
	g.w("      cur_tag: u64 = %sunpack_tag(states, cur_id)\n", p)
	if spec.WithData {
		g.w("      cur_d: %s = %sunpack_data(states, cur_id)\n", spec.DataType, p)
	}
	g.w("      enabled: u32 = u32(0)\n")
	if len(spec.States) == 1 {
		if spec.WithData {
			g.w("      enabled = %sexpand_s0(cur_id, cur_depth, cur_d, max_states, states, parent, action, depth, ht, ht_mask, inv_fail, reach_hit%s, run)\n", p, extraArgs)
		} else {
			g.w("      enabled = %sexpand_s0(cur_id, cur_depth, max_states, states, parent, action, depth, ht, ht_mask, inv_fail, reach_hit%s, run)\n", p, extraArgs)
		}
	} else {
		g.w("      ")
		for si := range spec.States {
			var call string
			if spec.WithData {
				call = fmt.Sprintf("%sexpand_s%d(cur_id, cur_depth, cur_d, max_states, states, parent, action, depth, ht, ht_mask, inv_fail, reach_hit%s, run)", p, si, extraArgs)
			} else {
				call = fmt.Sprintf("%sexpand_s%d(cur_id, cur_depth, max_states, states, parent, action, depth, ht, ht_mask, inv_fail, reach_hit%s, run)", p, si, extraArgs)
			}
			if si < len(spec.States)-1 {
				g.w("cur_tag == u64(%d) ? { enabled = %s } | { ", si, call)
			} else {
				g.w("enabled = %s", call)
			}
		}
		for si := 0; si < len(spec.States)-1; si++ {
			g.w(" }")
		}
		g.w("\n")
	}
	if g.plan.CheckDeadlock {
		g.w("      (enabled == u32(0) && !run[u32(0)].truncated && run[u32(0)].deadlock_state == %sNONE) ? {\n", p)
		if spec.WithData {
			g.w("        %sis_terminal(%stag_state(cur_tag), cur_d) ? { } | { run[u32(0)].deadlock_state = cur_id }\n", p, p)
		} else {
			g.w("        %sis_terminal(%stag_state(cur_tag)) ? { } | { run[u32(0)].deadlock_state = cur_id }\n", p, p)
		}
		g.w("      } | { }\n")
	}
	g.w("      run[u32(0)].head = cur_id + u32(1)\n")
	g.w("    }\n")
	g.w("    }\n")

	// Disown every buffer cleanly before leaving unsafe block.
	if g.plan.RecordEdges {
		g.w("    rel_ea: c.Ptr = c.disown(ea_buf)\n")
		g.w("    rel_et: c.Ptr = c.disown(et_buf)\n")
		g.w("    rel_ef: c.Ptr = c.disown(ef_buf)\n")
		g.w("    _ = rel_ea\n    _ = rel_et\n    _ = rel_ef\n")
	}
	if lwords > 0 {
		g.w("    rel_live: c.Ptr = c.disown(live_buf)\n")
		g.w("    _ = rel_live\n")
	}
	g.w("    rel_ht: c.Ptr = c.disown(ht_buf)\n")
	g.w("    rel_depth: c.Ptr = c.disown(depth_buf)\n")
	g.w("    rel_action: c.Ptr = c.disown(action_buf)\n")
	g.w("    rel_parent: c.Ptr = c.disown(parent_buf)\n")
	g.w("    rel_states: c.Ptr = c.disown(states_buf)\n")
	g.w("    _ = rel_ht\n    _ = rel_depth\n    _ = rel_action\n    _ = rel_parent\n    _ = rel_states\n")
	g.w("  }\n")
	g.w("}\n\n")
}

func (g *oakEmitter) emitGrowHelpers() {
	p := g.p
	W := g.spec.WordsPerState
	lwords := g.livenessWordsPerState()

	// Copy + rehash state arenas into larger capacity.
	g.w("%sgrow_states: (n_states: u32, old_cap: u32, new_cap: u32, new_ht_cap: u32, old_states: c.Ptr, old_parent: c.Ptr, old_action: c.Ptr, old_depth: c.Ptr, new_states: c.Ptr, new_parent: c.Ptr, new_action: c.Ptr, new_depth: c.Ptr, new_ht: c.Ptr", p)
	if lwords > 0 {
		g.w(", old_live: c.Ptr, new_live: c.Ptr")
	}
	g.w("): () {\n")
	g.w("  unsafe {\n")
	g.w("    osb: Buffer[u64] = c.own[u64](old_states, old_cap * u32(%d))\n", W)
	g.w("    opb: Buffer[u32] = c.own[u32](old_parent, old_cap)\n")
	g.w("    oab: Buffer[u32] = c.own[u32](old_action, old_cap)\n")
	g.w("    odb: Buffer[u32] = c.own[u32](old_depth, old_cap)\n")
	g.w("    nsb: Buffer[u64] = c.own[u64](new_states, new_cap * u32(%d))\n", W)
	g.w("    npb: Buffer[u32] = c.own[u32](new_parent, new_cap)\n")
	g.w("    nab: Buffer[u32] = c.own[u32](new_action, new_cap)\n")
	g.w("    ndb: Buffer[u32] = c.own[u32](new_depth, new_cap)\n")
	g.w("    nhtb: Buffer[u64] = c.own[u64](new_ht, new_ht_cap)\n")
	if lwords > 0 {
		g.w("    olb: Buffer[u32] = c.own[u32](old_live, old_cap * u32(%d))\n", lwords)
		g.w("    nlb: Buffer[u32] = c.own[u32](new_live, new_cap * u32(%d))\n", lwords)
	}
	g.w("    {\n")
	g.w("    os: []u64 = view(&osb)\n")
	g.w("    op: []u32 = view(&opb)\n")
	g.w("    oa: []u32 = view(&oab)\n")
	g.w("    od: []u32 = view(&odb)\n")
	g.w("    ns: [*]u64 = span(&nsb)\n")
	g.w("    np: [*]u32 = span(&npb)\n")
	g.w("    na: [*]u32 = span(&nab)\n")
	g.w("    nd: [*]u32 = span(&ndb)\n")
	g.w("    nht: [*]u64 = span(&nhtb)\n")
	if lwords > 0 {
		g.w("    ol: []u32 = view(&olb)\n")
		g.w("    nl: [*]u32 = span(&nlb)\n")
	}
	g.w("    mask: u32 = new_ht_cap - u32(1)\n")
	g.w("    tmp: [%d]u64\n", W)
	g.w("    i: u32 = u32(0)\n")
	g.w("    while i < n_states {\n")
	g.w("      np[i] = op[i]\n")
	g.w("      na[i] = oa[i]\n")
	g.w("      nd[i] = od[i]\n")
	if W == 1 {
		g.w("      w0: u64 = os[i]\n")
		g.w("      ns[i] = w0\n")
		g.w("      tmp[u32(0)] = w0\n")
	} else {
		g.w("      base: u32 = i * u32(%d)\n", W)
		for wi := 0; wi < W; wi++ {
			g.w("      tw%d: u64 = os[base + u32(%d)]\n", wi, wi)
			g.w("      ns[base + u32(%d)] = tw%d\n", wi, wi)
			g.w("      tmp[u32(%d)] = tw%d\n", wi, wi)
		}
	}
	if lwords > 0 {
		if lwords == 1 {
			g.w("      nl[i] = ol[i]\n")
		} else {
			g.w("      lbase: u32 = i * u32(%d)\n", lwords)
			for lw := 0; lw < lwords; lw++ {
				g.w("      nl[lbase + u32(%d)] = ol[lbase + u32(%d)]\n", lw, lw)
			}
		}
	}
	g.w("      h: u64 = %shash_state(view(&tmp))\n", p)
	g.w("      fp: u64 = h >> u64(32)\n")
	g.w("      pos: u32 = u32_trunc_u64(h) & mask\n")
	g.w("      while nht[pos] != u64(0) {\n")
	g.w("        pos = (pos + u32(1)) & mask\n")
	g.w("      }\n")
	g.w("      nht[pos] = (fp << u64(32)) | u64(i + u32(1))\n")
	g.w("      i = i + u32(1)\n")
	g.w("    }\n")
	g.w("    }\n")
	if lwords > 0 {
		g.w("    r_nlb: c.Ptr = c.disown(nlb)\n    r_olb: c.Ptr = c.disown(olb)\n    _ = r_nlb\n    _ = r_olb\n")
	}
	g.w("    r_nht: c.Ptr = c.disown(nhtb)\n    r_nd: c.Ptr = c.disown(ndb)\n    r_na: c.Ptr = c.disown(nab)\n    r_np: c.Ptr = c.disown(npb)\n    r_ns: c.Ptr = c.disown(nsb)\n")
	g.w("    r_od: c.Ptr = c.disown(odb)\n    r_oa: c.Ptr = c.disown(oab)\n    r_op: c.Ptr = c.disown(opb)\n    r_os: c.Ptr = c.disown(osb)\n")
	g.w("    _ = r_nht\n    _ = r_nd\n    _ = r_na\n    _ = r_np\n    _ = r_ns\n    _ = r_od\n    _ = r_oa\n    _ = r_op\n    _ = r_os\n")
	g.w("  }\n")
	g.w("}\n\n")

	if g.plan.RecordEdges {
		g.w("%sgrow_edges: (n_edges: u32, old_cap: u32, new_cap: u32, old_ef: c.Ptr, old_et: c.Ptr, old_ea: c.Ptr, new_ef: c.Ptr, new_et: c.Ptr, new_ea: c.Ptr): () {\n", p)
		g.w("  unsafe {\n")
		g.w("    oef: Buffer[u32] = c.own[u32](old_ef, old_cap)\n")
		g.w("    oet: Buffer[u32] = c.own[u32](old_et, old_cap)\n")
		g.w("    oea: Buffer[u32] = c.own[u32](old_ea, old_cap)\n")
		g.w("    nef: Buffer[u32] = c.own[u32](new_ef, new_cap)\n")
		g.w("    net: Buffer[u32] = c.own[u32](new_et, new_cap)\n")
		g.w("    nea: Buffer[u32] = c.own[u32](new_ea, new_cap)\n")
		g.w("    {\n")
		g.w("    sf: []u32 = view(&oef)\n")
		g.w("    st: []u32 = view(&oet)\n")
		g.w("    sa: []u32 = view(&oea)\n")
		g.w("    df: [*]u32 = span(&nef)\n")
		g.w("    dt: [*]u32 = span(&net)\n")
		g.w("    da: [*]u32 = span(&nea)\n")
		g.w("    i: u32 = u32(0)\n")
		g.w("    while i < n_edges {\n")
		g.w("      df[i] = sf[i]\n")
		g.w("      dt[i] = st[i]\n")
		g.w("      da[i] = sa[i]\n")
		g.w("      i = i + u32(1)\n")
		g.w("    }\n")
		g.w("    }\n")
		g.w("    r_nea: c.Ptr = c.disown(nea)\n    r_net: c.Ptr = c.disown(net)\n    r_nef: c.Ptr = c.disown(nef)\n")
		g.w("    r_oea: c.Ptr = c.disown(oea)\n    r_oet: c.Ptr = c.disown(oet)\n    r_oef: c.Ptr = c.disown(oef)\n")
		g.w("    _ = r_nea\n    _ = r_net\n    _ = r_nef\n    _ = r_oea\n    _ = r_oet\n    _ = r_oef\n")
		g.w("  }\n")
		g.w("}\n\n")
	}
}

func (g *oakEmitter) emitTraceOutput() {
	p := g.p
	lwords := g.livenessWordsPerState()

	// Write a single target state index + shortest reconstructed action-rank path.
	g.w("%semit_trace_for: (out: [*]u8, pos: [*]u32, target: u32, parent: []u32, action: []u32, depth: []u32): () {\n", p)
	g.w("  %sput_u32(out, pos, target)\n", p)
	g.w("  target != %sNONE ? {\n", p)
	g.w("    tlen: u32 = depth[target]\n")
	g.w("    %sput_u32(out, pos, tlen)\n", p)
	g.w("    tlen > u32(0) ? {\n")
	g.w("      tptr: c.Ptr = %scalloc(c.Size(tlen), c.Size(u32(4)))\n", p)
	g.w("      tptr != c.null() ? {\n")
	g.w("        unsafe {\n")
	g.w("          tbuf: Buffer[u32] = c.own[u32](tptr, tlen)\n")
	g.w("          {\n")
	g.w("          ts: [*]u32 = span(&tbuf)\n")
	g.w("          cur: u32 = target\n")
	g.w("          k: u32 = tlen\n")
	g.w("          while k > u32(0) {\n")
	g.w("            k = k - u32(1)\n")
	g.w("            ts[k] = action[cur]\n")
	g.w("            cur = parent[cur]\n")
	g.w("          }\n")
	g.w("          j: u32 = u32(0)\n")
	g.w("          while j < tlen {\n")
	g.w("            %sput_u32(out, pos, ts[j])\n", p)
	g.w("            j = j + u32(1)\n")
	g.w("          }\n")
	g.w("          }\n")
	g.w("          %sfree(c.disown(tbuf))\n", p)
	g.w("        }\n")
	g.w("      } | { }\n")
	g.w("    } | { }\n")
	g.w("  } | { }\n")
	g.w("}\n\n")

	// Emit full binary output stream.
	g.w("%semit_report: (parent_ptr: c.Ptr, action_ptr: c.Ptr, depth_ptr: c.Ptr, cap: u32, inv_fail: []u32, reach_hit: []u32", p)
	if lwords > 0 {
		g.w(", live_ptr: c.Ptr")
	}
	if g.plan.RecordEdges {
		g.w(", ef_ptr: c.Ptr, et_ptr: c.Ptr, ea_ptr: c.Ptr, edge_cap: u32")
	}
	g.w(", run: %s, bfs_nanos: u64, oom: Bool): () {\n", g.stateStructType())
	g.w("  out_arr: [4096]u8\n")
	g.w("  pos_arr: [1]u32 = [1]u32{ u32(0) }\n")
	g.w("  out: [*]u8 = span(&out_arr)\n")
	g.w("  pos: [*]u32 = span(&pos_arr)\n")
	g.w("  flags: u32 = u32(0)\n")
	g.w("  run.truncated ? { flags = flags | u32(1) } | { }\n")
	if g.plan.RecordEdges {
		g.w("  flags = flags | u32(2)\n")
	}
	g.w("  oom ? { flags = flags | u32(4) } | { }\n")
	g.w("  digest: u64 = %smix64(run.digest_xor ^ %smix64(run.digest_sum))\n", p, p)

	// Header.
	g.w("  %sput_u32(out, pos, u32(0x584B414F))\n", p) // "OAKX"
	g.w("  %sput_u32(out, pos, u32(1))\n", p)          // wire version 1
	g.w("  %sput_u32(out, pos, flags)\n", p)
	g.w("  %sput_u32(out, pos, u32(%d))\n", p, g.spec.WordsPerState)
	g.w("  %sput_u64(out, pos, u64(run.n_states))\n", p)
	g.w("  %sput_u64(out, pos, run.n_transitions)\n", p)
	g.w("  %sput_u32(out, pos, run.max_depth)\n", p)
	g.w("  %sput_u64(out, pos, digest)\n", p)
	g.w("  %sput_u64(out, pos, bfs_nanos)\n", p)
	g.w("  %sput_u32(out, pos, u32(%d))\n", p, len(g.plan.Invariants))
	g.w("  %sput_u32(out, pos, u32(%d))\n", p, len(g.plan.Reachability))
	deadlockFlag := 0
	if g.plan.CheckDeadlock {
		deadlockFlag = 1
	}
	g.w("  %sput_u32(out, pos, u32(%d))\n", p, deadlockFlag)
	g.w("  %sput_u32(out, pos, u32(%d))\n", p, len(g.plan.LivenessEntries))

	g.w("  !oom ? {\n")
	g.w("    unsafe {\n")
	g.w("      pb: Buffer[u32] = c.own[u32](parent_ptr, cap)\n")
	g.w("      ab: Buffer[u32] = c.own[u32](action_ptr, cap)\n")
	g.w("      db: Buffer[u32] = c.own[u32](depth_ptr, cap)\n")
	g.w("      {\n")
	g.w("      pv: []u32 = view(&pb)\n")
	g.w("      av: []u32 = view(&ab)\n")
	g.w("      dv: []u32 = view(&db)\n")
	for k := range g.plan.Invariants {
		g.w("      %semit_trace_for(out, pos, inv_fail[u32(%d)], pv, av, dv)\n", p, k)
	}
	if g.plan.CheckDeadlock {
		g.w("      %semit_trace_for(out, pos, run.deadlock_state, pv, av, dv)\n", p)
	}
	for k := range g.plan.Reachability {
		g.w("      %semit_trace_for(out, pos, reach_hit[u32(%d)], pv, av, dv)\n", p, k)
	}
	if g.plan.RecordEdges {
		g.w("      %sput_u32(out, pos, run.n_states)\n", p)
		g.w("      gi: u32 = u32(0)\n")
		g.w("      while gi < run.n_states {\n")
		g.w("        %sput_u32(out, pos, pv[gi])\n", p)
		g.w("        gi = gi + u32(1)\n")
		g.w("      }\n")
		g.w("      gi = u32(0)\n")
		g.w("      while gi < run.n_states {\n")
		g.w("        %sput_u32(out, pos, av[gi])\n", p)
		g.w("        gi = gi + u32(1)\n")
		g.w("      }\n")
		g.w("      %sput_u32(out, pos, u32(%d))\n", p, lwords)
		if lwords > 0 {
			g.w("      lb: Buffer[u32] = c.own[u32](live_ptr, cap * u32(%d))\n", lwords)
			g.w("      {\n")
			g.w("      lv: []u32 = view(&lb)\n")
			g.w("      ltotal: u32 = run.n_states * u32(%d)\n", lwords)
			g.w("      li: u32 = u32(0)\n")
			g.w("      while li < ltotal {\n")
			g.w("        %sput_u32(out, pos, lv[li])\n", p)
			g.w("        li = li + u32(1)\n")
			g.w("      }\n")
			g.w("      }\n")
			g.w("      r_lb: c.Ptr = c.disown(lb)\n      _ = r_lb\n")
		}
		g.w("      efb: Buffer[u32] = c.own[u32](ef_ptr, edge_cap)\n")
		g.w("      etb: Buffer[u32] = c.own[u32](et_ptr, edge_cap)\n")
		g.w("      eab: Buffer[u32] = c.own[u32](ea_ptr, edge_cap)\n")
		g.w("      {\n")
		g.w("      efv: []u32 = view(&efb)\n")
		g.w("      etv: []u32 = view(&etb)\n")
		g.w("      eav: []u32 = view(&eab)\n")
		g.w("      %sput_u64(out, pos, u64(run.n_edges))\n", p)
		g.w("      ej: u32 = u32(0)\n")
		g.w("      while ej < run.n_edges {\n")
		g.w("        %sput_u32(out, pos, efv[ej])\n", p)
		g.w("        %sput_u32(out, pos, etv[ej])\n", p)
		g.w("        %sput_u32(out, pos, eav[ej])\n", p)
		g.w("        ej = ej + u32(1)\n")
		g.w("      }\n")
		g.w("      }\n")
		g.w("      r_eab: c.Ptr = c.disown(eab)\n      r_etb: c.Ptr = c.disown(etb)\n      r_efb: c.Ptr = c.disown(efb)\n")
		g.w("      _ = r_eab\n      _ = r_etb\n      _ = r_efb\n")
	}
	g.w("      }\n")
	g.w("      r_db: c.Ptr = c.disown(db)\n      r_ab: c.Ptr = c.disown(ab)\n      r_pb: c.Ptr = c.disown(pb)\n")
	g.w("      _ = r_db\n      _ = r_ab\n      _ = r_pb\n")
	g.w("    }\n")
	g.w("  } | { }\n")
	g.w("  %sflush(out, pos)\n", p)
	g.w("}\n\n")
}

func (g *oakEmitter) emitEntry() {
	p := g.p
	W := g.spec.WordsPerState
	lwords := g.livenessWordsPerState()

	invCap := len(g.plan.Invariants)
	if invCap == 0 {
		invCap = 1
	}
	reachCap := len(g.plan.Reachability)
	if reachCap == 0 {
		reachCap = 1
	}

	initCap := uint32(4096)
	if g.plan.MaxBranching*2 > initCap {
		initCap = g.plan.MaxBranching * 2
	}
	if initCap > g.plan.MaxStates {
		initCap = g.plan.MaxStates
	}
	if initCap == 0 {
		initCap = 1
	}

	initEdgeCap := uint32(8192)
	if g.plan.MaxBranching*4 > initEdgeCap {
		initEdgeCap = g.plan.MaxBranching * 4
	}

	g.w("%s: (): i32 {\n", g.plan.EntryName)
	g.w("  t_start: i64 = i64(%smonotonic_nanos())\n", p)
	g.w("  max_states: u32 = u32(%d)\n", g.plan.MaxStates)
	g.w("  cap: u32 = u32(%d)\n", initCap)
	g.w("  ht_cap: u32 = %snext_pow2(cap * u32(2))\n", p)

	g.w("  states_ptr: c.Ptr = %scalloc(c.Size(cap * u32(%d)), c.Size(u32(8)))\n", p, W)
	g.w("  parent_ptr: c.Ptr = %scalloc(c.Size(cap), c.Size(u32(4)))\n", p)
	g.w("  action_ptr: c.Ptr = %scalloc(c.Size(cap), c.Size(u32(4)))\n", p)
	g.w("  depth_ptr: c.Ptr = %scalloc(c.Size(cap), c.Size(u32(4)))\n", p)
	g.w("  ht_ptr: c.Ptr = %scalloc(c.Size(ht_cap), c.Size(u32(8)))\n", p)
	if lwords > 0 {
		g.w("  live_ptr: c.Ptr = %scalloc(c.Size(cap * u32(%d)), c.Size(u32(4)))\n", p, lwords)
	}
	if g.plan.RecordEdges {
		g.w("  edge_cap: u32 = u32(%d)\n", initEdgeCap)
		g.w("  ef_ptr: c.Ptr = %scalloc(c.Size(edge_cap), c.Size(u32(4)))\n", p)
		g.w("  et_ptr: c.Ptr = %scalloc(c.Size(edge_cap), c.Size(u32(4)))\n", p)
		g.w("  ea_ptr: c.Ptr = %scalloc(c.Size(edge_cap), c.Size(u32(4)))\n", p)
	}

	g.w("  inv_fail_arr: [%d]u32\n", invCap)
	g.w("  ii: u32 = u32(0)\n")
	g.w("  while ii < u32(%d) {\n", invCap)
	g.w("    inv_fail_arr[ii] = %sNONE\n", p)
	g.w("    ii = ii + u32(1)\n")
	g.w("  }\n")
	g.w("  reach_hit_arr: [%d]u32\n", reachCap)
	g.w("  ri: u32 = u32(0)\n")
	g.w("  while ri < u32(%d) {\n", reachCap)
	g.w("    reach_hit_arr[ri] = %sNONE\n", p)
	g.w("    ri = ri + u32(1)\n")
	g.w("  }\n")

	g.w("  run_arr: [1]%s = [1]%s{ %s {\n", g.stateStructType(), g.stateStructType(), g.stateStructType())
	g.w("    head: u32(0),\n")
	g.w("    n_states: u32(0),\n")
	g.w("    n_transitions: u64(0),\n")
	g.w("    max_depth: u32(0),\n")
	g.w("    truncated: false,\n")
	g.w("    digest_xor: u64(0),\n")
	g.w("    digest_sum: u64(0),\n")
	g.w("    n_edges: u32(0),\n")
	g.w("    deadlock_state: %sNONE,\n", p)
	g.w("    stop_now: false,\n")
	g.w("    need_grow: u32(0)\n")
	g.w("  } }\n")

	g.w("  oom: Bool = states_ptr == c.null() || parent_ptr == c.null() || action_ptr == c.null() || depth_ptr == c.null() || ht_ptr == c.null()")
	if lwords > 0 {
		g.w(" || live_ptr == c.null()")
	}
	if g.plan.RecordEdges {
		g.w(" || ef_ptr == c.null() || et_ptr == c.null() || ea_ptr == c.null()")
	}
	g.w("\n")

	g.w("  while !oom {\n")
	g.w("    %sbfs_batch(states_ptr, parent_ptr, action_ptr, depth_ptr, ht_ptr, cap, ht_cap, max_states, span(&inv_fail_arr), span(&reach_hit_arr)", p)
	if lwords > 0 {
		g.w(", live_ptr")
	}
	if g.plan.RecordEdges {
		g.w(", ef_ptr, et_ptr, ea_ptr, edge_cap")
	}
	g.w(", span(&run_arr))\n")

	g.w("    ng: u32 = run_arr[u32(0)].need_grow\n")
	g.w("    ng == u32(0) ? { break } | { }\n")

	// Grow state arenas (ng == 1).
	g.w("    ng == u32(1) ? {\n")
	g.w("      new_cap: u32 = cap * u32(2)\n")
	g.w("      min_cap: u32 = run_arr[u32(0)].n_states + u32(%d)\n", g.plan.MaxBranching)
	g.w("      new_cap < min_cap ? { new_cap = min_cap } | { }\n")
	g.w("      new_cap > max_states ? { new_cap = max_states } | { }\n")
	g.w("      new_ht_cap: u32 = %snext_pow2(new_cap * u32(2))\n", p)
	g.w("      ns_ptr: c.Ptr = %scalloc(c.Size(new_cap * u32(%d)), c.Size(u32(8)))\n", p, W)
	g.w("      np_ptr: c.Ptr = %scalloc(c.Size(new_cap), c.Size(u32(4)))\n", p)
	g.w("      na_ptr: c.Ptr = %scalloc(c.Size(new_cap), c.Size(u32(4)))\n", p)
	g.w("      nd_ptr: c.Ptr = %scalloc(c.Size(new_cap), c.Size(u32(4)))\n", p)
	g.w("      nht_ptr: c.Ptr = %scalloc(c.Size(new_ht_cap), c.Size(u32(8)))\n", p)
	if lwords > 0 {
		g.w("      nl_ptr: c.Ptr = %scalloc(c.Size(new_cap * u32(%d)), c.Size(u32(4)))\n", p, lwords)
		g.w("      (ns_ptr == c.null() || np_ptr == c.null() || na_ptr == c.null() || nd_ptr == c.null() || nht_ptr == c.null() || nl_ptr == c.null()) ? {\n")
	} else {
		g.w("      (ns_ptr == c.null() || np_ptr == c.null() || na_ptr == c.null() || nd_ptr == c.null() || nht_ptr == c.null()) ? {\n")
	}
	g.w("        ns_ptr != c.null() ? { %sfree(ns_ptr) } | { }\n", p)
	g.w("        np_ptr != c.null() ? { %sfree(np_ptr) } | { }\n", p)
	g.w("        na_ptr != c.null() ? { %sfree(na_ptr) } | { }\n", p)
	g.w("        nd_ptr != c.null() ? { %sfree(nd_ptr) } | { }\n", p)
	g.w("        nht_ptr != c.null() ? { %sfree(nht_ptr) } | { }\n", p)
	if lwords > 0 {
		g.w("        nl_ptr != c.null() ? { %sfree(nl_ptr) } | { }\n", p)
	}
	g.w("        oom = true\n")
	g.w("      } | {\n")
	g.w("        %sgrow_states(run_arr[u32(0)].n_states, cap, new_cap, new_ht_cap, states_ptr, parent_ptr, action_ptr, depth_ptr, ns_ptr, np_ptr, na_ptr, nd_ptr, nht_ptr", p)
	if lwords > 0 {
		g.w(", live_ptr, nl_ptr")
	}
	g.w(")\n")
	g.w("        %sfree(states_ptr)\n", p)
	g.w("        %sfree(parent_ptr)\n", p)
	g.w("        %sfree(action_ptr)\n", p)
	g.w("        %sfree(depth_ptr)\n", p)
	g.w("        %sfree(ht_ptr)\n", p)
	if lwords > 0 {
		g.w("        %sfree(live_ptr)\n", p)
		g.w("        live_ptr = nl_ptr\n")
	}
	g.w("        states_ptr = ns_ptr\n")
	g.w("        parent_ptr = np_ptr\n")
	g.w("        action_ptr = na_ptr\n")
	g.w("        depth_ptr = nd_ptr\n")
	g.w("        ht_ptr = nht_ptr\n")
	g.w("        cap = new_cap\n")
	g.w("        ht_cap = new_ht_cap\n")
	g.w("      }\n")
	g.w("    } | { }\n")

	if g.plan.RecordEdges {
		g.w("    ng == u32(2) ? {\n")
		g.w("      new_ecap: u32 = edge_cap * u32(2)\n")
		g.w("      min_ecap: u32 = run_arr[u32(0)].n_edges + u32(%d)\n", g.plan.MaxBranching)
		g.w("      new_ecap < min_ecap ? { new_ecap = min_ecap } | { }\n")
		g.w("      nef_ptr: c.Ptr = %scalloc(c.Size(new_ecap), c.Size(u32(4)))\n", p)
		g.w("      net_ptr: c.Ptr = %scalloc(c.Size(new_ecap), c.Size(u32(4)))\n", p)
		g.w("      nea_ptr: c.Ptr = %scalloc(c.Size(new_ecap), c.Size(u32(4)))\n", p)
		g.w("      (nef_ptr == c.null() || net_ptr == c.null() || nea_ptr == c.null()) ? {\n")
		g.w("        nef_ptr != c.null() ? { %sfree(nef_ptr) } | { }\n", p)
		g.w("        net_ptr != c.null() ? { %sfree(net_ptr) } | { }\n", p)
		g.w("        nea_ptr != c.null() ? { %sfree(nea_ptr) } | { }\n", p)
		g.w("        oom = true\n")
		g.w("      } | {\n")
		g.w("        %sgrow_edges(run_arr[u32(0)].n_edges, edge_cap, new_ecap, ef_ptr, et_ptr, ea_ptr, nef_ptr, net_ptr, nea_ptr)\n", p)
		g.w("        %sfree(ef_ptr)\n", p)
		g.w("        %sfree(et_ptr)\n", p)
		g.w("        %sfree(ea_ptr)\n", p)
		g.w("        ef_ptr = nef_ptr\n")
		g.w("        et_ptr = net_ptr\n")
		g.w("        ea_ptr = nea_ptr\n")
		g.w("        edge_cap = new_ecap\n")
		g.w("      }\n")
		g.w("    } | { }\n")
	}
	g.w("  }\n")

	// Emit binary report.
	g.w("  t_end: i64 = i64(%smonotonic_nanos())\n", p)
	g.w("  bfs_nanos: u64 = t_end > t_start ? { u64_bits_i64(t_end - t_start) } | { u64(0) }\n")
	g.w("  %semit_report(parent_ptr, action_ptr, depth_ptr, cap, view(&inv_fail_arr), view(&reach_hit_arr)", p)
	if lwords > 0 {
		g.w(", live_ptr")
	}
	if g.plan.RecordEdges {
		g.w(", ef_ptr, et_ptr, ea_ptr, edge_cap")
	}
	g.w(", run_arr[u32(0)], bfs_nanos, oom)\n")

	// Clean up all heap allocations.
	if g.plan.RecordEdges {
		g.w("  ef_ptr != c.null() ? { %sfree(ef_ptr) } | { }\n", p)
		g.w("  et_ptr != c.null() ? { %sfree(et_ptr) } | { }\n", p)
		g.w("  ea_ptr != c.null() ? { %sfree(ea_ptr) } | { }\n", p)
	}
	if lwords > 0 {
		g.w("  live_ptr != c.null() ? { %sfree(live_ptr) } | { }\n", p)
	}
	g.w("  ht_ptr != c.null() ? { %sfree(ht_ptr) } | { }\n", p)
	g.w("  depth_ptr != c.null() ? { %sfree(depth_ptr) } | { }\n", p)
	g.w("  action_ptr != c.null() ? { %sfree(action_ptr) } | { }\n", p)
	g.w("  parent_ptr != c.null() ? { %sfree(parent_ptr) } | { }\n", p)
	g.w("  states_ptr != c.null() ? { %sfree(states_ptr) } | { }\n", p)
	g.w("  oom ? { i32(2) } | { i32(0) }\n")
	g.w("}\n")
}
