// Package wasm implements Oak's experimental, import-free Core Wasm profile.
// Structural checks and execution tests are not a formal refinement proof.
package wasm

import (
	"fmt"
	"slices"
	"sort"
	"strconv"
	"unicode/utf8"

	"github.com/SCKelemen/oak/optir"
	"github.com/SCKelemen/oak/wasm/check"
	"github.com/SCKelemen/oak/wasm/encoding"
)

const Profile = check.Profile
const TailCallProfile = check.TailCallProfile
const MemoryProfile = check.MemoryProfile
const StorageProfile = check.StorageProfile

// Export retains Oak types: Wasm's i32 alone cannot distinguish Bool/u32/i32.
// Aggregate parameters and results arrive flattened to their scalar leaves
// (docs/spec/91-wasm.md section 2.3). A one-result function names its result
// in Result; a multi-value function leaves Result empty and lists Results.
type Export struct {
	Name       string       `json:"name"`
	Parameters []optir.Type `json:"parameters"`
	Result     optir.Type   `json:"result"`
	Results    []optir.Type `json:"results,omitempty"`
}

// maxResults bounds multi-value function and call results; the independent
// validator enforces the same limit.
const maxResults = 16

// CFG size bounds materialization work. The forward emitter separately limits
// nesting to maxForwardBlocks, and larger graphs can use the dispatcher.
const maxCFGBlocks = 256

type Module struct {
	Bytes   []byte   `json:"bytes"`
	Exports []Export `json:"exports"`
	Profile string   `json:"profile"`
	// Always false until source-to-decoded-bytes refinement is implemented.
	TranslationVerified bool          `json:"translationVerified"`
	ByteValidation      *check.Report `json:"byteValidation,omitempty"`
}

// FunctionInput binds the structured program retained by the checked frontend
// to its canonical CFG projection. The encoder independently reprojects the
// structure and refuses any disagreement before using it as a lowering plan.
type FunctionInput struct {
	Structured optir.Function
	CFG        optir.CFG
	Internal   bool // called within the module, omitted from its host exports
}

type candidateInput struct {
	internal   bool
	cfg        optir.CFG
	structured *optir.Function
}

type function struct {
	internal     bool
	cfg          optir.CFG
	structured   *optir.Function
	entry        optir.Block
	slots        map[optir.ValueID]storageSlot
	simdCounts   map[optir.ValueID]byte // literal shift/window counts in [0,16]
	vectorLeaf   []vectorInstruction
	inlineBudget *int
	index        uint32
	locals       map[optir.ValueID]uint32
	types        map[optir.ValueID]optir.Type
	localTypes   []byte
	blocks       map[optir.BlockID]int
	tailCalls    map[optir.ValueID]bool

	stackDefinitions map[optir.ValueID]optir.Operation
	stackActive      map[optir.ValueID]bool
	stackConsumed    map[optir.ValueID]bool
}

func valueType(t optir.Type) (byte, error) {
	switch t {
	case "v128":
		return 0x7b, nil
	case "u8", "u16", "u32", "i8", "i16", "i32", "Bool", "()":
		return 0x7f, nil
	case "u64", "i64":
		return 0x7e, nil
	default:
		return 0, fmt.Errorf("wasm: unsupported type %s in %s", t, Profile)
	}
}

// Emit is all-or-nothing. It uses the checked raw CFG, not an optimized
// candidate whose equivalence has not been established for this target.
func Emit(cfgs []optir.CFG) (Module, error) {
	out, err := EncodeCandidate(cfgs)
	if err != nil {
		return Module{}, err
	}
	report, err := out.ValidateBytes()
	if err != nil {
		return Module{}, fmt.Errorf("wasm: emitted bytes refused: %w", err)
	}
	out.ByteValidation = &report
	return out, nil
}

// EmitStructured is the safe combined API for a checked structured/CFG pair.
// Byte validation remains structural and does not claim source translation
// verification.
func EmitStructured(inputs []FunctionInput) (Module, error) {
	out, err := EncodeStructuredCandidate(inputs)
	if err != nil {
		return Module{}, err
	}
	report, err := out.ValidateBytes()
	if err != nil {
		return Module{}, fmt.Errorf("wasm: emitted bytes refused: %w", err)
	}
	out.ByteValidation = &report
	return out, nil
}

// EncodeCandidate is untrusted materialization for a compiler artifact graph.
// It enforces the input subset but does NOT independently admit output bytes.
// Use Emit for the safe combined API, or gate this result with ValidateBytes.
// Its result has no ByteValidation report or translation-verification authority.
func EncodeCandidate(cfgs []optir.CFG) (Module, error) {
	inputs := make([]candidateInput, len(cfgs))
	for i, cfg := range cfgs {
		inputs[i] = candidateInput{cfg: cfg}
	}
	return encodeCandidateInputs(inputs, false)
}

// EncodeStructuredCandidate is untrusted materialization for exact checked
// structured/CFG pairs. Structure is used only as a lowering plan; exact
// reprojection prevents it from acquiring independent semantic authority.
func EncodeStructuredCandidate(inputs []FunctionInput) (Module, error) {
	prepared := make([]candidateInput, len(inputs))
	for i, input := range inputs {
		if err := validateStructuredLimits(input.Structured); err != nil {
			return Module{}, err
		}
		structured, _, err := optir.SnapshotFunction(input.Structured)
		if err != nil {
			return Module{}, fmt.Errorf("wasm: invalid structured function: %w", err)
		}
		cfg, _, err := optir.SnapshotCFG(input.CFG)
		if err != nil {
			return Module{}, fmt.Errorf("wasm: invalid CFG projection: %w", err)
		}
		projected, err := optir.Project(structured)
		if err != nil {
			return Module{}, err
		}
		equal, err := optir.ExactCFGEqual(projected, cfg)
		if err != nil {
			return Module{}, err
		}
		if !equal {
			return Module{}, fmt.Errorf("wasm: structured function %s disagrees with its exact CFG projection", structured.Name)
		}
		prepared[i] = candidateInput{cfg: cfg, structured: &structured, internal: input.Internal}
	}
	return encodeCandidateInputs(prepared, true)
}

func encodeCandidateInputs(inputs []candidateInput, inline bool) (Module, error) {
	if len(inputs) == 0 || len(inputs) > 128 {
		return Module{}, fmt.Errorf("wasm: need 1..128 functions")
	}
	ordered := append([]candidateInput(nil), inputs...)
	sort.Slice(ordered, func(i, j int) bool { return ordered[i].cfg.Name < ordered[j].cfg.Name })
	functions := make([]*function, 0, len(ordered))
	byName := map[string]*function{}
	total := 0
	memory, storage := false, false
	for _, input := range ordered {
		cfg := input.cfg
		if cfg.Name == "" || len(cfg.Name) > 256 || !utf8.ValidString(cfg.Name) || byName[cfg.Name] != nil {
			return Module{}, fmt.Errorf("wasm: invalid or duplicate function name %q", cfg.Name)
		}
		if len(cfg.Blocks) == 0 || len(cfg.Blocks) > maxCFGBlocks || len(cfg.Results) == 0 || len(cfg.Results) > maxResults {
			return Module{}, fmt.Errorf("wasm: %s needs 1..%d blocks and 1..%d results", cfg.Name, maxCFGBlocks, maxResults)
		}
		f := &function{cfg: cfg, structured: input.structured, internal: input.internal, index: uint32(len(functions)), locals: map[optir.ValueID]uint32{}, types: map[optir.ValueID]optir.Type{}, blocks: map[optir.BlockID]int{}}
		for i, b := range cfg.Blocks {
			if b.ID == cfg.Entry {
				f.entry = b
			}
			f.blocks[b.ID] = i
			total += len(b.Operations) + len(b.Parameters)
			for _, op := range b.Operations {
				if optir.IsLinearMemoryOp(op.Code) {
					memory = true
					if op.Code != optir.OpViewRead8 && (op.Code != optir.OpViewCheck || len(op.Attributes) != 0) {
						storage = true
					}
				}
				// Only a call to a flattened multi-value callee has several results.
				results := len(op.Results) == 1 || (op.Code == optir.OpCall && len(op.Results) > 1 && len(op.Results) <= maxResults)
				if !results || len(op.Operands) > 64 || len(op.Attributes) > 1 {
					return Module{}, fmt.Errorf("wasm: unsupported operation shape %s", op.Code)
				}
				for _, a := range op.Attributes {
					if len(a.Value) > 256 && op.Code != optir.OpLinearData {
						return Module{}, fmt.Errorf("wasm: oversized operation attribute")
					}
				}
			}
		}
		if total > 16384 || len(f.entry.Parameters) > 64 {
			return Module{}, fmt.Errorf("wasm: scalar profile size limit exceeded")
		}
		for _, result := range cfg.Results {
			if _, err := valueType(result); err != nil {
				return Module{}, err
			}
			if result == "()" && len(cfg.Results) != 1 {
				return Module{}, fmt.Errorf("wasm: %s has a Unit result inside a multi-value result", cfg.Name)
			}
		}
		if _, err := optir.AnalyzeSCCP(cfg); err != nil {
			return Module{}, fmt.Errorf("wasm: %s: %w", cfg.Name, err)
		}
		define := func(v optir.Value) error {
			if _, exists := f.locals[v.ID]; exists {
				return nil
			}
			if v.Type == "v128" {
				storage = true
			}
			t, err := valueType(v.Type)
			if err != nil {
				return err
			}
			f.locals[v.ID] = uint32(len(f.localTypes))
			f.types[v.ID] = v.Type
			f.localTypes = append(f.localTypes, t)
			return nil
		}
		for _, p := range f.entry.Parameters {
			if p.Type == "()" {
				return Module{}, fmt.Errorf("wasm: Unit parameters are not supported")
			}
			if err := define(p); err != nil {
				return Module{}, err
			}
		}
		for _, b := range cfg.Blocks {
			for _, p := range b.Parameters {
				if err := define(p); err != nil {
					return Module{}, err
				}
			}
			for _, op := range b.Operations {
				for _, result := range op.Results {
					if err := define(result); err != nil {
						return Module{}, err
					}
				}
			}
		}
		functions = append(functions, f)
		byName[cfg.Name] = f
	}
	var layout storagePlan
	if storage {
		var err error
		layout, err = planStorage(functions)
		if err != nil {
			return Module{}, err
		}
		memory = true
	}
	remainingInline := maxVectorInlineInstructions
	if storage && inline {
		for _, f := range functions {
			f.vectorLeaf = f.vectorExpression()
			f.inlineBudget = &remainingInline
		}
	}
	// Wrappers share the implementation's type index. Internal calls continue
	// to target the implementation and can use compiler-owned storage.
	wrappers := map[uint32]uint32{}
	var wrapperDecls, wrapperCode binary
	exportCount := 0
	for _, f := range functions {
		if f.internal {
			continue
		}
		exportCount++
		if layout.end > 0 {
			if body := f.storageEntry(layout.end); body != nil {
				wrappers[f.index] = uint32(len(functions) + len(wrappers))
				wrapperDecls.u(uint64(f.index))
				wrapperCode.u(uint64(len(body)))
				wrapperCode = append(wrapperCode, body...)
			}
		}
	}
	var types, decls, exports, code binary
	types.u(uint64(len(functions)))
	decls.u(uint64(len(functions) + len(wrappers)))
	if memory {
		exportCount++
	}
	if layout.active {
		exportCount++
	}
	exports.u(uint64(exportCount))
	code.u(uint64(len(functions) + len(wrappers)))
	out := Module{Profile: Profile}
	if planTailCalls(functions) {
		out.Profile = TailCallProfile
	}
	if memory {
		if f := byName["memory"]; f != nil && !f.internal {
			return Module{}, fmt.Errorf("wasm: function name memory conflicts with the linear memory export")
		}
		out.Profile = MemoryProfile
		exports.name("memory")
		exports.op(2, 0)
		if layout.active {
			if f := byName["__heap_base"]; f != nil && !f.internal {
				return Module{}, fmt.Errorf("reserved linear-memory export __heap_base")
			}
			out.Profile = StorageProfile
			exports.name("__heap_base")
			exports.op(3, 0)
		}
	}
	for _, f := range functions {
		types.op(0x60)
		types.u(uint64(len(f.entry.Parameters)))
		e := Export{Name: f.cfg.Name, Result: f.cfg.Results[0], Parameters: []optir.Type{}}
		if len(f.cfg.Results) > 1 {
			e.Result, e.Results = "", append([]optir.Type(nil), f.cfg.Results...)
		}
		for _, p := range f.entry.Parameters {
			t, _ := valueType(p.Type)
			types.op(t)
			e.Parameters = append(e.Parameters, p.Type)
		}
		if f.cfg.Results[0] == "()" {
			types.u(0)
		} else {
			types.u(uint64(len(f.cfg.Results)))
			for _, result := range f.cfg.Results {
				t, _ := valueType(result)
				types.op(t)
			}
		}
		decls.u(uint64(f.index))
		if !f.internal {
			exports.name(f.cfg.Name)
			exports.op(0)
			index := f.index
			if entry, ok := wrappers[index]; ok {
				index = entry
			}
			exports.u(uint64(index))
			out.Exports = append(out.Exports, e)
		}
		body, err := f.body(byName)
		if err != nil {
			return Module{}, fmt.Errorf("wasm: %s: %w", f.cfg.Name, err)
		}
		code.u(uint64(len(body)))
		code = append(code, body...)
	}
	b := binary{0, 0x61, 0x73, 0x6d, 1, 0, 0, 0}
	b.section(1, types)
	b.section(3, append(decls, wrapperDecls...))
	if layout.active {
		mem := binary{1, 0}
		mem.u(uint64(layout.end/65536 + 1))
		b.section(5, mem)
		globals := binary{1, 0x7f, 0}
		globals.i32(int32(layout.end))
		globals.op(0x0b)
		b.section(6, globals)
	} else if memory {
		b.section(5, binary{1, 0, 1})
	} // one unshared memory, initially 64 KiB
	b.section(7, exports)
	b.section(10, append(code, wrapperCode...))
	if layout.active {
		data := binary{1, 0, 0x41, 0, 0x0b}
		data.u(uint64(len(layout.data)))
		data = append(data, layout.data...)
		b.section(11, data)
	}
	// Expansion introduces neither locals nor control frames. Keep an
	// unexpanded module available near byte or instruction admission limits.
	if remainingInline < maxVectorInlineInstructions && (len(b) > check.MaxModuleBytes || len(code)+len(wrapperCode) > check.MaxInstructions) {
		return encodeCandidateInputs(inputs, false)
	}
	out.Bytes = []byte(b)
	return out, nil
}

// ValidateBytes rechecks actual bytes and the carrier-level export manifest.
// Never trust a stored ByteValidation report after mutation. Carrier matching
// cannot distinguish Bool/u32/i32, or prove that a named function implements Oak.
func (m Module) ValidateBytes() (check.Report, error) {
	if (m.Profile != Profile && m.Profile != TailCallProfile && m.Profile != MemoryProfile && m.Profile != StorageProfile) || m.TranslationVerified {
		return check.Report{}, fmt.Errorf("wasm: unsupported profile or translation-verification claim")
	}
	report, err := check.ValidateProfile(m.Bytes, m.Profile)
	if err != nil {
		return check.Report{}, err
	}
	if report.Profile != m.Profile || len(report.Exports) != len(m.Exports) {
		return check.Report{}, fmt.Errorf("wasm: byte export manifest disagrees")
	}
	carrier := func(t optir.Type) check.ValueType {
		switch t {
		case "v128":
			return check.V128
		case "Bool", "u8", "u16", "u32", "i8", "i16", "i32":
			return check.I32
		case "u64", "i64":
			return check.I64
		default:
			return ""
		}
	}
	results := func(e Export) []optir.Type {
		if len(e.Results) != 0 {
			if e.Result != "" || len(e.Results) < 2 {
				return nil
			}
			return e.Results
		}
		if e.Result == "()" {
			return []optir.Type{}
		}
		return []optir.Type{e.Result}
	}
	for i, e := range m.Exports {
		actual := report.Exports[i]
		if e.Name != actual.Name || len(e.Parameters) != len(actual.Parameters) {
			return check.Report{}, fmt.Errorf("wasm: export name/arity mismatch")
		}
		for j, p := range e.Parameters {
			if carrier(p) != actual.Parameters[j] {
				return check.Report{}, fmt.Errorf("wasm: export parameter carrier mismatch")
			}
		}
		want := results(e)
		if want == nil || len(actual.Results) != len(want) {
			return check.Report{}, fmt.Errorf("wasm: export result arity mismatch")
		}
		for j, result := range want {
			if carrier(result) != actual.Results[j] {
				return check.Report{}, fmt.Errorf("wasm: export result carrier mismatch")
			}
		}
	}
	return report, nil
}

func (f *function) body(functions map[string]*function) (out binary, err error) {
	defer func() {
		if err == nil {
			err = f.validateStackExpressions()
			if err != nil {
				out = nil
			}
		}
	}()
	var b binary
	// A single returning block needs no dispatcher or program-counter local.
	// Do not select this path for a single-block back edge, even if an analysis
	// claims it is unreachable: this emitter consumes the checked raw CFG.
	direct := len(f.cfg.Blocks) == 1 && f.entry.Terminator.Kind == optir.TerminatorReturn
	loop, structuredLoop := f.matchLoop()
	diamond, structuredDiamond := f.matchDiamond()
	dispatch := !direct && !structuredLoop && !structuredDiamond
	var forward []optir.BlockID
	if dispatch && len(f.cfg.Blocks) <= maxForwardBlocks {
		var err error
		forward, err = optir.AcyclicOrder(f.cfg)
		if err != nil {
			return nil, err
		}
		dispatch = len(forward) == 0
	}
	var regionLoop regionLoopShape
	var structuredRegionLoop bool
	if dispatch {
		var err error
		regionLoop, structuredRegionLoop, err = f.matchRegionLoop()
		if err != nil {
			return nil, err
		}
		dispatch = !structuredRegionLoop
	}
	structuredTree := dispatch && f.structured != nil
	if structuredTree {
		dispatch = false
	}
	f.planStackExpressions()
	if f.structured != nil {
		if err := f.bindStructuredArguments(structuredTree); err != nil {
			return nil, err
		}
	}
	if err := f.compactStackLocals(); err != nil {
		return nil, err
	}
	extra := 0
	if dispatch {
		extra = 1
	}
	// One group per SSA local, plus the optional i32 program counter. Entry
	// parameters already occupy local slots; local indices are never reordered.
	n := len(f.entry.Parameters)
	b.u(uint64(len(f.localTypes) - n + extra))
	for _, t := range f.localTypes[n:] {
		b.u(1)
		b.op(t)
	}
	if dispatch {
		b.u(1)
		b.op(0x7f)
	}
	pc := uint32(len(f.localTypes))
	for _, p := range f.entry.Parameters {
		if p.Type == "Bool" {
			f.get(&b, p.ID)
			b.i32(1)
			b.op(0x4b, 0x04, 0x40, 0x00, 0x0b)
		} else if narrowInteger(p.Type) {
			f.narrowGuard(&b, p)
		}
	}
	if direct {
		if err := f.operations(&b, f.entry, functions); err != nil {
			return nil, err
		}
		if err := f.returnValues(&b, f.entry.Terminator.Values, functions); err != nil {
			return nil, err
		}
		b.op(0x0b) // function end returns the result already on the operand stack
		return b, nil
	}
	if structuredLoop {
		if err := f.loopBody(&b, loop, functions); err != nil {
			return nil, err
		}
		return b, nil
	}
	if structuredDiamond {
		if err := f.diamondBody(&b, diamond, functions); err != nil {
			return nil, err
		}
		return b, nil
	}
	if len(forward) != 0 {
		if err := f.forwardBody(&b, forward, functions); err != nil {
			return nil, err
		}
		return b, nil
	}
	if structuredRegionLoop {
		if err := f.regionLoopBody(&b, regionLoop, functions); err != nil {
			return nil, err
		}
		return b, nil
	}
	if structuredTree {
		if err := f.structuredBody(&b, functions); err != nil {
			return nil, err
		}
		return b, nil
	}
	b.i32(int32(f.blocks[f.cfg.Entry]))
	b.local(0x21, pc)
	b.op(0x03, 0x40) // loop, empty block type
	for i, block := range f.cfg.Blocks {
		b.local(0x20, pc)
		b.i32(int32(i))
		b.op(0x46, 0x04, 0x40)
		if err := f.operations(&b, block, functions); err != nil {
			return nil, err
		}
		switch t := block.Terminator; t.Kind {
		case optir.TerminatorReturn:
			if err := f.returnValues(&b, t.Values, functions); err != nil {
				return nil, err
			}
			b.op(0x0f)
		case optir.TerminatorBranch:
			if err := f.edge(&b, t.True, pc, 1, functions); err != nil {
				return nil, err
			}
		case optir.TerminatorCondBranch:
			if err := f.emitValue(&b, t.Condition, functions); err != nil {
				return nil, err
			}
			b.op(0x04, 0x40)
			if err := f.edge(&b, t.True, pc, 2, functions); err != nil {
				return nil, err
			}
			b.op(0x05)
			if err := f.edge(&b, t.False, pc, 2, functions); err != nil {
				return nil, err
			}
			b.op(0x0b)
		default:
			return nil, fmt.Errorf("unsupported terminator %s", t.Kind)
		}
		b.op(0x0b)
	}
	b.op(0x00, 0x0b, 0x00, 0x0b) // invalid PC traps; unreachable after loop; function end
	return b, nil
}

// Structural recognizers share bounds-checked lookup, not reachability guesses.
func (f *function) lookupBlock(id optir.BlockID) (optir.Block, bool) {
	i, ok := f.blocks[id]
	if !ok || i < 0 || i >= len(f.cfg.Blocks) {
		return optir.Block{}, false
	}
	return f.cfg.Blocks[i], true
}

func (f *function) operations(b *binary, block optir.Block, functions map[string]*function) error {
	for _, op := range block.Operations {
		if err := f.operation(b, op, functions); err != nil {
			return err
		}
	}
	return nil
}

func (f *function) returnValues(b *binary, values []optir.ValueID, functions map[string]*function) error {
	if len(f.cfg.Results) > 1 {
		// A flattened aggregate result: every leaf in order, Wasm
		// multi-value; each leaf may itself be a deferred stack expression.
		if len(values) != len(f.cfg.Results) {
			return fmt.Errorf("return arity %d, want %d", len(values), len(f.cfg.Results))
		}
		for _, value := range values {
			if err := f.emitValue(b, value, functions); err != nil {
				return err
			}
		}
		return nil
	}
	if f.cfg.Results[0] != "()" {
		return f.emitValue(b, values[0], functions)
	}
	for _, value := range values {
		if _, planned := f.stackDefinitions[value]; planned {
			// Unit has no result carrier. Check the deferred expression with
			// the normal emitter before discarding its instructions.
			var discarded binary
			if err := f.emitValue(&discarded, value, functions); err != nil {
				return err
			}
		}
	}
	return nil
}

func (f *function) get(b *binary, id optir.ValueID) { b.local(0x20, f.locals[id]) }
func (f *function) edge(b *binary, e optir.Edge, pc, depth uint32, functions map[string]*function) error {
	if err := f.edgeValues(b, e, functions); err != nil {
		return err
	}
	b.i32(int32(f.blocks[e.Target]))
	b.local(0x21, pc)
	b.op(0x0c)
	b.u(uint64(depth))
	return nil
}

func (f *function) edgeValues(b *binary, e optir.Edge, functions map[string]*function) error {
	params := f.cfg.Blocks[f.blocks[e.Target]].Parameters
	return f.parallelValues(b, params, e.Arguments, functions)
}

func (f *function) parallelValues(b *binary, destinations []optir.Value, sources []optir.ValueID, functions map[string]*function) error {
	// Evaluate every source before updating any loop-carried or merge local.
	for _, source := range sources {
		if err := f.emitValue(b, source, functions); err != nil {
			return err
		}
	}
	for i := len(destinations) - 1; i >= 0; i-- {
		b.local(0x21, f.locals[destinations[i].ID])
	}
	return nil
}

func (f *function) operation(b *binary, op optir.Operation, functions map[string]*function) error {
	if len(op.Results) == 1 {
		if _, planned := f.stackDefinitions[op.Results[0].ID]; planned {
			return nil
		}
	}
	return f.emitOperation(b, op, functions, true)
}

func (f *function) emitOperation(b *binary, op optir.Operation, functions map[string]*function, store bool) error {
	if op.MemoryAccessID != "" {
		return fmt.Errorf("memory is outside %s", Profile)
	}
	if optir.IsLinearMemoryOp(op.Code) && op.Code != optir.OpViewCheck && op.Code != optir.OpViewRead8 {
		if err := f.storageOp(b, op, functions); err != nil {
			return err
		}
		if store {
			b.local(0x21, f.locals[op.Results[0].ID])
		}
		return nil
	}
	switch op.Code {
	case optir.OpViewRead8:
		if !slices.Equal(op.Effects, []optir.Effect{optir.EffectReadMemory, optir.EffectTrap}) {
			return fmt.Errorf("malformed effects on %s", op.Code)
		}
	case optir.OpIntDiv, optir.OpIntRem, optir.OpAssert, optir.OpIntShl, optir.OpIntShr, optir.OpViewCheck:
		if len(op.Effects) != 1 || op.Effects[0] != optir.EffectTrap {
			return fmt.Errorf("%s requires exactly the trap effect in %s", op.Code, Profile)
		}
	case optir.OpCall:
		// Its actual effects come from the checked in-module callee.
	default:
		if len(op.Effects) != 0 {
			return fmt.Errorf("effects of %s are outside %s", op.Code, Profile)
		}
	}
	r := op.Results[0]
	wide := r.Type == "u64" || r.Type == "i64"
	if len(op.Attributes) != 0 && op.Code != optir.OpViewCheck && op.Code != optir.OpConstInt && op.Code != optir.OpConstBool && op.Code != optir.OpCall {
		return fmt.Errorf("unexpected attributes on %s", op.Code)
	}
	switch op.Code {
	case optir.OpViewCheck, optir.OpViewRead8:
		if err := f.byteViewOperation(b, op, functions); err != nil {
			return err
		}
	case optir.OpConstUnit:
		b.i32(0)
	case optir.OpConstBool:
		if op.Attributes[0].Value == "true" {
			b.i32(1)
		} else {
			b.i32(0)
		}
	case optir.OpConstInt:
		v := op.Attributes[0].Value
		var bits uint64
		var err error
		if r.Type == "u32" || r.Type == "u64" {
			bits, err = strconv.ParseUint(v, 10, 64)
		} else {
			var signed int64
			signed, err = strconv.ParseInt(v, 10, 64)
			bits = uint64(signed)
		}
		if err != nil {
			return err
		}
		if wide {
			b.op(0x42)
			b.s(int64(bits))
		} else {
			b.i32(int32(bits))
		}
	case optir.OpCopy:
		if err := f.emitValue(b, op.Operands[0], functions); err != nil {
			return err
		}
	case optir.OpBoolNot:
		if err := f.emitValue(b, op.Operands[0], functions); err != nil {
			return err
		}
		b.op(0x45)
	case optir.OpIntNeg:
		if wide {
			b.op(0x42)
			b.s(0)
		} else {
			b.i32(0)
		}
		if err := f.emitValue(b, op.Operands[0], functions); err != nil {
			return err
		}
		if wide {
			b.op(0x7d)
		} else {
			b.op(0x6b)
		}
		b.normalize(r.Type)
	case optir.OpIntDiv, optir.OpIntRem:
		if err := f.divrem(b, op, functions); err != nil {
			return err
		}
	case optir.OpIntShl, optir.OpIntShr:
		if err := f.shift(b, op, functions); err != nil {
			return err
		}
	case optir.OpCastInt, optir.OpIntTrunc, optir.OpIntSaturate, optir.OpIntBits:
		if err := f.convert(b, op, functions); err != nil {
			return err
		}
	case optir.OpAssert:
		// Oak's assert traps exactly when its Bool is false and yields Unit
		// (docs/spec/85-discipline.md section 5). Wasm's unreachable traps
		// unconditionally (Core spec, Instructions: unreachable,
		// https://webassembly.github.io/spec/core/exec/instructions.html#xref-syntax-instructions-syntax-instr-control-mathsf-unreachable),
		// so it sits in the false arm only.
		if len(op.Operands) != 1 || f.types[op.Operands[0]] != optir.TypeBool || r.Type != "()" {
			return fmt.Errorf("malformed %s in %s", op.Code, Profile)
		}
		if err := f.emitValue(b, op.Operands[0], functions); err != nil {
			return err
		}
		b.op(0x45, 0x04, 0x40, 0x00, 0x0b) // i32.eqz; if; unreachable; end
		b.i32(0)                           // the Unit result
	case optir.OpCall:
		callee := functions[op.Attributes[0].Value]
		if callee == nil || len(callee.entry.Parameters) != len(op.Operands) || len(callee.cfg.Results) != len(op.Results) {
			return fmt.Errorf("unknown or mismatched callee %q", op.Attributes[0].Value)
		}
		for i, result := range op.Results {
			if callee.cfg.Results[i] != result.Type {
				return fmt.Errorf("unknown or mismatched callee %q", op.Attributes[0].Value)
			}
		}
		for i, id := range op.Operands {
			if f.types[id] != callee.entry.Parameters[i].Type {
				return fmt.Errorf("callee argument type mismatch")
			}
		}
		if f.emitVectorCall(b, op, callee) {
			break
		}
		for _, id := range op.Operands {
			if err := f.emitValue(b, id, functions); err != nil {
				return err
			}
		}
		if f.tailCalls[r.ID] {
			if !slices.Equal(f.cfg.Results, callee.cfg.Results) {
				return fmt.Errorf("tail-call result type mismatch")
			}
			b.op(0x12) // return_call transfers the arguments and releases the caller's frame
			b.u(uint64(callee.index))
			return nil
		}
		b.op(0x10)
		b.u(uint64(callee.index))
		if r.Type == "()" {
			b.i32(0)
		}
		if len(op.Results) > 1 {
			// Multi-value results arrive in order; the last is on top.
			if !store {
				return fmt.Errorf("multi-value call cannot be a stack expression")
			}
			for i := len(op.Results) - 1; i >= 0; i-- {
				b.local(0x21, f.locals[op.Results[i].ID])
			}
			return nil
		}
	default:
		if len(op.Operands) != 2 {
			return fmt.Errorf("unsupported operation %s", op.Code)
		}
		t := f.types[op.Operands[0]]
		opcode, ok := binaryOpcode(op.Code, t)
		if !ok {
			return fmt.Errorf("unsupported operation %s in %s", op.Code, Profile)
		}
		if err := f.emitValue(b, op.Operands[0], functions); err != nil {
			return err
		}
		if err := f.emitValue(b, op.Operands[1], functions); err != nil {
			return err
		}
		b.op(opcode)
		if op.Code == optir.OpIntAdd || op.Code == optir.OpIntSub || op.Code == optir.OpIntMul {
			b.normalize(r.Type)
		}
	}
	if store {
		b.local(0x21, f.locals[r.ID])
	}
	return nil
}

// divrem preserves Oak's zero-divisor trap and signed overflow behavior. Wasm
// div_s traps on MIN/-1, while Oak wraps. For every dividend, division by -1
// is wrapping negation, so that arm never executes div_s. rem_s already returns
// zero for MIN%-1. Operands are SSA locals: no calls are evaluated again here.
func (f *function) divrem(b *binary, op optir.Operation, functions map[string]*function) error {
	t := op.Results[0].Type
	bits, signed, ok := integerShape(t)
	if !ok || len(op.Operands) != 2 || f.types[op.Operands[0]] != t || f.types[op.Operands[1]] != t {
		return fmt.Errorf("malformed %s in %s", op.Code, Profile)
	}
	wide := bits == 64
	opcode := byte(0x6d) // i32.div_s
	if op.Code == optir.OpIntRem {
		opcode += 2
	}
	if !signed {
		opcode++
	}
	if wide {
		opcode += 0x12
	}
	// A narrow signed carrier holds at most |MIN| = 2^15, so i32 div_s cannot
	// overflow on it: MIN / -1 yields +2^(N-1), which normalization wraps
	// back to MIN exactly as Oak specifies. Only full-width signed division
	// needs the guard below.
	guard := signed && op.Code == optir.OpIntDiv && bits >= 32
	if guard {
		if err := f.emitValue(b, op.Operands[1], functions); err != nil {
			return err
		}
		if wide {
			b.op(0x42)
			b.s(-1)
			b.op(0x51, 0x04, 0x7e) // i64.eq; if (result i64)
			b.op(0x42)
			b.s(0)
		} else {
			b.i32(-1)
			b.op(0x46, 0x04, 0x7f) // i32.eq; if (result i32)
			b.i32(0)
		}
		if err := f.emitValue(b, op.Operands[0], functions); err != nil {
			return err
		}
		if wide {
			b.op(0x7d)
		} else {
			b.op(0x6b)
		}
		b.op(0x05) // else
	}
	if err := f.emitValue(b, op.Operands[0], functions); err != nil {
		return err
	}
	if err := f.emitValue(b, op.Operands[1], functions); err != nil {
		return err
	}
	b.op(opcode)
	if guard {
		b.op(0x0b)
	}
	if op.Code == optir.OpIntDiv {
		b.normalize(t)
	}
	return nil
}

func binaryOpcode(code string, t optir.Type) (byte, bool) {
	bits, signed, _ := integerShape(t)
	wide := bits == 64
	var opcode byte
	switch code {
	case optir.OpIntAdd:
		opcode = 0x6a
	case optir.OpIntSub:
		opcode = 0x6b
	case optir.OpIntMul:
		opcode = 0x6c
	case optir.OpIntAnd:
		opcode = 0x71
	case optir.OpIntOr:
		opcode = 0x72
	case optir.OpIntXor:
		opcode = 0x73
	case optir.OpEqual:
		if wide {
			return 0x51, true
		}
		return 0x46, true
	case optir.OpNotEqual:
		if wide {
			return 0x52, true
		}
		return 0x47, true
	case optir.OpLess:
		opcode = 0x48
	case optir.OpGreater:
		opcode = 0x4a
	case optir.OpLessEqual:
		opcode = 0x4c
	case optir.OpGreaterEqual:
		opcode = 0x4e
	default:
		return 0, false
	}
	if opcode >= 0x6a {
		if wide {
			opcode += 0x12
		}
		return opcode, true
	}
	if wide {
		// i64 orders the comparison pairs less/greater/less-equal/greater-equal.
		opcode += 0x0b
	}
	if !signed {
		opcode++
	}
	return opcode, true
}

type binary []byte

func (b *binary) op(v ...byte)                { *b = append(*b, v...) }
func (b *binary) u(v uint64)                  { *b = encoding.AppendUnsigned(*b, v) }
func (b *binary) s(v int64)                   { *b = encoding.AppendSigned(*b, v) }
func (b *binary) i32(v int32)                 { b.op(0x41); b.s(int64(v)) }
func (b *binary) local(op byte, index uint32) { b.op(op); b.u(uint64(index)) }
func (b *binary) name(s string)               { b.u(uint64(len(s))); *b = append(*b, []byte(s)...) }
func (b *binary) section(id byte, payload binary) {
	b.op(id)
	b.u(uint64(len(payload)))
	*b = append(*b, payload...)
}
