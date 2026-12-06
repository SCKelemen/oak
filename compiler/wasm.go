package compiler

import (
	"context"
	"fmt"
	"slices"
	"sort"

	"github.com/SCKelemen/oak/internal/ice"
	"github.com/SCKelemen/oak/opt"
	"github.com/SCKelemen/oak/optir"
	"github.com/SCKelemen/oak/target"
	"github.com/SCKelemen/oak/wasm"
	"github.com/SCKelemen/oak/wasm/check"
)

// v22 uses single loads and stores for small fixed-size object copies.
const wasmEncodeRevision = "oak.wasm.encode.v22/" + wasm.StorageProfile

const wasmAdmissionRevision = "oak.wasm.manifest-admission.v3/" + check.Validator + "/" + check.TailCallValidator + "/" + check.MemoryValidator + "/" + check.StorageValidator + "/" + check.CoreSpecRevision

// WasmEmission contains only an admitted module and diagnostic DAG provenance.
// Pipeline is not a proof of source-to-Wasm correspondence.
type WasmEmission struct {
	Module   wasm.Module    `json:"module"`
	Pipeline EmissionReport `json:"pipeline"`
}

// WithWasmExports selects the checked functions visible to the host. Their
// transitive callees are compiled as internal functions. Without a selection
// EmitWasm exports every function in the checked program.
func (comp Compilation) WithWasmExports(names ...string) Compilation {
	comp.wasmExports = slices.Clone(names)
	return comp
}

// EmitWasm emits the experimental core/wasm32 scalar profile. It deliberately
// refuses verified-only builds: source checks and Wasm validation do not yet
// establish formal source-to-output correspondence. No C fallback is possible.
func (comp Compilation) EmitWasm() Stage[wasm.Module] {
	return comp.EmitWasmWithReport().Then(func(result WasmEmission) (wasm.Module, error) {
		return result.Module, nil
	})
}

// EmitWasmWithReport uses the same frontend as EmitWasm and records the typed
// materialization/admission graph. Straight-line frontend checks stay outside
// the DAG. Successful byte admission still does not license --verified.
func (comp Compilation) EmitWasmWithReport() Stage[WasmEmission] {
	if comp.options.VerifiedProfile {
		return Failure[WasmEmission](fmt.Errorf("wasm: source-to-bytes formal verification is not implemented; --verified is unavailable"))
	}
	if comp.options.NativeBodies || comp.options.NativeAsm || len(comp.options.AsmUnits) != 0 || comp.options.CPU != "" {
		return Failure[WasmEmission](fmt.Errorf("wasm: native/assembly/CPU options are not supported"))
	}
	comp = comp.WithTarget(target.Target{OS: target.OSCore, Arch: target.ArchWasm32})
	description, err := comp.requireBackend(target.BackendWasm, "EmitWasm")
	if err != nil {
		return Failure[WasmEmission](err)
	}
	return comp.Check().Then(func(model *SemanticModel) (WasmEmission, error) {
		emission, err := comp.emitWasm(description, model)
		if err != nil {
			return WasmEmission{}, wasmRefusal(model, err)
		}
		return emission, nil
	})
}

// emitWasm lowers the checked program and emits the module. What it says
// of a program the lane does not lower is the lane's own error, which
// EmitWasmWithReport turns into a diagnostic (wasmRefusal).
func (comp Compilation) emitWasm(description target.Description, model *SemanticModel) (WasmEmission, error) {
	{
		ice.Enter(ice.Codegen)
		if model.Tree.EntryFunction != "" {
			return WasmEmission{}, fmt.Errorf("wasm: a core Wasm module has no process entry")
		}
		if len(model.AsmFunctions) != 0 {
			return WasmEmission{}, fmt.Errorf("wasm: assembler units are unsupported")
		}
		profile, functions, err := wasmDeclarations(model)
		if err != nil {
			return WasmEmission{}, err
		}
		planner := newOptIRCallEffectPlanner(model.Tree.Root, model.TypeChecker, nil)
		planner.profile = profile
		roots := comp.wasmExports
		if len(roots) == 0 {
			roots = make([]string, 0, len(functions))
			for _, fn := range functions {
				if fn.Name == nil {
					return WasmEmission{}, fmt.Errorf("wasm: unnamed function")
				}
				roots = append(roots, fn.Name.Value)
			}
		}
		inputs, err := lowerWasmFunctions(planner, roots)
		if err != nil {
			return WasmEmission{}, err
		}
		return emitStructuredWasmGraph(context.Background(), description, inputs)
	}
}

// Follow calls in the checked projection, including calls introduced by
// builtin lowering. Source-level names alone would miss those dependencies.
func lowerWasmFunctions(planner *optIRCallEffectPlanner, roots []string) ([]wasm.FunctionInput, error) {
	pending := slices.Clone(roots)
	exported := make(map[string]bool, len(roots))
	for _, name := range roots {
		if planner.functions[name] == nil {
			return nil, fmt.Errorf("wasm: unknown function export %q", name)
		}
		if exported[name] {
			return nil, fmt.Errorf("wasm: duplicate function export %q", name)
		}
		exported[name] = true
	}
	var inputs []wasm.FunctionInput
	for i := 0; i < len(pending); i++ {
		if len(pending) > 128 {
			return nil, fmt.Errorf("wasm: need 1..128 functions")
		}
		name := pending[i]
		fn := planner.functions[name]
		if fn == nil || fn.Body == nil || fn.ExternSymbol != "" || fn.AsmBacked || len(fn.TypeParams) != 0 || fn.Receiver != nil || len(fn.Dispatch) != 0 {
			err := fmt.Errorf("wasm: %s requires concrete, non-extern, non-dispatched functions", name)
			if fn != nil && fn.Name != nil {
				return nil, &wasmPlaced{node: fn.Name, err: err}
			}
			return nil, err
		}
		checked, err := planner.lowerRoot(fn)
		if err != nil {
			return nil, &wasmPlaced{node: fn.Name, err: fmt.Errorf("wasm: %s: %w", name, err)}
		}
		inputs = append(inputs, wasm.FunctionInput{Structured: checked.structured, CFG: checked.cfg, Internal: !exported[name]})
		for _, block := range checked.cfg.Blocks {
			for _, op := range block.Operations {
				if op.Code == optir.OpCall {
					callee := op.Attributes[0].Value // checked OpCall has one callee attribute
					if _, seen := exported[callee]; !seen {
						pending = append(pending, callee)
						exported[callee] = false
					}
				}
			}
		}
	}
	return inputs, nil
}

// emitStructuredWasmGraph owns and keys both views of every checked function.
// Materialization independently binds them by exact reprojection. Keeping this
// separate from the raw-CFG test boundary makes structured provenance explicit
// in the artifact recipe without granting it verification authority.
func emitStructuredWasmGraph(ctx context.Context, description target.Description, functions []wasm.FunctionInput) (WasmEmission, error) {
	if description.Backend != target.BackendWasm {
		return WasmEmission{}, fmt.Errorf("wasm: incompatible emission target")
	}
	if len(functions) == 0 || len(functions) > 128 {
		return WasmEmission{}, fmt.Errorf("wasm: need 1..128 functions")
	}
	owned := make([]wasm.FunctionInput, len(functions))
	inputs := make([]opt.ArtifactKey, len(functions))
	for i, function := range functions {
		structured, structuredFingerprint, err := optir.SnapshotFunction(function.Structured)
		if err != nil {
			return WasmEmission{}, err
		}
		cfg, cfgFingerprint, err := optir.SnapshotCFG(function.CFG)
		if err != nil {
			return WasmEmission{}, err
		}
		owned[i] = wasm.FunctionInput{Structured: structured, CFG: cfg, Internal: function.Internal}
		structuredKey := opt.ArtifactKey{Kind: opt.ArtifactIR, Name: structured.Name + ".structured", Version: structuredFingerprint}
		cfgKey := opt.ArtifactKey{Kind: opt.ArtifactIR, Name: cfg.Name + ".cfg", Version: cfgFingerprint}
		visibility := "exported"
		if function.Internal {
			visibility = "internal"
		}
		inputs[i] = opt.ArtifactKey{Kind: opt.ArtifactChecked, Name: cfg.Name,
			Version: opt.DeriveArtifactVersion("oak.wasm.checked-function.v2/"+visibility, structuredKey, cfgKey)}
	}
	sort.Slice(owned, func(i, j int) bool { return owned[i].CFG.Name < owned[j].CFG.Name })
	sort.Slice(inputs, func(i, j int) bool { return inputs[i].Name < inputs[j].Name })
	key := opt.ArtifactKey{Kind: opt.ArtifactChecked, Name: "wasm.checked-structured-cfg",
		Version: opt.DeriveArtifactVersion("oak.wasm.checked-structured-cfg.v1", inputs...)}
	module, report, err := runEmissionGraph(ctx, description, key, owned, emissionBackend[[]wasm.FunctionInput, wasm.Module]{
		name: "wasm", materializeRevision: wasmEncodeRevision,
		admissionRevision: wasmAdmissionRevision,
		materialize: func(_ context.Context, _ target.Description, input []wasm.FunctionInput) (wasm.Module, error) {
			return wasm.EncodeStructuredCandidate(input)
		},
		admit: func(ctx context.Context, d target.Description, candidate wasm.Module) (wasm.Module, error) {
			if err := checkWasmExportSelection(owned, candidate.Exports); err != nil {
				return wasm.Module{}, err
			}
			return admitWasmCandidate(ctx, d, candidate)
		},
	})
	if err != nil {
		return WasmEmission{}, err
	}
	return WasmEmission{Module: module, Pipeline: report}, nil
}

// The byte validator compares actual exports with the encoder's manifest.
// Also bind the names and Oak types to the selected checked functions.
func checkWasmExportSelection(ordered []wasm.FunctionInput, exports []wasm.Export) error {
	for _, input := range ordered {
		if input.Internal {
			continue
		}
		fn := input.Structured
		if len(exports) == 0 || exports[0].Name != fn.Name {
			return fmt.Errorf("wasm: missing or misplaced export %q", fn.Name)
		}
		e := exports[0]
		results := e.Results
		if e.Result != "" {
			results = []optir.Type{e.Result}
		}
		if !slices.Equal(results, fn.Results) || len(e.Parameters) != len(fn.Parameters) {
			return fmt.Errorf("wasm: export signature disagrees with checked function %s", fn.Name)
		}
		for i, p := range fn.Parameters {
			if e.Parameters[i] != p.Type {
				return fmt.Errorf("wasm: export parameter %d disagrees with checked function %s", i, fn.Name)
			}
		}
		exports = exports[1:]
	}
	if len(exports) != 0 {
		return fmt.Errorf("wasm: unexpected export %q", exports[0].Name)
	}
	return nil
}

// Raw-CFG compatibility and backend tests call this boundary. Production Wasm
// emission uses emitStructuredWasmGraph so lowering-plan identity is retained.
// A valid CFG alone is not permission to substitute an optimized candidate.
func emitWasmGraph(ctx context.Context, description target.Description, cfgs []optir.CFG) (WasmEmission, error) {
	if description.Backend != target.BackendWasm {
		return WasmEmission{}, fmt.Errorf("wasm: incompatible emission target")
	}
	if len(cfgs) == 0 || len(cfgs) > 128 {
		return WasmEmission{}, fmt.Errorf("wasm: need 1..128 functions")
	}
	owned := make([]optir.CFG, len(cfgs))
	inputs := make([]opt.ArtifactKey, len(cfgs))
	for i, cfg := range cfgs {
		snapshot, fingerprint, err := optir.SnapshotCFG(cfg)
		if err != nil {
			return WasmEmission{}, err
		}
		owned[i] = snapshot
		inputs[i] = opt.ArtifactKey{Kind: opt.ArtifactIR, Name: cfg.Name, Version: fingerprint}
	}
	// Declaration order does not affect Wasm output, so normalize input identity.
	sort.Slice(owned, func(i, j int) bool { return owned[i].Name < owned[j].Name })
	sort.Slice(inputs, func(i, j int) bool { return inputs[i].Name < inputs[j].Name })
	key := opt.ArtifactKey{Kind: opt.ArtifactChecked, Name: "wasm.checked-raw-cfg",
		Version: opt.DeriveArtifactVersion("oak.wasm.checked-raw-cfg.v1", inputs...)}
	module, report, err := runEmissionGraph(ctx, description, key, owned, emissionBackend[[]optir.CFG, wasm.Module]{
		name: "wasm", materializeRevision: wasmEncodeRevision,
		admissionRevision: wasmAdmissionRevision,
		materialize: func(_ context.Context, _ target.Description, input []optir.CFG) (wasm.Module, error) {
			return wasm.EncodeCandidate(input)
		},
		admit: admitWasmCandidate,
	})
	if err != nil {
		return WasmEmission{}, err
	}
	return WasmEmission{Module: module, Pipeline: report}, nil
}

func admitWasmCandidate(_ context.Context, description target.Description, candidate wasm.Module) (wasm.Module, error) {
	if err := description.Validate(); err != nil {
		return wasm.Module{}, err
	}
	if description.Backend != target.BackendWasm {
		return wasm.Module{}, fmt.Errorf("wasm: byte admission requires the Core Wasm target")
	}
	checked, err := candidate.ValidateBytes()
	if err != nil {
		return wasm.Module{}, err
	}
	candidate.ByteValidation = &checked
	return candidate, nil
}
