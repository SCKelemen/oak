package compiler

import (
	"bytes"
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"fmt"
	"io"
	"reflect"
	"sort"
	"strconv"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/nativegen"
	"github.com/SCKelemen/oak/opt"
	"github.com/SCKelemen/oak/optir"
	"github.com/SCKelemen/oak/typechecker"
)

// nativeMaterializationShared holds the immutable, per-pass spellings and
// pre-encoded key fragments shared across every candidate of every function
// in one lowerNativeBodies pass. All fields are read-only once constructed
// so parallel function workers read them without synchronization.
type nativeMaterializationShared struct {
	programKey    string
	fnStrings     map[string]string
	directCallees map[string][]string
	calleeDigests map[string]string
	// checkedTypes is the checker's record the verifier is handed, and
	// checkedTypeDigests the callee digests over what it reads of the
	// record under each function (coverCheckedTypes); nil until covered.
	checkedTypes       *typechecker.TypeEnvironment
	checkedTypeDigests map[string]string
	laneTail           []byte
	declTail           []byte
	globalsPtr         uintptr
	globalsLen         int
	aggPtr             uintptr
	aggLen             int
	tablesPtr          uintptr
	tablesLen          int
}

func mapIdentity[K comparable, V any](m map[K]V) (uintptr, int) {
	if m == nil {
		return 0, 0
	}
	return reflect.ValueOf(m).Pointer(), len(m)
}

func newNativeMaterializationShared(
	functions map[string]*ast.FunctionStatement,
	records map[string]*ast.RecordLiteral,
	adts map[string]*ast.ADTType,
	constants map[string]asm.Constant,
	globals map[string]asm.Global,
	aggregates map[string]*ast.VariableDeclaration,
	tables map[string]nativegen.GlobalArray,
	declarations string,
	tcFingerprint string,
) *nativeMaterializationShared {
	fnStrings := make(map[string]string, len(functions))
	for name, fn := range functions {
		if fn != nil {
			fnStrings[name] = fn.String()
		}
	}
	programKey := nativeMaterializationProgramKeyWith(functions, fnStrings, records, adts, constants)
	directCallees, calleeDigests := buildCalleeDigestGraph(functions, fnStrings)
	var laneTail bytes.Buffer
	writeNativeLaneEnv(&laneTail, globals, aggregates, tables)
	var declTail bytes.Buffer
	writeNativeMaterializationPart(&declTail, "program", programKey)
	writeNativeMaterializationPart(&declTail, "declarations", declarations)
	writeNativeMaterializationPart(&declTail, "typechecker", tcFingerprint)
	gPtr, gLen := mapIdentity(globals)
	aPtr, aLen := mapIdentity(aggregates)
	tPtr, tLen := mapIdentity(tables)
	return &nativeMaterializationShared{
		programKey:    programKey,
		fnStrings:     fnStrings,
		directCallees: directCallees,
		calleeDigests: calleeDigests,
		laneTail:      laneTail.Bytes(),
		declTail:      declTail.Bytes(),
		globalsPtr:    gPtr,
		globalsLen:    gLen,
		aggPtr:        aPtr,
		aggLen:        aLen,
		tablesPtr:     tPtr,
		tablesLen:     tLen,
	}
}

// coverCheckedTypes takes, once for the pass and before any worker reads
// the shared state, the digests of what the verifier reads of the
// checker's record under each program function, for the verdict keys
// (checkedTypeKey).
func (s *nativeMaterializationShared) coverCheckedTypes(types *typechecker.TypeEnvironment, functions map[string]*ast.FunctionStatement) {
	if s == nil || types == nil {
		return
	}
	roots := make([]string, 0, len(functions))
	for name := range functions {
		roots = append(roots, name)
	}
	sort.Strings(roots)
	s.checkedTypes = types
	s.checkedTypeDigests = computeCalleeDigests(roots, functions, checkedTypeSpellings(types, roots, functions), s.directCallees)
}

func (s *nativeMaterializationShared) matchesLaneEnv(lane nativegen.Lane) bool {
	if s == nil {
		return false
	}
	gPtr, gLen := mapIdentity(lane.Globals)
	if gPtr != s.globalsPtr || gLen != s.globalsLen {
		return false
	}
	aPtr, aLen := mapIdentity(lane.Aggregates)
	if aPtr != s.aggPtr || aLen != s.aggLen {
		return false
	}
	tPtr, tLen := mapIdentity(lane.Tables)
	return tPtr == s.tablesPtr && tLen == s.tablesLen
}

// MaterializationKey identifies every input the native Driver's Materialize
// method reads before a body exists. It is deliberately independent of the
// eventual assembly: the artifact graph needs this recipe key to schedule the
// lowering that produces that assembly.
func (d *nativeDriver) MaterializationKey(candidate *opt.Candidate) (string, error) {
	lane, ok := candidate.Config.(nativegen.Lane)
	if !ok {
		return "", fmt.Errorf("compiler: native materialization has configuration %T, expected nativegen.Lane", candidate.Config)
	}
	digest := sha256.New()
	writeNativeMaterializationPart(digest, "oak.native.materialization.v55")
	var laneTail []byte
	if d.shared.matchesLaneEnv(lane) {
		laneTail = d.shared.laneTail
	}
	writeNativeLaneWithTail(digest, lane, laneTail)
	if d.source == nil {
		writeNativeMaterializationPart(digest, "source:nil")
	} else {
		writeNativeMaterializationPart(digest, "source", d.sourceString())
	}
	if d.shared != nil && d.programKey == d.shared.programKey {
		_, _ = digest.Write(d.shared.declTail)
	} else {
		programKey := d.programKey
		if programKey == "" {
			programKey = nativeMaterializationProgramKey(d.functions, d.records, d.adts, d.constants)
		}
		writeNativeMaterializationPart(digest, "program", programKey)
		writeNativeMaterializationPart(digest, "declarations", d.declarations)
		fingerprint := d.tcFingerprint
		if fingerprint == "" {
			fingerprint = d.tc.NativeLoweringFingerprint()
		}
		writeNativeMaterializationPart(digest, "typechecker", fingerprint)
	}
	return hex.EncodeToString(digest.Sum(nil)), nil
}

// These source spellings are shared by all functions and candidate lanes in
// one checked program. The native backing markers assigned during lowering
// do not change them.
func nativeMaterializationProgramKey(functions map[string]*ast.FunctionStatement, records map[string]*ast.RecordLiteral, adts map[string]*ast.ADTType, constants map[string]asm.Constant) string {
	return nativeMaterializationProgramKeyWith(functions, nil, records, adts, constants)
}

func nativeMaterializationProgramKeyWith(functions map[string]*ast.FunctionStatement, fnStrings map[string]string, records map[string]*ast.RecordLiteral, adts map[string]*ast.ADTType, constants map[string]asm.Constant) string {
	digest := sha256.New()
	writeNativeFunctions(digest, functions, fnStrings)
	writeNativeRecords(digest, records)
	writeNativeADTs(digest, adts)
	writeNativeConstants(digest, constants)
	return hex.EncodeToString(digest.Sum(nil))
}

func writeNativeLane(digest io.Writer, lane nativegen.Lane) {
	writeNativeLaneWithTail(digest, lane, nil)
}

func writeNativeLaneWithTail(digest io.Writer, lane nativegen.Lane, laneTail []byte) {
	writeNativeMaterializationPart(digest, "lane", lane.Arch)
	for _, peer := range lane.RecursiveGroup {
		writeNativeMaterializationPart(digest, "recursive-group", peer)
	}
	flags := []struct {
		name    string
		enabled bool
	}{
		{"vector-reductions", lane.VectorReductions},
		{"vector-maps", lane.VectorMaps},
		{"unroll-vector-maps", lane.UnrollVectorMaps},
		{"unroll-fills", lane.UnrollFills},
		{"vector-folds", lane.VectorFolds},
		{"unroll-constant", lane.UnrollConstant},
		{"vectorize-lanes", lane.VectorLanes},
		{"unroll-vector-folds", lane.UnrollVectorFolds},
		{"unroll-small", lane.UnrollSmall},
		{"use-optir", lane.UseOptIR},
		{"no-reductions", lane.NoReductions},
		{"hoist-invariants", lane.HoistInvariants},
		{"soft-float", lane.SoftFloat},
		{"no-simd", lane.NoSIMD},
		{"elide-proven", lane.ElideProven},
		{"reuse-flags", lane.ReuseFlags},
		{"rotate-loops", lane.RotateLoops},
		{"carry-loop-indices", lane.CarryLoopIndices},
		{"elide-redundant-guards", lane.ElideRedundantGuards},
		{"strength", lane.Strength},
		{"vector-homes", lane.VectorHomes},
		{"loop-array-homes", lane.LoopArrayHomes},
		{"loop-result-homes", lane.LoopResultHomes},
		{"share-record-bases", lane.ShareRecordBases},
		{"reuse-record-base-carriers", lane.ReuseRecordBaseDestinations},
		{"reuse-remaining-record-base-carriers", lane.ReuseRemainingRecordBaseDestinations},
		{"reschedule-record-base-carriers", lane.RescheduleRecordBaseCarriers},
		{"share-global-addresses", lane.ShareGlobalAddresses},
		{"forward-global-loads", lane.ForwardGlobalLoads},
		{"elide-global-load-masks", lane.ElideGlobalLoadMasks},
		{"vector-blocks", lane.VectorBlocks},
		{"share-vector-addresses", lane.ShareVectorAddresses},
		{"multiply-add", lane.MultiplyAdd},
		{"value-select", lane.ValueSelect},
		{"fuse", lane.Fuse},
		{"fuse-exits", lane.FuseExits},
		{"cleanup", lane.Cleanup},
		{"post-schedule-cleanup", lane.PostScheduleCleanup},
		{"vector", lane.Vector},
		{"reallocate", lane.Reallocate},
		{"evict-leaf-callee-saves", lane.EvictLeafCalleeSaves},
		{"retain-callee-save-carriers", lane.RetainCalleeSaveCarriers},
		{"trim-callee-saves", lane.TrimCalleeSaves},
		{"elide-empty-frame", lane.ElideEmptyFrame},
		{"schedule", lane.Schedule},
		{"fuse", lane.Fuse},
		{"fuse-exits", lane.FuseExits},
		{"packed-stack-args", lane.PackedStackArgs},
	}
	for _, flag := range flags {
		writeNativeMaterializationPart(digest, flag.name, strconv.FormatBool(flag.enabled))
	}
	writeNativeMaterializationPart(digest, "optir-fingerprint", lane.OptIRFingerprint, "optir-changes", strconv.Itoa(lane.OptIRChanges))
	writeNativeMaterializationPart(digest, "optir-memory", strconv.FormatBool(lane.OptIRMemory != nil))
	if lane.OptIRMemoryAuthority == nil {
		writeNativeMaterializationPart(digest, "optir-memory-authority:nil")
	} else {
		writeNativeMaterializationPart(digest, "optir-memory-authority", lane.OptIRMemoryAuthority.Fingerprint())
	}
	if lane.OptIRMemoryProjection == nil {
		writeNativeMaterializationPart(digest, "optir-memory-projection:nil")
	} else {
		writeNativeMaterializationPart(digest, "optir-memory-projection", lane.OptIRMemoryProjection.Fingerprint())
	}
	if lane.OptIRMemoryCallCertificate == nil {
		writeNativeMaterializationPart(digest, "optir-memory-call-certificate:nil")
	} else {
		writeNativeMaterializationPart(digest, "optir-memory-call-certificate", lane.OptIRMemoryCallCertificate.Fingerprint())
	}
	regionIDs := make([]string, 0, len(lane.OptIRRegionGlobals))
	for region := range lane.OptIRRegionGlobals {
		regionIDs = append(regionIDs, string(region))
	}
	sort.Strings(regionIDs)
	writeNativeMaterializationPart(digest, "optir-region-globals", strconv.Itoa(len(regionIDs)))
	for _, regionID := range regionIDs {
		binding := lane.OptIRRegionGlobals[optir.RegionID(regionID)]
		writeNativeMaterializationPart(digest, regionID, binding.Symbol, binding.Global.Type,
			strconv.Itoa(binding.Global.Bits), strconv.FormatBool(binding.Global.Aggregate), strconv.FormatInt(binding.Global.Size, 10))
	}

	lines := make([]int, 0, len(lane.GuardLines))
	for line := range lane.GuardLines {
		lines = append(lines, line)
	}
	sort.Ints(lines)
	writeNativeMaterializationPart(digest, "guard-lines", strconv.Itoa(len(lines)))
	for _, line := range lines {
		writeNativeMaterializationPart(digest, strconv.Itoa(line), strconv.FormatBool(lane.GuardLines[line]))
	}

	if laneTail != nil {
		_, _ = digest.Write(laneTail)
		return
	}
	writeNativeLaneEnv(digest, lane.Globals, lane.Aggregates, lane.Tables)
}

func writeNativeLaneEnv(digest io.Writer, globals map[string]asm.Global, aggregates map[string]*ast.VariableDeclaration, tables map[string]nativegen.GlobalArray) {
	globalNames := nativeMaterializationNames(globals)
	writeNativeMaterializationPart(digest, "globals", strconv.Itoa(len(globalNames)))
	for _, name := range globalNames {
		global := globals[name]
		writeNativeMaterializationPart(digest, name, global.Type, strconv.Itoa(global.Bits), strconv.FormatBool(global.Aggregate), strconv.FormatInt(global.Size, 10))
	}
	aggregateNames := nativeMaterializationNames(aggregates)
	writeNativeMaterializationPart(digest, "aggregates", strconv.Itoa(len(aggregateNames)))
	for _, name := range aggregateNames {
		declaration := aggregates[name]
		value := "<nil>"
		if declaration != nil {
			value = declaration.String()
		}
		writeNativeMaterializationPart(digest, name, value)
	}
	tableNames := nativeMaterializationNames(tables)
	writeNativeMaterializationPart(digest, "tables", strconv.Itoa(len(tableNames)))
	for _, name := range tableNames {
		table := tables[name]
		writeNativeMaterializationPart(digest, name, table.Symbol, table.Elem, strconv.FormatInt(table.Length, 10))
	}
}

func writeNativeFunctions(digest io.Writer, functions map[string]*ast.FunctionStatement, fnStrings map[string]string) {
	names := nativeMaterializationNames(functions)
	writeNativeMaterializationPart(digest, "functions", strconv.Itoa(len(names)))
	for _, name := range names {
		function := functions[name]
		value := "<nil>"
		if function != nil {
			if cached, ok := fnStrings[name]; ok {
				value = cached
			} else {
				value = function.String()
			}
		}
		writeNativeMaterializationPart(digest, name, value)
	}
}

func writeNativeRecords(digest io.Writer, records map[string]*ast.RecordLiteral) {
	names := nativeMaterializationNames(records)
	writeNativeMaterializationPart(digest, "records", strconv.Itoa(len(names)))
	for _, name := range names {
		record := records[name]
		value := "<nil>"
		if record != nil {
			value = record.String()
		}
		writeNativeMaterializationPart(digest, name, value)
	}
}

func writeNativeADTs(digest io.Writer, adts map[string]*ast.ADTType) {
	names := nativeMaterializationNames(adts)
	writeNativeMaterializationPart(digest, "adts", strconv.Itoa(len(names)))
	for _, name := range names {
		adt := adts[name]
		value := "<nil>"
		if adt != nil {
			value = adt.String()
		}
		writeNativeMaterializationPart(digest, name, value)
	}
}

func writeNativeConstants(digest io.Writer, constants map[string]asm.Constant) {
	names := nativeMaterializationNames(constants)
	writeNativeMaterializationPart(digest, "constants", strconv.Itoa(len(names)))
	for _, name := range names {
		constant := constants[name]
		writeNativeMaterializationPart(digest, name, constant.Type, strconv.FormatUint(constant.Value, 10))
	}
}

func nativeMaterializationNames[T any](values map[string]T) []string {
	names := make([]string, 0, len(values))
	for name := range values {
		names = append(names, name)
	}
	sort.Strings(names)
	return names
}

func writeNativeMaterializationPart(digest io.Writer, values ...string) {
	for _, value := range values {
		var length [8]byte
		binary.BigEndian.PutUint64(length[:], uint64(len(value)))
		_, _ = digest.Write(length[:])
		_, _ = digest.Write([]byte(value))
	}
}
