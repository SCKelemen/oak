package borrowchecker

import (
	"fmt"
	"reflect"
	"regexp"
	"sort"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
)

const (
	// CodeBorrowGeneric is the fallback of the family. A code is defined
	// once (docs/spec/15-diagnostics.md section 2.2), and this one in
	// package diagnostic.
	CodeBorrowGeneric          diagnostic.Code = diagnostic.CodeBorrowGeneric
	CodeBorrowReassign         diagnostic.Code = "OAK-B0101"
	CodeOwnerUsedDuringSpan    diagnostic.Code = "OAK-B0102"
	CodeOwnerWrittenDuringView diagnostic.Code = "OAK-B0103"
	CodeViewConflictsWithSpan  diagnostic.Code = "OAK-B0104"
	CodeSpanConflictsWithView  diagnostic.Code = "OAK-B0105"
	CodeSpanOverlap            diagnostic.Code = "OAK-B0106"
	CodeBorrowSuspended        diagnostic.Code = "OAK-B0107"
	CodeReborrowOverlap        diagnostic.Code = "OAK-B0108"
	CodeBorrowEscape           diagnostic.Code = "OAK-B0109"
	CodeUnsafeAssumption       diagnostic.Code = "OAK-B0110"
	// OAK-B0111 and OAK-B0112 are the resource-flow codes of
	// docs/spec/50-borrowing.md section 9 (use after consume, aliased
	// exclusive arguments), reserved there.
	CodeReturnedBorrowRegion diagnostic.Code = "OAK-B0113"
	// CodeForeignFunctionAssumption is the recorded assumption of
	// `c.fn_at(p)` (docs/spec/92-ffi.md section 2.10): the pointer is a
	// function of the annotated signature, callable until the block ends.
	// OAK-B0114..B0121 are the resource-flow codes of 50-borrowing.md
	// section 9, reserved there.
	CodeForeignFunctionAssumption diagnostic.Code = "OAK-B0122"
	// CodeMachineRegisterAssumption records what an unsafe block assumes
	// when it makes a register from an address with arm64.mmio_unsafe_*
	// (docs/spec/96-aarch64-mmio.md section 2). The type checker refuses
	// the same constructor outside a block (OAK-B0124).
	CodeMachineRegisterAssumption diagnostic.Code = "OAK-B0123"
)

type diagnosticsState struct {
	collector *diagnostic.DiagnosticCollector
	// backed are the bindings that the checker's backing loans stand
	// behind, by the prefix of the loans' names (regions.go). A diagnostic
	// names the binding (displayLoanNames).
	backed map[string]string
}

func newDiagnosticsState() *diagnosticsState {
	return &diagnosticsState{collector: diagnostic.NewDiagnosticCollector()}
}

func (s *diagnosticsState) ensure() {
	if s == nil {
		return
	}
	if s.collector == nil {
		s.collector = diagnostic.NewDiagnosticCollector()
	}
}

func (s *diagnosticsState) clear() {
	if s == nil {
		return
	}
	s.ensure()
	s.collector.Clear()
}

func (s *diagnosticsState) errorStrings() []string {
	if s == nil {
		return nil
	}
	s.ensure()
	out := make([]string, 0, len(s.collector.Errors()))
	for _, d := range s.collector.Errors() {
		out = append(out, s.displayLoanNames(d.PlainText()))
	}
	return out
}

// Diagnostics returns the semantic borrow diagnostics. Callers should prefer
// this over Errors(); Errors exists only as a compatibility text projection.
// Both are the checker's way out, and both write a loan the checker named
// for itself as a reader can place it (displayLoanNames).
//
// The payload of an assumption names the two borrows as its texts do
// (UnsafeAssumptionData). It held the checker's own name of a borrow
// written as an argument, which ends in the address of the call: the
// session printed it in the Lean statement of an assumption over a
// symbolic region, so two runs printed two texts, and two checks of one
// program, each of its own copy of the tree, recorded one assumption as
// two (docs/spec/15-diagnostics.md sections 6 and 11).
func (bc *BorrowChecker) Diagnostics() []*diagnostic.Diagnostic {
	diagnostics := bc.recorded()
	for _, d := range diagnostics {
		d.MapText(bc.diagnostics.displayLoanNames)
		if data, isAssumption := d.Data.(UnsafeAssumptionData); isAssumption {
			data.RequestedName = bc.diagnostics.displayLoanNames(data.RequestedName)
			data.ExistingName = bc.diagnostics.displayLoanNames(data.ExistingName)
			d.Data = data
		}
	}
	return diagnostics
}

// recorded are the diagnostics so far, as the checks recorded them. The
// checker's own bookkeeping counts them; nothing prints them.
func (bc *BorrowChecker) recorded() []*diagnostic.Diagnostic {
	if bc == nil {
		return nil
	}
	if bc.diagnostics == nil {
		bc.diagnostics = newDiagnosticsState()
	}
	return bc.diagnostics.collector.Diagnostics()
}

// The names the checker gives a loan that the program has no name for.
var (
	// argumentLoanName is the loan of a borrow written directly as an
	// argument (argumentLoan): `$argument:1:0x14000a2c0`, the index of the
	// argument and the address of the call, which keeps two calls apart.
	argumentLoanName = regexp.MustCompile(regexp.QuoteMeta(argumentLoanPrefix) + `[0-9]+:0x[0-9a-f]+`)
	// backingLoanName is one of the loans behind a binding that borrows
	// from one of several sources (freshBackingPrefix): `$backing:3:0`, a
	// number for the binding and the index of the source.
	backingLoanName = regexp.MustCompile(regexp.QuoteMeta(backingLoanPrefix) + `[0-9]+:[0-9]+`)
)

// nameBacking records the binding that the backing loans with a prefix
// stand behind.
func (s *diagnosticsState) nameBacking(prefix, binding string) {
	if s.backed == nil {
		s.backed = make(map[string]string)
	}
	s.backed[prefix] = binding
}

// displayLoanNames writes such a loan as a reader can place it: the
// argument by its position, "(argument 2)", and a backing loan as the
// binding it stands behind. The checker's name is nothing the program has,
// and with an address in it a message differed from one run to the next
// (docs/spec/15-diagnostics.md sections 6 and 11). Twenty-odd reporting
// sites print the name of a loan and six of them printed it as it was, so
// the name is put right here, once, for every text of every diagnostic that
// leaves the checker.
func (s *diagnosticsState) displayLoanNames(text string) string {
	if !strings.Contains(text, "$") {
		return text
	}
	if s != nil && len(s.backed) != 0 {
		text = backingLoanName.ReplaceAllStringFunc(text, func(name string) string {
			binding, known := s.backed[name[:strings.LastIndex(name, ":")+1]]
			if !known {
				return name
			}
			return borrowDisplayName(binding)
		})
	}
	return argumentLoanName.ReplaceAllStringFunc(text, func(name string) string {
		position, _ := argumentLoanPosition(name)
		return fmt.Sprintf("(argument %d)", position)
	})
}

func (bc *BorrowChecker) hasErrorSince(start int) bool {
	for _, d := range bc.recorded()[start:] {
		if d.Severity == diagnostic.SeverityError {
			return true
		}
	}
	return false
}

// reportBorrow records a diagnostic at node. A check that has no node of
// its own, an invariant of the checker's state, is reported at the
// statement being checked: every diagnostic names a place
// (docs/spec/15-diagnostics.md section 10).
func (bc *BorrowChecker) reportBorrow(node ast.Node, code diagnostic.Code, title string) *diagnostic.Diagnostic {
	if bc.diagnostics == nil {
		bc.diagnostics = newDiagnosticsState()
	}
	if node == nil || reflect.ValueOf(node).Kind() == reflect.Pointer && reflect.ValueOf(node).IsNil() {
		node = bc.checking
	}
	d := diagnostic.NewDiagnosticFromNodeWithCode(node, "borrowchecker", string(code), title)
	bc.diagnostics.collector.AddDiagnostic(d)
	return d
}

// A joined custody state keeps a source site from a path reaching the use.
func (bc *BorrowChecker) reportConsumed(node ast.Node, owner, message string) *diagnostic.Diagnostic {
	d := bc.reportBorrow(node, CodeResourceUsedAfterConsume, message)
	if site := bc.consumedOwners[owner]; site != nil {
		d.AddSecondary(diagnostic.NodeToRange(site), "this operation moved or handed back the buffer")
	}
	return d
}

// RegionFact is a region as the borrow checker knew it when it recorded an
// assumption: the half-open element range [Lo, Hi) when Known, otherwise a
// symbolic region.
type RegionFact struct {
	Lo, Hi int64
	Known  bool
}

// UnsafeAssumptionData is the structured payload of an OAK-B0110
// diagnostic (Diagnostic.Data): the two writable regions an unsafe block
// assumed disjoint, so a proof-aware tool can state the assumption in
// Lean's terms (Oak.Regions) without parsing the rendered text.
type UnsafeAssumptionData struct {
	// Requested is the new writable borrow; Existing the live one it is
	// assumed disjoint from. Names are the borrow names in the source.
	RequestedName, ExistingName string
	Requested, Existing         RegionFact
}

func regionFact(region *Region) RegionFact {
	end, ok := regionEnd(region)
	if !ok {
		return RegionFact{}
	}
	return RegionFact{Lo: region.Offset, Hi: end, Known: true}
}

// reportUnsafeAssumption records an admitted unsafe assumption as an
// auditable warning (Oak.Unsafe): the obligation is not silently dropped,
// it is visibly assumed. The regions travel with the diagnostic as
// UnsafeAssumptionData.
// reportForeignFunctionAssumption records the trust contract of `c.fn_at`
// (docs/spec/92-ffi.md section 2.10) as a warning, so `oak vet`, the REPL's
// :obligations, and the strict profile see it like every other recorded
// assumption; a module accepts it with `admit OAK-B0122`.
func (bc *BorrowChecker) reportForeignFunctionAssumption(node ast.Node, title string, bindingName string) *diagnostic.Diagnostic {
	d := bc.reportBorrow(node, CodeForeignFunctionAssumption, title)
	d.Severity = diagnostic.SeverityWarning
	d.Data = UnsafeAssumptionData{RequestedName: bindingName}
	return d
}

// reportMachineRegisterAssumption records the trust contract of a register
// constructor (docs/spec/96-aarch64-mmio.md section 2) as a warning, so
// `oak vet`, the REPL's :obligations, and the strict profile see it like
// every other recorded assumption; a module accepts it with
// `admit OAK-B0123`.
func (bc *BorrowChecker) reportMachineRegisterAssumption(node ast.Node, member, carrier, access string) *diagnostic.Diagnostic {
	d := bc.reportBorrow(node, CodeMachineRegisterAssumption,
		fmt.Sprintf("machine register contract assumed by arm64.%s: the address is a %s %s device register that the caller may access", member, access, carrier))
	d.Severity = diagnostic.SeverityWarning
	d.Data = UnsafeAssumptionData{RequestedName: "arm64." + member}
	d.AddNote("the assumption is the unsafe block's: that the address is the intended register, mapped as device memory, within the caller's authority, with the declared access direction (docs/spec/96-aarch64-mmio.md section 2); Oak checks only that the address is aligned to the access width")
	return d
}

func (bc *BorrowChecker) reportUnsafeAssumption(node ast.Node, title string, requestedName string, requested *Region, existingName string, existing *Region) *diagnostic.Diagnostic {
	d := bc.reportBorrow(node, CodeUnsafeAssumption, title)
	d.Severity = diagnostic.SeverityWarning
	d.Data = UnsafeAssumptionData{RequestedName: requestedName, ExistingName: existingName, Requested: regionFact(requested), Existing: regionFact(existing)}
	return d
}

// activeBorrowNames returns a deterministic causal ordering. Borrow origins
// with source positions come first in source order; names are only the stable
// fallback when provenance is unavailable or tied.
func (bc *BorrowChecker) activeBorrowNames(owner string, kind borrowKind) []string {
	names := make([]string, 0)
	for name, info := range bc.activeBorrows {
		if info.owner == owner && info.ownerKind() == kind {
			names = append(names, name)
		}
	}
	sort.Slice(names, func(i, j int) bool {
		left := bc.activeBorrows[names[i]]
		right := bc.activeBorrows[names[j]]
		if left.origin != nil && right.origin != nil {
			lr := diagnostic.NodeToRange(left.origin).Start
			rr := diagnostic.NodeToRange(right.origin).Start
			if lr.Line != rr.Line {
				return lr.Line < rr.Line
			}
			if lr.Character != rr.Character {
				return lr.Character < rr.Character
			}
		} else if left.origin != nil {
			return true
		} else if right.origin != nil {
			return false
		}
		return names[i] < names[j]
	})
	return names
}

func (bc *BorrowChecker) firstActiveBorrow(owner string, kind borrowKind) (string, borrowInfo, bool) {
	names := bc.activeBorrowNames(owner, kind)
	if len(names) == 0 {
		return "", borrowInfo{}, false
	}
	name := names[0]
	// A binding the program wrote names the conflict better than the
	// temporary a match holds (borrowchecker/scrutinee.go), which usually
	// has an arm's binder beside it.
	for _, candidate := range names {
		if !isScrutineeTemporary(candidate) {
			name = candidate
			break
		}
	}
	return borrowDisplayName(name), bc.activeBorrows[name], true
}

// reborrowDisplayName names a live reborrow for a diagnostic. The temporary
// a match holds is named through the binder that reborrows it in turn, when
// the arm has one: `t.rest`, not the scrutinee's own path.
func (bc *BorrowChecker) reborrowDisplayName(name string) string {
	for isScrutineeTemporary(name) {
		info, live := bc.activeBorrows[name]
		if !live || len(info.reborrows) == 0 {
			break
		}
		name = info.reborrows[0]
	}
	return borrowDisplayName(name)
}

func borrowDisplayName(name string) string {
	if key, hidden := strings.CutPrefix(name, "$arm:"); hidden {
		_, name, _ = strings.Cut(key, ":")
	}
	if isScrutineeTemporary(name) {
		// `$scrutinee:7.$Ok.payload` reads as a binding's path would.
		_, path, _ := strings.Cut(name, ".")
		return withPrefix("(matched value)", path)
	}
	return name
}

func (bc *BorrowChecker) addBorrowContext(d *diagnostic.Diagnostic, borrowName string, info borrowInfo, message string) {
	if d == nil {
		return
	}
	if info.origin != nil {
		d.AddSecondary(diagnostic.NodeToRange(info.origin), message)
	} else if message != "" {
		d.AddNote(message)
	}
	if info.region != nil {
		d.AddNote(fmt.Sprintf("%s covers %s of owner %q", borrowName, describeRegion(info.region), info.owner))
	}
}

func describeRegion(region *Region) string {
	if region == nil {
		return "an unknown region"
	}
	end, ok := regionEnd(region)
	if !ok {
		return "an invalid or overflowing region"
	}
	return fmt.Sprintf("[%d..%d)", region.Offset, end)
}
