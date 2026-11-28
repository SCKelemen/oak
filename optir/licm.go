package optir

import "fmt"

// LICMMove records one operation moved from a natural loop to its canonical
// preheader. Results retain their SSA identities across the move.
type LICMMove struct {
	From    BlockID
	To      BlockID
	Code    string
	Results []ValueID
}

// LICMReport is deterministic evidence about loop-invariant operations moved
// in a verified CFG.
type LICMReport struct {
	LoopsAnalyzed         int
	LoopsWithoutPreheader int
	HoistedOperations     int
	Moves                 []LICMMove
}

// HoistLoopInvariants returns a new CFG with total, pure loop-invariant scalar
// operations moved to canonical preheaders. It never moves operations with
// effects, potentially trapping or unknown semantics, or facts beyond the
// result-local checked type fact, and it never mutates the caller's CFG.
func HoistLoopInvariants(cfg CFG) (CFG, LICMReport, error) {
	analysis, err := AnalyzeLoops(cfg)
	if err != nil {
		return CFG{}, LICMReport{}, err
	}
	return HoistLoopInvariantsWithAnalysis(cfg, analysis)
}

// HoistLoopInvariantsWithAnalysis is the artifact-oriented LICM entry point.
// It consumes loop and dominance facts previously produced for this exact CFG,
// rejecting stale or mutated evidence instead of silently recomputing it.
func HoistLoopInvariantsWithAnalysis(cfg CFG, analysis LoopAnalysis) (CFG, LICMReport, error) {
	if err := validateAnalysisCFG(cfg); err != nil {
		return CFG{}, LICMReport{}, err
	}
	if analysis.inputFingerprint == "" || analysis.inputFingerprint != fingerprintCFG(cfg) {
		return CFG{}, LICMReport{}, fmt.Errorf("optir: LICM loop analysis belongs to a different CFG")
	}
	if analysis.integrity == "" || analysis.integrity != fingerprintLoopAnalysis(analysis) {
		return CFG{}, LICMReport{}, fmt.Errorf("optir: LICM loop analysis was mutated")
	}
	result := cloneCFG(cfg)
	blocks := make(map[BlockID]*Block, len(result.Blocks))
	for index := range result.Blocks {
		block := &result.Blocks[index]
		blocks[block.ID] = block
	}
	definitions, _ := transformGraphInfo(result)
	dominators, err := dominatorTreeFromLoopAnalysis(result.Entry, blocks, analysis)
	if err != nil {
		return CFG{}, LICMReport{}, err
	}
	definitionBlocks := make(map[ValueID]BlockID, len(definitions))
	for value, definition := range definitions {
		definitionBlocks[value] = definition.block
	}

	report := LICMReport{LoopsAnalyzed: len(analysis.Loops)}
	for _, loop := range analysis.Loops {
		if !loop.HasPreheader {
			report.LoopsWithoutPreheader++
			continue
		}
		members := make(map[BlockID]bool, len(loop.Blocks))
		for _, block := range loop.Blocks {
			members[block] = true
		}
		preheader := blocks[loop.Preheader]
		changed := true
		for changed {
			changed = false
			for _, blockID := range loop.Blocks {
				block := blocks[blockID]
				kept := make([]Operation, 0, len(block.Operations))
				for _, operation := range block.Operations {
					if !canHoistLoopOperation(operation, loop.Preheader, members, definitionBlocks, dominators) {
						kept = append(kept, operation)
						continue
					}
					preheader.Operations = append(preheader.Operations, operation)
					results := valueIDs(operation.Results)
					for _, result := range results {
						definitionBlocks[result] = loop.Preheader
					}
					report.HoistedOperations++
					report.Moves = append(report.Moves, LICMMove{From: blockID, To: loop.Preheader, Code: operation.Code, Results: results})
					changed = true
				}
				block.Operations = kept
			}
		}
	}
	if err := validateAnalysisCFG(result); err != nil {
		return CFG{}, LICMReport{}, fmt.Errorf("optir: LICM produced invalid CFG: %w", err)
	}
	return result, report, nil
}

// Rebuild the index from the authenticated loop artifact. Every parent must
// precede its child in reverse postorder, so each chain ends at the entry.
func dominatorTreeFromLoopAnalysis(entry BlockID, blocks map[BlockID]*Block, analysis LoopAnalysis) (dominatorTree, error) {
	order := analysis.ReversePostOrder
	if len(order) != len(blocks) || len(analysis.Dominators) != len(blocks) || len(order) == 0 || order[0] != entry {
		return nil, fmt.Errorf("optir: LICM loop analysis has inconsistent dominator coverage")
	}
	records := make(map[BlockID]Dominator, len(order))
	for _, record := range analysis.Dominators {
		records[record.Block] = record
	}
	rank := make(map[BlockID]int, len(order))
	parents := make([]int, len(order))
	for i, id := range order {
		record, found := records[id]
		if _, duplicate := rank[id]; !found || duplicate || blocks[id] == nil {
			return nil, fmt.Errorf("optir: LICM invalid dominator coverage at block %d", id)
		}
		if i == 0 {
			if record.HasImmediate || record.Depth != 0 {
				return nil, fmt.Errorf("optir: LICM invalid entry dominator")
			}
			parents[i] = -1
		} else {
			p, known := rank[record.Immediate]
			if !record.HasImmediate || !known || record.Depth != records[record.Immediate].Depth+1 {
				return nil, fmt.Errorf("optir: LICM inconsistent dominator chain for block %d", id)
			}
			parents[i] = p
		}
		rank[id] = i
	}
	return indexDominatorTree(order, parents), nil
}

func canHoistLoopOperation(operation Operation, preheader BlockID, members map[BlockID]bool, definitions map[ValueID]BlockID, dominators dominatorTree) bool {
	if !isClosedPureOperation(operation) || !locationIndependentOperationFacts(operation) {
		return false
	}
	for _, operand := range operation.Operands {
		definition, exists := definitions[operand]
		if !exists {
			return false
		}
		if definition == preheader {
			continue
		}
		if members[definition] || !dominators.dominates(definition, preheader) {
			return false
		}
	}
	return true
}

// The checked type fact merely restates the typed SSA result and is therefore
// valid wherever that definition moves. Every other fact remains pinned until
// a proof-domain-specific motion rule licenses it.
func locationIndependentOperationFacts(operation Operation) bool {
	results := make(map[ValueID]Type, len(operation.Results))
	for _, result := range operation.Results {
		results[result.ID] = result.Type
	}
	for _, fact := range operation.Facts {
		if fact.Name != "checked.type" || fact.Provenance != "checked" || len(fact.Values) != 1 {
			return false
		}
		resultType, exists := results[fact.Values[0]]
		if !exists || fact.Witness != string(resultType) {
			return false
		}
	}
	return true
}
