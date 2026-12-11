package nativegen

import (
	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/machine"
)

// loweringFacts follow the generated function that owns them. A shallow
// copy may carry the storage pointer, but only the original candidate can
// report its lowering decisions. Independent compilations share no table.
type loweringFacts struct {
	owner                                 *asm.Function
	carriedLoopIndices                    int
	cleanedCopies                         int
	elidedEmptyFrames                     int
	elidedGlobalLoadMasks                 int
	elidedBounds                          []asm.ElidedBoundsClaim
	elidedGuards                          int
	evictedLeafCalleeSaves                int
	forwardedGlobalLoads                  int
	frameObjects                          []machine.FrameObject
	fusedExits                            int
	fusedMultiplies                       int
	fused                                 int
	fusedVectorBlocks                     int
	hoistedLoops                          int
	leafVectorHomes                       int
	loopArrayHomes                        int
	loopResultHomes                       int
	optIRLowered                          int
	postScheduledCleanup                  int
	pressured                             bool
	siblingJumps                          bool
	promotedSlots                         int
	reallocated                           int
	reducedOps                            int
	redundantGuards                       int
	rescheduledRecordBaseCarriers         int
	retainedCalleeSaveCarriers            int
	reusedCompares                        int
	reusedRecordBaseDestinations          int
	reusedRemainingRecordBaseDestinations int
	rewriteSites                          []RewriteSite
	rotatedLoops                          int
	rotatedOps                            int
	scalarCounts                          int // arm64.cnt32/cnt64 lowered through a vector register
	scheduled                             int
	sharedGlobalAddresses                 int
	sharedRecordBases                     int
	sharedVectorAddresses                 int
	trimmedCalleeSaves                    int
	valueSelects                          int
	vectorHomes                           int
}

var emptyFacts loweringFacts

func factsOf(fn *asm.Function) *loweringFacts {
	if fn != nil {
		if facts, ok := fn.LoweringMetadata.(*loweringFacts); ok && facts.owner == fn {
			return facts
		}
	}
	return &emptyFacts
}

func editFacts(fn *asm.Function) *loweringFacts {
	if facts := factsOf(fn); facts != &emptyFacts {
		return facts
	}
	facts := &loweringFacts{owner: fn}
	fn.LoweringMetadata = facts
	return facts
}
