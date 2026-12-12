package asm

import (
	"math"
	"runtime"
	"sync/atomic"

	"github.com/SCKelemen/oak/internal/ice"
)

// bddRacerSem bounds process-wide concurrent BDD racer goroutines so that
// multiple concurrent body-verification workers cannot multiply into dozens
// of simultaneous 2M-node diagrams.
var bddRacerSem = make(chan struct{}, maxConcurrentBDDRacers())

func maxConcurrentBDDRacers() int {
	if n := runtime.GOMAXPROCS(0) * 2; n > 8 {
		return n
	}
	return 8
}

// raceSmallest runs decide under every variable order at once and returns
// the answer of the smallest diagram that decided, the earlier order on a
// tie, with that diagram's node count (docs/spec/94-assembler.md, "One
// body, one verdict text").
//
// The orders share a ceiling. An order that decides lowers it to its own
// node count; an order that would decide in fewer nodes never reaches it
// and runs on; one that needs more stops there, as if past its budget. So
// the answer, and what it cost, are the same whichever order the scheduler
// ran first, where a stop flag set by the first to finish made both follow
// the scheduler. The price is that an order past the winner's size stops
// at that size and not at once.
//
// decide reports whether its order decided; an order stopped at the ceiling
// or past its own budget reports that it did not. At most limit orders run
// at a time when limit is positive; an order that waits still runs, since
// it may be the smallest. A racer that panics answers as an order that did
// not decide, and its panic continues on the caller's goroutine once every
// racer has answered, where a command reports it (internal/ice). Every
// racer has returned before raceSmallest does, so the caller may read the
// diagrams.
func raceSmallest[T any](blasters []*blaster, limit int, decide func(order int, bl *blaster) (T, bool)) (answer T, nodes int, decided bool) {
	var ceiling atomic.Int64
	ceiling.Store(math.MaxInt64)
	type attempt struct {
		order   int
		answer  T
		decided bool
		nodes   int
	}
	results := make(chan attempt, len(blasters))
	var running chan struct{}
	if limit > 0 {
		running = make(chan struct{}, limit)
	}
	var crash ice.Relay
	for order, bl := range blasters {
		bl.bdd.ceiling = &ceiling
		go func(order int, bl *blaster) {
			defer crash.Catch(func() { results <- attempt{order: order} })
			if running != nil {
				running <- struct{}{}
				defer func() { <-running }()
			}
			bddRacerSem <- struct{}{}
			defer func() { <-bddRacerSem }()
			answer, decided := decide(order, bl)
			size := len(bl.bdd.nodes)
			if decided {
				for {
					held := ceiling.Load()
					if int64(size) >= held || ceiling.CompareAndSwap(held, int64(size)) {
						break
					}
				}
			}
			results <- attempt{order, answer, decided, size}
		}(order, bl)
	}
	best := attempt{}
	for range blasters {
		r := <-results
		if r.decided && (!best.decided || r.nodes < best.nodes || (r.nodes == best.nodes && r.order < best.order)) {
			best = r
		}
	}
	crash.Rethrow()
	return best.answer, best.nodes, best.decided
}
