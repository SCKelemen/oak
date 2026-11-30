// Package modelcheck explores the executions of Oak thread bodies and
// checks every one against Oak's memory model
// (docs/spec/66-memory-model.md): its data-race predicate, the threads'
// own assertions, and a final check. It is the systematic concurrency
// checker of docs/notes/sanitizers-2026-11.md, the counterpart of Rust's
// loom, built on the checked interpreter.
//
// Each thread body runs as a coroutine (iter.Pull): the explorer resumes
// exactly one at a time, and a switch is a direct handoff with no
// operating-system wakeup. The scheduling points are the atomic operations
// (evaluator.MemoryObserver), where a thread yields: between two of them it
// runs alone. Plain reads and writes of array elements, record fields and
// scalar package globals are recorded too, so every
// execution becomes a semir.MemoryExecution whose happens-before decides
// the data races. For a data-race-free program, switching only at
// synchronization operations reaches every outcome of interleaving
// execution; a racy access is found through happens-before whichever way
// its neighbors interleave.
//
// An atomic load need not read its cell's latest store. Each cell keeps its
// stores in modification order, and each thread keeps a view: per cell, the
// oldest store the thread may still read. A load reads a store from its
// view on, which is coherence. A release-like store carries its writer's
// view and an acquire-like read joins it, and fences and release sequences
// move views exactly as chapter 67's synchronizes-with edges order events.
// So the explorer reaches the outcomes only weak memory allows, store
// buffering and relaxed message passing among them, and none that Oak's
// model forbids. Seq_cst operations follow C++20 ([atomics.order]
// paragraph 4, https://eel.is/c++draft/atomics.order#4), with the global
// order S taken as the order the explorer runs them in: seq_cst stores,
// loads and fences raise a global view, which a seq_cst load reads no older
// than and a seq_cst fence joins. A store takes the end of modification
// order, and a read-modify-write or a compare-exchange, failed or not,
// reads the latest store: outcomes that need modification order to run
// against execution order (2+2W) are not generated.
//
// The exploration is a depth-first search over an execution's decisions,
// which thread runs at each scheduling point and which store each load
// reads, each execution re-run from a fresh program state. Two bounds keep
// it finite: an execution's preemptions (switching away from a thread that
// could continue) and its stale reads (a load reading other than the latest
// store). A thread that re-reads a cell nothing has written since it last
// read it is spinning: it runs only when no other thread can, which keeps
// spin-waits finite and fair, and every thread spinning at once is a
// livelock. An execution that reaches a state an earlier one reached with
// no less of either bound left stops there, everything after it explored
// (states.go).
package modelcheck

import (
	"errors"
	"fmt"
	"iter"
	"path/filepath"
	"runtime/debug"
	"slices"
	"sort"
	"strings"
	"sync/atomic"
	"time"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/semir"
	"github.com/SCKelemen/oak/token"
)

// Options configures one exploration.
type Options struct {
	// Threads are the bodies run concurrently: the name of a function of
	// type `(): ()`, or an Oak call such as
	// `consume(span(&cursor), span(&storage), u32(3))`, whose arguments
	// the explorer evaluates when the thread starts (borrows of shared
	// storage are made here, outside the checked bodies). An entry may
	// repeat to run two copies of one body.
	Threads []string
	// Setup is an Oak call, or a function name, run once before the
	// threads start, unobserved: it initializes the shared state
	// (`mpsc_init(span(&cursor), span(&seqs))`). Empty for none.
	Setup string
	// Check names a function of type `(): Bool` run once every thread has
	// finished; it must return true. Empty for none.
	Check string
	// PreemptionBound is the number of times an execution may switch away
	// from a thread that could continue: zero means the default, 2, and a
	// negative bound allows no preemption at all.
	PreemptionBound int
	// StaleReadBound is the number of loads of an execution that may read
	// a store older than the latest one: store buffering and relaxed
	// message passing each need one. Zero means the default, 1, and a
	// negative bound reads only the latest store, which explores the
	// sequentially consistent interleavings alone.
	StaleReadBound int
	// MaxExecutions bounds the executions explored (default 100000).
	MaxExecutions int
	// MaxSteps bounds the atomic operations of one execution (default
	// 100000).
	MaxSteps int
	// StepTimeout bounds how long a thread may run between two atomic
	// operations: an infinite loop on plain memory never reaches one
	// (default 10 seconds).
	StepTimeout time.Duration
	// RevisitStates runs every execution to its end, even past a state an
	// earlier execution explored everything after (states.go): the
	// exploration without its reduction, to check the reduction against.
	RevisitStates bool
}

// Step is one scheduling decision of an execution: the thread that ran and
// the atomic operation it was about to perform.
type Step struct {
	Thread    int
	Operation string
	Position  token.Token
	// Reads describes the store a load read when it was not the latest:
	// "the initial value 0", or "1 from thread 0's atomic_store_relaxed
	// at file:line:column". Empty otherwise.
	Reads string
}

// Failure is the first execution that broke a rule.
type Failure struct {
	// Kind is "data race", "error" (a thread's assertion or runtime check
	// failed), "check" (the final check returned false), "livelock" or
	// "bound".
	Kind     string
	Message  string
	Schedule []Step
}

func (f *Failure) Error() string {
	var b strings.Builder
	fmt.Fprintf(&b, "%s: %s", f.Kind, f.Message)
	if len(f.Schedule) > 0 {
		b.WriteString("\nschedule:")
		// A run of one repeated step (a spin) prints once, with its count.
		for i := 0; i < len(f.Schedule); {
			step, n := f.Schedule[i], 1
			for i+n < len(f.Schedule) && f.Schedule[i+n] == step {
				n++
			}
			fmt.Fprintf(&b, "\n  thread %d: %s%s", step.Thread, step.Operation, where(step.Position))
			if step.Reads != "" {
				fmt.Fprintf(&b, " reads %s, not the latest store", step.Reads)
			}
			if n > 1 {
				fmt.Fprintf(&b, " (%d times)", n)
			}
			i += n
		}
	}
	return b.String()
}

// Report is the outcome of an exploration.
type Report struct {
	// Executions is the number of executions run.
	Executions int
	// Complete reports that every execution within the bounds was explored
	// without a failure.
	Complete bool
	// StaleReadsExplored is the largest number of stale reads for which
	// every execution with at most that many was explored: the executions
	// run in rounds by their stale reads, the sequentially consistent ones
	// first. It is -1 when the exploration stopped within that first round.
	StaleReadsExplored int
	// Failure is the first failing execution, or nil.
	Failure *Failure
	// Pruned counts the executions, among Executions, that stopped at a
	// state an earlier execution had reached with at least as much of each
	// bound left, so that everything after it was explored (states.go).
	Pruned int
}

const (
	defaultPreemptionBound = 2
	defaultStaleReadBound  = 1
	defaultMaxExecutions   = 100000
	defaultMaxSteps        = 100000
	defaultStepTimeout     = 10 * time.Second
	// spinReads is how many repeated reads in a row make a thread spin.
	spinReads = 2
	// livelockSteps is how many consecutive scheduling steps may pass with
	// every runnable thread spinning before the execution is a livelock.
	livelockSteps = 64
)

// Explore runs the threads of model under every execution within the
// bounds and reports the first one that races, fails an assertion, fails
// the final check or livelocks.
func Explore(model *compiler.SemanticModel, opts Options) (Report, error) {
	if len(opts.Threads) == 0 {
		return Report{}, errors.New("modelcheck: no threads to run")
	}
	opts.PreemptionBound = bound(opts.PreemptionBound, defaultPreemptionBound)
	opts.StaleReadBound = bound(opts.StaleReadBound, defaultStaleReadBound)
	if opts.MaxExecutions == 0 {
		opts.MaxExecutions = defaultMaxExecutions
	}
	if opts.MaxSteps == 0 {
		opts.MaxSteps = defaultMaxSteps
	}
	if opts.StepTimeout == 0 {
		opts.StepTimeout = defaultStepTimeout
	}
	// The exploration runs on a goroutine of its own, watched: a thread that
	// runs StepTimeout without reaching an atomic operation or its end
	// cannot be interrupted, so the exploration is abandoned with it.
	type outcome struct {
		report Report
		err    error
		panic  any
		stack  []byte
	}
	w := &watch{}
	done := make(chan outcome, 1)
	go func() {
		defer func() {
			if recovered := recover(); recovered != nil {
				done <- outcome{panic: recovered, stack: debug.Stack()}
			}
		}()
		report, err := search(model, opts, w)
		done <- outcome{report: report, err: err}
	}()
	tick := time.NewTicker(max(opts.StepTimeout/8, time.Millisecond))
	defer tick.Stop()
	// The step the watchdog last saw running, and when it first saw it: a
	// step is timed from the first tick that sees it, so that taking a step
	// costs a counter increment and no clock read.
	seen, since := int64(-1), time.Time{}
	for {
		select {
		case out := <-done:
			if out.panic != nil {
				panic(fmt.Sprintf("modelcheck: %v\n%s", out.panic, out.stack))
			}
			return out.report, out.err
		case now := <-tick.C:
			running, step := w.running.Load(), w.step.Load()
			if running == 0 {
				continue
			}
			if step != seen {
				seen, since = step, now
				continue
			}
			if now.Sub(since) < opts.StepTimeout {
				continue
			}
			w.abandoned.Store(true)
			thread := int(running - 1)
			return Report{Executions: int(w.executions.Load()), Failure: &Failure{Kind: "bound",
				Message: fmt.Sprintf("thread %d (%s) ran %s without reaching an atomic operation or its end: an infinite loop on plain memory?", thread, opts.Threads[thread], opts.StepTimeout)}}, nil
		}
	}
}

// watch is what Explore's watchdog sees of the exploration.
type watch struct {
	// running is the running thread's index plus one while a step runs and
	// zero between steps; step counts the steps begun.
	running, step atomic.Int64
	// executions counts the finished executions.
	executions atomic.Int64
	// abandoned stops the exploration once its stuck thread returns, if it
	// ever does: the thread's next plain access unwinds it.
	abandoned atomic.Bool
}

// search explores the executions depth first, in rounds by their stale
// reads: every execution with none (the sequentially consistent
// interleavings), then every one with one, up to the bound. A stale read
// that would pass the round's count is deferred: its prefix starts a
// subtree of the next round. So each execution runs once, and an
// exploration stopped by MaxExecutions has finished its early rounds.
func search(model *compiler.SemanticModel, opts Options, w *watch) (Report, error) {
	report := Report{StaleReadsExplored: -1}
	var cache *stateCache
	if !opts.RevisitStates {
		cache = newStateCache()
	}
	subtrees := [][]int32{nil}
	// whole reports that subtrees holds every subtree of the round, none
	// dropped for want of executions.
	whole := true
	for round := 0; round <= opts.StaleReadBound; round++ {
		var later [][]int32
		dropped := false
		for _, start := range subtrees {
			prefix := start
			for {
				if report.Executions >= opts.MaxExecutions {
					return report, nil
				}
				run, err := execute(model, opts, prefix, w, cache)
				if err != nil {
					return report, err
				}
				report.Executions++
				if run.pruned {
					report.Pruned++
				}
				w.executions.Store(int64(report.Executions))
				if run.failure != nil || w.abandoned.Load() {
					report.Failure = run.failure
					return report, nil
				}
				next, deferred := backtrack(run.choices, len(start), opts.PreemptionBound, opts.StaleReadBound, round)
				// Each deferred subtree runs at least one execution: keep
				// no more of them than the executions left.
				if room := opts.MaxExecutions - report.Executions - len(later); len(deferred) > room {
					deferred, dropped = deferred[:max(room, 0)], true
				}
				later = append(later, deferred...)
				if next == nil {
					break
				}
				prefix = next
			}
		}
		if !whole {
			return report, nil
		}
		report.StaleReadsExplored = round
		subtrees, whole = later, !dropped
	}
	report.Complete = true
	return report, nil
}

// bound reads an Options bound: zero is the default, a negative bound none.
func bound(given, fallback int) int {
	switch {
	case given == 0:
		return fallback
	case given < 0:
		return 0
	}
	return given
}

// choice is one decision of an execution: which thread runs at a
// scheduling point, or which store a load reads.
type choice struct {
	// options are the alternatives in the order the search tries them.
	// options[0] is the default, which costs nothing.
	options []int
	chosen  int // an element of options
	// read marks a read choice, whose options are store indices, latest
	// first: any other is a stale read. A scheduling choice's options are
	// threads, the one that ran last (current) first when it can continue:
	// switching away from it is a preemption.
	read    bool
	current int
	// preemptions and stale count the execution's preemptions and stale
	// reads up to and including this choice.
	preemptions, stale int
}

// costs reports whether taking option o counts against a bound.
func (c choice) costs(o int) bool {
	return o != c.options[0] && (c.read || c.options[0] == c.current)
}

// backtrack returns the decision prefix of the next execution of a
// subtree that starts at depth floor: the deepest choice at floor or below
// with an untried alternative within the bounds, taken. An alternative
// whose stale read would pass round is not taken but deferred: its prefix
// is returned to start a subtree of a later round.
func backtrack(choices []choice, floor, preemptionBound, staleBound, round int) (next []int32, deferred [][]int32) {
	for i := len(choices) - 1; i >= floor; i-- {
		c := choices[i]
		preemptions, stale := 0, 0
		if i > 0 {
			preemptions, stale = choices[i-1].preemptions, choices[i-1].stale
		}
		tried := false
		for _, o := range c.options {
			if o == c.chosen {
				tried = true
				continue
			}
			if !tried {
				continue
			}
			costly := c.costs(o)
			if costly && (c.read && stale >= staleBound || !c.read && preemptions >= preemptionBound) {
				continue
			}
			prefix := make([]int32, i+1)
			for j := 0; j < i; j++ {
				prefix[j] = int32(choices[j].chosen)
			}
			prefix[i] = int32(o)
			if costly && c.read && stale >= round {
				deferred = append(deferred, prefix)
				continue
			}
			return prefix, deferred
		}
	}
	return nil, deferred
}

// scheduleOptions orders the threads that may run for the search: first
// the one that ran last, which costs no preemption, then the others in
// index order.
func scheduleOptions(enabled []int, current int) []int {
	options := make([]int, 0, len(enabled))
	for _, t := range enabled {
		if t == current {
			options = append(options, t)
		}
	}
	for _, t := range enabled {
		if t != current {
			options = append(options, t)
		}
	}
	return options
}

// threadEvent is the atomic operation a suspended thread waits to perform.
type threadEvent struct {
	operation string
	pos       token.Token
}

type thread struct {
	index int
	name  string
	call  ast.Expression
	// next resumes the thread's coroutine until its next atomic operation,
	// which it returns, or its end (false); stop unwinds a suspended one;
	// yield is the coroutine's side of next.
	next     func() (threadEvent, bool)
	stop     func()
	yield    func(threadEvent) bool
	started  bool
	finished bool
	result   object.Object
	sequence uint32
	// spinning reports that the thread's recent atomic operations are
	// repeated reads: each returned what the thread last read from that
	// cell, with no write to the cell in between, repeats in a row.
	spinning bool
	repeats  int
	// reads holds the thread's last read of each cell.
	reads   map[*object.AtomicCell]readMark
	pending threadEvent
	// The thread's weak-memory state. view holds, per cell, the oldest
	// store the thread may still read. acquired joins the views carried by
	// the stores its relaxed reads read, which a later acquire fence takes
	// (chapter 67 sections 4.4 and 4.5). released is its view at its last
	// release fence, carried by its later stores (sections 4.3 and 4.5).
	view, acquired, released view
	// loaded is the store its current load chose (LoadValue).
	loaded int
	// history hashes the thread's operations for the state fingerprint
	// (states.go).
	history history
}

type readMark struct {
	value  int64
	writes int // the cell's store count when it was read
	// sequence is the thread's sequence number at the read, which orders
	// the marks in a fingerprint.
	sequence uint32
}

// view maps a cell to the index of the oldest of its stores a thread may
// still read: a vector clock over the cells' modification orders.
type view map[*cellState]int

func (v view) raise(cell *cellState, index int) {
	if v[cell] < index {
		v[cell] = index
	}
}

func (v view) join(other view) {
	for cell, index := range other {
		v.raise(cell, index)
	}
}

func (v view) clone() view {
	out := make(view, len(v))
	for cell, index := range v {
		out[cell] = index
	}
	return out
}

type cellState struct {
	location semir.MemoryLocationID
	// stores is the cell's modification order: stores[0] is the value the
	// cell held when a thread first touched it, and each atomic write
	// appends.
	stores []store
}

// store is one entry of a cell's modification order. Its views are never
// changed once stored.
type store struct {
	event int // the record of the write, -1 for the initial value
	value int64
	// released is the view an acquire-like read of the store joins
	// through release sequences (chapter 67 section 2): the writer's view
	// at a release-like write, joined, at a read-modify-write, with the
	// released view of the store it replaced. Nil for none.
	released view
	// fenced is the writer's view at its last release fence before the
	// write, which only a direct read of the store joins (sections 4.3
	// and 4.5). Nil for none.
	fenced view
}

// elementKey and fieldKey name the plain locations: an array element and a
// record field.
type elementKey struct {
	array *object.Array
	index int
}

type fieldKey struct {
	record *object.Record
	field  string
}

// globalKey names a scalar package global: the root scope that binds it
// and its name.
type globalKey struct {
	scope *object.Environment
	name  string
}

// eventInfo is a recorded event's provenance, for reports.
type eventInfo struct {
	operation string
	pos       token.Token
}

type execution struct {
	opts    Options
	watch   *watch
	threads []*thread
	choices []choice
	prefix  []int32
	steps   []Step
	failure *Failure
	// scView is the global seq_cst view: per cell, the oldest store a
	// seq_cst load may read, raised by every seq_cst access and fence.
	scView view
	// The memory-model record.
	records      []semir.MemoryEvent
	infos        []eventInfo
	cells        map[*object.AtomicCell]*cellState
	plain        map[any]semir.MemoryLocationID
	elementUsers map[semir.MemoryLocationID]map[int]bool
	nextLocation semir.MemoryLocationID
	// The reduction (states.go): the cache of explored states, nil when
	// every execution runs to its end; the order of the seq_cst
	// operations, hashed; and whether this execution stopped at a state
	// already explored.
	cache   *stateCache
	seqCst  history
	scratch []byte
	pruned  bool
}

// abortSignal unwinds a thread the explorer stops early.
type abortSignal struct{}

// observer is one thread's evaluator.MemoryObserver.
type observer struct {
	x *execution
	t *thread
}

func (o observer) BeforeAtomic(cell *object.AtomicCell, spec semir.AtomicBuiltinSpec, pos token.Token) {
	if cell != nil {
		o.x.cell(cell) // its initial value, before any thread writes it
	}
	if !o.t.yield(threadEvent{operation: spec.Name, pos: pos}) {
		panic(abortSignal{}) // the explorer stops the thread
	}
}

func (o observer) LoadValue(cell *object.AtomicCell, spec semir.AtomicBuiltinSpec, pos token.Token) (int64, bool) {
	return o.x.load(o.t, cell, spec)
}

func (o observer) AfterAtomic(cell *object.AtomicCell, spec semir.AtomicBuiltinSpec, wrote bool, value int64, pos token.Token) {
	o.x.recordAtomic(o.t, cell, spec, wrote, value, pos)
}

func (o observer) Element(array *object.Array, index int, write bool, pos token.Token) {
	o.x.abandon()
	if _, isCell := array.Elements[index].(*object.AtomicCell); isCell {
		return // the path to an atomic cell, not a data access
	}
	o.x.recordPlain(o.t, elementKey{array: array, index: index}, write, pos)
}

func (o observer) Global(scope *object.Environment, name string, write bool, pos token.Token) {
	o.x.abandon()
	o.x.recordPlain(o.t, globalKey{scope: scope, name: name}, write, pos)
}

func (o observer) Field(record *object.Record, field string, write bool, pos token.Token) {
	o.x.abandon()
	if _, isCell := record.Fields[field].(*object.AtomicCell); isCell {
		return
	}
	o.x.recordPlain(o.t, fieldKey{record: record, field: field}, write, pos)
}

// abandon unwinds a thread the watchdog gave up on.
func (x *execution) abandon() {
	if x.watch.abandoned.Load() {
		panic(abortSignal{})
	}
}

// execute runs one execution: the prefix's decisions, then the defaults.
func execute(model *compiler.SemanticModel, opts Options, prefix []int32, w *watch, cache *stateCache) (*execution, error) {
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	if failed, ok := evaluator.Eval(model.Tree.Root, env).(*object.Error); ok {
		return nil, fmt.Errorf("modelcheck: loading the program: %s", failed.Message)
	}
	if opts.Setup != "" {
		setup, err := threadCall(opts.Setup, env)
		if err != nil {
			return nil, err
		}
		if failed, isError := evaluator.Eval(setup, env).(*object.Error); isError {
			return nil, fmt.Errorf("modelcheck: setup %s: %s", opts.Setup, failed.Message)
		}
	}
	calls := make([]ast.Expression, len(opts.Threads))
	for i, entry := range opts.Threads {
		call, err := threadCall(entry, env)
		if err != nil {
			return nil, err
		}
		calls[i] = call
	}
	x := &execution{
		opts:         opts,
		watch:        w,
		prefix:       prefix,
		scView:       view{},
		cells:        map[*object.AtomicCell]*cellState{},
		plain:        map[any]semir.MemoryLocationID{},
		elementUsers: map[semir.MemoryLocationID]map[int]bool{},
		cache:        cache,
	}
	if cache != nil {
		x.seqCst.init(cache.seeds)
	}
	for i, entry := range opts.Threads {
		t := &thread{index: i, name: entry, call: calls[i], reads: map[*object.AtomicCell]readMark{}, view: view{}, acquired: view{}}
		if cache != nil {
			t.history.init(cache.seeds)
		}
		t.next, t.stop = iter.Pull(x.body(t, evaluator.ObserveMemory(env, observer{x: x, t: t})))
		x.threads = append(x.threads, t)
	}
	x.schedule()
	x.stop()
	if x.failure != nil {
		return x, nil
	}
	if race := x.firstRace(); race != nil {
		x.failure = race
		return x, nil
	}
	if x.pruned {
		// The threads did not finish: the state they stopped in was
		// explored to every end, each checked there.
		return x, nil
	}
	if opts.Check != "" {
		call := &ast.InvocationExpression{Function: &ast.Identifier{Value: opts.Check}}
		switch result := evaluator.Eval(call, env).(type) {
		case *object.Boolean:
			if !result.Value {
				x.fail("check", fmt.Sprintf("%s() returned false after every thread finished", opts.Check))
			}
		case *object.Error:
			x.fail("error", fmt.Sprintf("%s(): %s", opts.Check, result.Message))
		default:
			return nil, fmt.Errorf("modelcheck: %s must return Bool, returned %s", opts.Check, result.Type())
		}
	}
	return x, nil
}

// body is a thread's coroutine: it evaluates the entry call in scope, the
// scope the thread's observer watches, yielding at each atomic operation.
func (x *execution) body(t *thread, scope *object.Environment) iter.Seq[threadEvent] {
	return func(yield func(threadEvent) bool) {
		t.yield = yield
		defer func() {
			if recovered := recover(); recovered != nil {
				if _, aborted := recovered.(abortSignal); !aborted {
					panic(recovered)
				}
			}
		}()
		t.result = evaluator.Eval(t.call, scope)
	}
}

// enabled are the threads that may run next: the unfinished ones, without
// the spinning ones while any other can run.
func (x *execution) enabled() (threads []int, allSpinning bool) {
	var spinning []int
	for _, t := range x.threads {
		switch {
		case t.finished:
		case t.spinning:
			spinning = append(spinning, t.index)
		default:
			threads = append(threads, t.index)
		}
	}
	if len(threads) == 0 {
		return spinning, len(spinning) > 0
	}
	return threads, false
}

func (x *execution) schedule() {
	current := -1
	spinSteps := 0
	for step := 0; x.failure == nil; step++ {
		enabled, allSpinning := x.enabled()
		if len(enabled) == 0 {
			return // every thread finished
		}
		if allSpinning {
			spinSteps++
			if spinSteps > livelockSteps {
				var names []string
				for _, t := range enabled {
					names = append(names, fmt.Sprintf("thread %d (%s)", t, x.threads[t].name))
				}
				verb := " spins on a value no thread writes again"
				if len(names) > 1 {
					verb = " spin on values no thread writes again"
				}
				x.fail("livelock", strings.Join(names, ", ")+verb)
				return
			}
		} else {
			spinSteps = 0
		}
		if step >= x.opts.MaxSteps {
			x.fail("bound", fmt.Sprintf("an execution took more than %d atomic operations (MaxSteps)", x.opts.MaxSteps))
			return
		}
		// A state an earlier execution reached with no less of either
		// bound left has had everything after it explored (states.go). A
		// replayed decision is not checked: its state is the earlier
		// execution's own.
		if x.cache != nil && len(x.choices) >= len(x.prefix) {
			preemptions, stale := x.used()
			free := -1
			if slices.Contains(enabled, current) {
				free = current
			}
			if x.cache.explored(x.fingerprint(spinSteps), preemptions, stale, free) {
				x.pruned = true
				return
			}
		}
		chosen := x.decide(choice{options: scheduleOptions(enabled, current), current: current})
		if x.failure != nil {
			return
		}
		t := x.threads[chosen]
		operation := "start " + t.name
		pos := token.Token{}
		if t.started {
			operation, pos = t.pending.operation, t.pending.pos
		}
		x.steps = append(x.steps, Step{Thread: t.index, Operation: operation, Position: pos})
		t.started = true
		current = t.index
		x.watch.step.Add(1)
		x.watch.running.Store(int64(t.index) + 1)
		ev, suspended := t.next()
		x.watch.running.Store(0)
		if x.watch.abandoned.Load() {
			return
		}
		if !suspended {
			t.finished = true
			if failed, isError := t.result.(*object.Error); isError {
				x.fail("error", fmt.Sprintf("thread %d (%s): %s", t.index, t.name, failed.Message))
				return
			}
			continue
		}
		t.pending = ev
	}
}

// decide takes an execution's next decision, the replayed prefix's while
// it lasts and then the default, and counts its cost. The scheduler takes
// the scheduling choices and the running thread its read choices, one at a
// time.
func (x *execution) decide(c choice) int {
	n := len(x.choices)
	c.chosen = c.options[0]
	if n < len(x.prefix) {
		c.chosen = int(x.prefix[n])
		if !slices.Contains(c.options, c.chosen) {
			x.fail("error", fmt.Sprintf("modelcheck: decision %d of a replayed execution has no option %d: the program does not run the same way twice", n, c.chosen))
			c.chosen = c.options[0]
		}
	}
	if n > 0 {
		c.preemptions, c.stale = x.choices[n-1].preemptions, x.choices[n-1].stale
	}
	if c.costs(c.chosen) {
		if c.read {
			c.stale++
		} else {
			c.preemptions++
		}
	}
	x.choices = append(x.choices, c)
	return c.chosen
}

// staleReads is the number of stale reads the execution has made.
func (x *execution) staleReads() int {
	if n := len(x.choices); n > 0 {
		return x.choices[n-1].stale
	}
	return 0
}

// used is the preemptions and stale reads the execution has made.
func (x *execution) used() (preemptions, stale int) {
	if n := len(x.choices); n > 0 {
		return x.choices[n-1].preemptions, x.choices[n-1].stale
	}
	return 0, 0
}

// stop unwinds every thread still suspended at an atomic operation, one at
// a time: no Oak code runs once the schedule ends.
func (x *execution) stop() {
	for _, t := range x.threads {
		t.stop()
	}
}

func (x *execution) fail(kind, message string) {
	if x.failure == nil {
		x.failure = &Failure{Kind: kind, Message: message, Schedule: append([]Step(nil), x.steps...)}
	}
}

func (x *execution) cell(c *object.AtomicCell) *cellState {
	state, ok := x.cells[c]
	if !ok {
		x.nextLocation++
		state = &cellState{location: x.nextLocation, stores: []store{{event: -1, value: c.Load()}}}
		x.cells[c] = state
	}
	return state
}

// load chooses the store an atomic load reads (MemoryObserver.LoadValue):
// any from the thread's view of the cell on, and for a seq_cst load from
// the global seq_cst view on as well, the latest first. Another is a stale
// read, which the stale-read bound limits.
func (x *execution) load(t *thread, c *object.AtomicCell, spec semir.AtomicBuiltinSpec) (int64, bool) {
	state := x.cell(c)
	latest := len(state.stores) - 1
	if value := c.Load(); value != state.stores[latest].value {
		x.fail("error", fmt.Sprintf("modelcheck: an atomic cell holds %d, but its last observed store wrote %d: the cell changed outside an atomic operation", value, state.stores[latest].value))
	}
	oldest := t.view[state]
	if spec.Order == semir.MemoryOrderSeqCst && x.scView[state] > oldest {
		oldest = x.scView[state]
	}
	chosen := latest
	if oldest < latest && x.staleReads() < x.opts.StaleReadBound {
		options := make([]int, 0, latest-oldest+1)
		for i := latest; i >= oldest; i-- {
			options = append(options, i)
		}
		chosen = x.decide(choice{read: true, options: options})
	}
	t.loaded = chosen
	if chosen != latest && len(x.steps) > 0 {
		x.steps[len(x.steps)-1].Reads = x.describe(state.stores[chosen])
	}
	return state.stores[chosen].value, true
}

// describe names a store for a report.
func (x *execution) describe(s store) string {
	if s.event < 0 {
		return fmt.Sprintf("the initial value %d", s.value)
	}
	info := x.infos[s.event]
	return fmt.Sprintf("%d from thread %d's %s%s", s.value, x.records[s.event].Thread, info.operation, where(info.pos))
}

func (x *execution) record(t *thread, event semir.MemoryEvent, info eventInfo) int {
	event.Thread = semir.MemoryThreadID(t.index)
	event.Sequence = t.sequence
	t.sequence++
	x.records = append(x.records, event)
	x.infos = append(x.infos, info)
	return len(x.records) - 1
}

func (x *execution) recordAtomic(t *thread, c *object.AtomicCell, spec semir.AtomicBuiltinSpec, wrote bool, value int64, pos token.Token) {
	info := eventInfo{operation: spec.Name, pos: pos}
	if spec.Kind == semir.AtomicBuiltinFence {
		x.record(t, semir.MemoryEvent{Access: semir.MemoryAccessFence, Atomic: true, Order: spec.Order}, info)
		x.noteEvent(t, 'F', spec.Name, spec.Order, pos, 0, noName, noName)
		x.fence(t, spec.Order)
		return
	}
	state := x.cell(c)
	latest := len(state.stores) - 1
	readsFrom := func(event *semir.MemoryEvent, from int) {
		if source := state.stores[from].event; source >= 0 {
			event.HasReadsFrom = true
			event.ReadsFrom = semir.MemoryEventID(source)
		}
	}
	switch {
	case spec.Kind == semir.AtomicBuiltinLoad || (spec.Kind == semir.AtomicBuiltinCompareExchange && !wrote):
		order, from := spec.Order, t.loaded
		if spec.Kind == semir.AtomicBuiltinCompareExchange {
			order, from = spec.FailureOrder, latest
		}
		event := semir.MemoryEvent{Location: state.location, Access: semir.MemoryAccessRead, Atomic: true, Order: order}
		readsFrom(&event, from)
		x.record(t, event, info)
		x.noteEvent(t, 'L', spec.Name, order, pos, value, x.storeName(state, from), noName)
		x.read(t, state, from, order)
		x.noteRead(t, c, state, value)
	case spec.Kind == semir.AtomicBuiltinStore:
		event := semir.MemoryEvent{Location: state.location, Access: semir.MemoryAccessWrite, Atomic: true, Order: spec.Order,
			HasModification: true, Modification: uint32(latest)}
		id := x.record(t, event, info)
		x.noteEvent(t, 'S', spec.Name, spec.Order, pos, c.Load(), noName, x.storeName(state, latest))
		x.write(t, state, id, spec.Order, c.Load(), nil)
		x.noteWrite(t, c)
	default: // the read-modify-writes and a successful compare-exchange
		event := semir.MemoryEvent{Location: state.location, Access: semir.MemoryAccessReadWrite, Atomic: true, Order: spec.Order,
			HasModification: true, Modification: uint32(latest)}
		readsFrom(&event, latest)
		id := x.record(t, event, info)
		x.noteEvent(t, 'M', spec.Name, spec.Order, pos, value, x.storeName(state, latest), x.storeName(state, latest))
		x.read(t, state, latest, spec.Order)
		x.write(t, state, id, spec.Order, c.Load(), state.stores[latest].released)
		x.noteWrite(t, c)
	}
}

// read is a read of the cell's store from. The thread may read no older
// store of the cell afterwards; an acquire-like read joins the views the
// store carries, and a relaxed one keeps them for a later acquire fence
// (chapter 67 section 4). A seq_cst read raises the global seq_cst view.
func (x *execution) read(t *thread, state *cellState, from int, order semir.MemoryOrder) {
	t.view.raise(state, from)
	s := state.stores[from]
	if acquireLike(order) {
		t.view.join(s.released)
		t.view.join(s.fenced)
	} else {
		t.acquired.join(s.released)
		t.acquired.join(s.fenced)
	}
	if order == semir.MemoryOrderSeqCst {
		x.scView.raise(state, from)
	}
}

// write appends a store to the cell's modification order (chapter 67
// section 1). A release-like store carries the writer's view; a
// read-modify-write also carries on the released view of the store it
// replaced, its release sequence (section 2); and every store carries the
// view at its writer's last release fence for its direct readers. A
// seq_cst store raises the global seq_cst view.
func (x *execution) write(t *thread, state *cellState, event int, order semir.MemoryOrder, value int64, replaced view) {
	index := len(state.stores)
	t.view.raise(state, index)
	var released view
	if releaseLike(order) {
		released = t.view.clone()
	}
	if len(replaced) > 0 {
		if released == nil {
			released = replaced // views in stores are never changed
		} else {
			released.join(replaced)
		}
	}
	state.stores = append(state.stores, store{event: event, value: value, released: released, fenced: t.released})
	if order == semir.MemoryOrderSeqCst {
		x.scView.raise(state, index)
	}
}

// fence applies a fence to the thread's views (chapter 67 section 3): an
// acquire-like fence joins what its relaxed reads saw, and a release-like
// one marks the view its later stores carry. A seq_cst fence also joins
// the global seq_cst view and raises it to the thread's view, which is
// C++20's fence rules ([atomics.order] paragraph 4).
func (x *execution) fence(t *thread, order semir.MemoryOrder) {
	if acquireLike(order) {
		t.view.join(t.acquired)
	}
	if order == semir.MemoryOrderSeqCst {
		t.view.join(x.scView)
		x.scView.join(t.view)
	}
	if releaseLike(order) {
		t.released = t.view.clone()
	}
}

// noteRead tracks spinning: a read repeats when it returns what the
// thread last read from the cell, with no write to the cell in between,
// and spinReads repeats in a row make the thread spin. A read that learns
// something new ends it.
func (x *execution) noteRead(t *thread, c *object.AtomicCell, state *cellState, value int64) {
	mark, seen := t.reads[c]
	repeated := seen && mark.value == value && mark.writes == len(state.stores)
	t.reads[c] = readMark{value: value, writes: len(state.stores), sequence: t.sequence}
	if !repeated {
		t.repeats, t.spinning = 0, false
		return
	}
	t.repeats++
	if t.repeats >= spinReads {
		t.spinning = true
	}
}

// noteWrite records writer's write to c: the writer is not spinning, and
// every thread that has read c may find something new there.
func (x *execution) noteWrite(writer *thread, c *object.AtomicCell) {
	writer.repeats, writer.spinning = 0, false
	for _, t := range x.threads {
		if _, read := t.reads[c]; read {
			t.repeats, t.spinning = 0, false
		}
	}
}

func (x *execution) recordPlain(t *thread, key any, write bool, pos token.Token) {
	location, ok := x.plain[key]
	if !ok {
		x.nextLocation++
		location = x.nextLocation
		x.plain[key] = location
		x.elementUsers[location] = map[int]bool{}
	}
	x.elementUsers[location][t.index] = true
	access, operation := semir.MemoryAccessRead, "read"
	if write {
		access, operation = semir.MemoryAccessWrite, "write"
	}
	x.record(t, semir.MemoryEvent{Location: location, Access: access}, eventInfo{operation: operation, pos: pos})
	x.noteEvent(t, 'P', operation, "", pos, 0, noName, noName)
}

// firstRace builds the execution's memory-model witness and reports its
// first data race (docs/spec/66-memory-model.md section 7). A plain access
// to an element only one thread touched cannot race and is left out; the
// sequence numbers keep the per-thread order of what remains.
func (x *execution) firstRace() *Failure {
	shared := map[semir.MemoryLocationID]bool{}
	for location, users := range x.elementUsers {
		if len(users) > 1 {
			shared[location] = true
		}
	}
	if len(shared) == 0 {
		return nil
	}
	remap := make([]int, len(x.records))
	var events []semir.MemoryEvent
	var infos []eventInfo
	for i, event := range x.records {
		remap[i] = -1
		if event.Atomic || shared[event.Location] {
			remap[i] = len(events)
			events = append(events, event)
			infos = append(infos, x.infos[i])
		}
	}
	for i := range events {
		if events[i].HasReadsFrom {
			events[i].ReadsFrom = semir.MemoryEventID(remap[events[i].ReadsFrom])
		}
	}
	witness := semir.MemoryExecution{Events: events, Synchronizes: synchronizes(events)}
	if err := witness.Validate(); err != nil {
		return &Failure{Kind: "error", Message: "modelcheck built an invalid execution witness: " + err.Error(), Schedule: x.steps}
	}
	workspace := semir.MemoryWorkspace{Visited: make([]bool, len(events)), Stack: make([]semir.MemoryEventID, len(events))}
	a, b, found, err := witness.FirstDataRace(workspace)
	if err != nil {
		return &Failure{Kind: "error", Message: "modelcheck: " + err.Error(), Schedule: x.steps}
	}
	if !found {
		return nil
	}
	describe := func(id semir.MemoryEventID) string {
		event, info := events[id], infos[id]
		return fmt.Sprintf("thread %d %s%s", event.Thread, info.operation, where(info.pos))
	}
	return &Failure{
		Kind:     "data race",
		Message:  describe(a) + " and " + describe(b) + " touch one location, one of them plainly, and neither happens before the other",
		Schedule: x.steps,
	}
}

func releaseLike(order semir.MemoryOrder) bool {
	return order == semir.MemoryOrderRelease || order == semir.MemoryOrderAcqRel || order == semir.MemoryOrderSeqCst
}

func acquireLike(order semir.MemoryOrder) bool {
	return order == semir.MemoryOrderAcquire || order == semir.MemoryOrderAcqRel || order == semir.MemoryOrderSeqCst
}

// synchronizes derives the execution's synchronizes-with edges from its
// reads-from (docs/spec/66-memory-model.md section 4, chapter 67): an
// acquire read of a release write or of a member of its release sequence,
// and the fence forms. An edge from an event of the reading thread itself
// is left out, since sequenced-before already orders the two; a release
// head in another thread still synchronizes with a read of a member the
// reading thread wrote.
func synchronizes(events []semir.MemoryEvent) []semir.MemorySyncEdge {
	// The fences of each thread, in sequence order.
	fences := map[semir.MemoryThreadID][]int{}
	for i, event := range events {
		if event.Access == semir.MemoryAccessFence {
			fences[event.Thread] = append(fences[event.Thread], i)
		}
	}
	lastReleaseFenceBefore := func(id int) (int, bool) {
		at := events[id]
		found := -1
		for _, f := range fences[at.Thread] {
			if events[f].Sequence < at.Sequence && releaseLike(events[f].Order) {
				found = f
			}
		}
		return found, found >= 0
	}
	firstAcquireFenceAfter := func(id int) (int, bool) {
		at := events[id]
		for _, f := range fences[at.Thread] {
			if events[f].Sequence > at.Sequence && acquireLike(events[f].Order) {
				return f, true
			}
		}
		return -1, false
	}
	var edges []semir.MemorySyncEdge
	for r, read := range events {
		if !read.Atomic || !read.HasReadsFrom || (read.Access != semir.MemoryAccessRead && read.Access != semir.MemoryAccessReadWrite) {
			continue
		}
		member := int(read.ReadsFrom)
		// The release-sequence members m, m's read-from RMW chain back to
		// its head: each release-like one heads a sequence m belongs to.
		var heads []int
		for current := member; ; {
			if releaseLike(events[current].Order) && events[current].Thread != read.Thread {
				heads = append(heads, current)
			}
			e := events[current]
			if e.Access != semir.MemoryAccessReadWrite || !e.HasReadsFrom {
				break
			}
			current = int(e.ReadsFrom)
		}
		fence, afterFence := firstAcquireFenceAfter(r)
		for _, head := range heads {
			if acquireLike(read.Order) {
				kind := semir.MemorySyncReleaseSequenceAcquire
				if head == member {
					kind = semir.MemorySyncReleaseAcquire
				}
				edges = append(edges, semir.MemorySyncEdge{From: semir.MemoryEventID(head), To: semir.MemoryEventID(r), Kind: kind})
			} else if afterFence {
				edges = append(edges, semir.MemorySyncEdge{From: semir.MemoryEventID(head), To: semir.MemoryEventID(fence), Kind: semir.MemorySyncReleaseAcquireFence,
					HasReadWitness: true, ReadWitness: semir.MemoryEventID(r)})
			}
		}
		if events[member].Thread == read.Thread {
			continue // a release fence before member is sequenced before the read
		}
		if release, beforeWrite := lastReleaseFenceBefore(member); beforeWrite {
			if acquireLike(read.Order) {
				edges = append(edges, semir.MemorySyncEdge{From: semir.MemoryEventID(release), To: semir.MemoryEventID(r), Kind: semir.MemorySyncReleaseFenceAcquire,
					HasWriteWitness: true, WriteWitness: semir.MemoryEventID(member)})
			} else if afterFence {
				edges = append(edges, semir.MemorySyncEdge{From: semir.MemoryEventID(release), To: semir.MemoryEventID(fence), Kind: semir.MemorySyncReleaseFenceAcquireFence,
					HasWriteWitness: true, WriteWitness: semir.MemoryEventID(member), HasReadWitness: true, ReadWitness: semir.MemoryEventID(r)})
			}
		}
	}
	sort.SliceStable(edges, func(i, j int) bool { return edges[i].To < edges[j].To })
	return edges
}

// threadCall is the expression a thread evaluates: a call of the named
// function, or the Oak call the entry spells.
func threadCall(entry string, env *object.Environment) (ast.Expression, error) {
	if !strings.Contains(entry, "(") {
		if _, found := env.Get(entry); !found {
			return nil, fmt.Errorf("modelcheck: no function %s", entry)
		}
		return &ast.InvocationExpression{Function: &ast.Identifier{Value: entry}}, nil
	}
	p := parser.New(layout.New(scanner.New(entry)))
	program := p.ParseProgram()
	if errs := p.Errors(); len(errs) != 0 {
		return nil, fmt.Errorf("modelcheck: thread %q: %v", entry, errs)
	}
	if len(program.Statements) == 1 {
		if statement, ok := program.Statements[0].(*ast.ExpressionStatement); ok {
			if call, ok := statement.Expression.(*ast.InvocationExpression); ok {
				return call, nil
			}
		}
	}
	return nil, fmt.Errorf("modelcheck: thread %q is not one call", entry)
}

// where spells a position for a report: " at file:line:column" when the
// module loader stamped the token with its file (`package#file`), " at
// line:column" otherwise, and nothing for a token with no position.
func where(pos token.Token) string {
	if pos.Line <= 0 {
		return ""
	}
	file := ""
	if _, stamped := pos.Origin(); stamped != "" {
		file = filepath.Base(stamped) + ":"
	}
	return fmt.Sprintf(" at %s%d:%d", file, pos.Line, pos.Column)
}
