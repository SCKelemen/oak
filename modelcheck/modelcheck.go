// Package modelcheck explores the interleavings of Oak thread bodies and
// checks every execution against Oak's memory model
// (docs/spec/66-memory-model.md): its data-race predicate, the threads'
// own assertions, and a final check. It is the systematic concurrency
// checker of docs/notes/sanitizers-2026-11.md, the counterpart of Rust's
// loom, built on the checked interpreter.
//
// Each thread body runs on its own goroutine, and the explorer lets exactly
// one of them run at a time. The scheduling points are the atomic
// operations (evaluator.MemoryObserver): between two of them a thread runs
// alone. Plain element reads and writes are recorded too, so every
// execution becomes a semir.MemoryExecution whose happens-before decides
// the data races. For a data-race-free program, switching only at
// synchronization operations reaches every outcome of interleaving
// execution; a racy access is found through happens-before whichever way
// its neighbors interleave.
//
// The exploration is a depth-first search over the scheduling choices with
// a preemption bound (switching away from a thread that could continue
// counts against it), each schedule re-run from a fresh program state. A
// thread that re-reads a cell nothing has written since it last read it
// is spinning: it runs only when no other thread can, which keeps
// spin-waits finite and fair, and every thread spinning at once is a
// livelock. Version 1 explores sequentially consistent interleavings:
// outcomes only weak memory allows (relaxed store buffering) need the
// reads-from exploration of a later version.
package modelcheck

import (
	"errors"
	"fmt"
	"path/filepath"
	"sort"
	"strings"
	"sync"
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
	// PreemptionBound is the number of times a schedule may switch away
	// from a thread that could continue: zero means the default, 2, and a
	// negative bound allows no preemption at all.
	PreemptionBound int
	// MaxExecutions bounds the schedules explored (default 100000).
	MaxExecutions int
	// MaxSteps bounds the atomic operations of one execution (default
	// 100000).
	MaxSteps int
	// StepTimeout bounds how long a thread may run between two atomic
	// operations: an infinite loop on plain memory never reaches one
	// (default 10 seconds).
	StepTimeout time.Duration
}

// Step is one scheduling decision of an execution: the thread that ran and
// the atomic operation it was about to perform.
type Step struct {
	Thread    int
	Operation string
	Position  token.Token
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
	// Executions is the number of schedules run.
	Executions int
	// Complete reports that every schedule within the preemption bound
	// was explored without a failure.
	Complete bool
	// Failure is the first failing execution, or nil.
	Failure *Failure
}

const (
	defaultPreemptionBound = 2
	defaultMaxExecutions   = 100000
	defaultMaxSteps        = 100000
	defaultStepTimeout     = 10 * time.Second
	// spinReads is how many repeated reads in a row make a thread spin.
	spinReads = 2
	// livelockSteps is how many consecutive scheduling steps may pass with
	// every runnable thread spinning before the execution is a livelock.
	livelockSteps = 64
)

// Explore runs the threads of model under every schedule within the
// preemption bound and reports the first execution that races, fails an
// assertion, fails the final check or livelocks.
func Explore(model *compiler.SemanticModel, opts Options) (Report, error) {
	if len(opts.Threads) == 0 {
		return Report{}, errors.New("modelcheck: no threads to run")
	}
	switch {
	case opts.PreemptionBound == 0:
		opts.PreemptionBound = defaultPreemptionBound
	case opts.PreemptionBound < 0:
		opts.PreemptionBound = 0
	}
	if opts.MaxExecutions == 0 {
		opts.MaxExecutions = defaultMaxExecutions
	}
	if opts.MaxSteps == 0 {
		opts.MaxSteps = defaultMaxSteps
	}
	if opts.StepTimeout == 0 {
		opts.StepTimeout = defaultStepTimeout
	}
	var report Report
	var prefix []int
	for report.Executions < opts.MaxExecutions {
		run, err := execute(model, opts, prefix)
		if err != nil {
			return report, err
		}
		report.Executions++
		if run.failure != nil {
			report.Failure = run.failure
			return report, nil
		}
		next, more := backtrack(run.choices, opts.PreemptionBound)
		if !more {
			report.Complete = true
			return report, nil
		}
		prefix = next
	}
	return report, nil
}

// choice is one scheduling point of an execution.
type choice struct {
	enabled []int // the threads that could run, in index order
	current int   // the thread that ran last, -1 before the first
	chosen  int
	// preemptions counts the preemptions of the schedule up to and
	// including this choice.
	preemptions int
}

// order is the sequence in which the search tries a choice's alternatives:
// first the thread that ran last (no preemption), then the others in index
// order.
func (c choice) order() []int {
	var out []int
	for _, t := range c.enabled {
		if t == c.current {
			out = append(out, t)
		}
	}
	for _, t := range c.enabled {
		if t != c.current {
			out = append(out, t)
		}
	}
	return out
}

func (c choice) preempts(t int) bool {
	if t == c.current {
		return false
	}
	for _, e := range c.enabled {
		if e == c.current {
			return true
		}
	}
	return false
}

// backtrack returns the schedule prefix of the next execution: the deepest
// choice with an untried alternative within the preemption bound, taken.
func backtrack(choices []choice, bound int) ([]int, bool) {
	for i := len(choices) - 1; i >= 0; i-- {
		c := choices[i]
		before := 0
		if i > 0 {
			before = choices[i-1].preemptions
		}
		order := c.order()
		tried := false
		for _, t := range order {
			if t == c.chosen {
				tried = true
				continue
			}
			if !tried {
				continue
			}
			cost := before
			if c.preempts(t) {
				cost++
			}
			if cost > bound {
				continue
			}
			prefix := make([]int, i+1)
			for j := 0; j < i; j++ {
				prefix[j] = choices[j].chosen
			}
			prefix[i] = t
			return prefix, true
		}
	}
	return nil, false
}

// threadEvent is what a thread tells the scheduler: it waits to perform an
// atomic operation, or it has finished.
type threadEvent struct {
	thread    int
	finished  bool
	operation string
	pos       token.Token
}

type thread struct {
	index    int
	name     string
	call     ast.Expression
	resume   chan bool // true: proceed; false: abort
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
}

type readMark struct {
	value  int64
	writes int // the cell's write count when it was read
}

type cellState struct {
	location      semir.MemoryLocationID
	lastWrite     int // the record of the last atomic write, -1 for none
	modifications uint32
	writes        int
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

// eventInfo is a recorded event's provenance, for reports.
type eventInfo struct {
	operation string
	pos       token.Token
}

type execution struct {
	opts     Options
	threads  []*thread
	events   chan threadEvent
	exits    sync.WaitGroup
	choices  []choice
	prefix   []int
	steps    []Step
	failure  *Failure
	aborting bool
	// The memory-model record.
	records      []semir.MemoryEvent
	infos        []eventInfo
	cells        map[*object.AtomicCell]*cellState
	plain        map[any]semir.MemoryLocationID
	elementUsers map[semir.MemoryLocationID]map[int]bool
	nextLocation semir.MemoryLocationID
}

// abortSignal unwinds a thread the explorer stops early.
type abortSignal struct{}

// observer is one thread's evaluator.MemoryObserver.
type observer struct {
	x *execution
	t *thread
}

func (o observer) BeforeAtomic(cell *object.AtomicCell, spec semir.AtomicBuiltinSpec, pos token.Token) {
	o.x.events <- threadEvent{thread: o.t.index, operation: spec.Name, pos: pos}
	if proceed := <-o.t.resume; !proceed {
		panic(abortSignal{})
	}
}

func (o observer) AfterAtomic(cell *object.AtomicCell, spec semir.AtomicBuiltinSpec, wrote bool, value int64, pos token.Token) {
	o.x.recordAtomic(o.t, cell, spec, wrote, value, pos)
}

func (o observer) Element(array *object.Array, index int, write bool, pos token.Token) {
	if _, isCell := array.Elements[index].(*object.AtomicCell); isCell {
		return // the path to an atomic cell, not a data access
	}
	o.x.recordPlain(o.t, elementKey{array: array, index: index}, write, pos)
}

func (o observer) Field(record *object.Record, field string, write bool, pos token.Token) {
	if _, isCell := record.Fields[field].(*object.AtomicCell); isCell {
		return
	}
	o.x.recordPlain(o.t, fieldKey{record: record, field: field}, write, pos)
}

// execute runs one schedule: the prefix's choices, then the default policy.
func execute(model *compiler.SemanticModel, opts Options, prefix []int) (*execution, error) {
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
	x := &execution{
		opts:         opts,
		events:       make(chan threadEvent),
		prefix:       prefix,
		cells:        map[*object.AtomicCell]*cellState{},
		plain:        map[any]semir.MemoryLocationID{},
		elementUsers: map[semir.MemoryLocationID]map[int]bool{},
	}
	for i, entry := range opts.Threads {
		call, err := threadCall(entry, env)
		if err != nil {
			return nil, err
		}
		t := &thread{index: i, name: entry, call: call, resume: make(chan bool), reads: map[*object.AtomicCell]readMark{}}
		x.threads = append(x.threads, t)
		x.exits.Add(1)
		go x.runThread(t, env)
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

func (x *execution) runThread(t *thread, env *object.Environment) {
	defer x.exits.Done()
	stop := evaluator.ObserveMemory(observer{x: x, t: t})
	defer stop()
	defer func() {
		if recovered := recover(); recovered != nil {
			if _, aborted := recovered.(abortSignal); !aborted {
				panic(recovered)
			}
		}
	}()
	if proceed := <-t.resume; !proceed {
		return
	}
	t.result = evaluator.Eval(t.call, env)
	x.events <- threadEvent{thread: t.index, finished: true}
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
	for step := 0; ; step++ {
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
		c := choice{enabled: enabled, current: current}
		if len(x.choices) < len(x.prefix) {
			c.chosen = x.prefix[len(x.choices)]
		} else {
			c.chosen = c.order()[0]
		}
		c.preemptions = 0
		if len(x.choices) > 0 {
			c.preemptions = x.choices[len(x.choices)-1].preemptions
		}
		if c.preempts(c.chosen) {
			c.preemptions++
		}
		x.choices = append(x.choices, c)
		t := x.threads[c.chosen]
		operation := "start " + t.name
		pos := token.Token{}
		if t.started {
			operation, pos = t.pending.operation, t.pending.pos
		}
		x.steps = append(x.steps, Step{Thread: t.index, Operation: operation, Position: pos})
		t.started = true
		current = t.index
		t.resume <- true
		select {
		case ev := <-x.events:
			next := x.threads[ev.thread]
			if ev.finished {
				next.finished = true
				if failed, isError := next.result.(*object.Error); isError {
					x.fail("error", fmt.Sprintf("thread %d (%s): %s", next.index, next.name, failed.Message))
					return
				}
			} else {
				next.pending = ev
			}
		case <-time.After(x.opts.StepTimeout):
			x.fail("bound", fmt.Sprintf("thread %d (%s) ran %s without reaching an atomic operation or its end: an infinite loop on plain memory?", t.index, t.name, x.opts.StepTimeout))
			x.aborting = true
			return
		}
	}
}

// stop releases every thread still waiting, one at a time, and waits for
// each to unwind: no Oak code runs once the schedule ends.
func (x *execution) stop() {
	if x.aborting {
		// A thread is stuck in plain code: it cannot be stopped, and the
		// execution's state is abandoned with it.
		return
	}
	for _, t := range x.threads {
		if !t.finished {
			t.resume <- false
		}
	}
	x.exits.Wait()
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
		state = &cellState{location: x.nextLocation, lastWrite: -1}
		x.cells[c] = state
	}
	return state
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
		return
	}
	state := x.cell(c)
	readsFrom := func(event *semir.MemoryEvent) {
		if state.lastWrite >= 0 {
			event.HasReadsFrom = true
			event.ReadsFrom = semir.MemoryEventID(state.lastWrite)
		}
	}
	switch {
	case spec.Kind == semir.AtomicBuiltinLoad || (spec.Kind == semir.AtomicBuiltinCompareExchange && !wrote):
		order := spec.Order
		if spec.Kind == semir.AtomicBuiltinCompareExchange {
			order = spec.FailureOrder
		}
		event := semir.MemoryEvent{Location: state.location, Access: semir.MemoryAccessRead, Atomic: true, Order: order}
		readsFrom(&event)
		x.record(t, event, info)
		x.noteRead(t, c, state, value)
	case spec.Kind == semir.AtomicBuiltinStore:
		event := semir.MemoryEvent{Location: state.location, Access: semir.MemoryAccessWrite, Atomic: true, Order: spec.Order,
			HasModification: true, Modification: state.modifications}
		state.lastWrite = x.record(t, event, info)
		x.noteWrite(t, c, state)
	default: // the read-modify-writes and a successful compare-exchange
		event := semir.MemoryEvent{Location: state.location, Access: semir.MemoryAccessReadWrite, Atomic: true, Order: spec.Order,
			HasModification: true, Modification: state.modifications}
		readsFrom(&event)
		state.lastWrite = x.record(t, event, info)
		x.noteWrite(t, c, state)
	}
}

// noteRead tracks spinning: a read repeats when it returns what the
// thread last read from the cell, with no write to the cell in between,
// and spinReads repeats in a row make the thread spin. A read that learns
// something new ends it.
func (x *execution) noteRead(t *thread, c *object.AtomicCell, state *cellState, value int64) {
	mark, seen := t.reads[c]
	repeated := seen && mark.value == value && mark.writes == state.writes
	t.reads[c] = readMark{value: value, writes: state.writes}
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
func (x *execution) noteWrite(writer *thread, c *object.AtomicCell, state *cellState) {
	state.modifications++
	state.writes++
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

// synchronizes derives the execution's synchronizes-with edges from its
// reads-from (docs/spec/66-memory-model.md section 4, chapter 67): an
// acquire read of a release write or of a member of its release sequence,
// and the fence forms.
func synchronizes(events []semir.MemoryEvent) []semir.MemorySyncEdge {
	releaseLike := func(order semir.MemoryOrder) bool {
		return order == semir.MemoryOrderRelease || order == semir.MemoryOrderAcqRel || order == semir.MemoryOrderSeqCst
	}
	acquireLike := func(order semir.MemoryOrder) bool {
		return order == semir.MemoryOrderAcquire || order == semir.MemoryOrderAcqRel || order == semir.MemoryOrderSeqCst
	}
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
		if events[member].Thread == read.Thread {
			continue // sequenced-before already orders them
		}
		// The release-sequence members m, m's read-from RMW chain back to
		// its head: each release-like one heads a sequence m belongs to.
		var heads []int
		for current := member; ; {
			if releaseLike(events[current].Order) {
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
	if hash := strings.LastIndex(pos.SemanticContext, "#"); hash >= 0 && hash < len(pos.SemanticContext)-1 {
		file = filepath.Base(pos.SemanticContext[hash+1:]) + ":"
	}
	return fmt.Sprintf(" at %s%d:%d", file, pos.Line, pos.Column)
}
