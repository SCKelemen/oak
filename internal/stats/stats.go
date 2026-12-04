// Package stats counts the work the compiler does, in units that depend on
// the program compiled and not on the machine or its load: tokens read,
// types walked, packages parsed, bytes of C written.
//
// A cost that enters the compiler with a change shows in such a count
// whatever the machine is doing, which wall time and even the count of
// instructions do not allow. The counts have three readers:
//
//   - a command, which prints them on one line when OAK_STATS asks
//     (docs/spec/115-tooling.md section 3.3);
//   - a test that holds one walk to the size of its input (the scaling
//     tests of the checker and of the inliner);
//   - the gate of compiler/counters_test.go, which holds how each count
//     grows with a program and what it is for three fixed inputs.
//
// A counter is one word for the process. Counting is an addition, done
// whether or not anybody reads the count, and where a pass counts per token
// or per node it adds to a field of its own and reports once at its end
// (parser.Parser). Nothing is allocated and no token, node or type carries
// a count. The process's counters do not grow: a language server that
// compiles all day has the same few words.
//
// The package imports the standard library alone, so every package of the
// compiler can count.
package stats

import (
	"os"
	"runtime"
	"strconv"
	"strings"
	"sync/atomic"
)

// Env names the environment variable that makes a command print its
// counters when it ends: anything but the empty string or 0.
const Env = "OAK_STATS"

// Requested reports whether the environment asks for the line.
func Requested() bool {
	value := os.Getenv(Env)
	return value != "" && value != "0"
}

// A Counter is one count of work. The zero value counts from zero.
type Counter struct {
	n atomic.Uint64
}

// Add counts delta more.
func (c *Counter) Add(delta uint64) {
	c.n.Add(delta)
}

// Load returns the count so far in this process.
func (c *Counter) Load() uint64 {
	return c.n.Load()
}

// The counters, in the order the line prints them. Each is counted in one
// place, named here.
var (
	// Files is the source texts parsed: a file of the program, a library
	// package, the core prelude (parser.Parser.ParseProgram).
	Files Counter
	// Tokens is the tokens the parser read from them; comments and white
	// space are not tokens.
	Tokens Counter
	// Nodes is the syntax nodes the parser built: the statements of each
	// program and block, and the expressions.
	Nodes Counter
	// LibraryPackages is the standard library packages loaded because a
	// program imports them, directly or through another package
	// (compiler: moduleLoader).
	LibraryPackages Counter
	// ExportParses is the library packages parsed to say which of them
	// exports a name, for the advice to add an import (compiler:
	// stdlibExportTable). A program that is given no such advice parses
	// none.
	ExportParses Counter
	// TypeChecks is the programs type checked (typechecker.CheckProgram):
	// a build that inlines calls checks the source as written and then the
	// program it inlined into.
	TypeChecks Counter
	// GeneralizationWalks is the types generalization walked for their
	// free variables (typechecker: freeTypeVarBinders).
	GeneralizationWalks Counter
	// CaptureBindings is the names capture analysis entered into a set of
	// bound names (typechecker: boundNames).
	CaptureBindings Counter
	// LiteralOnlyVisits is the nodes visited to answer whether an operand
	// is built from literals alone, for the checker, the C backend and
	// the static assertions (typechecker.LiteralOnly).
	LiteralOnlyVisits Counter
	// InlineCallSiteScans, InlineCandidateChecks and InlineCallerScopes
	// are the inliner's: call sites looked at, callees considered, and
	// scopes of callers built (compiler/inline.go).
	InlineCallSiteScans   Counter
	InlineCandidateChecks Counter
	InlineCallerScopes    Counter
	// CFunctions is the functions the C backend emitted with a body, and
	// CBytes the bytes of C it produced (codegen.CodeGenerator.Generate).
	CFunctions Counter
	CBytes     Counter
	// ReturnCopies is the syntax nodes the lowering of early returns
	// copied: the rest of a block for each path after the first that goes
	// on to it, and the deferred statements a return runs
	// (parser: returnLowering.copyStatements).
	ReturnCopies Counter
	// ConditionDerivations is the conditions whose facts were derived: a
	// comparison, a Bool binding, a conjunction and each of its operands
	// (typechecker: factsFromConditionAs).
	ConditionDerivations Counter
	// CallChecks is the calls type checked, a call that is checked twice
	// counted twice (typechecker: checkInvocationExpression).
	CallChecks Counter
	// ScopeSteps is the scopes passed on the way to a name's binding by
	// the lookups that passed more than 8 of them
	// (typechecker: TypeEnvironment.Get; discipline: nameScope.lookup;
	// compiler: effectBinding.lookup).
	ScopeSteps Counter
)

// counters gives each counter the name the line prints it under.
var counters = [...]struct {
	name    string
	counter *Counter
}{
	{"files", &Files},
	{"tokens", &Tokens},
	{"nodes", &Nodes},
	{"library-packages", &LibraryPackages},
	{"export-parses", &ExportParses},
	{"type-checks", &TypeChecks},
	{"generalization-walks", &GeneralizationWalks},
	{"capture-bindings", &CaptureBindings},
	{"literal-only-visits", &LiteralOnlyVisits},
	{"inline-call-site-scans", &InlineCallSiteScans},
	{"inline-candidate-checks", &InlineCandidateChecks},
	{"inline-caller-scopes", &InlineCallerScopes},
	{"c-functions", &CFunctions},
	{"c-bytes", &CBytes},
	{"return-copies", &ReturnCopies},
	{"condition-derivations", &ConditionDerivations},
	{"call-checks", &CallChecks},
	{"scope-steps", &ScopeSteps},
}

// The two counts the Go runtime keeps for the process: the bytes and the
// objects it has allocated. They are not exact from run to run as the
// counters are (a map grows when its hash seed says so), and are close.
const (
	AllocBytes = "alloc-bytes"
	Mallocs    = "mallocs"
)

// Count is one counter's name and value.
type Count struct {
	Name  string
	Value uint64
}

// Counts is every count at one moment, in the order the line prints them.
type Counts []Count

// Snapshot returns the counters as they stand, followed by the runtime's
// two.
func Snapshot() Counts {
	counts := make(Counts, 0, len(counters)+2)
	for _, c := range counters {
		counts = append(counts, Count{c.name, c.counter.Load()})
	}
	var memory runtime.MemStats
	runtime.ReadMemStats(&memory)
	return append(counts, Count{AllocBytes, memory.TotalAlloc}, Count{Mallocs, memory.Mallocs})
}

// Since returns what was counted after an earlier snapshot of this process.
func (c Counts) Since(before Counts) Counts {
	since := make(Counts, len(c))
	for i, count := range c {
		since[i] = Count{count.Name, count.Value - before[i].Value}
	}
	return since
}

// Value returns the count of that name, and whether there is one.
func (c Counts) Value(name string) (uint64, bool) {
	for _, count := range c {
		if count.Name == name {
			return count.Value, true
		}
	}
	return 0, false
}

// String is the counts as a command prints them: name=value, separated by
// single spaces.
func (c Counts) String() string {
	var b strings.Builder
	for i, count := range c {
		if i != 0 {
			b.WriteByte(' ')
		}
		b.WriteString(count.Name)
		b.WriteByte('=')
		b.WriteString(strconv.FormatUint(count.Value, 10))
	}
	return b.String()
}

// LinePrefix begins the line a command prints.
const LinePrefix = "oak stats: "

// Line is the line a command prints when the environment asks: every count
// of the process so far.
func Line() string {
	return LinePrefix + Snapshot().String()
}

// ParseLine reads the counts back from a line Line wrote. It reports false
// for any other text.
func ParseLine(line string) (Counts, bool) {
	rest, ok := strings.CutPrefix(strings.TrimSpace(line), LinePrefix)
	if !ok {
		return nil, false
	}
	var counts Counts
	for _, field := range strings.Fields(rest) {
		name, text, found := strings.Cut(field, "=")
		value, err := strconv.ParseUint(text, 10, 64)
		if !found || name == "" || err != nil {
			return nil, false
		}
		counts = append(counts, Count{name, value})
	}
	return counts, len(counts) != 0
}
