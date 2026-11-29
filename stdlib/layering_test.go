package stdlib

import (
	"regexp"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// The standard library's dependency layers, machine-checked
// (docs/spec/75-standard-library.md sections 3, 6 and 18).
//
// packagePlacements below is the one table to review: every embedded library
// package, the section 6 layer it belongs to, and its section 3 environment.
// The tests parse each package's import clauses with the Oak parser and
// hold the table to the sources:
//
//   - every package is placed, and every placed name is a package;
//   - every import resolves to a placed package;
//   - no import points upward (a package imports only its own layer or a
//     lower one), and the import graph has no cycle;
//   - a freestanding package reaches no capability or target package
//     (section 18, first law), and declares no extern binding or host
//     effect itself;
//   - the foundation leaves and the contract leaves import nothing.
//
// A dependency that is real and not yet removed is recorded in
// knownExceptions with its reason; an exception that no longer occurs fails
// the test, so the list cannot go stale.

type layer int

const (
	// layerCore is the core prelude, std.oak: every library package builds
	// on it unqualified and it imports nothing. It is not a package.
	layerCore layer = iota
	layerFoundation
	layerStorage
	layerText
	layerParallel
	layerService
	layerRealization
	layerVerification
)

var layerNames = map[layer]string{
	layerCore:         "Core",
	layerFoundation:   "Pure foundation",
	layerStorage:      "Storage and algorithms",
	layerText:         "Text and data",
	layerParallel:     "Parallel and machine-portable",
	layerService:      "Service contracts",
	layerRealization:  "Realizations",
	layerVerification: "Verification",
}

type environment int

const (
	// freestanding: no operating system, allocator, scheduler, thread
	// runtime, or global mutable state (section 3).
	freestanding environment = iota
	// capability: effects only through values or ports that grant the
	// authority; here, the simulated realizations and the testing module.
	capability
	// target: a named ABI, architecture, or host realization; here, every
	// package that binds an extern symbol.
	target
)

var environmentNames = map[environment]string{freestanding: "freestanding", capability: "capability", target: "target"}

type placement struct {
	layer       layer
	environment environment
}

// flatPrelude and testingModule are the two bootstrap imports a library
// package can name without quotes (docs/spec/83-modules.md section 9). They
// are placed like packages so an edge to one is checked like any other: the
// flat prelude carries every flattened package up to the text layer, and the
// testing module is the verification layer's root.
const (
	flatPrelude   = "std"
	testingModule = "testing"
)

var packagePlacements = map[string]placement{
	// Pure foundation: leaves over the core prelude.
	"bytes":   {layerFoundation, freestanding},
	"endian":  {layerFoundation, freestanding},
	"utf8":    {layerFoundation, freestanding},
	"bits":    {layerFoundation, freestanding},
	"cmp":     {layerFoundation, freestanding},
	"slices":  {layerFoundation, freestanding},
	"strconv": {layerFoundation, freestanding},
	// atomic is the qualified namespace of the atomic builtins and the
	// fetch-max/fetch-min compositions over them (docs/spec/89-atomic.md
	// section 1): no import, no extern binding, no declared effect.
	"atomic": {layerFoundation, freestanding},
	"math":   {layerFoundation, freestanding},
	"mx":     {layerFoundation, freestanding},

	// Storage and algorithms: bounded structures over caller storage,
	// sorting, deterministic hashes and generators, and the pure
	// cryptographic primitives built on them.
	"bitset":          {layerStorage, freestanding},
	"bitset_algebra":  {layerStorage, freestanding},
	"filters":         {layerStorage, freestanding},
	"hash_table":      {layerStorage, freestanding},
	"buffer":          {layerStorage, freestanding},
	"array_list":      {layerStorage, freestanding},
	"slab":            {layerStorage, freestanding},
	"arena":           {layerStorage, freestanding},
	"causal_frontier": {layerStorage, freestanding},
	"sort":            {layerStorage, freestanding},
	"hash":            {layerStorage, freestanding},
	"random":          {layerStorage, freestanding},
	"crypto/subtle":   {layerStorage, freestanding},
	"crypto/hmac":     {layerStorage, freestanding},
	"crypto/hkdf":     {layerStorage, freestanding},
	"crypto/drbg":     {layerStorage, freestanding},
	// intrusive structures, approximate-membership filters, and replicated
	// data types over causal_frontier's version vectors.
	"intrusive":             {layerStorage, freestanding},
	"probabilistic/filters": {layerStorage, freestanding},

	// Text and data: encoded text, Unicode, codecs and data formats, pure
	// time values.
	"unicode":   {layerText, freestanding},
	"strings":   {layerText, freestanding},
	"grapheme":  {layerText, freestanding},
	"normalize": {layerText, freestanding},
	"literals":  {layerText, freestanding},
	"wide":      {layerText, freestanding},
	"float":     {layerText, freestanding},
	"encoding":  {layerText, freestanding},
	"varint":    {layerText, freestanding},
	// crdt has a canonical binary encoding over varint, so it sits with the
	// data formats, above the storage layer its merges would otherwise suit.
	"crdt":     {layerText, freestanding},
	"protobuf": {layerText, freestanding},
	"json":     {layerText, freestanding},
	"url":      {layerText, freestanding},
	"path":     {layerText, freestanding},
	"glob":     {layerText, freestanding},
	"uuid":     {layerText, freestanding},
	// uuidsecure draws from crypto/drbg, uuidsimd formats in vectors, and
	// uuidshared keeps a generator in one atomic word; all build on uuid.
	"uuidsecure": {layerText, freestanding},
	"uuidsimd":   {layerText, freestanding},
	"uuidshared": {layerText, freestanding},
	"time":       {layerText, freestanding},

	// Parallel and machine-portable.
	"reduce": {layerParallel, freestanding},
	// strided is the view arithmetic under shape and tensor; canon and
	// kernels build on reduce.
	"strided": {layerParallel, freestanding},
	"canon":   {layerParallel, freestanding},
	"kernels": {layerParallel, freestanding},
	"tensor":  {layerParallel, freestanding},
	"shape":   {layerParallel, freestanding},
	"rings":   {layerParallel, freestanding},

	// Service contracts: the pure halves of services. `io` and `objstore`
	// are contracts too, but they are port paths without a package
	// (portPaths below).
	"process": {layerService, freestanding},
	"bufio":   {layerService, freestanding},
	"stream":  {layerService, freestanding},
	// sync is the pure step machine of the blocking primitives, over the
	// atomic builtins; syncnative and syncsim park and wake for it.
	"sync":       {layerService, freestanding},
	"net/status": {layerService, freestanding},
	"net/tls":    {layerService, freestanding},

	// Realizations: host and target implementations. Each binds extern
	// symbols, so each is a target package.
	"host":          {layerRealization, target},
	"objc":          {layerRealization, target},
	"timenative":    {layerRealization, target},
	"timehost":      {layerRealization, target},
	"ionative":      {layerRealization, target},
	"processnative": {layerRealization, target},
	"streamnative":  {layerRealization, target},
	"syncnative":    {layerRealization, target},
	"net/mail":      {layerRealization, target},
	"entropynative": {layerRealization, target},
	"pagesnative":   {layerRealization, target},
	// regex binds the host's regular-expression engine (oak_regex_*) and
	// declares Memory.Allocate: a target realization, not a pure text
	// package, although nothing in the library imports it.
	"regex": {layerRealization, target},
	// net is the shared address, endpoint and resolver surface of the
	// transports; its resolver binds host symbols.
	"net":        {layerRealization, target},
	"net/stream": {layerRealization, target},
	"net/tcp":    {layerRealization, target},
	"net/udp":    {layerRealization, target},
	"net/quic":   {layerRealization, target},
	"net/http":   {layerRealization, target},
	"net/grpc":   {layerRealization, target},

	// Verification: the testing module, the simulated realizations it
	// drives, and the network test servers.
	"timesim":              {layerVerification, capability},
	"iosim":                {layerVerification, capability},
	"objsim":               {layerVerification, capability},
	"processsim":           {layerVerification, capability},
	"streamsim":            {layerVerification, capability},
	"syncsim":              {layerVerification, capability},
	"testing/property":     {layerVerification, capability},
	"testing/iotest":       {layerVerification, freestanding},
	"testing/differential": {layerVerification, capability},
	"testing/simulation":   {layerVerification, capability},
	"testing/emulation":    {layerVerification, capability},
	"testing/hypothesis":   {layerVerification, capability},
	"testing/fuzz":         {layerVerification, capability},
	"testing/stress":       {layerVerification, capability},
	"testing/laws":         {layerVerification, capability},
	"testing/consistency":  {layerVerification, capability},
	"entropysim":           {layerVerification, capability},
	"net/internal/nettest": {layerVerification, target},
	"net/http/httptest":    {layerVerification, target},
	"net/grpc/grpctest":    {layerVerification, target},
}

// bootstrapPlacements places the two unquoted bootstrap imports.
var bootstrapPlacements = map[string]placement{
	flatPrelude:   {layerText, freestanding},
	testingModule: {layerVerification, capability},
}

// foundationLeaves import nothing: they build on the core prelude alone, the
// way Go's unicode/utf8 and internal/byteorder have no dependencies.
var foundationLeaves = []string{"bytes", "endian", "utf8", "bits", "cmp", "slices", "strconv", "atomic"}

// contractLeaves are service contracts that import nothing: the pure half of
// a service, which its realizations import from above. `stream` is the
// byte-stream contract (docs/spec/122-stream.md section 1); streamnative and
// streamsim realize it.
var contractLeaves = map[string][]string{
	"stream": {"streamnative", "streamsim"},
	"sync":   {"syncnative", "syncsim"},
}

// portPaths are import paths a program names for a service whose
// realization the build selects with a `replace` directive
// (docs/spec/120-io.md section 1, docs/spec/121-object-store.md). No
// package exists at the port path itself: compiler/modules.go loads the
// selected realization under it. They are listed so the absence is a
// recorded fact, not an accident, and so a realization cannot disappear.
var portPaths = map[string][]string{
	"io":       {"iosim", "ionative"},
	"objstore": {"objsim"},
}

type edge struct{ from, to string }

// knownExceptions are dependencies the layering rules reject and the library
// still has. Each names the rule it is excused from and why. An entry that
// stops occurring fails TestLayeringExceptionsAreCurrent.
var knownExceptions = map[edge]string{
	// docs/spec/83-modules.md section 9: a library package builds on the
	// core prelude "and nothing else". net/status names the whole flat
	// prelude instead, which pulls every flattened package into a program
	// that imports any net package. Not an upward edge (the flat prelude
	// stops at the text layer); recorded because it is the only library
	// package that does this.
	{from: "net/status", to: flatPrelude}: "library package imports the flat prelude rather than the packages it uses",
}

// sharedFragments are source files compiled into more than one package. The
// utf8 leaf's Table 3-7 kernel is the only one: strings.utf8_decode needs it
// inlined into its loads, and the forced inliner expands private helpers of
// the calling package only (docs/spec/72-utf8.md section 5).
var sharedFragments = map[string]struct {
	text     *string
	owner    string
	includes []string
}{
	"utf8_table.oak": {text: &utf8TableSource, owner: "utf8", includes: []string{"strings"}},
}

func placementOf(name string) (placement, bool) {
	if p, ok := packagePlacements[name]; ok {
		return p, true
	}
	p, ok := bootstrapPlacements[name]
	return p, ok
}

// packageImports parses a library package and returns the paths it imports,
// sorted and without duplicates.
func packageImports(t *testing.T, name, text string) []string {
	t.Helper()
	p := parser.New(layout.New(scanner.New(text)))
	program := p.ParseProgram()
	if errs := p.Errors(); len(errs) != 0 {
		t.Fatalf("package %s does not parse: %v", name, errs)
	}
	seen := map[string]bool{}
	for _, statement := range program.Statements {
		imp, ok := statement.(*ast.ImportStatement)
		if !ok || imp.Path == nil {
			continue
		}
		seen[imp.Path.Value] = true
	}
	imports := make([]string, 0, len(seen))
	for path := range seen {
		imports = append(imports, path)
	}
	sort.Strings(imports)
	return imports
}

func importGraph(t *testing.T) map[string][]string {
	t.Helper()
	graph := map[string][]string{}
	for name, text := range Packages {
		graph[name] = packageImports(t, name, text)
	}
	return graph
}

func sortedKeys[V any](m map[string]V) []string {
	keys := make([]string, 0, len(m))
	for key := range m {
		keys = append(keys, key)
	}
	sort.Strings(keys)
	return keys
}

// Every embedded package is placed exactly once, and the table names nothing
// that is not a package.
func TestLayeringTableCoversEveryPackage(t *testing.T) {
	for _, name := range sortedKeys(Packages) {
		if _, ok := packagePlacements[name]; !ok {
			t.Errorf("package %q has no layer: add it to packagePlacements (docs/spec/75-standard-library.md section 6)", name)
		}
	}
	for _, name := range sortedKeys(packagePlacements) {
		if _, ok := Packages[name]; !ok {
			t.Errorf("packagePlacements names %q, which is not an embedded package", name)
		}
		if _, clash := bootstrapPlacements[name]; clash {
			t.Errorf("%q is both a package and a bootstrap import", name)
		}
	}
}

// Dependencies point downward: a package imports only its own layer or a
// lower one, and every import resolves to something placed.
func TestLayeringDependenciesPointDownward(t *testing.T) {
	graph := importGraph(t)
	for _, from := range sortedKeys(graph) {
		source, ok := packagePlacements[from]
		if !ok {
			continue // reported by TestLayeringTableCoversEveryPackage
		}
		for _, to := range graph[from] {
			if _, excused := knownExceptions[edge{from, to}]; excused {
				continue
			}
			if realizations, isPort := portPaths[to]; isPort {
				t.Errorf("%s imports the port path %q, which has no package: a library package names a realization (%s)", from, to, strings.Join(realizations, ", "))
				continue
			}
			dependency, placed := placementOf(to)
			if !placed {
				t.Errorf("%s imports %q, which is not a standard library package", from, to)
				continue
			}
			if _, bootstrap := bootstrapPlacements[to]; bootstrap && to == flatPrelude {
				t.Errorf("%s imports the flat prelude: a library package builds on the core prelude and the packages it names (docs/spec/83-modules.md section 9)", from)
				continue
			}
			if dependency.layer > source.layer {
				t.Errorf("upward dependency: %s (%s) imports %s (%s)", from, layerNames[source.layer], to, layerNames[dependency.layer])
			}
		}
	}
}

// The import graph has no cycle, so same-layer imports are an order and not
// a knot. Edges through the two bootstrap imports end there: neither imports
// a package.
func TestLayeringHasNoCycle(t *testing.T) {
	graph := importGraph(t)
	const (
		unvisited = iota
		active
		done
	)
	state := map[string]int{}
	var path []string
	var visit func(name string)
	visit = func(name string) {
		switch state[name] {
		case done:
			return
		case active:
			start := 0
			for i, entry := range path {
				if entry == name {
					start = i
				}
			}
			t.Errorf("import cycle: %s -> %s", strings.Join(path[start:], " -> "), name)
			return
		}
		state[name] = active
		path = append(path, name)
		for _, dependency := range graph[name] {
			visit(dependency)
		}
		path = path[:len(path)-1]
		state[name] = done
	}
	for _, name := range sortedKeys(graph) {
		visit(name)
	}
}

// docs/spec/75-standard-library.md section 18: a freestanding package has no
// transitive dependency on a capability or target realization package.
func TestLayeringFreestandingReachesOnlyFreestanding(t *testing.T) {
	graph := importGraph(t)
	for _, root := range sortedKeys(packagePlacements) {
		if packagePlacements[root].environment != freestanding {
			continue
		}
		seen := map[string]bool{root: true}
		queue := []string{root}
		parent := map[string]string{}
		for len(queue) > 0 {
			name := queue[0]
			queue = queue[1:]
			for _, dependency := range graph[name] {
				if seen[dependency] {
					continue
				}
				seen[dependency] = true
				parent[dependency] = name
				queue = append(queue, dependency)
				placed, ok := placementOf(dependency)
				if !ok || placed.environment == freestanding {
					continue
				}
				chain := []string{dependency}
				for at := name; ; at = parent[at] {
					chain = append([]string{at}, chain...)
					if at == root {
						break
					}
				}
				t.Errorf("freestanding package %s reaches %s package %s: %s", root, environmentNames[placed.environment], dependency, strings.Join(chain, " -> "))
			}
		}
	}
}

var (
	lineComment   = regexp.MustCompile(`(?m)//.*$`)
	externBinding = regexp.MustCompile(`\bc\.extern\(`)
	hostEffect    = regexp.MustCompile(`effects\s*\{[^}]*\b(Os|Host)\.|effects\s*\{[^}]*\bMemory\.Allocate\b`)
)

// The environment column is held to the sources: a package that binds an
// extern symbol is a target package, and a freestanding package neither binds
// one nor declares an operating-system, host, or allocation effect.
func TestLayeringEnvironmentsMatchSources(t *testing.T) {
	for _, name := range sortedKeys(packagePlacements) {
		text, ok := Packages[name]
		if !ok {
			continue
		}
		code := lineComment.ReplaceAllString(text, "")
		placed := packagePlacements[name]
		binds := externBinding.MatchString(code)
		if binds && placed.environment != target {
			t.Errorf("%s binds an extern symbol but is placed as %s: it is a target package", name, environmentNames[placed.environment])
		}
		if !binds && placed.environment == target {
			t.Errorf("%s is placed as a target package but binds no extern symbol", name)
		}
		if placed.environment == freestanding && hostEffect.MatchString(code) {
			t.Errorf("freestanding package %s declares an operating-system, host, or allocation effect", name)
		}
	}
}

// The foundation leaves import nothing at all.
func TestLayeringFoundationLeavesImportNothing(t *testing.T) {
	graph := importGraph(t)
	for _, name := range foundationLeaves {
		if placed, ok := packagePlacements[name]; !ok || placed.layer != layerFoundation || placed.environment != freestanding {
			t.Errorf("%s is listed as a foundation leaf but is not placed as a freestanding foundation package", name)
		}
		if imports := graph[name]; len(imports) != 0 {
			t.Errorf("%s must be a leaf over the core prelude but imports %s", name, strings.Join(imports, ", "))
		}
	}
	for _, name := range sortedKeys(contractLeaves) {
		if placed, ok := packagePlacements[name]; !ok || placed.layer != layerService || placed.environment != freestanding {
			t.Errorf("%s is listed as a contract leaf but is not placed as a freestanding service contract", name)
		}
		if imports := graph[name]; len(imports) != 0 {
			t.Errorf("%s must be a leaf over the core prelude but imports %s", name, strings.Join(imports, ", "))
		}
		for _, realization := range contractLeaves[name] {
			imported := false
			for _, to := range graph[realization] {
				imported = imported || to == name
			}
			if !imported {
				t.Errorf("%s is recorded as a realization of %s but does not import it", realization, name)
			}
		}
	}
	// The core prelude under them imports nothing either.
	if imports := packageImports(t, "std", Prelude); len(imports) != 0 {
		t.Errorf("the core prelude imports %s", strings.Join(imports, ", "))
	}
}

// Every recorded exception still occurs, and a port path stays a path with
// no package and at least one realization.
func TestLayeringExceptionsAreCurrent(t *testing.T) {
	graph := importGraph(t)
	for exception, reason := range knownExceptions {
		found := false
		for _, to := range graph[exception.from] {
			found = found || to == exception.to
		}
		if !found {
			t.Errorf("stale exception: %s no longer imports %s (%s); remove it from knownExceptions", exception.from, exception.to, reason)
		}
	}
	for _, port := range sortedKeys(portPaths) {
		if _, exists := Packages[port]; exists {
			t.Errorf("port path %q is now a package: place it in packagePlacements and drop it from portPaths", port)
		}
		for _, realization := range portPaths[port] {
			if _, exists := Packages[realization]; !exists {
				t.Errorf("port %q names the realization %q, which is not a package", port, realization)
			}
		}
	}
}

// A shared fragment is compiled into its owner and into exactly the packages
// recorded for it, each of which imports the owner, so the textual
// dependency is also a declared one.
func TestLayeringSharedFragmentsAreDeclared(t *testing.T) {
	graph := importGraph(t)
	for _, file := range sortedKeys(sharedFragments) {
		fragment := sharedFragments[file]
		// The fragment's code, without its leading comment: flattening may
		// rewrite a package name inside prose, never a declaration.
		code := *fragment.text
		for strings.HasPrefix(code, "//") || strings.HasPrefix(code, "\n") {
			_, code, _ = strings.Cut(code, "\n")
		}
		marker := strings.TrimSpace(code)
		if marker == "" {
			t.Fatalf("shared fragment %s is empty", file)
		}
		allowed := map[string]bool{fragment.owner: true}
		for _, name := range fragment.includes {
			allowed[name] = true
			imported := false
			for _, to := range graph[name] {
				imported = imported || to == fragment.owner
			}
			if !imported {
				t.Errorf("%s compiles in %s but does not import its owner %s", name, file, fragment.owner)
			}
		}
		for _, name := range sortedKeys(Packages) {
			if has := strings.Contains(Packages[name], marker); has != allowed[name] {
				t.Errorf("shared fragment %s: package %s contains it = %v, recorded = %v", file, name, has, allowed[name])
			}
		}
		if count := strings.Count(FlatSource(), marker); count != 1 {
			t.Errorf("the flat prelude contains shared fragment %s %d times, want exactly once", file, count)
		}
	}
}

// The flat spelling of the utf8 leaf renames every top-level declaration of
// its scalar file and nothing else, so no short leaf name (count, step)
// enters a single-namespace program.
func TestUtf8FlatSpellingRenamesEveryScalarDeclaration(t *testing.T) {
	flat, ok := FlatText("utf8")
	if !ok {
		t.Fatal("no flat text for utf8")
	}
	p := parser.New(layout.New(scanner.New(flat)))
	program := p.ParseProgram()
	if errs := p.Errors(); len(errs) != 0 {
		t.Fatalf("flat utf8 does not parse: %v", errs)
	}
	for _, statement := range program.Statements {
		name := ""
		switch s := statement.(type) {
		case *ast.FunctionStatement:
			if s.Name != nil {
				name = s.Name.Value
			}
		case *ast.ADTType:
			if s.Name != nil {
				name = s.Name.Value
			}
		default:
			continue
		}
		if !strings.HasPrefix(name, "utf8_") && !strings.HasPrefix(name, "Utf8") {
			t.Errorf("flat utf8 declares %q without a utf8 prefix", name)
		}
	}
	for _, short := range []string{"valid", "locate"} {
		if regexp.MustCompile(`(?m)^(pub )?` + short + `: \(`).MatchString(flat) {
			t.Errorf("flat utf8 carries the vector validator's %q", short)
		}
	}
}
