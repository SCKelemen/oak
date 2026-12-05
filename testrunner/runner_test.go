package testrunner

import (
	"bytes"
	"encoding/binary"
	"encoding/json"
	"math"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

func fixture(t *testing.T, files map[string]string) string {
	t.Helper()
	dir := t.TempDir()
	for path, src := range files {
		full := filepath.Join(dir, path)
		if err := os.MkdirAll(filepath.Dir(full), 0755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(full, []byte(src), 0600); err != nil {
			t.Fatal(err)
		}
	}
	return dir
}
func runCLI(t *testing.T, args ...string) (int, []Result, string) {
	t.Helper()
	if _, err := exec.LookPath("cc"); err != nil {
		t.Skip("requires cc")
	}
	var stdout, stderr bytes.Buffer
	// The per-case process timeout defaults to two seconds of wall time —
	// right for a user's terminal, wrong for a machine running several
	// test suites at once, where a healthy case can be starved past it and
	// report "timeout" (a liveness failure) for what is a correctness or
	// pass outcome. Tests that exercise the timeout itself pass their own
	// --timeout; every other run gets a budget that load cannot reach.
	hasTimeout, hasBuildTimeout := false, false
	for _, arg := range args {
		switch arg {
		case "--timeout":
			hasTimeout = true
		case "--build-timeout":
			hasBuildTimeout = true
		}
	}
	if !hasTimeout {
		args = append([]string{"--timeout", "60s"}, args...)
	}
	if !hasBuildTimeout {
		// The C compiler's minute is likewise wall time a loaded machine
		// exceeds (a fixture's build then reports as a failure with no test
		// name); give it a budget load cannot reach.
		args = append([]string{"--build-timeout", "10m"}, args...)
	}
	args = append([]string{"--json"}, args...)
	code := Main(args, &stdout, &stderr)
	var results []Result
	for _, line := range strings.Split(strings.TrimSpace(stdout.String()), "\n") {
		if line == "" {
			continue
		}
		var r Result
		if err := json.Unmarshal([]byte(line), &r); err != nil {
			t.Fatalf("invalid JSON: %v\n%s", err, line)
		}
		results = append(results, r)
	}
	return code, results, stderr.String()
}
func TestDiscoveryAndValidation(t *testing.T) {
	dir := fixture(t, map[string]string{
		"production.oak":           "TestNotRegistered: (): () {}",
		"a_test.oak":               "TestOne: (): () {}\nPropertyTwo: (data: []u8): () {}\nTesthelper: (): () {}",
		"testdata/broken_test.oak": "not valid Oak",
	})
	packages, err := Discover([]string{dir, filepath.Join(dir, "...")})
	if err != nil {
		t.Fatal(err)
	}
	if len(packages) != 1 || len(packages[0].Tests) != 2 {
		t.Fatalf("discovery: %+v", packages)
	}
	// The function of the production file is declared as a test and is not
	// registered, which a run says (NotRun); Testhelper is a word.
	if unregistered := packages[0].NotRun; len(unregistered) != 1 || unregistered[0].Name != "TestNotRegistered" || unregistered[0].File != "production.oak" || unregistered[0].Line != 1 || unregistered[0].Column != 1 {
		t.Fatalf("what is not registered: %+v", unregistered)
	}
	bad := fixture(t, map[string]string{"a_test.oak": "TestWrong: (x: u32): () {}"})
	if _, err := Discover([]string{bad}); err == nil {
		t.Fatal("accepted invalid signature")
	}
}

func TestSelectTestsByFile(t *testing.T) {
	dir := fixture(t, map[string]string{
		"oak.mod": "module example.com/sample\noak 0.1.0\n",
		"lib.oak": "package sample\nready: (): Bool = true",
		"a_test.oak": `package sample
selected_law: theorem (x: u8) { x == x }
PropertySelected: (data: []u8): () { assert(helper()) }`,
		"b_test.oak": `package sample
other_law: theorem (x: u8) { x == x }
helper: (): Bool = ready()
GeneratePropertySelected: (data: []u8): () {}
TestOther: (): () { assert(false) }`,
		"c_test.oak":       "package sample\nTestThird: (): () {}",
		".hidden_test.oak": "ignored",
	})
	a, b := filepath.Join(dir, "a_test.oak"), filepath.Join(dir, "b_test.oak")
	pattern := filepath.Join(dir, "...")
	for _, tc := range []struct {
		paths []string
		tests []string
	}{
		{[]string{a}, []string{"PropertySelected"}},
		{[]string{b, a, a}, []string{"PropertySelected", "TestOther"}},
		{[]string{dir, a}, []string{"PropertySelected", "TestOther", "TestThird"}},
		{[]string{a, pattern}, []string{"PropertySelected", "TestOther", "TestThird"}},
	} {
		pkgs, err := Discover(tc.paths)
		if err != nil || len(pkgs) != 1 {
			t.Fatalf("Discover(%v): %d packages, %v", tc.paths, len(pkgs), err)
		}
		var names []string
		for _, test := range pkgs[0].Tests {
			names = append(names, test.Name)
		}
		if !slices.Equal(names, tc.tests) || pkgs[0].Tests[0].Generator != "GeneratePropertySelected" {
			t.Fatalf("Discover(%v): %+v", tc.paths, pkgs[0].Tests)
		}
	}
	for _, name := range []string{"lib.oak", ".hidden_test.oak", "missing_test.oak"} {
		if _, err := Discover([]string{filepath.Join(dir, name)}); err == nil {
			t.Errorf("accepted %s as a test file", name)
		}
	}
	code, listed, stderr := runText("--list", a)
	if code != 0 || !strings.Contains(listed, "selected_law") || strings.Contains(listed, "other_law") {
		t.Fatalf("file listing: %d %s %s", code, listed, stderr)
	}
	code, results, stderr := runCLI(t, "--runs", "3", a)
	if code != 0 || len(results) != 1 || results[0].Name != "PropertySelected" {
		t.Fatalf("file run with sibling helper and generator: %d %+v %s", code, results, stderr)
	}
}
func TestNativeUnitPropertyFuzzAndSim(t *testing.T) {
	dir := fixture(t, map[string]string{
		"production.oak": "double: (x: u32): u32 = x + x\nmain: (): i32 = 42",
		"a_test.oak": `import(testing)
TestArithmetic: (): () { test_check(double(u32(3)) == u32(6), u32(1)) }
PropertyRange: (data: []u8): () {
 state: [1]TestChoices
 choices: [*]TestChoices = span(&state)
 value: u32 = test_range(choices, data, u32(5), u32(10))
 test_check(value >= u32(5) && value <= u32(10), u32(2))
 testing_classify(u32(12))
}
FuzzBytes: (data: []u8): () { test_check(len(data) <= u32(256), u32(3)) }
SimOrder: (data: []u8): () {
 q: [1]SimQueue
 e: [4]SimEvent
 c: [1]SimClock
 s: [1]TestChoices
 queue: [*]SimQueue = span(&q)
 events: [*]SimEvent = span(&e)
 clock: [*]SimClock = span(&c)
 choices: [*]TestChoices = span(&s)
 test_check(sim_schedule(queue, events, clock, SimEvent { at: u64(20), kind: u32(1), value: u32(0) }), u32(4))
 test_check(sim_schedule(queue, events, clock, SimEvent { at: u64(10), kind: u32(2), value: u32(0) }), u32(5))
 first: SimEvent = sim_next(queue, events, clock, choices, data)
 test_check(first.kind == u32(2) && clock[0].now == u64(10), u32(6))
 second: SimEvent = sim_next(queue, events, clock, choices, data)
 test_check(second.kind == u32(1) && clock[0].now == u64(20), u32(7))
}`,
	})
	code, results, stderr := runCLI(t, "--runs", "8", dir)
	if code != 0 || len(results) != 4 {
		t.Fatalf("code %d: %+v\n%s", code, results, stderr)
	}
	for _, r := range results {
		if r.Status != "pass" {
			t.Fatalf("%+v", r)
		}
	}
	code, results, stderr = runCLI(t, "--fuzz", "FuzzBytes", "--runs", "20", dir)
	if code != 0 || len(results) != 1 || results[0].Cases != 20 {
		t.Fatalf("fuzz: %d %+v %s", code, results, stderr)
	}
	code, results, stderr = runCLI(t, "--run", "PropertyRange", "--runs", "5", "--cover", "12:5", dir)
	if code != 0 {
		t.Fatalf("coverage: %d %+v %s", code, results, stderr)
	}
	code, results, _ = runCLI(t, "--run", "PropertyRange", "--runs", "5", "--cover", "13:1", dir)
	if code != 1 || !strings.Contains(results[0].Failure, "class 13") {
		t.Fatalf("missed vacuous property: %d %+v", code, results)
	}
}
func TestFailureShrinkReplayAndCorpus(t *testing.T) {
	dir := fixture(t, map[string]string{
		"b_test.oak": "TestOther: (): () {}",
		"a_test.oak": `import(testing)
PropertyFails: (data: []u8): () {
 state: [1]TestChoices
 choices: [*]TestChoices = span(&state)
 value: u8 = test_byte(choices, data)
 test_check(value < u8(7), u32(7001))
}`,
	})
	code, results, stderr := runCLI(t, "--runs", "4", dir)
	if code != 1 || len(results) != 2 {
		t.Fatalf("%d %+v %s", code, results, stderr)
	}
	var failure Result
	for _, r := range results {
		if r.Name == "PropertyFails" {
			failure = r
		}
	}
	if failure.Artifact == "" || failure.Failure != "invariant:7001" {
		t.Fatalf("%+v", failure)
	}
	a, err := readArtifact(failure.Artifact, 256)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(a.Input, []byte{7}) {
		t.Fatalf("not minimized: %v", a.Input)
	}
	code, results, stderr = runCLI(t, "--replay", failure.Artifact, filepath.Join(dir, "a_test.oak"))
	if code != 1 || len(results) != 1 || results[0].Failure != "reproduced invariant:7001" {
		t.Fatalf("replay: %d %+v %s", code, results, stderr)
	}
	// Corpus runs even with a different root seed and before the empty input.
	code, results, stderr = runCLI(t, "--run", "PropertyFails", "--runs", "1", "--seed", "999", dir)
	if code != 1 || results[0].Cases != 1 {
		t.Fatalf("corpus: %d %+v %s", code, results, stderr)
	}
	// Source drift must not silently masquerade as exact replay.
	f := filepath.Join(dir, "a_test.oak")
	data, _ := os.ReadFile(f)
	os.WriteFile(f, append(data, []byte("\nTestAdded: (): () {}\n")...), 0600)
	code, results, _ = runCLI(t, "--replay", failure.Artifact, dir)
	if code == 0 || !strings.Contains(results[0].Failure, "build mismatch") {
		t.Fatalf("drift: %d %+v", code, results)
	}
}
func TestDiscardTimeoutAndCrashIsolation(t *testing.T) {
	dir := fixture(t, map[string]string{"a_test.oak": `import(testing)
PropertyDiscard: (data: []u8): () { test_assume(false) }
TestCrash: (): () { assert(false) }
TestTimeout: (): () { while true {} }
TestSurvives: (): () { test_check(true, u32(1)) }
`})
	code, results, stderr := runCLI(t, "--runs", "1", "--max-discards", "2", "--timeout", "2s", "--shrink", "0", dir)
	if code != 1 || len(results) != 4 {
		t.Fatalf("%d %+v %s", code, results, stderr)
	}
	states := map[string]Result{}
	for _, r := range results {
		states[r.Name] = r
	}
	if states["TestSurvives"].Status != "pass" || states["TestTimeout"].Failure != "timeout" || states["TestCrash"].Status != "fail" || states["PropertyDiscard"].Discards != 3 {
		t.Fatalf("%+v", states)
	}
	a, err := readArtifact(states["TestTimeout"].Artifact, 256)
	if err != nil || a.TimeoutNanos != 2000000000 {
		t.Fatalf("timeout configuration lost: %+v %v", a, err)
	}
	code, results, stderr = runCLI(t, "--replay", states["TestTimeout"].Artifact, dir)
	if code != 1 || len(results) != 1 || results[0].Failure != "reproduced timeout" {
		t.Fatalf("timeout replay: %d %+v %s", code, results, stderr)
	}
}
func TestNoTestsAndInvalidFlagsFail(t *testing.T) {
	dir := t.TempDir()
	for _, args := range [][]string{{dir}, {"--runs", "0", dir}, {"--run", "[", dir}} {
		var out, err bytes.Buffer
		if Main(args, &out, &err) != 2 {
			t.Fatalf("expected error for %v", args)
		}
	}
}

func TestFuzzHarnessExportAndNativeExecution(t *testing.T) {
	dir := fixture(t, map[string]string{"a_test.oak": `import(testing)
FuzzExport: (data: []u8): () {
  test_assume(len(data) > u32(0))
  test_check(data[0] != u8(7), u32(8080))
}
`})
	output := filepath.Join(t.TempDir(), "fuzz.c")
	var stdout, stderr bytes.Buffer
	code := Main([]string{"--fuzz", "^FuzzExport$", "--emit-fuzz-harness", output, dir}, &stdout, &stderr)
	if code != 0 {
		t.Fatalf("export: %d %s", code, stderr.String())
	}
	if Main([]string{"--fuzz", "^FuzzExport$", "--emit-fuzz-harness", output, dir}, &stdout, &stderr) != 2 {
		t.Fatal("overwrote existing harness")
	}
	clang, err := exec.LookPath("clang")
	if err == nil && !fuzzerRuntimeAvailable(t, clang) {
		t.Skip("clang has no libFuzzer runtime on this host")
	}
	if err != nil {
		t.Skip("requires clang")
	}
	binary := filepath.Join(t.TempDir(), "fuzz")
	cmd := exec.Command(clang, append(dialectFlags(), "-g", "-O1", "-fsanitize=fuzzer,address,undefined", "-fno-sanitize-recover=all", output, "-o", binary)...)
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("clang: %v\n%s", err, out)
	}
	seed := filepath.Join(t.TempDir(), "seed")
	os.WriteFile(seed, []byte{1}, 0600)
	if out, err := exec.Command(binary, "-runs=1", seed).CombinedOutput(); err != nil {
		t.Fatalf("valid seed: %v\n%s", err, out)
	}
	os.WriteFile(seed, []byte{}, 0600)
	if out, err := exec.Command(binary, "-runs=1", seed).CombinedOutput(); err != nil {
		t.Fatalf("discard: %v\n%s", err, out)
	}
	os.WriteFile(seed, []byte{7}, 0600)
	if out, err := exec.Command(binary, "-runs=1", seed).CombinedOutput(); err == nil || !strings.Contains(string(out), "Oak invariant 8080 failed") {
		t.Fatalf("missed invariant: %v\n%s", err, out)
	}
}

func TestTestingLibraryBoundaries(t *testing.T) {
	dir := fixture(t, map[string]string{"a_test.oak": `import(testing)
fill_four: (writable: [*]u8): () {
  writable[0] = u8(255)
  writable[1] = u8(255)
  writable[2] = u8(255)
  writable[3] = u8(255)
}
TestChoicesAndCapacity: (): () {
  bytes: [4]u8
  fill_four(span(&bytes))
  data: []u8 = view(&bytes)
  state: [1]TestChoices
  choices: [*]TestChoices = span(&state)
  test_check(test_range(choices, data, u32(0), u32(4294967295)) == u32(4294967295), u32(9001))
  test_check(test_byte(choices, data) == u8(0), u32(9002))
  test_check(choices[0].offset == u32(4), u32(9003))
  test_check(test_range(choices, data, u32(7), u32(7)) == u32(7), u32(9004))
  q: [1]SimQueue
  e: [1]SimEvent
  c: [1]SimClock
  queue: [*]SimQueue = span(&q)
  events: [*]SimEvent = span(&e)
  clock: [*]SimClock = span(&c)
  event: SimEvent = SimEvent { at: u64(5), kind: u32(2), value: u32(3) }
  test_check(sim_schedule(queue, events, clock, event), u32(9005))
  test_check(!sim_schedule(queue, events, clock, event), u32(9006))
  test_check(queue[0].count == u32(1) && events[0].at == u64(5), u32(9007))
  result: SimEvent = sim_next(queue, events, clock, choices, data)
  test_check(result.value == u32(3) && queue[0].count == u32(0) && clock[0].now == u64(5), u32(9008))
}
`})
	code, results, stderr := runCLI(t, dir)
	if code != 0 {
		t.Fatalf("boundaries: %d %+v %s", code, results, stderr)
	}
}

// Prove that the independent model detects a deliberately injected lost-edge
// bug in the Oak IRQ pilot, and that its operation history can be minimized.
func TestIRQMutationDetected(t *testing.T) {
	files := map[string]string{}
	for _, name := range []string{"irq.oak", "irq_test.oak"} {
		data, err := os.ReadFile(filepath.Join("..", "examples", "testing", name))
		if err != nil {
			t.Fatal(err)
		}
		files[name] = string(data)
	}
	original := "action == u32(2) ? { state[0].latched = true }"
	mutant := "action == u32(2) && !state[0].active ? { state[0].latched = true }"
	if !strings.Contains(files["irq.oak"], original) {
		t.Fatal("mutation site changed")
	}
	files["irq.oak"] = strings.Replace(files["irq.oak"], original, mutant, 1)
	files["testdata/oak/PropertyIrqHistory/lost-edge.bin"] = string([]byte{0, 2, 5, 2})
	dir := fixture(t, files)
	code, results, stderr := runCLI(t, "--run", "^PropertyIrqHistory$", "--runs", "1", dir)
	if code != 1 || len(results) != 1 || results[0].Failure != "invariant:2011" {
		t.Fatalf("mutation escaped: %d %+v %s", code, results, stderr)
	}
	a, err := readArtifact(results[0].Artifact, 256)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(a.Input, []byte{0, 2, 5, 2}) {
		t.Fatalf("unexpected minimized history: %v", a.Input)
	}
}

// Importing testing alone must not reserve the unrelated std codec names.
func TestTestingImportPreservesProductionNames(t *testing.T) {
	dir := fixture(t, map[string]string{"a_test.oak": `import(testing)
encode: (value: u32): u32 = value
TestEncode: (): () { test_check(encode(u32(7)) == u32(7), u32(1)) }
`})
	code, results, stderr := runCLI(t, dir)
	if code != 0 {
		t.Fatalf("testing import reserved a production name: %d %+v %s", code, results, stderr)
	}
}

// A test package inside a module imports a sibling package through the
// module loader (docs/spec/83-modules.md section 10).
func TestRunnerCompilesTestPackageThroughModuleLoader(t *testing.T) {
	dir := fixture(t, map[string]string{
		"oak.mod":            "module example.com/app\n",
		"math/math.oak":      "package math\n\npub square: (v: u32): u32 = v * v\n",
		"calc/calc.oak":      "package calc\n\nimport(\"example.com/app/math\")\n\npub area: (side: u32): u32 = math.square(side)\n",
		"calc/calc_test.oak": "package calc\n\nimport(testing)\n\nTestArea: (): () {\n  test_check(area(6) == 36, 1)\n}\n",
	})
	code, results, stderr := runCLI(t, filepath.Join(dir, "calc"))
	if code != 0 {
		t.Fatalf("exit %d: %s", code, stderr)
	}
	if len(results) != 1 || results[0].Status != "pass" {
		t.Fatalf("results = %+v", results)
	}
}

// fuzzerRuntimeAvailable probes whether clang can link -fsanitize=fuzzer on
// this host (Apple's clang ships without libclang_rt.fuzzer).
func fuzzerRuntimeAvailable(t *testing.T, clang string) bool {
	t.Helper()
	dir := t.TempDir()
	src := filepath.Join(dir, "probe.c")
	if err := os.WriteFile(src, []byte("#include <stddef.h>\n#include <stdint.h>\nint LLVMFuzzerTestOneInput(const uint8_t *d, size_t n) { (void)d; (void)n; return 0; }\n"), 0o600); err != nil {
		return false
	}
	cmd := exec.Command(clang, "-fsanitize=fuzzer", src, "-o", filepath.Join(dir, "probe"))
	return cmd.Run() == nil
}

// Table targets (docs/spec/110-testing.md, "Table targets"): every file
// under testdata/oak/<Test>/rows is one case in name order, results carry
// the failing row's name, rows are never minimized, and a target without
// rows is an error rather than a vacuous pass. Float fields are compared
// by ULP distance.
func TestTableRows(t *testing.T) {
	row := func(x, want float64) string {
		var b [16]byte
		binary.LittleEndian.PutUint64(b[0:], math.Float64bits(x))
		binary.LittleEndian.PutUint64(b[8:], math.Float64bits(want))
		return string(b[:])
	}
	files := map[string]string{
		"production.oak": "halve: (x: f64): f64 = x * 0.5\nmain: (): i32 = 42",
		"a_test.oak": `import(testing)
TableHalve: (row: []u8): () {
  x: f64 = test_row_f64(row, u32(0))
  want: f64 = test_row_f64(row, u32(8))
  test_check_ulps_f64(halve(x), want, u64(0), u32(1))
  test_check(test_ulp_distance_f64(x, x) == u64(0), u32(2))
}
TableEmpty: (row: []u8): () { test_check(len(row) == u32(0), u32(3)) }`,
		"testdata/oak/TableHalve/rows/001-one.bin":  row(1, 0.5),
		"testdata/oak/TableHalve/rows/002-tiny.bin": row(5e-324, 0),
		"testdata/oak/TableHalve/rows/003-inf.bin":  row(math.Inf(1), math.Inf(1)),
		"testdata/oak/TableHalve/rows/.ignored":     row(1, 2),
	}
	dir := fixture(t, files)
	code, results, stderr := runCLI(t, "--run", "TableHalve", dir)
	if code != 0 || len(results) != 1 || results[0].Status != "pass" || results[0].Cases != 3 || results[0].Row != "" {
		t.Fatalf("table pass: %d %+v %s", code, results, stderr)
	}
	// A wrong expectation names its row, and the row is the saved input.
	if err := os.WriteFile(filepath.Join(dir, "testdata/oak/TableHalve/rows/004-wrong.bin"), []byte(row(3, 1.5000000000000002)), 0600); err != nil {
		t.Fatal(err)
	}
	code, results, stderr = runCLI(t, "--run", "TableHalve", dir)
	if code != 1 || len(results) != 1 || results[0].Status != "fail" || results[0].Row != "004-wrong.bin" || results[0].Cases != 4 || !strings.HasPrefix(results[0].Failure, "row 004-wrong.bin: ") {
		t.Fatalf("table fail: %d %+v %s", code, results, stderr)
	}
	artifact, err := readArtifact(results[0].Artifact, 1<<20)
	if err != nil || artifact.Row != "004-wrong.bin" || artifact.Kind != "table" || string(artifact.Input) != row(3, 1.5000000000000002) {
		t.Fatalf("artifact: %v %+v", err, artifact)
	}
	// Without rows the target is an error, not a pass.
	code, results, _ = runCLI(t, "--run", "TableEmpty", dir)
	if code == 0 || len(results) != 1 || results[0].Status != "error" || !strings.Contains(results[0].Failure, "has no rows") {
		t.Fatalf("missing rows: %d %+v", code, results)
	}
}

// A table target may declare its own row limit in
// testdata/oak/<Test>/max_bytes (docs/spec/110-testing.md, "Table
// targets"): its rows may exceed the run's --max-bytes, the harness accepts
// them, and a target without the file keeps the run's limit.
func TestTableRowLimit(t *testing.T) {
	big := strings.Repeat("x", 600)
	files := map[string]string{
		"a_test.oak": `import(testing)
TableWide: (row: []u8): () { test_check(len(row) == u32(600), u32(1)) }
TableNarrow: (row: []u8): () { test_check(len(row) == u32(600), u32(2)) }`,
		"b_test.oak":                            "import(testing)\nTestSibling: (): () { test_check(false, u32(3)) }",
		"testdata/oak/TableWide/rows/001.bin":   big,
		"testdata/oak/TableWide/max_bytes":      "1024\n",
		"testdata/oak/TableNarrow/rows/001.bin": big,
	}
	dir := fixture(t, files)
	code, results, stderr := runCLI(t, "--run", "TableWide", dir)
	if code != 0 || len(results) != 1 || results[0].Status != "pass" || results[0].Cases != 1 {
		t.Fatalf("declared limit: %d %+v %s", code, results, stderr)
	}
	code, results, _ = runCLI(t, "--run", "TableNarrow", dir)
	if code == 0 || len(results) != 1 || results[0].Status != "error" || !strings.Contains(results[0].Failure, "exceeds the input limit") {
		t.Fatalf("run limit: %d %+v", code, results)
	}

	// A wide row and another target from the same build can each be
	// replayed by file, with the original native capacity and target IDs.
	if err := os.WriteFile(filepath.Join(dir, "testdata/oak/TableWide/rows/002.bin"), []byte(big+"x"), 0600); err != nil {
		t.Fatal(err)
	}
	code, results, stderr = runCLI(t, "--run", "^(TableWide|TestSibling)$", dir)
	if code != 1 || len(results) != 2 {
		t.Fatalf("expected two failures: %d %+v %s", code, results, stderr)
	}
	for _, failed := range results {
		saved, err := readArtifact(failed.Artifact, 1<<20)
		if err != nil || saved.MaxBytes != 256 || saved.HarnessMaxBytes != 1024 {
			t.Fatalf("input limits: %+v %v", saved, err)
		}
		code, replayed, stderr := runCLI(t, "--replay", failed.Artifact, filepath.Join(dir, failed.File))
		if code != 1 || len(replayed) != 1 || replayed[0].Failure != "reproduced "+saved.Signature {
			t.Fatalf("replay %s: %d %+v %s", failed.Name, code, replayed, stderr)
		}
		if saved.Kind == "table" {
			// Older artifacts already contain the whole row. The table's own
			// limit reconstructs this build without the newer capacity field.
			saved.HarnessMaxBytes = 0
			path, err := saveArtifact(Package{Dir: dir}, failed.Test, saved)
			if err != nil {
				t.Fatal(err)
			}
			code, replayed, stderr = runCLI(t, "--replay", path, filepath.Join(dir, failed.File))
			if code != 1 || len(replayed) != 1 || replayed[0].Failure != "reproduced "+saved.Signature {
				t.Fatalf("legacy table replay: %d %+v %s", code, replayed, stderr)
			}
		}
	}
}
