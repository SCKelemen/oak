package testrunner

import (
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"testing"
)

// The testing/* packages (docs/spec/110-testing.md, "The testing
// packages") are tested by finding bugs. Each directory under
// examples/testing/<package> holds correct implementations and, behind the
// PLANT constant of its plant.oak, deliberately buggy twins. The correct
// twins must pass; every planted bug must be found within its budget, by
// the stated check, shrunk to the stated counterexample where one is known,
// and reproduced exactly from its saved artifact.

// exampleCopy copies examples/testing/<sub> into a temporary directory with
// PLANT set, so failures never write a corpus into the tree.
func exampleCopy(t *testing.T, sub string, plant int) string {
	t.Helper()
	src := filepath.Join("..", "examples", "testing", sub)
	entries, err := os.ReadDir(src)
	if err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()
	for _, entry := range entries {
		if entry.IsDir() {
			continue
		}
		data, err := os.ReadFile(filepath.Join(src, entry.Name()))
		if err != nil {
			t.Fatal(err)
		}
		if entry.Name() == "plant.oak" {
			patched := strings.Replace(string(data), "PLANT: u32 = 0", fmt.Sprintf("PLANT: u32 = %d", plant), 1)
			if plant != 0 && patched == string(data) {
				t.Fatalf("%s/plant.oak has no PLANT constant to set", sub)
			}
			data = []byte(patched)
		}
		if err := os.WriteFile(filepath.Join(dir, entry.Name()), data, 0600); err != nil {
			t.Fatal(err)
		}
	}
	return dir
}

var testingPackageDirs = []string{"property", "differential", "simulation", "emulation", "hypothesis", "fuzz"}

// The correct twins pass under tapes long enough to reach the fault paths.
func TestTestingPackagesCorrectTwinsPass(t *testing.T) {
	for _, sub := range testingPackageDirs {
		t.Run(sub, func(t *testing.T) {
			t.Parallel()
			dir := exampleCopy(t, sub, 0)
			code, results, stderr := runCLI(t, "--runs", "400", "--max-bytes", "1024", "--workers", "4", dir)
			if code != 0 || len(results) == 0 {
				t.Fatalf("exit %d: %s\n%+v", code, stderr, results)
			}
			for _, r := range results {
				if r.Status != "pass" {
					t.Errorf("%s: %s %s", r.Name, r.Status, r.Failure)
				}
			}
		})
	}
}

// plantedBug is one row of the planted-bug table (stdlib/README.md,
// "Planted bugs"): the bug, the target that must find it, the budget in
// generated cases, the signature it must fail with, and what the minimized
// counterexample must be.
type plantedBug struct {
	sub       string
	plant     int
	what      string
	test      string
	runs      int
	signature string
	check     func(t *testing.T, r Result)
}

func traceIs(index int, a, b uint64) func(*testing.T, Result) {
	return func(t *testing.T, r Result) {
		t.Helper()
		if len(r.Trace) <= index || r.Trace[index].A != a || r.Trace[index].B != b {
			t.Errorf("minimized trace[%d] = %+v, want a=%d b=%d", index, r.Trace, a, b)
		}
	}
}

// keyIs checks the key a per-key linearizability failure names.
func keyIs(key uint64) func(*testing.T, Result) {
	return func(t *testing.T, r Result) {
		t.Helper()
		if len(r.Trace) == 0 || r.Trace[0].A&0xffffffff != 1 || r.Trace[0].B != key {
			t.Errorf("trace %+v, want a violation on key %d", r.Trace, key)
		}
	}
}

var plantedBugs = []plantedBug{
	{"property", 10, "bucket overflows above 1000", "PropertyBucketBounded", 200, "invariant:8060", func(t *testing.T, r Result) {
		// The minimal counterexample exactly: range is monotone in its word
		// and a draw is all or nothing.
		if r.Got != "1001" {
			t.Errorf("minimized to %s, want 1001", r.Got)
		}
	}},
	{"property", 11, "two equal neighbors miscounted", "PropertyRunsCounted", 200, "invariant:8061", func(t *testing.T, r Result) {
		if r.Got != "2" {
			t.Errorf("minimized to length %s, want 2", r.Got)
		}
		traceIs(0, 0, 0)(t, r)
	}},
	// The smallest tape is the three-element list [1, 0, 0] (a length draw
	// and one element; the zeros are the exhausted tape), which is shorter
	// than the tape of the two-element list [1, 1]: the runner minimizes
	// the tape, in (length, bytes) order. First mismatch at index 1.
	{"differential", 12, "sort drops duplicates", "PropertySortMatchesReference", 200, "invariant:8160", traceIs(0, 1, 3<<32|3)},
	{"differential", 13, "batch form skips the tail element", "PropertyBatchEqualsMap", 200, "invariant:8161", traceIs(0, 0, 1<<32|1)},
	{"hypothesis", 7, "ring buffer accepts a fifth element", "PropertyRingMatchesModel", 200, "invariant:8600", func(t *testing.T, r Result) {
		if len(r.Commands) != 5 {
			t.Fatalf("minimized to %d commands, want the five pushes: %+v", len(r.Commands), r.Commands)
		}
		for _, c := range r.Commands {
			if c.Kind != 0 || c.Value != 0 {
				t.Errorf("minimized command %+v, want push 0", c)
			}
		}
		if r.Got != "1" || r.Want != "0" {
			t.Errorf("got %s want %s, want the fifth push accepted (1) against the model's refusal (0)", r.Got, r.Want)
		}
	}},
	{"emulation", 8, "emulator hides a message one tick too long", "PropertyQueueConformsToReference", 400, "invariant:8500", nil},
	{"emulation", 9, "consumer is not idempotent", "PropertyConsumerIsIdempotent", 400, "invariant:8510", nil},
	{"simulation", 1, "register never resends after a partition heals", "SimRegisterConverges", 400, "liveness:8211", func(t *testing.T, r Result) {
		if r.Class != "liveness" {
			t.Errorf("class %q, want liveness", r.Class)
		}
	}},
	{"simulation", 2, "storage acknowledges before fsync", "SimStorageDurable", 400, "invariant:8220", nil},
	{"simulation", 3, "counter loses an update", "PropertyCounterSchedules", 400, "invariant:8303", nil},
	{"simulation", 3, "counter loses an update (PCT)", "PropertyCounterPct", 400, "invariant:8303", nil},
	{"simulation", 3, "counter loses an update (exhaustive)", "TestCounterAllSchedules", 1, "invariant:8303", nil},
	{"simulation", 4, "mutex loses a wakeup", "PropertyMutexSchedules", 400, "invariant:8301", nil},
	{"simulation", 4, "mutex loses a wakeup (PCT)", "PropertyMutexPct", 2000, "invariant:8301", nil},
	{"simulation", 4, "mutex loses a wakeup (exhaustive)", "TestMutexAllSchedules", 1, "invariant:8301", nil},
	{"simulation", 5, "Treiber stack ABA", "PropertyStackSchedules", 2000, "invariant:8300", nil},
	{"simulation", 5, "Treiber stack ABA (PCT)", "PropertyStackPct", 2000, "invariant:8300", nil},
	{"simulation", 5, "Treiber stack ABA (exhaustive)", "TestStackAllSchedules", 1, "invariant:8300", nil},
	{"simulation", 6, "double-checked init publishes early", "PropertyInitSchedules", 400, "invariant:8300", nil},
	{"simulation", 6, "double-checked init publishes early (PCT)", "PropertyInitPct", 400, "invariant:8300", nil},
	{"simulation", 6, "double-checked init publishes early (exhaustive)", "TestInitAllSchedules", 1, "invariant:8300", nil},
	// Keyed histories with failed operations: the violation is on key 0
	// (the trace's second payload).
	{"simulation", 14, "two puts of one absent key both succeed", "PropertyKvSchedules", 400, "invariant:8460", keyIs(0)},
	{"simulation", 14, "two puts of one absent key both succeed (exhaustive)", "TestKvAllSchedules", 1, "invariant:8460", keyIs(0)},
	{"simulation", 15, "a failed put is observed by a later get", "PropertyKvSchedules", 400, "invariant:8460", keyIs(0)},
	{"simulation", 15, "a failed put is observed by a later get (exhaustive)", "TestKvAllSchedules", 1, "invariant:8460", keyIs(0)},
}

func runPlanted(t *testing.T, dir string, bug plantedBug, seed int) (int, []Result, string) {
	t.Helper()
	return runCLI(t, "--run", "^"+bug.test+"$", "--runs", fmt.Sprint(bug.runs), "--seed", fmt.Sprint(seed), "--max-bytes", "1024", "--workers", "4", dir)
}

func TestTestingPackagesFindPlantedBugs(t *testing.T) {
	for _, bug := range plantedBugs {
		t.Run(fmt.Sprintf("%s/%d/%s", bug.sub, bug.plant, bug.test), func(t *testing.T) {
			t.Parallel()
			dir := exampleCopy(t, bug.sub, bug.plant)
			code, results, stderr := runPlanted(t, dir, bug, 1)
			if code != 1 || len(results) != 1 {
				t.Fatalf("%s was not found within %d cases: exit %d %+v %s", bug.what, bug.runs, code, results, stderr)
			}
			r := results[0]
			if r.Status != "fail" || !strings.HasPrefix(r.Failure, bug.signature) {
				t.Fatalf("%s: %s %q, want %s", bug.what, r.Status, r.Failure, bug.signature)
			}
			t.Logf("%s: found by %s at case %d of %d", bug.what, bug.test, r.Cases, bug.runs)
			if bug.check != nil {
				bug.check(t, r)
			}
			// Every failure reproduces exactly from its saved tape: the same
			// build, the same signature, the same recorded trace.
			if r.Artifact == "" {
				t.Fatal("no artifact saved")
			}
			code, replayed, stderr := runCLI(t, "--replay", r.Artifact, dir)
			if code != 1 || len(replayed) != 1 || replayed[0].Failure != "reproduced "+bug.signature || replayed[0].Divergence != nil {
				t.Fatalf("replay of %s: exit %d %+v %s", r.Artifact, code, replayed, stderr)
			}
		})
	}
}

// A simulation run is a function of the seed: two campaigns over the same
// seed agree on every count, and a different worker count changes nothing.
func TestTestingSimulationCampaignIsDeterministic(t *testing.T) {
	dir := exampleCopy(t, "simulation", 0)
	run := func(workers string) []Result {
		code, results, stderr := runCLI(t, "--run", "^Sim", "--runs", "200", "--seed", "11", "--max-bytes", "1024", "--workers", workers, dir)
		if code != 0 {
			t.Fatalf("exit %d: %s", code, stderr)
		}
		return results
	}
	first, second, wide := run("1"), run("1"), run("8")
	for i := range first {
		for _, other := range [][]Result{second, wide} {
			if first[i].Name != other[i].Name || first[i].Cases != other[i].Cases || first[i].Attempts != other[i].Attempts || fmt.Sprint(first[i].Classes) != fmt.Sprint(other[i].Classes) {
				t.Errorf("%s: %+v differs from %+v", first[i].Name, first[i], other[i])
			}
		}
	}
}

// The find rates recorded in stdlib/README.md: for each planted bug, the
// case at which ten seeds find it. Opt-in, since it is a measurement, not a
// gate: OAK_TESTING_FIND_RATES=1 go test ./testrunner -run FindRates -v.
func TestTestingPackagesFindRates(t *testing.T) {
	if os.Getenv("OAK_TESTING_FIND_RATES") != "1" {
		t.Skip("set OAK_TESTING_FIND_RATES=1 to measure find rates")
	}
	for _, bug := range plantedBugs {
		dir := exampleCopy(t, bug.sub, bug.plant)
		var cases []int
		missed := 0
		for seed := 1; seed <= 10; seed++ {
			code, results, _ := runPlanted(t, dir, bug, seed)
			if code == 1 && len(results) == 1 && strings.HasPrefix(results[0].Failure, bug.signature) {
				cases = append(cases, results[0].Cases)
				os.RemoveAll(filepath.Join(dir, "testdata"))
			} else {
				missed++
			}
		}
		sort.Ints(cases)
		median := -1
		if len(cases) > 0 {
			median = cases[len(cases)/2]
		}
		t.Logf("| %s | %s | %d/10 | median case %d, worst %v | budget %d |", bug.what, bug.test, 10-missed, median, cases, bug.runs)
	}
}
