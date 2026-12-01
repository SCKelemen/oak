package testrunner

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// The simulation of the causal delta anti-entropy layer
// (examples/crdt/sync_test.oak, docs/spec/106-crdt.md section 15) is tested
// the way the testing packages are: by finding a bug. Behind the PLANT
// constant of examples/crdt/plant.oak the receiver applies a delta-interval
// wherever it starts, skipping the causal delta-merging condition. The
// correct receiver must pass; the planted one must be found within the
// budget, by one of the simulation's four checks, and reproduce from its
// saved tape. A second plant (section 15.12) keeps a neighbor's echo without
// the test that two runs are adjacent, so that a node withholds from a
// neighbor changes that neighbor never sent; it must be found the same way.

// crdtSyncCopy copies the sync tests of examples/crdt into a temporary
// module with PLANT set. Only the files the simulation needs are copied, so
// the build does not include the rest of the directory's tests.
func crdtSyncCopy(t *testing.T, plant int) string {
	t.Helper()
	src := filepath.Join("..", "examples", "crdt")
	dir := t.TempDir()
	for _, name := range []string{"oak.mod", "sync_test.oak", "plant.oak"} {
		data, err := os.ReadFile(filepath.Join(src, name))
		if err != nil {
			t.Fatal(err)
		}
		if name == "plant.oak" {
			patched := strings.Replace(string(data), "PLANT: u32 = 0", fmt.Sprintf("PLANT: u32 = %d", plant), 1)
			if plant != 0 && patched == string(data) {
				t.Fatal("examples/crdt/plant.oak has no PLANT constant to set")
			}
			data = []byte(patched)
		}
		if err := os.WriteFile(filepath.Join(dir, name), data, 0600); err != nil {
			t.Fatal(err)
		}
	}
	return dir
}

const crdtSyncSimulation = "SimCrdtSyncCausal"

func crdtSyncRun(t *testing.T, dir string) (int, []Result, string) {
	t.Helper()
	return runCLI(t, "--run", "^"+crdtSyncSimulation+"$", "--runs", "400", "--seed", "1", "--max-bytes", "1024", "--workers", "4", dir)
}

func TestCrdtSyncSimulationPasses(t *testing.T) {
	t.Parallel()
	code, results, stderr := crdtSyncRun(t, crdtSyncCopy(t, 0))
	if code != 0 || len(results) != 1 || results[0].Status != "pass" {
		t.Fatalf("exit %d: %s\n%+v", code, stderr, results)
	}
	// The run must have exercised what it claims: refusals, full-state
	// fallbacks, crashes and echo messages (classes 224, 226, 228 and 230
	// of the simulation).
	classes := results[0].Classes
	for _, class := range []uint32{224, 226, 228, 230} {
		if classes[class] == 0 {
			t.Errorf("class %d was never reached: %v", class, classes)
		}
	}
	t.Logf("%d cases: %d with refusals, %d with full-state fallbacks, %d with crashes, %d with echo messages", results[0].Cases, classes[224], classes[226], classes[228], classes[230])
}

func TestCrdtSyncSimulationFindsPlantedBug(t *testing.T) {
	t.Parallel()
	dir := crdtSyncCopy(t, 1)
	code, results, stderr := crdtSyncRun(t, dir)
	if code != 1 || len(results) != 1 {
		t.Fatalf("a receiver that applies out-of-order intervals was not found within 400 cases: exit %d %+v %s", code, results, stderr)
	}
	r := results[0]
	// A skipped add shows as a delta that does not fit (9410), a skipped
	// removal as two entries of one actor (9411) or as replicas that never
	// agree (9413); 9412 is the store's validity.
	found := false
	for _, signature := range []string{"invariant:9410", "invariant:9411", "invariant:9412", "liveness:9413"} {
		found = found || strings.HasPrefix(r.Failure, signature)
	}
	if r.Status != "fail" || !found {
		t.Fatalf("%s %q, want a failure of one of the simulation's checks", r.Status, r.Failure)
	}
	t.Logf("found at case %d of 400: %s", r.Cases, r.Failure)
	if r.Artifact == "" {
		t.Fatal("no artifact saved")
	}
	code, replayed, stderr := runCLI(t, "--replay", r.Artifact, dir)
	if code != 1 || len(replayed) != 1 || replayed[0].Failure != "reproduced "+r.Failure || replayed[0].Divergence != nil {
		t.Fatalf("replay of %s: exit %d %+v %s", r.Artifact, code, replayed, stderr)
	}
}

func TestCrdtSyncSimulationFindsPlantedEcho(t *testing.T) {
	t.Parallel()
	dir := crdtSyncCopy(t, 2)
	code, results, stderr := crdtSyncRun(t, dir)
	if code != 1 || len(results) != 1 {
		t.Fatalf("an echo extended over changes the neighbor never sent was not found within 400 cases: exit %d %+v %s", code, results, stderr)
	}
	r := results[0]
	// A change withheld from a neighbor shows as replicas that never agree
	// (9413), or as a later delta that names a dot the neighbor's vector
	// cannot hold (9410) or leaves two entries of one actor (9411).
	found := false
	for _, signature := range []string{"invariant:9410", "invariant:9411", "invariant:9412", "liveness:9413"} {
		found = found || strings.HasPrefix(r.Failure, signature)
	}
	if r.Status != "fail" || !found {
		t.Fatalf("%s %q, want a failure of one of the simulation's checks", r.Status, r.Failure)
	}
	t.Logf("found at case %d of 400: %s", r.Cases, r.Failure)
	if r.Artifact == "" {
		t.Fatal("no artifact saved")
	}
	code, replayed, stderr := runCLI(t, "--replay", r.Artifact, dir)
	if code != 1 || len(replayed) != 1 || replayed[0].Failure != "reproduced "+r.Failure || replayed[0].Divergence != nil {
		t.Fatalf("replay of %s: exit %d %+v %s", r.Artifact, code, replayed, stderr)
	}
}
