package testrunner

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// The bundled write-ahead-log scenarios (examples/testing: SimWalRecovery in
// sim_storage_test.oak, SimWalEvents in sim_sched_test.oak) state three
// invariants against the device's fault ledger (docs/spec/110-testing.md,
// "Simulated storage"). The second, prefix, used to be unqualified: recovery
// yields no more records than were appended. The log cannot keep that. It
// truncates after a crash by writing blank records over the tail and syncing
// them, and the device may acknowledge either without completing it, which
// can leave the old record valid in its block. The ledger marks that block,
// so the invariant now reads like its neighbors: no record past the last
// append unless its block is untrusted. Such a run is counted in class 97.

// walExample reads the two scenario files for a fixture. A failing run saves
// its artifact under the package directory, which must not be the source
// tree, and the scenarios need nothing else from examples/testing.
func walExample(t *testing.T) map[string]string {
	t.Helper()
	files := map[string]string{}
	for _, name := range []string{"sim_storage_test.oak", "sim_sched_test.oak"} {
		data, err := os.ReadFile(filepath.Join("..", "examples", "testing", name))
		if err != nil {
			t.Fatal(err)
		}
		files[name] = string(data)
	}
	return files
}

// The seed the review found (docs/notes/v1-review-2026-11/stdlib-hosted.md,
// F10). In its 79th attempt a misdirected append costs the log two of three
// acknowledged records; recovery keeps one and blanks the rest, and the blank
// for block 2 is misdirected as well. One append, an fsync and a crash later,
// the old record 2 is read as the third record of a two-record log. Block 2
// is stale in the ledger on both copies, so the run passes and is classified.
func TestSimWalRecoverySeed11(t *testing.T) {
	dir := fixture(t, walExample(t))
	code, results, stderr := runCLI(t, "--sim", "^SimWalRecovery$", "--seed", "11", "--runs", "100", dir)
	if code != 0 || len(results) != 1 || results[0].Status != "pass" || results[0].Cases != 100 {
		t.Fatalf("code %d: %+v\n%s", code, results, stderr)
	}
	if results[0].Classes[97] == 0 {
		t.Fatalf("seed 11 no longer recovers a record past the last append (class 97): classes %v", results[0].Classes)
	}
}

// A fixed campaign over both scenarios: five seeds, a hundred attempts each.
// Every seed broke the unqualified invariant in the scenario named beside it.
// With seed 11 above they cover each way the device leaves a record under a
// truncation it acknowledged: the blank is torn before a word of it lands,
// misdirected to another block, or dropped, or it lands and its fsync is
// lost. In the last row the block was unreadable rather than invalid (a
// latent sector error); the torn blank ends the read error and leaves the
// record whole.
func TestSimWalStaleTailCampaign(t *testing.T) {
	dir := fixture(t, walExample(t))
	for _, c := range []struct{ seed, scenario, fault string }{
		{"213", "SimWalRecovery", "torn"},
		{"2312", "SimWalRecovery", "dropped"},
		{"5191", "SimWalRecovery", "lost fsync"},
		{"888", "SimWalEvents", "misdirected"},
		{"759", "SimWalEvents", "torn over a latent sector error"},
	} {
		code, results, stderr := runCLI(t, "--sim", "^SimWal", "--seed", c.seed, "--runs", "100", dir)
		if code != 0 || len(results) != 2 {
			t.Fatalf("seed %s: code %d: %+v\n%s", c.seed, code, results, stderr)
		}
		for _, r := range results {
			if r.Status != "pass" || r.Cases != 100 {
				t.Fatalf("seed %s: %+v\n%s", c.seed, r, stderr)
			}
			if r.Name == c.scenario && r.Classes[97] == 0 {
				t.Fatalf("seed %s: %s no longer recovers a record past the last append (class 97, %s): classes %v", c.seed, r.Name, c.fault, r.Classes)
			}
		}
	}
}

// The qualification excuses the device, not the log. A log that leaves its
// tail in place fails the same invariant on a block the ledger trusts: here
// a torn append hides record 1 behind an invalid block 0, recovery keeps
// nothing and blanks nothing, and after one new append, an fsync and a crash
// record 1 is read as the second record of a one-record log.
func TestSimWalUntruncatedTailDetected(t *testing.T) {
	files := walExample(t)
	original := "      q: u32 = recovered\n"
	mutant := "      q: u32 = u32(8)\n"
	if strings.Count(files["sim_storage_test.oak"], original) != 1 {
		t.Fatal("mutation site changed")
	}
	files["sim_storage_test.oak"] = strings.Replace(files["sim_storage_test.oak"], original, mutant, 1)
	dir := fixture(t, files)
	code, results, stderr := runCLI(t, "--sim", "^SimWalRecovery$", "--seed", "4", "--runs", "20", "--shrink", "0", dir)
	if code != 1 || len(results) != 1 || results[0].Failure != "invariant:5041" {
		t.Fatalf("mutation escaped: %d %+v %s", code, results, stderr)
	}
}
