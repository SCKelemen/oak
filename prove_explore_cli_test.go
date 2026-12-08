package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/prove"
	"github.com/SCKelemen/oak/prove/explore"
	"github.com/SCKelemen/oak/testrunner"
)

func cliTwoPhaseCommitSource(n int, buggyCommit bool) string {
	zeros := strings.TrimSuffix(strings.Repeat("0, ", n), ", ")
	falses := strings.TrimSuffix(strings.Repeat("false, ", n), ", ")
	commitGuard := "all(data.votes)"
	if buggyCommit {
		commitGuard = "any(data.votes)"
	}
	return fmt.Sprintf(`
Participant: type = u8 where value < u8(%d)

TwoPhase: protocol = {
  data { stages: [%d]u8, votes: [%d]Bool, prepared: [%d]Bool, commit_sent: Bool, abort_sent: Bool }
  init { stages: [%d]u8{ %s }, votes: [%d]Bool{ %s }, prepared: [%d]Bool{ %s }, commit_sent: false, abort_sent: false }
  initial Working
  receives_vote(p: Participant): Working -> Working when data.prepared[u32(p)] then { data.votes[u32(p)] = true }
  decides_commit: Working -> Committed when %s then { data.commit_sent = true }
  decides_abort: Working -> Aborted then { data.abort_sent = true }
  prepares(p: Participant): Working -> Working when data.stages[u32(p)] == u8(0) then { data.stages[u32(p)] = u8(1); data.prepared[u32(p)] = true }
  prepares(p: Participant): Committed -> Committed when data.stages[u32(p)] == u8(0) then { data.stages[u32(p)] = u8(1); data.prepared[u32(p)] = true }
  prepares(p: Participant): Aborted -> Aborted when data.stages[u32(p)] == u8(0) then { data.stages[u32(p)] = u8(1); data.prepared[u32(p)] = true }
  aborts(p: Participant): Working -> Working when data.stages[u32(p)] == u8(0) || data.abort_sent then { data.stages[u32(p)] = u8(3) }
  aborts(p: Participant): Committed -> Committed when data.stages[u32(p)] == u8(0) || data.abort_sent then { data.stages[u32(p)] = u8(3) }
  aborts(p: Participant): Aborted -> Aborted when data.stages[u32(p)] == u8(0) || data.abort_sent then { data.stages[u32(p)] = u8(3) }
  commits(p: Participant): Working -> Working when data.commit_sent then { data.stages[u32(p)] = u8(2) }
  commits(p: Participant): Committed -> Committed when data.commit_sent then { data.stages[u32(p)] = u8(2) }
  commits(p: Participant): Aborted -> Aborted when data.commit_sent then { data.stages[u32(p)] = u8(2) }
}

consistency: invariant (s: TwoPhaseState, d: TwoPhaseData) {
  ok: Bool = true
  i: u32 = 0
  while i < u32(%d) {
    k: u32 = 0
    while k < u32(%d) {
      ok = ok && !(d.stages[i] == u8(2) && d.stages[k] == u8(3))
      k = k + u32(1)
    }
    i = i + u32(1)
  }
  ok
}

main: (): i32 = 0
`, n, n, n, n, n, zeros, n, falses, n, falses, commitGuard, n, n)
}

func decodeStrictTestRunnerArtifact(t *testing.T, path string) testrunner.Artifact {
	t.Helper()
	raw, err := os.ReadFile(path)
	if err != nil {
		t.Fatalf("read replay artifact %s: %v", path, err)
	}
	dec := json.NewDecoder(bytes.NewReader(raw))
	dec.DisallowUnknownFields()
	var art testrunner.Artifact
	if err := dec.Decode(&art); err != nil {
		t.Fatalf("strict testrunner.Artifact decode of %s failed: %v\n%s", path, err, string(raw))
	}
	if art.Version != 1 || art.Engine != explore.TestRunnerEngineVersion || art.InputFormat != explore.ReplayCommandFormat {
		t.Fatalf("unexpected testrunner.Artifact header: %+v", art)
	}
	if art.Kind != "property" || !strings.HasPrefix(art.Test, "Property") || len(art.Build) != 64 || art.TimeoutNanos <= 0 || art.Signature == "" {
		t.Fatalf("invalid testrunner.Artifact metadata: %+v", art)
	}
	return art
}

func TestProveExploreDecidesSafeTwoPhaseCommit(t *testing.T) {
	dir := t.TempDir()
	path := filepath.Join(dir, "tpc3_safe.oak")
	if err := os.WriteFile(path, []byte(cliTwoPhaseCommitSource(3, false)), 0o644); err != nil {
		t.Fatal(err)
	}

	// Text output: exit 0, decided with 288 states.
	var outBuf, errBuf bytes.Buffer
	code := oakCLI(&outBuf, &errBuf, "prove", "--explore", path)
	if code != 0 {
		t.Fatalf("safe 2PC --explore exit = %d, want 0\nstdout:\n%s\nstderr:\n%s", code, outBuf.String(), errBuf.String())
	}
	if !strings.Contains(outBuf.String(), "decided   consistency: holds on all 288 reachable states") || !strings.Contains(outBuf.String(), "oak prove: 1 decided") {
		t.Fatalf("unexpected text output:\n%s", outBuf.String())
	}

	// JSON output: exit 0, valid prove.JSONReport schema v1, deterministic across runs.
	var jsonOut1, jsonErr1 bytes.Buffer
	code = oakCLI(&jsonOut1, &jsonErr1, "prove", "--explore", "--json", path)
	if code != 0 {
		t.Fatalf("safe 2PC --explore --json exit = %d, want 0\nstdout:\n%s\nstderr:\n%s", code, jsonOut1.String(), jsonErr1.String())
	}
	var report prove.JSONReport
	if err := json.Unmarshal(jsonOut1.Bytes(), &report); err != nil {
		t.Fatalf("invalid JSONReport: %v\n%s", err, jsonOut1.String())
	}
	if report.SchemaVersion != prove.JSONSchemaVersion {
		t.Fatalf("schema_version = %d, want %d", report.SchemaVersion, prove.JSONSchemaVersion)
	}
	if report.Summary.Total != 1 || report.Summary.Decided != 1 || report.Summary.Refuted != 0 || report.Summary.Open != 0 {
		t.Fatalf("summary = %+v", report.Summary)
	}
	if len(report.Verdicts) != 1 || report.Verdicts[0].Name != "consistency" || report.Verdicts[0].Status != prove.Decided || !report.Verdicts[0].Invariant {
		t.Fatalf("verdicts = %+v", report.Verdicts)
	}
	if report.Verdicts[0].File != path || report.Verdicts[0].Line == 0 {
		t.Errorf("expected source location attached, got file=%q line=%d", report.Verdicts[0].File, report.Verdicts[0].Line)
	}

	var jsonOut2, jsonErr2 bytes.Buffer
	code2 := oakCLI(&jsonOut2, &jsonErr2, "prove", "--explore", "--json", path)
	if code2 != 0 || jsonOut1.String() != jsonOut2.String() {
		t.Fatalf("explore --json output is not deterministic (code=%d):\n%s\nvs\n%s", code2, jsonOut1.String(), jsonOut2.String())
	}

	// Also verify package directory mode (`oak prove --explore <dir>`).
	pkgDir := writeTree(t, map[string]string{
		"oak.mod":  "module example.com/tpc\n",
		"main.oak": "package main\n" + cliTwoPhaseCommitSource(3, false),
	})
	var pkgOut, pkgErr bytes.Buffer
	if code := oakCLI(&pkgOut, &pkgErr, "prove", "--explore", pkgDir); code != 0 || !strings.Contains(pkgOut.String(), "decided   consistency:") {
		t.Fatalf("package dir --explore exit=%d\nstdout:\n%s\nstderr:\n%s", code, pkgOut.String(), pkgErr.String())
	}
}

func TestProveExploreRefutesBuggyProtocolAndReplaysInTestRunner(t *testing.T) {
	dir := t.TempDir()
	src := cliTwoPhaseCommitSource(3, true)
	path := filepath.Join(dir, "tpc3_buggy.oak")
	if err := os.WriteFile(path, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}

	// 1. Directory target for --replay-trace: writes .trace.json AND .replay.json.
	traceDir := filepath.Join(dir, "traces")
	var outBuf, errBuf bytes.Buffer
	code := oakCLI(&outBuf, &errBuf, "prove", "--explore", "--replay-trace", traceDir, path)
	if code != 1 {
		t.Fatalf("buggy 2PC --explore exit = %d, want 1\nstdout:\n%s\nstderr:\n%s", code, outBuf.String(), errBuf.String())
	}
	if !strings.Contains(outBuf.String(), "refuted   consistency:") || !strings.Contains(outBuf.String(), "oak prove: 1 refuted") {
		t.Fatalf("unexpected text output:\n%s", outBuf.String())
	}

	tracePath := filepath.Join(traceDir, "two_phase_consistency.trace.json")
	replayPath := filepath.Join(traceDir, "two_phase_consistency.replay.json")

	rawTrace, err := os.ReadFile(tracePath)
	if err != nil {
		t.Fatalf("expected emitted ExploreTrace at %s: %v", tracePath, err)
	}
	parsedTrace, err := explore.ParseExploreTrace(rawTrace)
	if err != nil {
		t.Fatalf("ParseExploreTrace: %v", err)
	}
	if !parsedTrace.Verified || parsedTrace.Verdict != explore.VerdictRefuted || len(parsedTrace.Stem) != 5 {
		t.Fatalf("unexpected parsed trace: verified=%v verdict=%s stem=%d", parsedTrace.Verified, parsedTrace.Verdict, len(parsedTrace.Stem))
	}

	// Independently verify emitted trace against checked model.
	model, err := compiler.New().WithSource(path, src).Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	if err := explore.VerifyTrace(model, parsedTrace); err != nil {
		t.Fatalf("explore.VerifyTrace failed on CLI-emitted trace: %v", err)
	}

	// Strictly decode emitted testrunner replay artifact (DisallowUnknownFields).
	art := decodeStrictTestRunnerArtifact(t, replayPath)
	if art.Test != "PropertyTwoPhase_consistency" {
		t.Fatalf("replay artifact test name = %q, want PropertyTwoPhase_consistency", art.Test)
	}
	cmds, err := explore.DecodeCommands(art.Input)
	if err != nil || len(cmds) != len(parsedTrace.Commands) {
		t.Fatalf("decoded commands len=%d err=%v, want %d", len(cmds), err, len(parsedTrace.Commands))
	}
	for i := range cmds {
		if cmds[i] != parsedTrace.Commands[i] {
			t.Fatalf("command[%d] = %+v, want %+v", i, cmds[i], parsedTrace.Commands[i])
		}
	}

	// 2. End-to-end replay in `oak test` (`testrunner.Run`) on the compiled C lane!
	// Drop our emitted .replay.json straight into testdata/oak/PropertyTwoPhase_consistency/
	// and prove that `testrunner.Run` executes its commands-v1-u32x3le payload through
	// `derive.test_decode` + `two_phase_legal` + `two_phase_next` and reproduces the
	// exact protocol consistency violation on case #1.
	replayBytes, err := os.ReadFile(replayPath)
	if err != nil {
		t.Fatal(err)
	}
	testPkgDir := writeTree(t, map[string]string{
		"tpc_test.oak": `import(std)
import(testing)

Participant: type = u8 where value < u8(3)

TwoPhase: protocol = {
  data { stages: [3]u8, votes: [3]Bool, prepared: [3]Bool, commit_sent: Bool, abort_sent: Bool }
  init { stages: [3]u8{ 0, 0, 0 }, votes: [3]Bool{ false, false, false }, prepared: [3]Bool{ false, false, false }, commit_sent: false, abort_sent: false }
  initial Working
  receives_vote(p: Participant): Working -> Working when data.prepared[u32(p)] then { data.votes[u32(p)] = true }
  decides_commit: Working -> Committed when any(data.votes) then { data.commit_sent = true }
  decides_abort: Working -> Aborted then { data.abort_sent = true }
  prepares(p: Participant): Working -> Working when data.stages[u32(p)] == u8(0) then { data.stages[u32(p)] = u8(1); data.prepared[u32(p)] = true }
  prepares(p: Participant): Committed -> Committed when data.stages[u32(p)] == u8(0) then { data.stages[u32(p)] = u8(1); data.prepared[u32(p)] = true }
  prepares(p: Participant): Aborted -> Aborted when data.stages[u32(p)] == u8(0) then { data.stages[u32(p)] = u8(1); data.prepared[u32(p)] = true }
  aborts(p: Participant): Working -> Working when data.stages[u32(p)] == u8(0) || data.abort_sent then { data.stages[u32(p)] = u8(3) }
  aborts(p: Participant): Committed -> Committed when data.stages[u32(p)] == u8(0) || data.abort_sent then { data.stages[u32(p)] = u8(3) }
  aborts(p: Participant): Aborted -> Aborted when data.stages[u32(p)] == u8(0) || data.abort_sent then { data.stages[u32(p)] = u8(3) }
  commits(p: Participant): Working -> Working when data.commit_sent then { data.stages[u32(p)] = u8(2) }
  commits(p: Participant): Committed -> Committed when data.commit_sent then { data.stages[u32(p)] = u8(2) }
  commits(p: Participant): Aborted -> Aborted when data.commit_sent then { data.stages[u32(p)] = u8(2) }
}

two_phase_step_encode: (v: TwoPhaseStep): TestCommand = derive.test_encode
two_phase_step_decode: (command: TestCommand): Option[TwoPhaseStep] = derive.test_decode

consistency_holds: (d: TwoPhaseData): Bool {
  ok: Bool = true
  i: u32 = u32(0)
  while i < u32(3) {
    k: u32 = u32(0)
    while k < u32(3) {
      ok = ok && !(d.stages[i] == u8(2) && d.stages[k] == u8(3))
      k = k + u32(1)
    }
    i = i + u32(1)
  }
  ok
}

GeneratePropertyTwoPhase_consistency: (data: []u8): () {
  // Generator required for typed-command property discovery; corpus replay supplies the trace.
}

PropertyTwoPhase_consistency: (data: []u8): () {
  count: u32 = test_command_count(data)
  store: [1]TwoPhaseData
  record: [*]TwoPhaseData = span(&store)
  record[0] = two_phase_initial_data()
  s: TwoPhaseState = two_phase_initial()
  i: u32 = u32(0)
  while i < count {
    raw: TestCommand = test_command_at(data, i)
    decoded: Option[TwoPhaseStep] = two_phase_step_decode(raw)
    step: TwoPhaseStep = decoded ? | .Some(v) => v | .None => .Decides_abort
    ok: Bool = decoded ? | .Some(v) => true | .None => false
    test_assume(ok)
    test_check(two_phase_legal(s, record[0], step), u32(9000))
    s = two_phase_next(s, record, step)
    test_check(consistency_holds(record[0]), u32(9001))
    i = i + u32(1)
  }
}
`,
		"testdata/oak/PropertyTwoPhase_consistency/counterexample.json": string(replayBytes),
	})

	cfg := testrunner.Defaults()
	cfg.Runs = 1
	cfg.Shrink = 0
	cfg.JSON = true
	var trOut, trErr bytes.Buffer
	trCode := testrunner.Run(cfg, []string{testPkgDir}, &trOut, &trErr)
	if trCode != 1 {
		t.Fatalf("testrunner replay of explore artifact exit = %d, want 1\nstdout:\n%s\nstderr:\n%s", trCode, trOut.String(), trErr.String())
	}
	var trRes testrunner.Result
	if err := json.Unmarshal(trOut.Bytes(), &trRes); err != nil {
		t.Fatalf("decode testrunner result: %v\n%s", err, trOut.String())
	}
	if trRes.Status != "fail" || trRes.Failure != "invariant:9001" || trRes.Cases != 1 {
		t.Fatalf("unexpected compiled testrunner replay result: %+v", trRes)
	}
	if len(trRes.Commands) != len(parsedTrace.Commands) {
		t.Fatalf("replayed commands len = %d, want %d", len(trRes.Commands), len(parsedTrace.Commands))
	}
	for i, c := range trRes.Commands {
		if c.Kind != parsedTrace.Commands[i].Kind || c.Target != parsedTrace.Commands[i].Target || c.Value != parsedTrace.Commands[i].Value {
			t.Fatalf("replayed command[%d] = %+v, want %+v", i, c, parsedTrace.Commands[i])
		}
	}

	// Verify strict `oak test --replay` also reproduces the saved artifact deterministically.
	replayCfg := testrunner.Defaults()
	replayCfg.Replay = trRes.Artifact
	replayCfg.JSON = true
	var repOut, repErr bytes.Buffer
	if repCode := testrunner.Run(replayCfg, []string{testPkgDir}, &repOut, &repErr); repCode != 1 {
		t.Fatalf("oak test --replay exit = %d, want 1\nstdout:\n%s\nstderr:\n%s", repCode, repOut.String(), repErr.String())
	}
	if !strings.Contains(repOut.String(), "reproduced invariant:9001") {
		t.Fatalf("expected reproduced invariant:9001, got:\n%s", repOut.String())
	}

	// 3. Single-file target for --replay-trace + --json output.
	singleTraceFile := filepath.Join(dir, "ce.json")
	var jsonOut, jsonErr bytes.Buffer
	code = oakCLI(&jsonOut, &jsonErr, "prove", "--explore", "--json", "--replay-trace", singleTraceFile, path)
	if code != 1 {
		t.Fatalf("buggy 2PC --explore --json exit = %d, want 1\nstdout:\n%s\nstderr:\n%s", code, jsonOut.String(), jsonErr.String())
	}
	var report prove.JSONReport
	if err := json.Unmarshal(jsonOut.Bytes(), &report); err != nil {
		t.Fatalf("invalid JSONReport for refuted protocol: %v\n%s", err, jsonOut.String())
	}
	if report.SchemaVersion != prove.JSONSchemaVersion || report.Summary.Refuted != 1 || len(report.Verdicts) != 1 {
		t.Fatalf("unexpected refuted JSONReport: %+v", report)
	}
	if report.Verdicts[0].Trace == nil || len(report.Verdicts[0].Trace.Actions) != 5 {
		t.Fatalf("expected 5-step trace in JSON verdict, got %+v", report.Verdicts[0].Trace)
	}
	if _, err := os.Stat(singleTraceFile); err != nil {
		t.Fatalf("expected single trace file %s: %v", singleTraceFile, err)
	}
	decodeStrictTestRunnerArtifact(t, filepath.Join(dir, "ce.replay.json"))
}

func TestProveExploreMaxStatesFailsClosed(t *testing.T) {
	dir := t.TempDir()
	path := filepath.Join(dir, "tpc3.oak")
	if err := os.WriteFile(path, []byte(cliTwoPhaseCommitSource(3, false)), 0o644); err != nil {
		t.Fatal(err)
	}

	// 2PC N=3 has 288 reachable states; bounding to 10 MUST fail closed as open (exit 1).
	var outBuf, errBuf bytes.Buffer
	code := oakCLI(&outBuf, &errBuf, "prove", "--explore", "--max-states", "10", path)
	if code != 1 {
		t.Fatalf("--max-states 10 exit = %d, want 1 (fail closed)\nstdout:\n%s\nstderr:\n%s", code, outBuf.String(), errBuf.String())
	}
	if !strings.Contains(outBuf.String(), "open      consistency:") || strings.Contains(outBuf.String(), "decided   ") || !strings.Contains(outBuf.String(), "oak prove: 1 open") {
		t.Fatalf("expected open verdict (never decided), got:\n%s", outBuf.String())
	}

	var jsonOut, jsonErr bytes.Buffer
	code = oakCLI(&jsonOut, &jsonErr, "prove", "--explore", "--max-states", "10", "--json", path)
	if code != 1 {
		t.Fatalf("--max-states 10 --json exit = %d, want 1", code)
	}
	var report prove.JSONReport
	if err := json.Unmarshal(jsonOut.Bytes(), &report); err != nil {
		t.Fatalf("invalid JSONReport: %v\n%s", err, jsonOut.String())
	}
	if report.Summary.Open != 1 || report.Summary.Decided != 0 || report.Verdicts[0].Status != prove.Open {
		t.Fatalf("expected open in JSONReport, got %+v", report)
	}

	// --max-states 0 uses DefaultMaxStates and decides 2PC N=3 cleanly.
	var defOut, defErr bytes.Buffer
	if code := oakCLI(&defOut, &defErr, "prove", "--explore", "--max-states", "0", path); code != 0 {
		t.Fatalf("--max-states 0 exit = %d, want 0\nstdout:\n%s\nstderr:\n%s", code, defOut.String(), defErr.String())
	}

	// Even a bare protocol without invariants must fail closed when truncated.
	barePath := filepath.Join(dir, "bare.oak")
	const bareSrc = `
Counter: protocol = {
  data { x: u8 }
  init { x: u8(0) }
  initial Run
  inc: Run -> Run when data.x < u8(50) then { data.x = data.x + u8(1) }
}
main: (): i32 = 0
`
	if err := os.WriteFile(barePath, []byte(bareSrc), 0o644); err != nil {
		t.Fatal(err)
	}
	var bareOut, bareErr bytes.Buffer
	if code := oakCLI(&bareOut, &bareErr, "prove", "--explore", "--max-states", "10", barePath); code != 1 || !strings.Contains(bareOut.String(), "open      Counter:") {
		t.Fatalf("bare truncated protocol: exit=%d stdout=%q stderr=%q", code, bareOut.String(), bareErr.String())
	}
}

func TestProveExploreDeadlockAndLiveness(t *testing.T) {
	dir := t.TempDir()

	// 1. Planted ABBA deadlock caught with --deadlock, exit 1, and verified trace.
	const abbaSrc = `
ABBA: protocol = {
  data { lock_a: Bool, lock_b: Bool, pc0: u8, pc1: u8 }
  init { lock_a: false, lock_b: false, pc0: u8(0), pc1: u8(0) }
  initial Run
  p0_take_a: Run -> Run when data.pc0 == u8(0) && !data.lock_a then { data.lock_a = true; data.pc0 = u8(1) }
  p0_take_b: Run -> Run when data.pc0 == u8(1) && !data.lock_b then { data.lock_b = true; data.pc0 = u8(2) }
  p0_release: Run -> Run when data.pc0 == u8(2) then { data.lock_a = false; data.lock_b = false; data.pc0 = u8(0) }
  p1_take_b: Run -> Run when data.pc1 == u8(0) && !data.lock_b then { data.lock_b = true; data.pc1 = u8(1) }
  p1_take_a: Run -> Run when data.pc1 == u8(1) && !data.lock_a then { data.lock_a = true; data.pc1 = u8(2) }
  p1_release: Run -> Run when data.pc1 == u8(2) then { data.lock_a = false; data.lock_b = false; data.pc1 = u8(0) }
}
main: (): i32 = 0
`
	abbaPath := filepath.Join(dir, "abba.oak")
	if err := os.WriteFile(abbaPath, []byte(abbaSrc), 0o644); err != nil {
		t.Fatal(err)
	}
	deadlockTraces := filepath.Join(dir, "deadlock_traces")
	var dlOut, dlErr bytes.Buffer
	code := oakCLI(&dlOut, &dlErr, "prove", "--explore", "--deadlock", "--replay-trace", deadlockTraces, abbaPath)
	if code != 1 {
		t.Fatalf("ABBA --deadlock exit = %d, want 1\nstdout:\n%s\nstderr:\n%s", code, dlOut.String(), dlErr.String())
	}
	wantDeadlockRow := compiler.ProtocolPrefix("ABBA") + "_deadlock_free"
	if !strings.Contains(dlOut.String(), "refuted   "+wantDeadlockRow+":") {
		t.Fatalf("expected %s refuted, got:\n%s", wantDeadlockRow, dlOut.String())
	}
	dlTraceBytes, err := os.ReadFile(filepath.Join(deadlockTraces, wantDeadlockRow+".trace.json"))
	if err != nil {
		t.Fatal(err)
	}
	dlTrace, err := explore.ParseExploreTrace(dlTraceBytes)
	if err != nil {
		t.Fatal(err)
	}
	abbaModel, err := compiler.New().WithSource(abbaPath, abbaSrc).Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	if err := explore.VerifyTrace(abbaModel, dlTrace); err != nil {
		t.Fatalf("VerifyTrace(ABBA deadlock) failed: %v", err)
	}
	if len(dlTrace.Stem) != 2 {
		t.Errorf("ABBA shortest deadlock trace len = %d, want 2", len(dlTrace.Stem))
	}
	decodeStrictTestRunnerArtifact(t, filepath.Join(deadlockTraces, wantDeadlockRow+".replay.json"))

	// 2. Fair Peterson (decided safety, deadlock-free, liveness) vs Unfair Peterson (refuted lasso).
	petersonSrc := func(fairExit1 bool) string {
		extra := ""
		if fairExit1 {
			extra = "  fair exit1\n"
		}
		return fmt.Sprintf(`
Peterson: protocol = {
  data { flag0: Bool, flag1: Bool, turn: u8, pc0: u8, pc1: u8 }
  init { flag0: false, flag1: false, turn: u8(0), pc0: u8(0), pc1: u8(0) }
  initial Run
  want0: Run -> Run when data.pc0 == u8(0) then { data.flag0 = true; data.pc0 = u8(1) }
  yield0: Run -> Run when data.pc0 == u8(1) then { data.turn = u8(1); data.pc0 = u8(2) }
  enter0: Run -> Run when data.pc0 == u8(2) && (!data.flag1 || data.turn == u8(0)) then { data.pc0 = u8(3) }
  exit0: Run -> Run when data.pc0 == u8(3) then { data.flag0 = false; data.pc0 = u8(0) }
  want1: Run -> Run when data.pc1 == u8(0) then { data.flag1 = true; data.pc1 = u8(1) }
  yield1: Run -> Run when data.pc1 == u8(1) then { data.turn = u8(0); data.pc1 = u8(2) }
  enter1: Run -> Run when data.pc1 == u8(2) && (!data.flag0 || data.turn == u8(1)) then { data.pc1 = u8(3) }
  exit1: Run -> Run when data.pc1 == u8(3) then { data.flag1 = false; data.pc1 = u8(0) }
  fair yield0
  fair enter0
  fair exit0
  fair yield1
  fair enter1
%s  eventually data.pc0 == u8(1) -> data.pc0 == u8(3)
  eventually data.pc1 == u8(1) -> data.pc1 == u8(3)
}
mutex: invariant (s: PetersonState, d: PetersonData) { !(d.pc0 == u8(3) && d.pc1 == u8(3)) }
main: (): i32 = 0
`, extra)
	}

	fairPath := filepath.Join(dir, "peterson_fair.oak")
	if err := os.WriteFile(fairPath, []byte(petersonSrc(true)), 0o644); err != nil {
		t.Fatal(err)
	}
	var fairOut, fairErr bytes.Buffer
	if code := oakCLI(&fairOut, &fairErr, "prove", "--explore", "--deadlock", "--json", fairPath); code != 0 {
		t.Fatalf("fair Peterson exit = %d, want 0\nstdout:\n%s\nstderr:\n%s", code, fairOut.String(), fairErr.String())
	}
	var fairRep prove.JSONReport
	if err := json.Unmarshal(fairOut.Bytes(), &fairRep); err != nil {
		t.Fatal(err)
	}
	if fairRep.Summary.Total != 4 || fairRep.Summary.Decided != 4 {
		t.Fatalf("fair Peterson summary = %+v, want 4 decided (mutex, deadlock_free, live1, live2)", fairRep.Summary)
	}

	unfairSource := petersonSrc(false)
	unfairPath := filepath.Join(dir, "peterson_unfair.oak")
	if err := os.WriteFile(unfairPath, []byte(unfairSource), 0o644); err != nil {
		t.Fatal(err)
	}
	lassoTraces := filepath.Join(dir, "lasso_traces")
	var unfairOut, unfairErr bytes.Buffer
	if code := oakCLI(&unfairOut, &unfairErr, "prove", "--explore", "--replay-trace", lassoTraces, unfairPath); code != 1 {
		t.Fatalf("unfair Peterson exit = %d, want 1\nstdout:\n%s\nstderr:\n%s", code, unfairOut.String(), unfairErr.String())
	}
	lassoBytes, err := os.ReadFile(filepath.Join(lassoTraces, "peterson_live1.trace.json"))
	if err != nil {
		t.Fatal(err)
	}
	lassoTrace, err := explore.ParseExploreTrace(lassoBytes)
	if err != nil {
		t.Fatal(err)
	}
	unfairModel, err := compiler.New().WithSource(unfairPath, unfairSource).Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	if err := explore.VerifyTrace(unfairModel, lassoTrace); err != nil {
		t.Fatalf("VerifyTrace(Peterson liveness lasso) failed: %v", err)
	}
	decodeStrictTestRunnerArtifact(t, filepath.Join(lassoTraces, "peterson_live1.replay.json"))
}

func TestProveExploreValidationAndErrors(t *testing.T) {
	dir := t.TempDir()
	validPath := filepath.Join(dir, "tpc.oak")
	if err := os.WriteFile(validPath, []byte(cliTwoPhaseCommitSource(3, false)), 0o644); err != nil {
		t.Fatal(err)
	}
	brokenPath := filepath.Join(dir, "broken.oak")
	if err := os.WriteFile(brokenPath, []byte("main: (): i32 = true\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	noProtoPath := filepath.Join(dir, "noproto.oak")
	if err := os.WriteFile(noProtoPath, []byte("main: (): i32 = 0\n"), 0o644); err != nil {
		t.Fatal(err)
	}

	// Usage / compile errors must exit 2.
	for _, tc := range []struct {
		name string
		args []string
		want string
	}{
		{"deadlock_without_explore", []string{"prove", "--deadlock", validPath}, "require --explore"},
		{"replay_trace_without_explore", []string{"prove", "--replay-trace", filepath.Join(dir, "t.json"), validPath}, "require --explore"},
		{"max_states_without_explore", []string{"prove", "--max-states", "10", validPath}, "require --explore"},
		{"negative_max_states", []string{"prove", "--explore", "--max-states", "-1", validPath}, "invalid --max-states"},
		{"explore_with_certify", []string{"prove", "--explore", "--certify", "consistency", validPath}, "usage: oak prove --explore"},
		{"explore_with_solver_go", []string{"prove", "--explore", "--solver", "go", validPath}, "usage: oak prove --explore"},
		{"compile_error", []string{"prove", "--explore", brokenPath}, "oak prove:"},
		{"missing_file", []string{"prove", "--explore", filepath.Join(dir, "missing.oak")}, "oak prove:"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			var out, diag bytes.Buffer
			code := oakCLI(&out, &diag, tc.args...)
			if code != 2 || !strings.Contains(diag.String(), tc.want) {
				t.Fatalf("%v: exit=%d want 2; stdout=%q stderr=%q (want %q)", tc.args, code, out.String(), diag.String(), tc.want)
			}
		})
	}

	// File with no protocols exits 0 with valid empty JSON report.
	var emptyOut, emptyErr bytes.Buffer
	if code := oakCLI(&emptyOut, &emptyErr, "prove", "--explore", "--json", noProtoPath); code != 0 {
		t.Fatalf("no-protocol --json exit=%d stderr=%q", code, emptyErr.String())
	}
	var emptyRep prove.JSONReport
	if err := json.Unmarshal(emptyOut.Bytes(), &emptyRep); err != nil || emptyRep.SchemaVersion != prove.JSONSchemaVersion || emptyRep.Summary.Total != 0 {
		t.Fatalf("unexpected empty JSON report: %+v err=%v", emptyRep, err)
	}
}

func TestProveExploreTimeoutExit124(t *testing.T) {
	dir := t.TempDir()
	path := filepath.Join(dir, "tpc5.oak")
	if err := os.WriteFile(path, []byte(cliTwoPhaseCommitSource(5, false)), 0o644); err != nil {
		t.Fatal(err)
	}
	exe, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command(exe, "prove", "--explore", "--timeout", "1ms", path)
	var stdout, stderr bytes.Buffer
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr
	err = cmd.Run()
	exitErr, ok := err.(*exec.ExitError)
	if !ok || exitErr.ExitCode() != proveTimeoutStatus {
		t.Fatalf("expected timeout exit %d, got err=%v stdout=%q stderr=%q", proveTimeoutStatus, err, stdout.String(), stderr.String())
	}
	if stdout.Len() != 0 {
		t.Errorf("expected empty stdout on timeout, got %q", stdout.String())
	}
	if !strings.Contains(stderr.String(), "oak prove: no verdict within 1ms (--timeout)") {
		t.Errorf("expected timeout diagnostic on stderr, got %q", stderr.String())
	}
}
