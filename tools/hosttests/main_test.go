package main

import (
	"go/ast"
	"go/parser"
	"go/token"
	"strings"
	"testing"
)

const fixture = "package fixture\n\nimport (\n\t\"runtime\"\n\t\"testing\"\n)\n\n" +
	"func requireArm64Host(t *testing.T) {\n\tif runtime.GOARCH != \"arm64\" {\n\t\tt.Skip(\"arm64 only\")\n\t}\n}\n\n" +
	"func requireDarwinArm64Host(t *testing.T) {}\n\n" +
	// A toolchain gate refines a host gate; clang alone does not select a
	// test, because the x86-64 shards run it too.
	"func requireClang(t *testing.T) {}\n\n" +
	// A package helper that skips on the host is a gate; one that only
	// branches on it is not.
	"func skipOffDarwin(t *testing.T) {\n\tif runtime.GOOS != \"darwin\" {\n\t\tt.Skipf(\"darwin only\")\n\t}\n}\n\n" +
	"func pickLane() string {\n\tif runtime.GOARCH == \"arm64\" {\n\t\treturn \"native\"\n\t}\n\treturn \"qemu\"\n}\n\n" +
	"func buildNative(t *testing.T) { requireDarwinArm64Host(t) }\n\n" +
	"func TestDirect(t *testing.T) { requireArm64Host(t) }\n\n" +
	"func TestClangToolchain(t *testing.T) { requireArm64Host(t); requireClang(t) }\n\n" +
	"func TestClangAlone(t *testing.T) { requireClang(t) }\n\n" +
	"func TestThroughHelper(t *testing.T) { buildNative(t) }\n\n" +
	"func TestThroughSkippingHelper(t *testing.T) { skipOffDarwin(t) }\n\n" +
	"func TestBranchingHelperOnly(t *testing.T) { _ = pickLane() }\n\n" +
	"func TestOwnComparison(t *testing.T) {\n\tt.Run(\"sub\", func(t *testing.T) {\n\t\tif \"arm64\" != runtime.GOARCH {\n\t\t\tt.Skip()\n\t\t}\n\t})\n}\n\n" +
	// A raw string whose lines start with a closing brace, before the gate:
	// a line-based scan ends the function there and misses the gate.
	"func TestRawStringBeforeGate(t *testing.T) {\n\t_ = `\nfunction f() {\n}\n`\n\tif runtime.GOOS == \"darwin\" {\n\t\treturn\n\t}\n}\n\n" +
	"func TestOtherOS(t *testing.T) {\n\tif runtime.GOOS == \"windows\" {\n\t\tt.Skip()\n\t}\n}\n\n" +
	// Skipping on macOS needs another system, not macOS: not host-gated.
	"func TestSkipsOnDarwin(t *testing.T) {\n\tif runtime.GOOS == \"darwin\" {\n\t\tt.Skip(\"needs an ELF toolchain\")\n\t}\n}\n\n" +
	// Either side of || states a need; a conjunction states none.
	"func TestLinuxOrDarwinArm64(t *testing.T) {\n\tif runtime.GOARCH != \"arm64\" || (runtime.GOOS != \"linux\" && runtime.GOOS != \"darwin\") {\n\t\tt.Skip()\n\t}\n}\n\n" +
	"func TestArm64OffDarwin(t *testing.T) {\n\trequireArm64Host(t)\n\tif runtime.GOOS == \"darwin\" {\n\t\tt.Skip()\n\t}\n}\n\n" +
	"func TestUngated(t *testing.T) {}\n\n" +
	"func Testlowercase(t *testing.T) { requireArm64Host(t) }\n\n" +
	"func TestMain(m *testing.M) {}\n\n" +
	"func BenchmarkGated(b *testing.B) { requireArm64Host(nil) }\n"

func TestGatedTests(t *testing.T) {
	f, err := parser.ParseFile(token.NewFileSet(), "fixture_test.go", fixture, parser.SkipObjectResolution)
	if err != nil {
		t.Fatal(err)
	}
	got := gatedTests([]*ast.File{f})
	want := map[string]gate{
		"TestDirect":                gateArm64,
		"TestClangToolchain":        gateArm64 | gateClang,
		"TestThroughHelper":         gateArm64 | gateDarwin,
		"TestThroughSkippingHelper": gateDarwin,
		"TestOwnComparison":         gateArm64,
		"TestRawStringBeforeGate":   gateDarwin,
		"TestLinuxOrDarwinArm64":    gateArm64,
		"TestArm64OffDarwin":        gateArm64 | gateNotDarwin,
	}
	for name, g := range want {
		if got[name] != g {
			t.Errorf("%s: gates %q, want %q", name, got[name], g)
		}
	}
	for name := range got {
		if _, ok := want[name]; !ok {
			t.Errorf("%s selected with gates %q; it runs on every host", name, got[name])
		}
	}
}

func TestGateString(t *testing.T) {
	if s := (gateArm64 | gateDarwin | gateSME | gateClang).String(); s != "arm64,darwin,sme,clang" {
		t.Fatalf("got %q", s)
	}
	if s := gate(0).String(); s != "" {
		t.Fatalf("empty gate printed %q", s)
	}
}

// The repository's inventory must keep finding the tests the arm64 jobs
// exist for; a parser or naming change must not empty it silently.
func TestRepositoryInventory(t *testing.T) {
	dirs := []string{"../..", "../../asm", "../../compiler", "../../testrunner"}
	inventory, err := inventoryOf(dirs)
	if err != nil {
		t.Fatal(err)
	}
	for dir, name := range map[string]string{
		"../..":            "TestWasmSolverBackendAgreement",
		"../../asm":        "TestWriteExecutableDarwinRuns",
		"../../compiler":   "TestE2ENativeDarwinExecutable",
		"../../testrunner": "TestDispatchClaimsAreChecked",
	} {
		if inventory[dir][name] == 0 {
			t.Errorf("%s: %s is no longer selected", dir, name)
		}
	}
	if g := inventory["../../compiler"]["TestE2EStdlibCmpIsBranchFreeOnArm64"]; g != gateArm64|gateClang {
		t.Errorf("compiler: TestE2EStdlibCmpIsBranchFreeOnArm64 has gates %s, want arm64,clang", g)
	}
	if n := len(inventory["../../compiler"]); n < 150 {
		t.Errorf("compiler: only %d host-gated tests found", n)
	}
	for name := range excluded {
		for _, tests := range inventory {
			if tests[name] != 0 {
				t.Errorf("excluded test %s is still selected", name)
			}
		}
	}
	seen := make(map[string]bool)
	for index := uint(0); index < 4; index++ {
		selected, err := shardInventory(inventory, index, 4)
		if err != nil {
			t.Fatal(err)
		}
		for dir, tests := range selected {
			for name, gates := range tests {
				key := dir + "/" + name
				if seen[key] || inventory[dir][name] != gates {
					t.Fatalf("duplicate or changed host test %s", key)
				}
				seen[key] = true
			}
		}
	}
	for dir, tests := range inventory {
		for name := range tests {
			if !seen[dir+"/"+name] {
				t.Fatalf("missing host test %s/%s", dir, name)
			}
		}
	}
	for _, shard := range [][2]uint{{0, 0}, {4, 4}} {
		if _, err := shardInventory(inventory, shard[0], shard[1]); err == nil {
			t.Fatalf("accepted invalid shard %v", shard)
		}
	}
}

func results(actions map[string]string) map[string]*result {
	out := map[string]*result{}
	for name, action := range actions {
		out[name] = &result{action: action}
	}
	return out
}

// judge fails a run on a new failure, a missing result, a skip on a host
// that satisfies the test's gates, a subtest skip on a host that satisfies
// its parent's gates, or an exit no failure explains; a known failure, a
// skip for a gate the host lacks, and a subtest skip for a gate its parent
// lacks pass.
func TestJudge(t *testing.T) {
	const known = "TestKnownFailure"
	allowlist := map[string]string{known: "test fixture"}
	tests := map[string]gate{
		"TestPass": gateArm64, "TestDarwinOnly": gateArm64 | gateDarwin, known: gateArm64,
	}
	names := sortedKeys(tests)
	linux := gateArm64 | gateNotDarwin
	darwin := gateArm64 | gateDarwin
	var sink strings.Builder
	for _, c := range []struct {
		name    string
		actions map[string]string
		host    gate
		exited  bool
		ok      bool
	}{
		{"all pass", map[string]string{"TestPass": "pass", "TestDarwinOnly": "pass", known: "pass"}, darwin, false, true},
		{"known failure explains the exit", map[string]string{"TestPass": "pass", "TestDarwinOnly": "pass", known: "fail"}, darwin, true, true},
		{"new failure", map[string]string{"TestPass": "fail", "TestDarwinOnly": "pass", known: "pass"}, darwin, true, false},
		{"darwin test skips on linux", map[string]string{"TestPass": "pass", "TestDarwinOnly": "skip", known: "pass"}, linux, false, true},
		{"darwin test skips on darwin", map[string]string{"TestPass": "pass", "TestDarwinOnly": "skip", known: "pass"}, darwin, false, false},
		{"missing result", map[string]string{"TestPass": "pass", known: "pass"}, darwin, false, false},
		{"unexplained exit", map[string]string{"TestPass": "pass", "TestDarwinOnly": "pass", known: "pass"}, darwin, true, false},
		{"subtest skip on its own host", map[string]string{"TestPass": "pass", "TestPass/lane": "skip", "TestDarwinOnly": "pass", known: "pass"}, darwin, false, false},
		{"subtest skip for a gate the host lacks", map[string]string{"TestPass": "pass", "TestDarwinOnly": "pass", "TestDarwinOnly/lane": "skip", known: "pass"}, linux, false, true},
	} {
		if v := judge(&sink, names, tests, results(c.actions), allowlist, nil, c.host, c.exited); v.ok != c.ok {
			t.Errorf("%s: ok = %v, want %v", c.name, v.ok, c.ok)
		}
	}
}

// A skipped subtest fails the run when its selected parent's gates are
// satisfied here; on a host that lacks the parent's gate it stays a report.
// Top-level skips keep their own behavior.
func TestJudgeSubtestSkipGuard(t *testing.T) {
	tests := map[string]gate{
		"TestEligible":   gateArm64,
		"TestIneligible": gateArm64 | gateDarwin,
	}
	host := gateArm64 | gateNotDarwin
	for _, c := range []struct {
		name    string
		actions map[string]string
		ok      bool
	}{
		{"eligible-host subtest skip fails", map[string]string{"TestEligible": "pass", "TestEligible/lane": "skip", "TestIneligible": "pass"}, false},
		{"ineligible-host subtest skip allowed", map[string]string{"TestEligible": "pass", "TestIneligible": "pass", "TestIneligible/lane": "skip"}, true},
		{"non-subtest skip on an eligible host still fails", map[string]string{"TestEligible": "skip", "TestIneligible": "pass"}, false},
		{"non-subtest skip on an ineligible host is allowed", map[string]string{"TestEligible": "pass", "TestIneligible": "skip"}, true},
	} {
		var report strings.Builder
		if v := judge(&report, sortedKeys(tests), tests, results(c.actions), nil, nil, host, false); v.ok != c.ok {
			t.Errorf("%s: ok = %v, want %v\n%s", c.name, v.ok, c.ok, report.String())
		}
	}
}

// An inventoried subtest skip is a pre-existing coverage gap: it stays
// visible in the report without failing the run. Any other own-host
// subtest skip still fails.
func TestJudgeKnownSubtestSkip(t *testing.T) {
	tests := map[string]gate{"TestEligible": gateArm64}
	knownSubSkips := map[string]string{
		"TestEligible/native": "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	}
	for _, c := range []struct {
		name    string
		actions map[string]string
		ok      bool
		known   int
	}{
		{"known subtest skip passes", map[string]string{"TestEligible": "pass", "TestEligible/native": "skip"}, true, 1},
		{"unknown subtest skip still fails", map[string]string{"TestEligible": "pass", "TestEligible/other": "skip"}, false, 0},
	} {
		var report strings.Builder
		v := judge(&report, []string{"TestEligible"}, tests, results(c.actions), nil, knownSubSkips, gateArm64, false)
		if v.ok != c.ok {
			t.Errorf("%s: ok = %v, want %v\n%s", c.name, v.ok, c.ok, report.String())
		}
		if len(v.knownSubSkips) != c.known {
			t.Errorf("%s: %d known subtest skips, want %d\n%s", c.name, len(v.knownSubSkips), c.known, report.String())
		}
		if c.known == 1 {
			want := "known subtest skip TestEligible/native (native backend lowers no body of this program on arm64 (pre-existing coverage gap))"
			if !strings.Contains(report.String(), want) {
				t.Errorf("%s: report lacks %q:\n%s", c.name, want, report.String())
			}
		}
		if !c.ok && !strings.Contains(report.String(), "SUBTEST SKIPPED ON ITS OWN HOST TestEligible/other") {
			t.Errorf("%s: report lacks the unknown skip:\n%s", c.name, report.String())
		}
	}
}

// A failing subtest's assertion output must reach the package report:
// go test -json attributes it to the subtest, not the top-level test.
func TestJudgeReportsFailedSubtestOutput(t *testing.T) {
	tests := map[string]gate{"TestAtomic": gateArm64}
	got := results(map[string]string{
		"TestAtomic":         "fail",
		"TestAtomic/armv8.0": "fail",
		"TestAtomic/armv8.1": "pass",
	})
	got["TestAtomic"].output.WriteString("--- FAIL: TestAtomic (0.10s)\n")
	got["TestAtomic/armv8.0"].output.WriteString("    atomic_test.go:147: no ldaxr in body\n")
	got["TestAtomic/armv8.1"].output.WriteString("    passing subtest noise\n")
	var report strings.Builder
	if v := judge(&report, []string{"TestAtomic"}, tests, got, nil, nil, gateArm64, true); v.ok {
		t.Fatal("judge passed a failing test")
	}
	if !strings.Contains(report.String(), "no ldaxr in body") {
		t.Fatalf("report lost the subtest assertion:\n%s", report.String())
	}
	if strings.Contains(report.String(), "passing subtest noise") {
		t.Fatalf("report includes a passing subtest:\n%s", report.String())
	}
}

// A clang-gated test skips cleanly on an arm64 host whose C compiler is not
// clang; a skip on a clang host is still a violation.
func TestJudgeClangGate(t *testing.T) {
	tests := map[string]gate{"TestClangCodegen": gateArm64 | gateClang}
	names := []string{"TestClangCodegen"}
	clangHost := gateArm64 | gateNotDarwin | gateClang
	for _, c := range []struct {
		name   string
		action string
		host   gate
		ok     bool
	}{
		{"skip without clang", "skip", gateArm64 | gateNotDarwin, true},
		{"skip with clang", "skip", clangHost, false},
		{"pass with clang", "pass", clangHost, true},
	} {
		var report strings.Builder
		got := map[string]*result{"TestClangCodegen": {action: c.action}}
		if v := judge(&report, names, tests, got, nil, nil, c.host, false); v.ok != c.ok {
			t.Errorf("%s: ok = %v, want %v\n%s", c.name, v.ok, c.ok, report.String())
		}
	}
}

// TestJudgeShowsWhereAnUnfinishedTestStopped checks the report of a package
// that ran out of time: the test that started and never finished prints the
// tail of its output, where go test puts the timeout panic and its list of
// running tests; a test that never started says so.
func TestJudgeShowsWhereAnUnfinishedTestStopped(t *testing.T) {
	tests := map[string]gate{"TestSlow": gateArm64, "TestQueued": gateArm64, "TestPass": gateArm64}
	running := &result{}
	running.output.WriteString("=== RUN   TestSlow\n" + strings.Repeat("progress\n", 100) + "panic: test timed out after 2h0m0s\n\trunning tests:\n\t\tTestSlow (1h59m)\n")
	got := map[string]*result{"TestSlow": running, "TestPass": {action: "pass"}}
	var report strings.Builder
	if v := judge(&report, sortedKeys(tests), tests, got, nil, nil, gateArm64, true); v.ok {
		t.Fatal("an unfinished test fails the run")
	}
	text := report.String()
	for _, want := range []string{"INTERRUPTED TestSlow: started without a final result", "panic: test timed out after 2h0m0s", "TestSlow (1h59m)", "NO RESULT TestQueued: selected but never reported"} {
		if !strings.Contains(text, want) {
			t.Errorf("report lacks %q:\n%s", want, text)
		}
	}
	if strings.Count(text, "progress") > unfinishedTail {
		t.Errorf("the report shows only the tail of the output:\n%s", text)
	}
}

func TestInterruptedRunnerPrintsActiveTestOutput(t *testing.T) {
	tests := map[string]gate{"TestActive": gateArm64, "TestPending": gateArm64}
	active := &result{}
	active.output.WriteString("compiling instruction corpus\n")
	var log strings.Builder
	v := judge(&log, sortedKeys(tests), tests, map[string]*result{"TestActive": active}, nil, nil, gateArm64, true)
	if v.ok || !v.unexplainedExit {
		t.Fatalf("interrupted package verdict: %+v", v)
	}
	for _, want := range []string{"INTERRUPTED TestActive", "compiling instruction corpus", "NO RESULT TestPending"} {
		if !strings.Contains(log.String(), want) {
			t.Errorf("missing %q in %q", want, log.String())
		}
	}
}
