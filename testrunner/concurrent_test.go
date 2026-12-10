package testrunner

import (
	"bytes"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// The concurrent tests of docs/spec/110-testing.md, "Concurrent tests": a
// declaration of thread bodies that oak test explores on the checked
// interpreter, beside the package's ordinary tests in the native harness.
const concurrentPackage = `flag: [1]Atomic[u32]
data: [1]u32
counter: [1]Atomic[u32]

two: (): Bool = atomic_load_relaxed(counter[0]) == u32(2)

main: (): i32 = 0
`

const concurrentTests = `import(testing)

ReleaseAcquire: concurrent {
  setup { data[0] = u32(0) }
  thread {
    data[0] = u32(42)
    atomic_store_release(flag[0], u32(1))
  }
  thread {
    seen: u32 = atomic_load_acquire(flag[0])
    seen == u32(1) ? { assert(data[0] == u32(42)) }
  }
}

Relaxed: concurrent {
  thread {
    data[0] = u32(42)
    atomic_store_relaxed(flag[0], u32(1))
  }
  thread {
    seen: u32 = atomic_load_relaxed(flag[0])
    seen == u32(1) ? { assert(data[0] == u32(42)) }
  }
}

LostUpdate: concurrent {
  thread {
    v: u32 = atomic_load_relaxed(counter[0])
    atomic_store_relaxed(counter[0], v + u32(1))
  }
  thread {
    v: u32 = atomic_load_relaxed(counter[0])
    atomic_store_relaxed(counter[0], v + u32(1))
  }
  check { two() }
}

TestPlain: (): () {
  test_check(true, u32(1))
}
`

func writeConcurrentPackage(t *testing.T, tests string) string {
	t.Helper()
	dir := t.TempDir()
	for name, body := range map[string]string{"handoff.oak": concurrentPackage, "handoff_test.oak": tests} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(body), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	return dir
}

func TestConcurrentTestsRun(t *testing.T) {
	dir := writeConcurrentPackage(t, concurrentTests)
	var stdout, stderr bytes.Buffer
	code := Main([]string{dir}, &stdout, &stderr)
	out := stdout.String()
	if code != 1 {
		t.Fatalf("exit %d, want 1 (two concurrent tests fail)\n%s%s", code, out, stderr.String())
	}
	for _, want := range []string{
		"PASS " + dir + "/ReleaseAcquire (",
		"FAIL " + dir + "/Relaxed (1 execution, 2 threads, preemption bound 2, stale-read bound 1)",
		"data race: thread 0 write at handoff_test.oak:17:",
		"FAIL " + dir + "/LostUpdate (",
		"check: check() returned false after every thread finished",
		"thread 1: atomic_store_relaxed at handoff_test.oak:",
		"PASS " + dir + "/TestPlain (1 cases",
	} {
		if !strings.Contains(out, want) {
			t.Errorf("missing %q in:\n%s", want, out)
		}
	}
	if strings.Contains(out, "__oak_concurrent_") {
		t.Errorf("a report names a generated function:\n%s", out)
	}
}

// The bounds decide what an execution may do. With neither a preemption
// nor a stale read, the lost update needs a thread switched away from
// mid-increment, so every execution keeps both increments.
func TestConcurrentPreemptionBound(t *testing.T) {
	dir := writeConcurrentPackage(t, concurrentTests)
	var stdout, stderr bytes.Buffer
	Main([]string{"--run", "^LostUpdate$", "--preemptions", "0", "--stale-reads", "0", dir}, &stdout, &stderr)
	if out := stdout.String(); !strings.Contains(out, "PASS "+dir+"/LostUpdate (") || !strings.Contains(out, "preemption bound 0, stale-read bound 0)") {
		t.Fatalf("with --preemptions 0 --stale-reads 0:\n%s%s", out, stderr.String())
	}
}

// Weak memory loses the update without a preemption: the second thread's
// relaxed load may read the initial value after the first thread's store.
// The two sequentially consistent orders run first, so the third execution
// is the one with the stale read.
func TestConcurrentStaleReads(t *testing.T) {
	dir := writeConcurrentPackage(t, concurrentTests)
	var stdout, stderr bytes.Buffer
	Main([]string{"--run", "^LostUpdate$", "--preemptions", "0", dir}, &stdout, &stderr)
	out := stdout.String()
	for _, want := range []string{
		"FAIL " + dir + "/LostUpdate (3 executions, 2 threads, preemption bound 0, stale-read bound 1)",
		"thread 1: atomic_load_relaxed at handoff_test.oak:32:",
		"reads the initial value 0, not the latest store",
	} {
		if !strings.Contains(out, want) {
			t.Errorf("missing %q in:\n%s%s", want, out, stderr.String())
		}
	}
}

// A package of concurrent tests alone builds no native harness.
func TestConcurrentTestsAlone(t *testing.T) {
	alone := strings.SplitN(concurrentTests, "Relaxed: concurrent", 2)[0]
	dir := writeConcurrentPackage(t, alone)
	var stdout, stderr bytes.Buffer
	if code := Main([]string{dir}, &stdout, &stderr); code != 0 || !strings.Contains(stdout.String(), "PASS "+dir+"/ReleaseAcquire (") {
		t.Fatalf("exit %d:\n%s%s", code, stdout.String(), stderr.String())
	}
}

func TestConcurrentTestsList(t *testing.T) {
	dir := writeConcurrentPackage(t, concurrentTests)
	var stdout, stderr bytes.Buffer
	Main([]string{"--list", "--json", dir}, &stdout, &stderr)
	if out := stdout.String(); !strings.Contains(out, `"name":"Relaxed"`) || !strings.Contains(out, `"kind":"concurrent"`) || !strings.Contains(out, `"threads":2`) {
		t.Fatalf("--list --json:\n%s", out)
	}
}

// TestConcurrentExecutionBound pins --max-executions: a concurrent test
// stops at the configured number of explored executions and says so,
// which is what keeps the race-enabled sync example within a runner's
// memory.
func TestConcurrentExecutionBound(t *testing.T) {
	dir := writeConcurrentPackage(t, concurrentTests)
	var stdout, stderr bytes.Buffer
	code := Main([]string{"--run", "^ReleaseAcquire$", "--max-executions", "2", dir}, &stdout, &stderr)
	if code != 0 {
		t.Fatalf("exit %d:\n%s%s", code, stdout.String(), stderr.String())
	}
	if out := stdout.String(); !strings.Contains(out, "PASS "+dir+"/ReleaseAcquire (2 executions,") ||
		!strings.Contains(out, "stopped after 2 executions, the bound on executions") {
		t.Fatalf("--max-executions 2:\n%s%s", out, stderr.String())
	}
}
