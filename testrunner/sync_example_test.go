package testrunner

import (
	"bytes"
	"path/filepath"
	"strings"
	"testing"
)

// The bundled simulations of the sync step machines (examples/sync: the
// machines of stdlib/sync.oak driven one instruction at a time through
// syncsim, the tape choosing the interleaving, the sleeper a wake unparks
// and spurious returns) must pass under the runner. The `--cover` classes
// keep the scenarios honest: a run counts only if parks (810), commits
// declined because a wake came first (811), wakes that found nobody (812)
// and injected spurious returns (813) were each reached, so a schedule
// generator that never got a waiter as far as the parking protocol would
// fail here rather than pass vacuously.
func TestSyncExample(t *testing.T) {
	dir := filepath.Join("..", "examples", "sync")
	var stdout, stderr bytes.Buffer
	code := Main([]string{"--runs", "200", "--max-bytes", "2048", "--timeout", "60s", "--cover", "810:20,811:5,812:5,813:2", dir}, &stdout, &stderr)
	if code != 0 {
		t.Fatalf("oak test examples/sync exited %d\nstdout:\n%s\nstderr:\n%s", code, stdout.String(), stderr.String())
	}
	for _, name := range []string{
		"TestMutexParkAndWake", "TestMutexWakeBeforeCommit", "TestSemaphoreWideWaiterDoesNotAbsorbWake",
		"PropertyMutexInterleavings", "PropertySemaphoreInterleavings", "PropertyRwMutexInterleavings",
		"PropertyOnceInterleavings", "PropertyWaitGroupInterleavings", "PropertyEventInterleavings",
	} {
		if !strings.Contains(stdout.String(), "PASS ") || !strings.Contains(stdout.String(), name+" (") {
			t.Fatalf("expected PASS for %s in:\n%s", name, stdout.String())
		}
	}
	if strings.Contains(stdout.String(), "FAIL ") || strings.Contains(stdout.String(), "ERROR ") {
		t.Fatalf("a sync simulation did not pass:\n%s", stdout.String())
	}
}
