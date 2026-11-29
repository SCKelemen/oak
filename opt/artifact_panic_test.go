package opt

import (
	"context"
	"strings"
	"sync/atomic"
	"testing"

	"github.com/SCKelemen/oak/internal/ice"
)

// analysisInvariant panics from a function whose name the test looks for
// in the task's stack.
//
//go:noinline
func analysisInvariant() (any, error) {
	panic("analysis invariant")
}

// A task that panics does not end the process from its own goroutine. The
// panic continues on the goroutine that called RunParallel, with the
// task's value and the task's stack, once the wave it ran in is done: a
// command reports it as an internal error
// (docs/spec/15-diagnostics.md §13.1).
func TestArtifactGraphParallelRunHandsATaskPanicToItsCaller(t *testing.T) {
	failing := artifactTestKey(ArtifactAnalysis, "a", "v1")
	sibling := artifactTestKey(ArtifactAnalysis, "b", "v1")
	var siblingFinished atomic.Bool
	release := make(chan struct{})
	graph, err := NewArtifactGraph(
		artifactTestTask(failing, nil, func(context.Context, []Artifact) (any, error) {
			defer close(release)
			return analysisInvariant()
		}),
		artifactTestTask(sibling, nil, func(context.Context, []Artifact) (any, error) {
			<-release
			siblingFinished.Store(true)
			return "b", nil
		}),
	)
	if err != nil {
		t.Fatal(err)
	}
	var recovered any
	func() {
		defer func() { recovered = recover() }()
		_, err := graph.RunParallel(context.Background(), nil, 2, failing, sibling)
		t.Errorf("RunParallel returned (%v) although a task panicked", err)
	}()
	handed, ok := recovered.(*ice.Panic)
	if !ok {
		t.Fatalf("recovered %T (%v), want the task's panic as *ice.Panic", recovered, recovered)
	}
	if handed.Value != "analysis invariant" || !strings.Contains(string(handed.Stack), "opt.analysisInvariant") {
		t.Errorf("the panic lost its value or its stack: %v\n%s", handed.Value, handed.Stack)
	}
	if !siblingFinished.Load() {
		t.Error("the panic was raised before the other task of the wave had finished")
	}
}
