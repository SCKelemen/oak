package compiler

import (
	"errors"
	"os"
	"path/filepath"
	"reflect"
	"testing"

	"github.com/SCKelemen/oak/internal/ice"
)

// phaseSource is a small program every stage accepts.
const phaseSource = "main: (): i32 = {\n  k: i32 = 40\n  k + 2\n}\n"

// recordPhases returns the phases entered while run executes, with
// consecutive repeats and the parses nested in another phase left out, and
// checks that run leaves the phase where it found it. A return to an outer
// phase (ice.Resume) enters nothing, so it is not in the list.
func recordPhases(t *testing.T, run func()) []ice.Phase {
	t.Helper()
	var entered []ice.Phase
	remove := ice.OnEnter(func(p ice.Phase) { entered = append(entered, p) })
	defer remove()
	before := ice.Current()
	run()
	if ice.Current() != before {
		t.Errorf("the pipeline left the phase at %v, it was %v", ice.Current(), before)
	}
	var outline []ice.Phase
	for i, p := range entered {
		if p == ice.Parse && i > 0 && entered[i-1] != ice.ModuleLoad && len(outline) > 0 {
			continue // a parse inside another phase: the standard library, a generated declaration
		}
		if len(outline) == 0 || outline[len(outline)-1] != p {
			outline = append(outline, p)
		}
	}
	return outline
}

// The pipeline enters the phases an internal-error report names in its own
// order, and a stage leaves the phase where it found it
// (docs/spec/15-diagnostics.md §13.1).
func TestPipelineEntersItsPhases(t *testing.T) {
	single := New().WithSource("main.oak", phaseSource)
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "oak.mod"), []byte("module example.com/app\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "main.oak"), []byte("package main\n\n"+phaseSource), 0o644); err != nil {
		t.Fatal(err)
	}
	pkg := New().WithPackageDir(dir)
	front := []ice.Phase{ice.Parse, ice.Elaborate, ice.TypeCheck, ice.BorrowCheck, ice.Analyze}
	emitting := []ice.Phase{ice.Parse, ice.Elaborate, ice.Inline, ice.TypeCheck, ice.Optimize, ice.BorrowCheck, ice.Analyze, ice.Lower, ice.Codegen}
	for _, c := range []struct {
		name string
		run  func() error
		want []ice.Phase
	}{
		{"Parse", func() error { return single.Parse().Err() }, []ice.Phase{ice.Parse}},
		{"Parse of a package", func() error { return pkg.Parse().Err() }, []ice.Phase{ice.ModuleLoad, ice.Parse}},
		{"Check", func() error { return single.Check().Err() }, front},
		{"Check of a package", func() error { return pkg.Check().Err() }, append([]ice.Phase{ice.ModuleLoad}, front...)},
		{"Lower", func() error { return single.Lower().Err() }, append(append([]ice.Phase{}, front...), ice.Lower)},
		{"EmitC", func() error { return single.EmitC().Err() }, emitting},
		{"EmitHeader", func() error { return single.EmitHeader().Err() }, append(append([]ice.Phase{}, front...), ice.Lower, ice.Codegen)},
		{"EmitLean", func() error { return single.EmitLean("Oak.Test").Err() }, append(append([]ice.Phase{}, front...), ice.Codegen)},
	} {
		var err error
		got := recordPhases(t, func() { err = c.run() })
		if err != nil {
			t.Errorf("%s: %v", c.name, err)
			continue
		}
		if !reflect.DeepEqual(got, c.want) {
			t.Errorf("%s entered %v, want %v", c.name, got, c.want)
		}
	}
}

// A stage function is the scope of its phases: Then and Map return to the
// phase that was running when the function returns, with or without an
// error, and a stage nested in a phase leaves that phase in place.
func TestStageScopesPhases(t *testing.T) {
	outer := ice.Enter(ice.Elaborate)
	defer ice.Resume(outer)

	stage := Value(1).Then(func(n int) (int, error) {
		ice.Enter(ice.TypeCheck)
		nested := Value(n).Map(func(n int) int {
			ice.Enter(ice.Parse)
			return n + 1
		})
		if ice.Current() != ice.TypeCheck {
			t.Errorf("a nested stage left the phase at %v", ice.Current())
		}
		value, _ := nested.Get()
		return value, nil
	})
	if value, err := stage.Get(); value != 2 || err != nil || ice.Current() != ice.Elaborate {
		t.Errorf("Then: %d, %v, phase %v", value, err, ice.Current())
	}

	failed := errors.New("rejected")
	if err := Value(1).Then(func(int) (int, error) {
		ice.Enter(ice.BorrowCheck)
		return 0, failed
	}).Err(); err != failed || ice.Current() != ice.Elaborate {
		t.Errorf("Then with an error: %v, phase %v", err, ice.Current())
	}

	// A failed stage runs no function and changes no phase.
	Failure[int](failed).Then(func(int) (int, error) {
		t.Error("Then ran a function after a failure")
		return 0, nil
	})
	Failure[int](failed).Map(func(int) int {
		t.Error("Map ran a function after a failure")
		return 0
	})
	if ice.Current() != ice.Elaborate {
		t.Errorf("a failed stage left the phase at %v", ice.Current())
	}

	// The loader's parse of one file is the parsing phase, and the loader
	// has its own phase back when the file is read.
	ice.Enter(ice.ModuleLoad)
	var during []ice.Phase
	remove := ice.OnEnter(func(p ice.Phase) { during = append(during, p) })
	file, parsed := (&moduleLoader{}).parseFile("main.oak", phaseSource)
	remove()
	if !parsed || file == nil || !reflect.DeepEqual(during, []ice.Phase{ice.Parse}) || ice.Current() != ice.ModuleLoad {
		t.Errorf("parseFile: parsed %v, entered %v, phase after it %v", parsed, during, ice.Current())
	}
}

// The compiler's packages have no boundary of their own: a panic in a
// phase reaches the caller of the stage as the panic it is, and the phase
// stays where the panic happened so that a command's boundary can name it.
func TestPipelineDoesNotRecoverPanics(t *testing.T) {
	outer := ice.Current()
	defer ice.Resume(outer)
	remove := ice.OnEnter(func(p ice.Phase) {
		if p == ice.BorrowCheck {
			panic("borrow checker invariant")
		}
	})
	defer remove()
	var recovered any
	func() {
		defer func() { recovered = recover() }()
		_, err := New().WithSource("main.oak", phaseSource).EmitC().Get()
		t.Errorf("EmitC returned (%v) although the borrow checker panicked", err)
	}()
	if recovered != "borrow checker invariant" {
		t.Fatalf("recovered %v, want the panic itself", recovered)
	}
	if ice.Current() != ice.BorrowCheck {
		t.Errorf("the phase after the panic is %v, want %v", ice.Current(), ice.BorrowCheck)
	}
}
