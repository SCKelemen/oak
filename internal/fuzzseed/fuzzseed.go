// Package fuzzseed supplies the seed corpus and the watchdog shared by the
// native Go fuzz targets of the Oak front end: FuzzScan (scanner), FuzzLayout
// (layout), FuzzParse (parser) and FuzzCheck (compiler).
//
// The seeds are every .oak file in the repository, so `go test` without
// -fuzz replays the whole corpus through each target as a regression test,
// and `go test -fuzz` mutates real programs instead of starting from nothing.
// Inputs a fuzzing run finds are saved under the package's testdata/fuzz
// directory and replay the same way.
package fuzzseed

import (
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"runtime"
	"runtime/debug"
	"sort"
	"strings"
	"testing"
	"time"
)

// MaxSeedBytes caps the size of a seed. Larger files add little coverage per
// byte and slow every mutation of them.
const MaxSeedBytes = 32 << 10

// Sources returns the text of every .oak file under the repository root of
// at most maxBytes bytes, in path order, so seed numbering is stable.
func Sources(tb testing.TB, maxBytes int) []string {
	tb.Helper()
	root, err := moduleRoot()
	if err != nil {
		tb.Fatalf("fuzzseed: %v", err)
	}
	var paths []string
	err = filepath.WalkDir(root, func(path string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if d.IsDir() {
			name := d.Name()
			if path != root && (strings.HasPrefix(name, ".") || name == "build" || name == "node_modules") {
				return filepath.SkipDir
			}
			return nil
		}
		if filepath.Ext(path) != ".oak" {
			return nil
		}
		info, err := d.Info()
		if err != nil {
			return err
		}
		if info.Mode().IsRegular() && info.Size() <= int64(maxBytes) {
			paths = append(paths, path)
		}
		return nil
	})
	if err != nil {
		tb.Fatalf("fuzzseed: walking %s: %v", root, err)
	}
	sort.Strings(paths)
	sources := make([]string, 0, len(paths))
	for _, path := range paths {
		text, err := os.ReadFile(path)
		if err != nil {
			tb.Fatalf("fuzzseed: %v", err)
		}
		sources = append(sources, string(text))
	}
	if len(sources) == 0 {
		tb.Fatalf("fuzzseed: no .oak files under %s", root)
	}
	return sources
}

// moduleRoot finds the directory holding go.mod at or above the working
// directory, which `go test` sets to the package being tested.
func moduleRoot() (string, error) {
	dir, err := os.Getwd()
	if err != nil {
		return "", err
	}
	for {
		if _, err := os.Stat(filepath.Join(dir, "go.mod")); err == nil {
			return dir, nil
		}
		parent := filepath.Dir(dir)
		if parent == dir {
			return "", fmt.Errorf("no go.mod above the working directory")
		}
		dir = parent
	}
}

// Within runs fn and fails tb if fn panics or has not returned after limit.
//
// Go's fuzzing engine has no per-input deadline: an input that sends the
// front end into an endless loop stalls the run until -fuzztime expires and
// is never recorded. Running fn on its own goroutine turns a hang into an
// ordinary failure, reported with every goroutine's stack and saved and
// minimized like a crash. A panic is reported the same way, with the stack
// of the goroutine that panicked. fn must not call tb's methods; it should
// store results for the caller to check after Within returns.
//
// On a timeout the goroutine running fn is abandoned; that only happens when
// the test is already failing.
func Within(tb testing.TB, limit time.Duration, fn func()) {
	tb.Helper()
	type outcome struct {
		recovered any
		stack     []byte
	}
	done := make(chan outcome, 1)
	go func() {
		var result outcome
		defer func() {
			if r := recover(); r != nil {
				result = outcome{recovered: r, stack: debug.Stack()}
			}
			done <- result
		}()
		fn()
	}()
	timer := time.NewTimer(limit)
	defer timer.Stop()
	select {
	case result := <-done:
		if result.stack != nil {
			tb.Fatalf("panic: %v\n%s", result.recovered, result.stack)
		}
	case <-timer.C:
		buf := make([]byte, 1<<20)
		buf = buf[:runtime.Stack(buf, true)]
		tb.Fatalf("did not finish within %v; goroutines:\n%s", limit, buf)
	}
}
