package stdlib_test

import (
	"bytes"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"reflect"
	"regexp"
	"sort"
	"testing"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/packageapi"
	"github.com/SCKelemen/oak/stdlib"
)

const stdlibAPIBaseline = "testdata/api-baseline/0.0.0.json"

var stdlibPackageClause = regexp.MustCompile(`(?m)^package [a-z0-9_]+\n`)

// TestStdlibAPISnapshotBaseline pins the checked public API of every
// standard library package. Scope: stdlib.Packages only; the flat Prelude
// and TestingSource are not part of this baseline.
func TestStdlibAPISnapshotBaseline(t *testing.T) {
	paths := make([]string, 0, len(stdlib.Packages))
	for path := range stdlib.Packages {
		paths = append(paths, path)
	}
	sort.Strings(paths)

	snapshots := make(map[string]packageapi.Snapshot, len(paths))
	for _, path := range paths {
		snapshot, err := stdlibAPISnapshot(path)
		if err != nil {
			t.Fatalf("stdlib package %q: %v", path, err)
		}
		snapshots[path] = snapshot
	}

	got, err := json.MarshalIndent(snapshots, "", "  ")
	if err != nil {
		t.Fatalf("marshal stdlib API baseline: %v", err)
	}
	got = append(got, '\n')

	if os.Getenv("OAK_UPDATE_API_BASELINE") == "1" {
		if err := os.MkdirAll(filepath.Dir(stdlibAPIBaseline), 0o755); err != nil {
			t.Fatalf("create baseline directory: %v", err)
		}
		if err := os.WriteFile(stdlibAPIBaseline, got, 0o644); err != nil {
			t.Fatalf("write baseline: %v", err)
		}
		return
	}

	want, err := os.ReadFile(stdlibAPIBaseline)
	if err != nil {
		t.Fatalf("read baseline: %v (run OAK_UPDATE_API_BASELINE=1 go test ./stdlib -run '^TestStdlibAPISnapshotBaseline$' to create it)", err)
	}
	if bytes.Equal(got, want) {
		return
	}
	t.Fatalf("stdlib API baseline mismatch: %s; run OAK_UPDATE_API_BASELINE=1 go test ./stdlib -run '^TestStdlibAPISnapshotBaseline$' to update", firstSnapshotDifference(want, snapshots, paths))
}

func stdlibAPISnapshot(path string) (packageapi.Snapshot, error) {
	src := stdlib.Packages[path]
	inject := "api_baseline_prelude := import(\"atomic\")\n"
	if loc := stdlibPackageClause.FindStringIndex(src); loc != nil {
		src = src[:loc[1]] + inject + src[loc[1]:]
	} else {
		src = inject + src
	}
	comp := compiler.New().WithPackageName(path).
		WithSessionSources(os.TempDir(), map[string]string{"pkg.oak": src}).
		WithImportsBeforeUse().WithCodegenChecks()
	for _, unit := range stdlib.AsmUnits[path] {
		comp = comp.WithAsmUnit(unit.Path, unit.Text)
	}
	return comp.APISnapshot("0.0.0").Get()
}

func firstSnapshotDifference(baseline []byte, current map[string]packageapi.Snapshot, paths []string) string {
	var want map[string]packageapi.Snapshot
	if err := json.Unmarshal(baseline, &want); err != nil {
		return fmt.Sprintf("baseline is not valid JSON: %v", err)
	}
	for _, path := range paths {
		before, ok := want[path]
		if !ok {
			return fmt.Sprintf("package %q is missing from the baseline", path)
		}
		if !reflect.DeepEqual(before, current[path]) {
			return fmt.Sprintf("first differing package is %q", path)
		}
	}
	extra := make([]string, 0, len(want))
	for path := range want {
		if _, ok := current[path]; !ok {
			extra = append(extra, path)
		}
	}
	if len(extra) != 0 {
		sort.Strings(extra)
		return fmt.Sprintf("baseline has extra package %q", extra[0])
	}
	return "baseline differs only in formatting"
}
