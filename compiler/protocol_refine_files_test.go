package compiler

import (
	"context"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"testing"
	"time"
)

// RefinementFiles names what WriteRefinement writes, so that a command
// can ask about each file before the check writes it.
func TestRefinementFilesAreTheFilesWritten(t *testing.T) {
	tree, err := New().WithSource("p.oak", slotsProtocolSource).Parse().Get()
	if err != nil {
		t.Fatal(err)
	}
	ref, err := ProtocolRefinement(Protocols(tree)[0], slotsSetsModule, RecordDeclarations(tree.Root), nil, "")
	if err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()
	if err := WriteRefinement(dir, ref, slotsSetsModule); err != nil {
		t.Fatal(err)
	}
	entries, err := os.ReadDir(dir)
	if err != nil {
		t.Fatal(err)
	}
	var written []string
	for _, entry := range entries {
		written = append(written, entry.Name())
	}
	named := RefinementFiles(ref)
	sort.Strings(named)
	if strings.Join(written, " ") != strings.Join(named, " ") {
		t.Errorf("WriteRefinement wrote %v, and RefinementFiles names %v", written, named)
	}
	if first := RefinementFiles(ref)[0]; first != ref.Module+".tla" {
		t.Errorf("the first file named is %s, want the hand-written module's own, %s.tla", first, ref.Module)
	}
}

// In the directory the hand-written module lies in, the copy the check
// needs is the module itself, and the check does not write it: a write of
// the bytes read from a file truncates the file before it fills it. The
// other three are written beside it, and the report names the module.
func TestRefinementLeavesTheModuleThatWasGiven(t *testing.T) {
	tree, err := New().WithSource("p.oak", slotsProtocolSource).Parse().Get()
	if err != nil {
		t.Fatal(err)
	}
	decl := Protocols(tree)[0]
	dir := t.TempDir()
	module := filepath.Join(dir, "SlotsSets.tla")
	if err := os.WriteFile(module, []byte(slotsSetsModule), 0o644); err != nil {
		t.Fatal(err)
	}
	longAgo := time.Date(2001, 1, 1, 0, 0, 0, 0, time.UTC)
	if err := os.Chtimes(module, longAgo, longAgo); err != nil {
		t.Fatal(err)
	}
	asked := 0
	given := func(file string) bool {
		asked++
		return file == module
	}
	// The test is of what is written, not of TLC's verdict: a context
	// that has ended starts no TLC.
	ctx, cancel := context.WithCancel(context.Background())
	cancel()
	ref, err := CheckRefinementBeside(ctx, decl, slotsSetsModule, RecordDeclarations(tree.Root), nil, "", dir, given)
	if err != nil {
		t.Fatal(err)
	}
	if ref.Kept != "SlotsSets.tla" || asked != 1 {
		t.Errorf("the report keeps %q after %d questions, want SlotsSets.tla after one, about the module's own name", ref.Kept, asked)
	}
	if info, err := os.Stat(module); err != nil || !info.ModTime().Equal(longAgo) {
		t.Errorf("the module that was given was written: %v, modified %v", err, info.ModTime())
	}
	for _, name := range RefinementFiles(ref)[1:] {
		if _, err := os.Stat(filepath.Join(dir, name)); err != nil {
			t.Errorf("%s was not written beside the module: %v", name, err)
		}
	}
	var report strings.Builder
	formatRefinement(&report, &ref)
	if want := "SlotsSets.tla is the module that was given: it is read where it lies and was not written\n"; !strings.Contains(report.String(), want) {
		t.Errorf("the report does not say %q:\n%s", want, report.String())
	}
	// Anywhere else the module is copied, as it was.
	other := t.TempDir()
	copied, err := CheckRefinement(ctx, decl, slotsSetsModule, RecordDeclarations(tree.Root), nil, "", other)
	if err != nil {
		t.Fatal(err)
	}
	if text, err := os.ReadFile(filepath.Join(other, "SlotsSets.tla")); err != nil || string(text) != slotsSetsModule || copied.Kept != "" {
		t.Errorf("in another directory the module is copied: %v, kept %q", err, copied.Kept)
	}
}
