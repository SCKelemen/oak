package compiler

import (
	"os"
	"sort"
	"strings"
	"testing"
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
