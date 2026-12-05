package bodyscopes

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// TestProgramsAreDistinct holds the list to one program for a name, each
// named by its binder, the name the binder repeats and the form of the
// function, with the control of its binder and form in the list, and each
// binder written under the name it is said to take.
func TestProgramsAreDistinct(t *testing.T) {
	programs := Programs()
	byName := map[string]Program{}
	for _, p := range programs {
		if _, twice := byName[p.Name]; twice {
			t.Errorf("%s: generated twice", p.Name)
		}
		byName[p.Name] = p
		if p.Name != strings.Join([]string{p.Binder, p.Outer, p.Form}, ".") {
			t.Errorf("%s: not named by its binder %q, the name it repeats %q and its form %q", p.Name, p.Binder, p.Outer, p.Form)
		}
		if !strings.Contains(p.Source, "\nmain: (): i32 = ") {
			t.Errorf("%s: no main", p.Name)
		}
		if p.Control != (p.Outer == OuterNothing || p.Outer == OuterNothingNested) {
			t.Errorf("%s: a control is the program whose binder repeats nothing", p.Name)
		}
		if p.Value != 42 {
			t.Errorf("%s: gives %d", p.Name, p.Value)
		}
		var written string
		switch p.Binder {
		case BinderParameter:
			written = ", " + p.Repeated + ": u32): u32 = " + p.Repeated + " + 40"
		case BinderLocal:
			written = "  " + p.Repeated + ": u32 = 2\n"
		case BinderInnerParameter:
			written = "inner: (" + p.Repeated + ": u32): u32 = " + p.Repeated + " + 40"
		case BinderArm:
			written = "| .Some(" + p.Repeated + ") => " + p.Repeated + " + 40"
		case BinderLiteral:
			written = "fn(" + p.Repeated + ": u32): u32 = " + p.Repeated + " + 40"
		case BinderName:
			written = "\n  " + p.Repeated
		case BinderTypeParameter:
			written = "  g[" + p.Repeated
		case BinderNone:
			written = "): u32 = " + p.Repeated + " + "
		default:
			t.Errorf("%s: a binder the test does not know", p.Name)
		}
		if !strings.Contains(p.Source, written) {
			t.Errorf("%s: the binder is not written as %q:\n%s", p.Name, written, p.Source)
		}
	}
	for _, p := range programs {
		if p.Binder == BinderNone {
			// A read of a binding has no name of its own to take.
			continue
		}
		control := strings.Join([]string{p.Binder, OuterNothing, p.Form}, ".")
		if _, listed := byName[control]; !listed {
			t.Errorf("%s: its control %s is not generated", p.Name, control)
		}
	}
	if len(programs) < 300 {
		t.Errorf("%d programs: the table lost rows", len(programs))
	}
}

// TestWritePrograms writes each program as main.oak in a directory of its
// name under OAK_BODYSCOPES_KEEP, for the commands.
func TestWritePrograms(t *testing.T) {
	dir := os.Getenv("OAK_BODYSCOPES_KEEP")
	if dir == "" {
		t.Skip("OAK_BODYSCOPES_KEEP names no directory")
	}
	for _, p := range Programs() {
		if err := os.MkdirAll(filepath.Join(dir, p.Name), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(dir, p.Name, "main.oak"), []byte(p.Source), 0o644); err != nil {
			t.Fatal(err)
		}
	}
}
