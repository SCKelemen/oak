package compiler

import (
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/target"
)

// TestUnplaceableRecordFailsClosedWithItsName checks the backstop behind the
// record layout check (compiler/record_layouts.go), which refuses a record
// without a layout (docs/spec/40-records.md section 6) before the emitter
// runs. Handed such a record all the same, the emitter still fails closed,
// and the C compiler's error names the Oak record instead of an undeclared
// OAK_UNSUPPORTED_RECORD_LAYOUT.
func TestUnplaceableRecordFailsClosedWithItsName(t *testing.T) {
	src := "Person: type = { name: string, age: i32 }\n\nmain: (): i32 = 0\n"
	_, err := New().WithSource("person.oak", src).EmitC().Get()
	refusedRecordLayouts(t, "EmitC", err)
	code := emitCWithoutCodegenChecks(t, "person.oak", src)
	if !strings.Contains(code, "#define OAK_UNSUPPORTED_RECORD_LAYOUT(T) typedef char oak_record_##T##_has_no_supported_C_layout[-1]") || !strings.Contains(code, "OAK_UNSUPPORTED_RECORD_LAYOUT(oak_Person);") {
		t.Fatalf("the record must fail closed through the defined assertion:\n%s", code)
	}
	if strings.Count(code, "#define OAK_UNSUPPORTED_RECORD_LAYOUT") != 1 {
		t.Fatal("the assertion macro must be defined once")
	}
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler")
	}
	file := filepath.Join(t.TempDir(), "person.c")
	if err := os.WriteFile(file, []byte(code), 0o644); err != nil {
		t.Fatal(err)
	}
	out, err := exec.Command(cc, append(append([]string{}, testCFlags...), "-fsyntax-only", file)...).CombinedOutput()
	if err == nil {
		t.Fatal("the C compiler accepted a record that has no layout")
	}
	// GCC and Clang both quote the array's name; glibc under -std=c99 would
	// have dropped a _Static_assert message.
	if !strings.Contains(string(out), "oak_record_oak_Person_has_no_supported_C_layout") {
		t.Fatalf("the C compiler's error must name the record:\n%s", out)
	}
}

// testCFlags are the strict C flags the drivers pass (cbuild.go ccFlags).
var testCFlags = []string{"-std=c99", "-ffp-contract=off", "-Wno-parentheses-equality"}

// TestMachOSectionSpelling checks docs/spec/65-machine-memory.md, Placement
// of statics: for darwin an ELF section spelling is a diagnostic at the
// declaration, in both C emission paths, and the Mach-O spelling builds.
func TestMachOSectionSpelling(t *testing.T) {
	program := func(section string) string {
		return "SHARED: u32 (section: \"" + section + "\") = 42\nmain: (): i32 = i32_bits_u32(SHARED)\n"
	}
	darwin := target.Target{OS: target.OSDarwin, Arch: target.ArchArm64}
	linux := target.Target{OS: target.OSLinux, Arch: target.ArchArm64}
	emits := map[string]func(Compilation) error{
		"EmitC": func(c Compilation) error { _, err := c.EmitC().Get(); return err },
		"EmitNative": func(c Compilation) error {
			_, err := c.EmitNative(ObjectFormat(c.Options().Target)).Get()
			return err
		},
	}
	for name, emit := range emits {
		t.Run(name, func(t *testing.T) {
			err := emit(New().WithSource("section.oak", program(".shared")).WithTarget(darwin))
			var rejected *DiagnosticError
			if !errors.As(err, &rejected) || len(rejected.Diagnostics) != 1 {
				t.Fatalf("darwin with an ELF spelling: want one diagnostic, got %v", err)
			}
			d := rejected.Diagnostics[0]
			if d.Code != CodeSectionSpelling || !strings.Contains(d.Message, `"__DATA,shared"`) || d.Range.Start.Line != 0 {
				t.Fatalf("diagnostic = %s %q at line %d", d.Code, d.Message, d.Range.Start.Line+1)
			}
			if err := emit(New().WithSource("section.oak", program("__DATA,shared")).WithTarget(darwin)); err != nil {
				t.Fatalf("darwin with a Mach-O spelling: %v", err)
			}
			if err := emit(New().WithSource("section.oak", program(".shared")).WithTarget(linux)); err != nil {
				t.Fatalf("linux with an ELF spelling: %v", err)
			}
		})
	}
}
