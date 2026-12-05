package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

// An export under a symbol the generated C names as the host's is refused
// by every command that generates C, as a diagnostic of the program:
// OAK-C0602, at the export, with the place of the generated C that names
// the symbol (docs/spec/92-ffi.md section 2.9.3; library request D73).
// Before it the program below built with every command, wrote nothing and
// exited 7: the host boundary binds the host's `write` by an assembler
// label, and the label was the program's function.
//
// The test runs the commands as a user does. The refusal needs no C
// compiler; the twin, which builds and runs, does.

const hostExportProgram = `package main

import("host")

export("write") pub zq_own: (zq_x: u32): u32 = zq_x + 40

zq_say: (zq_bytes: []u8): i64 = host.host_write(host.host_stdout(), zq_bytes)

main: (): i32 {
  zq_text: []u8 = str_bytes("OK\n")
  zq_say(zq_text) == i64(3) ? i32(42) | i32(7)
}
`

func TestCommandsRefuseAnExportTheGeneratedCNames(t *testing.T) {
	t.Setenv("OAKCACHE", "off")
	dir := t.TempDir()
	path := filepath.Join(dir, "main.oak")
	if err := os.WriteFile(path, []byte(hostExportProgram), 0o600); err != nil {
		t.Fatal(err)
	}
	binary, unit := filepath.Join(dir, "program"), filepath.Join(dir, "program.c")
	want := "exports failed:\n" +
		"error[OAK-C0602]: " + path + ":5:21: export symbol \"write\" is a function of the host that the generated C calls\n" +
		"  = note: the generated C binds it at its line N: extern ptrdiff_t oak_host_libc_write(int fd, const void *buf, size_t len) __asm__(OAK_HOST_LABEL(\"write\"));\n" +
		"  = note: an export defines its symbol in the program, so a call through that binding would reach zq_own and not the host's write\n" +
		"  = help: export the function under a symbol the generated C does not call\n"
	line := regexp.MustCompile(`its line [0-9]+`)
	commands := [][]string{
		{"build", "-o", binary, path},
		{"build", "--opt", "0", "-o", binary, path},
		{"build", "--native", "-o", binary, path},
		{"build", "--emit-c", "-o", unit, path},
		{"run", path},
	}
	for _, args := range commands {
		code, out := oak(t, args...)
		got := line.ReplaceAllString(out, "its line N")
		if args[1] == "--native" {
			// The native backend says what it lowered before the C stage
			// speaks; the refusal is what the command ends with.
			if at := strings.Index(got, "exports failed:\n"); at >= 0 {
				got = got[at:]
			}
		}
		if code != 1 || got != want {
			t.Errorf("oak %s: exit %d, want 1, and it prints\n%s\nwant\n%s", strings.Join(args, " "), code, out, want)
		}
		for _, written := range []string{binary, unit} {
			if _, err := os.Stat(written); err == nil {
				t.Errorf("oak %s wrote %s for the program it refused", strings.Join(args, " "), filepath.Base(written))
			}
		}
	}

	// `oak vet` generates no code and has no target, and which names a
	// unit calls is known once the unit is written: the refusal is the C
	// stage's, as the C stage's half of OAK-F0108 is.
	if code, out := oak(t, "vet", path); code != 0 {
		t.Errorf("oak vet: exit %d\n%s", code, out)
	}

	// Under a symbol nobody names the program is what it says: it writes
	// its line and exits 42.
	if _, err := exec.LookPath("cc"); err != nil {
		t.Log("no C compiler: the twin is not built")
		return
	}
	twin := filepath.Join(t.TempDir(), "main.oak")
	if err := os.WriteFile(twin, []byte(strings.Replace(hostExportProgram, `export("write")`, `export("zq_twin_symbol")`, 1)), 0o600); err != nil {
		t.Fatal(err)
	}
	if code, out := oak(t, "build", "-o", binary, twin); code != 0 {
		t.Fatalf("oak build of the twin: exit %d\n%s", code, out)
	}
	written, err := exec.CommandContext(t.Context(), binary).Output()
	if got := exitCode(t, err); got != 42 || string(written) != "OK\n" {
		t.Errorf("the twin exits %d and writes %q, want 42 and \"OK\\n\"", got, written)
	}
}
