package main

import (
	"debug/dwarf"
	"debug/elf"
	"debug/macho"
	"errors"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

// TestBuildDebugInfoMapsOakLines checks `oak build --debug`
// (docs/spec/90-backend.md section 10) through the executable's own DWARF,
// as a debugger reads it: the line table names the Oak file, built from
// outside the package directory, and attributes statements to their Oak
// lines and nothing past the file's last line. On macOS the line table is
// in the .dSYM bundle beside the executable.
func TestBuildDebugInfoMapsOakLines(t *testing.T) {
	if _, err := exec.LookPath("cc"); err != nil {
		t.Skip("no C compiler")
	}
	dir := t.TempDir()
	pkg := filepath.Join(dir, "pkg")
	if err := os.MkdirAll(pkg, 0o755); err != nil {
		t.Fatal(err)
	}
	source := filepath.Join(pkg, "main.oak")
	if err := os.WriteFile(source, []byte("add: (a: i32, b: i32): i32 = a + b\n\nmain: (): i32 {\n  x: i32 = add(40, 2)\n  x\n}\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	bin := filepath.Join(dir, "prog")
	if code, out := oak(t, "build", "--debug", "--opt", "0", "-o", bin, pkg); code != 0 {
		t.Fatalf("oak build --debug: exit %d\n%s", code, out)
	}
	if out, err := exec.Command(bin).CombinedOutput(); exitCode(t, err) != 42 {
		t.Fatalf("the debug build must still run: %v\n%s", err, out)
	}
	want, err := filepath.EvalSymlinks(source)
	if err != nil {
		t.Fatal(err)
	}
	debugFile := bin
	if runtime.GOOS == "darwin" {
		// The C compiler's dsymutil step wrote the debug map beside the
		// executable; the executable itself keeps only a debug map stub.
		debugFile = filepath.Join(bin+".dSYM", "Contents", "Resources", "DWARF", filepath.Base(bin))
	}
	lines := map[int]bool{}
	for file, fileLines := range debugLineTable(t, debugFile) {
		if resolved, err := filepath.EvalSymlinks(file); err == nil && resolved == want {
			for line := range fileLines {
				lines[line] = true
			}
		}
	}
	for _, line := range []int{4, 5} {
		if !lines[line] {
			t.Errorf("main.oak line %d has no line-table row; rows at %v", line, lines)
		}
	}
	for line := range lines {
		if line > 6 {
			t.Errorf("a row at main.oak line %d, past the file's six lines: generated C counted on from Oak", line)
		}
	}
}

// TestBuildDebugInfoNeedsTheCLink checks that --debug refuses the links
// that would build without DWARF instead of producing an executable a
// debugger cannot map.
func TestBuildDebugInfoNeedsTheCLink(t *testing.T) {
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "main.oak"), []byte("main: (): i32 = 0\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	for _, flag := range []string{"--link=oak", "--verified"} {
		code, out := oak(t, "build", "--debug", flag, "-o", filepath.Join(dir, "prog"), dir)
		if code != 2 || !strings.Contains(out, "--debug needs the C link") {
			t.Errorf("--debug %s: exit %d, want 2 with the refusal\n%s", flag, code, out)
		}
	}
}

// debugLineTable reads the DWARF line table of an ELF or Mach-O file (an
// executable, or a .dSYM's DWARF file): for each source file, the lines
// that have rows.
func debugLineTable(t *testing.T, path string) map[string]map[int]bool {
	t.Helper()
	var data *dwarf.Data
	if f, err := elf.Open(path); err == nil {
		defer f.Close()
		if data, err = f.DWARF(); err != nil {
			t.Fatalf("DWARF of %s: %v", path, err)
		}
	} else if f, err := macho.Open(path); err == nil {
		defer f.Close()
		if data, err = f.DWARF(); err != nil {
			t.Fatalf("DWARF of %s: %v", path, err)
		}
	} else {
		t.Fatalf("%s is neither ELF nor Mach-O: %v", path, err)
	}
	table := map[string]map[int]bool{}
	reader := data.Reader()
	for {
		entry, err := reader.Next()
		if err != nil {
			t.Fatal(err)
		}
		if entry == nil {
			break
		}
		if entry.Tag != dwarf.TagCompileUnit {
			reader.SkipChildren()
			continue
		}
		lines, err := data.LineReader(entry)
		if err != nil {
			t.Fatal(err)
		}
		if lines == nil {
			continue
		}
		var row dwarf.LineEntry
		for {
			if err := lines.Next(&row); err != nil {
				if errors.Is(err, io.EOF) {
					break
				}
				t.Fatal(err)
			}
			if row.File == nil {
				continue
			}
			if table[row.File.Name] == nil {
				table[row.File.Name] = map[int]bool{}
			}
			table[row.File.Name][row.Line] = true
		}
	}
	return table
}
