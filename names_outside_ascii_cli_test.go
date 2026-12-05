package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

// A name the front end accepts is no reason for a lane to stop
// (docs/spec/90-backend.md, "C identifier mangling"; road map gate G12).
// These are the eight programs of the finding
// (docs/notes/v1-roadmap-2026-12/language-types.md, A13 / X3), each with a
// function and a theorem that name the same identifier: `oak vet` passed
// all of them, and the first four stopped `oak build`, `oak build --native`
// and `oak prove --witness` in the C compiler ("character <U+200D> not
// allowed in an identifier", "unexpected character <U+FF41>").
//
// Whether the language keeps such names is not settled; while the front
// end takes them, every lane does.
var namesOutsideASCIIPrograms = map[string]string{
	"zero_width_joiner":     "a\u200db",   // U+200D
	"zero_width_non_joiner": "a\u200cb",   // U+200C
	"combining_mark":        "cafe\u0301", // U+0301 after e
	"fullwidth_letter":      "\uff41",     // U+FF41
	"precomposed_letter":    "café",       // U+00E9
	"cyrillic":              "а",          // U+0430
	"greek":                 "λ",          // U+03BB
}

// namesOutsideASCIIProgram declares name as a top-level binding, a
// function named after it, a parameter and a local, and a theorem over the
// function. It exits 0.
func namesOutsideASCIIProgram(name string) string {
	return name + ": u32 = 1\n" +
		"f" + name + ": (" + name + "2: u32): u32 {\n" +
		"  " + name + "3: u32 = " + name + "2 + " + name + "\n" +
		"  " + name + "3\n" +
		"}\n" +
		"holds: theorem (x: u8) { f" + name + "(u32(x)) == u32(x) + u32(1) }\n" +
		"main: (): i32 = f" + name + "(" + name + ") == u32(2) ? 0 | 1\n"
}

func TestNamesOutsideASCIIOnEveryLane(t *testing.T) {
	files := map[string]string{}
	for label, name := range namesOutsideASCIIPrograms {
		files[label+".oak"] = namesOutsideASCIIProgram(name)
	}
	// The eighth program of the finding: the name as a local only.
	files["greek_local.oak"] = "main: (): i32 = {\n  λ: u32 = 1\n  λ == u32(1) ? 0 | 1\n}\n"
	dir := writeTree(t, files)
	out := t.TempDir()
	_, ccErr := exec.LookPath("cc")
	for file := range files {
		label := strings.TrimSuffix(file, ".oak")
		source := filepath.Join(dir, file)
		t.Run(label, func(t *testing.T) {
			if status, log := oak(t, "vet", source); status != 0 {
				t.Fatalf("oak vet: exit %d\n%s", status, log)
			}
			if status, log := oak(t, "build", "--target", "core/wasm32", "-o", filepath.Join(out, label+".wasm"), source); status != 0 {
				t.Errorf("oak build --target core/wasm32: exit %d\n%s", status, log)
			}
			theorem := label != "greek_local"
			if theorem {
				if status, log := oak(t, "prove", "--solver", "go", source); status != 0 || !strings.Contains(log, "decided   holds") {
					t.Errorf("oak prove: exit %d\n%s", status, log)
				}
			}
			if ccErr != nil {
				t.Skip("no C compiler on PATH: the lanes that write C were not run")
			}
			lanes := [][]string{{"build"}, {"build", "--native"}}
			if runtime.GOOS == "darwin" && runtime.GOARCH == "arm64" {
				lanes = append(lanes, []string{"build", "--link", "oak"})
			}
			for i, lane := range lanes {
				executable := filepath.Join(out, label+"_"+string(rune('a'+i)))
				args := append(append([]string{}, lane...), "-o", executable, source)
				status, log := oak(t, args...)
				if status != 0 {
					t.Errorf("oak %s: exit %d\n%s", strings.Join(lane, " "), status, log)
					continue
				}
				// Nothing a valid program does reaches the user as C
				// compiler output.
				if strings.Contains(log, "program.c") || strings.Contains(log, "C compilation") {
					t.Errorf("oak %s: the C compiler spoke\n%s", strings.Join(lane, " "), log)
				}
				if got := exitCode(t, exec.Command(executable).Run()); got != 0 {
					t.Errorf("oak %s: the program exits %d, want 0", strings.Join(lane, " "), got)
				}
			}
			if theorem {
				if status, log := oak(t, "prove", "--solver", "go", "--witness", source); status != 0 || !strings.Contains(log, "witnessed in the compiled program") {
					t.Errorf("oak prove --witness: exit %d\n%s", status, log)
				}
			}
		})
	}
}

// The header of a build declares a function and a type under the names the
// generated C defines, in ASCII, and a diagnostic names a declaration as
// the program does.
func TestNamesOutsideASCIIInHeaderAndDiagnostics(t *testing.T) {
	dir := writeTree(t, map[string]string{
		"surface.oak": "pub Größe: type = struct { höhe: u32 }\n" +
			"pub fläche: (g: Größe): u32 = g.höhe\n" +
			"pub a\u200db: (x: u32): u32 = x\n" +
			"main: (): i32 = 0\n",
		"refused.oak": "f: (): u32 = 1\ngröße: u32 = f()\nmain: (): i32 = 0\n",
	})
	out := t.TempDir()
	header := filepath.Join(out, "surface.h")
	if _, err := exec.LookPath("cc"); err != nil {
		t.Skip("no C compiler on PATH")
	}
	if status, log := oak(t, "build", "--header", header, "-o", filepath.Join(out, "surface"), filepath.Join(dir, "surface.oak")); status != 0 {
		t.Fatalf("oak build --header: exit %d\n%s", status, log)
	}
	text, err := os.ReadFile(header)
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{"u32 (oak_fl_U0000e4che)( oak_Gr_U0000f6_U0000dfe oak_id_g );", "u32 (oak_a_U00200db)( u32 oak_id_x );", "u32 h_U0000f6he;"} {
		if !strings.Contains(string(text), want) {
			t.Errorf("the header does not declare %q:\n%s", want, text)
		}
	}
	for _, line := range strings.Split(string(text), "\n") {
		code, _, _ := strings.Cut(line, "/*")
		code, _, _ = strings.Cut(code, "//")
		for i := 0; i < len(code); i++ {
			if code[i] >= 0x80 {
				t.Fatalf("the header holds a character outside ASCII in its code:\n%s", line)
			}
		}
	}
	// The backend refuses the initializer of a top-level binding that is
	// not a constant, and names the binding as the program wrote it.
	status, log := oak(t, "build", "-o", filepath.Join(out, "refused"), filepath.Join(dir, "refused.oak"))
	if status == 0 || !strings.Contains(log, "global größe has an initializer that is not a compile-time constant") {
		t.Errorf("oak build of a global with a call for an initializer: exit %d\n%s", status, log)
	}
	if strings.Contains(log, "_U0000") {
		t.Errorf("the diagnostic shows the C spelling of a name:\n%s", log)
	}
}
