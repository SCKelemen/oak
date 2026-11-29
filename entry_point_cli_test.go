package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// The entry point of an executable (docs/spec/90-backend.md §3a). Every
// command that links an executable reports a missing main, or a main its
// entry code cannot serve, as one coded diagnostic with a position, before
// any backend runs. These programs used to end in the linker ("Undefined
// symbols ... _main") or the C compiler ("unknown type name 'oak_int'"), a
// WASI build wrote a module that traps when started, and the Oak linker
// built an executable that ran main on whatever the registers held
// (docs/notes/v1-review-2026-11/diagnostics.md, finding 4).

// entryPrograms are the four programs of the review and their neighbors.
var entryPrograms = map[string]string{
	"nomain.oak":        "helper: (): i32 = 1\n",
	"empty.oak":         "",
	"mainarg.oak":       "main: (x: i32): i32 = x\n",
	"mainint.oak":       "main: (): int = 0\n",
	"unit.oak":          "main: (): () { }\n",
	"record.oak":        "P: type = { x: i32 }\nmain: (): P = P{ x: 1 }\n",
	"theorem.oak":       "twice: (x: u8): u8 = x + x\n\nsame: theorem (x: u8) { twice(x) == x + x }\n",
	"status.oak":        "main: (): i32 = 7\n",
	"library/shape.oak": "package library\n\npub twice: (x: u32): u32 = x + x\n",
}

func TestEntryPointRefusedByEveryCommandThatLinksAnExecutable(t *testing.T) {
	dir := writeTree(t, entryPrograms)
	out := t.TempDir()
	t.Setenv("OAKBIN", filepath.Join(out, "bin")) // where `oak install` would write
	file := func(name string) string { return filepath.Join(dir, filepath.FromSlash(name)) }
	executable := filepath.Join(out, "program")
	for _, tc := range []struct {
		name     string
		args     []string
		code     string
		position string // the file, line and column the diagnostic names
		title    string
	}{
		// The C lane: the default build, `oak run`, `oak install`.
		{"build without main", []string{"build", "-o", executable, file("nomain.oak")}, "OAK-C0201", file("nomain.oak") + ":1:1", "nomain.oak declares none"},
		{"build an empty file", []string{"build", "-o", executable, file("empty.oak")}, "OAK-C0201", file("empty.oak") + ":1:1", "empty.oak is empty"},
		{"build main with a parameter", []string{"build", "-o", executable, file("mainarg.oak")}, "OAK-C0202", file("mainarg.oak") + ":1:8", "main cannot take parameters"},
		{"build main returning int", []string{"build", "-o", executable, file("mainint.oak")}, "OAK-C0203", file("mainint.oak") + ":1:11", "main returns int, which the C entry wrapper cannot return"},
		{"build a library directory", []string{"build", "-o", executable, file("library")}, "OAK-C0201", file("library/shape.oak") + ":1:1", "this package declares none"},
		{"run without main", []string{"run", file("nomain.oak")}, "OAK-C0201", file("nomain.oak") + ":1:1", "nomain.oak declares none"},
		{"run main with a parameter", []string{"run", file("mainarg.oak")}, "OAK-C0202", file("mainarg.oak") + ":1:8", "main cannot take parameters"},
		{"install a library directory", []string{"install", file("library")}, "OAK-C0201", file("library/shape.oak") + ":1:1", "this package declares none"},
		// The native backend through the C link.
		{"native without main", []string{"build", "--native", "-o", executable, file("nomain.oak")}, "OAK-C0201", file("nomain.oak") + ":1:1", "nomain.oak declares none"},
		// A WASI command module: wasi-libc declares main weak, so the link
		// used to succeed and the module trapped in _start.
		{"wasip1 without main", []string{"build", "--target", "wasip1/wasm32", "-o", executable + ".wasm", file("nomain.oak")}, "OAK-C0201", file("nomain.oak") + ":1:1", "nomain.oak declares none"},
		{"wasip1 main with a parameter", []string{"build", "--target", "wasip1/wasm32", "-o", executable + ".wasm", file("mainarg.oak")}, "OAK-C0202", file("mainarg.oak") + ":1:8", "main cannot take parameters"},
		// Executables the Oak assembler links: no C wrapper, a start stub
		// (or dyld) that passes no argument and exits with the integer
		// result register.
		{"link oak without main", []string{"build", "--link", "oak", "--target", "linux/arm64", "-o", executable, file("nomain.oak")}, "OAK-C0201", file("nomain.oak") + ":1:1", "nomain.oak declares none"},
		{"link oak main with a parameter", []string{"build", "--link", "oak", "--target", "darwin/arm64", "-o", executable, file("mainarg.oak")}, "OAK-C0202", file("mainarg.oak") + ":1:8", "main cannot take parameters"},
		{"link oak main without a result", []string{"build", "--link", "oak", "--target", "darwin/arm64", "-o", executable, file("unit.oak")}, "OAK-C0203", file("unit.oak") + ":1:11", "main returns (), which the start code of an executable linked by the Oak assembler cannot return"},
		{"verified without main", []string{"build", "--verified", "--target", "linux/arm64", "-o", executable, file("nomain.oak")}, "OAK-C0201", file("nomain.oak") + ":1:1", "nomain.oak declares none"},
		{"oak-image main with a parameter", []string{"build", "--link", "oak-image", "--target", "freestanding/arm64", "-o", executable, file("mainarg.oak")}, "OAK-C0202", file("mainarg.oak") + ":1:8", "main cannot take parameters"},
		// An object needs no main, but the wrapper of a parameterless main
		// is compiled into it.
		{"object with a record result", []string{"build", "-o", executable + ".o", file("record.oak")}, "OAK-C0203", file("record.oak") + ":2:11", "main returns P, which the C entry wrapper cannot return"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			status, log := oak(t, tc.args...)
			if status != 1 {
				t.Fatalf("exit %d, want 1\n%s", status, log)
			}
			if want := "error[" + tc.code + "]: " + tc.position + ": "; strings.Count(log, "error[") != 1 || !strings.Contains(log, want) {
				t.Fatalf("want exactly one diagnostic, %q:\n%s", want, log)
			}
			if !strings.Contains(log, tc.title) || !strings.Contains(log, "= help: ") {
				t.Fatalf("the diagnostic does not say %q and what is allowed:\n%s", tc.title, log)
			}
			// No backend ran: no linker or C compiler output, no native
			// lowering verdict, nothing built.
			for _, raw := range []string{"Undefined symbols", "symbol(s) not found", "linker command failed", "clang", "program.c", "C compilation", "unknown type name", "native backend", "Built "} {
				if strings.Contains(log, raw) {
					t.Fatalf("a backend ran (%q):\n%s", raw, log)
				}
			}
		})
	}
	for _, leftover := range []string{executable, executable + ".wasm", executable + ".o", filepath.Join(out, "bin", "library")} {
		if _, err := os.Stat(leftover); err == nil {
			t.Errorf("%s was written by a refused build", leftover)
		}
	}
}

// Commands that need no entry point accept a program without main, an
// empty file and a main with a parameter as they did before the check.
func TestEntryPointNotRequiredByCommandsWithoutAnExecutable(t *testing.T) {
	dir := writeTree(t, entryPrograms)
	out := t.TempDir()
	file := func(name string) string { return filepath.Join(dir, filepath.FromSlash(name)) }
	for _, program := range []string{"nomain.oak", "empty.oak", "mainarg.oak", "mainint.oak", "record.oak", "library"} {
		if status, log := oak(t, "vet", file(program)); status != 0 {
			t.Errorf("oak vet %s: exit %d\n%s", program, status, log)
		}
	}
	for _, program := range []string{"nomain.oak", "empty.oak", "mainarg.oak", "library"} {
		emitted := filepath.Join(out, strings.TrimSuffix(program, ".oak")+".c")
		if status, log := oak(t, "build", "--emit-c", "-o", emitted, file(program)); status != 0 {
			t.Errorf("oak build --emit-c %s: exit %d\n%s", program, status, log)
		} else if info, err := os.Stat(emitted); err != nil || info.Size() == 0 {
			t.Errorf("oak build --emit-c %s wrote no C: %v", program, err)
		}
	}
	// A Wasm core module has no start function: every function is exported
	// (docs/spec/91-wasm.md §1).
	for _, program := range []string{"nomain.oak", "mainarg.oak"} {
		module := filepath.Join(out, strings.TrimSuffix(program, ".oak")+".wasm")
		if status, log := oak(t, "build", "--target", "core/wasm32", "-o", module, file(program)); status != 0 {
			t.Errorf("oak build --target core/wasm32 %s: exit %d\n%s", program, status, log)
		}
	}
	// An object of the Oak assembler's code alone: a module exports its
	// functions and has no main.
	for _, program := range []string{"nomain.oak", "mainarg.oak"} {
		object := filepath.Join(out, strings.TrimSuffix(program, ".oak")+"_oak.o")
		if status, log := oak(t, "build", "--link", "oak", "--target", "freestanding/arm64", "-o", object, file(program)); status != 0 || !strings.Contains(log, "an object of the Oak assembler's code alone") {
			t.Errorf("oak build --link oak for a freestanding target, %s: exit %d\n%s", program, status, log)
		}
	}
	if status, log := oak(t, "prove", "--solver", "go", file("theorem.oak")); status != 0 || !strings.Contains(log, "decided   same") {
		t.Errorf("oak prove of a program without main: exit %d\n%s", status, log)
	}
	if _, err := exec.LookPath("cc"); err != nil {
		t.Skip("no C compiler on PATH")
	}
	// An object the host's C compiler writes.
	for _, program := range []string{"nomain.oak", "empty.oak", "mainarg.oak", "status.oak"} {
		object := filepath.Join(out, strings.TrimSuffix(program, ".oak")+".o")
		if status, log := oak(t, "build", "-o", object, file(program)); status != 0 || !strings.Contains(log, "Built") {
			t.Errorf("oak build -o name.o %s: exit %d\n%s", program, status, log)
		}
	}
	// The compiled witness replaces the program's main by its own driver.
	if status, log := oak(t, "prove", "--solver", "go", "--witness", file("theorem.oak")); status != 0 || !strings.Contains(log, "witnessed in the compiled program") {
		t.Errorf("oak prove --witness of a program without main: exit %d\n%s", status, log)
	}
}

// A program with an entry point builds and runs as before, and exits with
// the status main returns: 0 for a main without a result.
func TestEntryPointAcceptedProgramsRun(t *testing.T) {
	if _, err := exec.LookPath("cc"); err != nil {
		t.Skip("no C compiler on PATH")
	}
	dir := writeTree(t, entryPrograms)
	out := t.TempDir()
	for program, want := range map[string]int{"status.oak": 7, "unit.oak": 0} {
		executable := filepath.Join(out, strings.TrimSuffix(program, ".oak"))
		if status, log := oak(t, "build", "-o", executable, filepath.Join(dir, program)); status != 0 || !strings.Contains(log, "Built") {
			t.Fatalf("oak build %s: exit %d\n%s", program, status, log)
		}
		if status := exitCode(t, exec.Command(executable).Run()); status != want {
			t.Errorf("%s exited %d, want %d", program, status, want)
		}
		if status, log := oak(t, "run", filepath.Join(dir, program)); status != want {
			t.Errorf("oak run %s: exit %d, want %d\n%s", program, status, want, log)
		}
	}
}

// The cross targets, which need Zig's toolchain. A WASI command module's
// _start calls the C entry wrapper, so a program with an entry point builds
// and exits with main's status. A freestanding target's output is a
// relocatable object for the user's own startup code, which needs no main.
func TestEntryPointOnCrossTargets(t *testing.T) {
	requireWASIZig(t)
	dir := writeTree(t, entryPrograms)
	out := t.TempDir()
	for program, want := range map[string]int{"status.oak": 7, "unit.oak": 0} {
		module := filepath.Join(out, strings.TrimSuffix(program, ".oak")+".wasm")
		if status, log := oak(t, "build", "--target", "wasip1/wasm32", "-o", module, filepath.Join(dir, program)); status != 0 || !strings.Contains(log, "Built") {
			t.Fatalf("oak build --target wasip1/wasm32 %s: exit %d\n%s", program, status, log)
		}
		if status := runWASIModule(t, module); status != want {
			t.Errorf("%s as a WASI module exited %d, want %d", program, status, want)
		}
	}
	for _, program := range []string{"nomain.oak", "empty.oak", "mainarg.oak", "status.oak"} {
		object := filepath.Join(out, strings.TrimSuffix(program, ".oak")+"_freestanding.o")
		if status, log := oak(t, "build", "--target", "freestanding/arm64", "-o", object, filepath.Join(dir, program)); status != 0 || !strings.Contains(log, "Built") {
			t.Errorf("oak build --target freestanding/arm64 %s: exit %d\n%s", program, status, log)
		}
	}
	// The wrapper of a parameterless main is compiled into that object too.
	status, log := oak(t, "build", "--target", "freestanding/arm64", "-o", filepath.Join(out, "record.o"), filepath.Join(dir, "record.oak"))
	if status != 1 || !strings.Contains(log, "error[OAK-C0203]: ") || strings.Contains(log, "program.c") {
		t.Errorf("a freestanding object with a record result: exit %d\n%s", status, log)
	}
}
