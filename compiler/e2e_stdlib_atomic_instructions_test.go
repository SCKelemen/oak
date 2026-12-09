package compiler

import (
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"strings"
	"testing"
)

// The package layer is free in the machine code (docs/spec/89-atomic.md
// section 7): each function below is one atomic through a record field of a
// span element, spelled qualified (q_) and flat (f_). At -O2 the C compiler
// emits the same instructions for both, and they are the single atomic
// instruction (LSE) or the exclusive loop (ARMv8.0) the order asks for.
const atomicInstructionProgram = `package main

import("atomic")

Cursor: type = struct { tail: Atomic[u32], head: Atomic[u32], pad: u32 }

pub q_load: (c: [*]Cursor): u32 { atomic.load_seq_cst(c[0].tail) }
pub f_load: (c: [*]Cursor): u32 { atomic_load_seq_cst(c[0].tail) }
pub q_store: (c: [*]Cursor, v: u32): () { atomic.store_release(c[0].tail, v) }
pub f_store: (c: [*]Cursor, v: u32): () { atomic_store_release(c[0].tail, v) }
pub q_add: (c: [*]Cursor, v: u32): u32 { atomic.fetch_add_seq_cst(c[0].tail, v) }
pub f_add: (c: [*]Cursor, v: u32): u32 { atomic_fetch_add_seq_cst(c[0].tail, v) }
pub q_sub: (c: [*]Cursor, v: u32): u32 { atomic.fetch_sub_seq_cst(c[0].tail, v) }
pub f_sub: (c: [*]Cursor, v: u32): u32 { atomic_fetch_sub_seq_cst(c[0].tail, v) }
pub q_and: (c: [*]Cursor, v: u32): u32 { atomic.fetch_and_seq_cst(c[0].tail, v) }
pub f_and: (c: [*]Cursor, v: u32): u32 { atomic_fetch_and_seq_cst(c[0].tail, v) }
pub q_or: (c: [*]Cursor, v: u32): u32 { atomic.fetch_or_seq_cst(c[0].tail, v) }
pub f_or: (c: [*]Cursor, v: u32): u32 { atomic_fetch_or_seq_cst(c[0].tail, v) }
pub q_xor: (c: [*]Cursor, v: u32): u32 { atomic.fetch_xor_seq_cst(c[0].tail, v) }
pub f_xor: (c: [*]Cursor, v: u32): u32 { atomic_fetch_xor_seq_cst(c[0].tail, v) }
pub q_swap: (c: [*]Cursor, v: u32): u32 { atomic.exchange_seq_cst(c[0].tail, v) }
pub f_swap: (c: [*]Cursor, v: u32): u32 { atomic_exchange_seq_cst(c[0].tail, v) }
pub q_cas: (c: [*]Cursor, e: u32, d: u32): u32 { atomic.compare_exchange_seq_cst_seq_cst(c[0].tail, e, d) }
pub f_cas: (c: [*]Cursor, e: u32, d: u32): u32 { atomic_compare_exchange_seq_cst_seq_cst(c[0].tail, e, d) }
`

var asmLocalLabel = regexp.MustCompile(`\.?LBB\d+_\d+|\.L[A-Za-z0-9_.]+`)

// functionInstructions extracts each oak_<name> function's instructions
// from clang's assembly: mnemonics and operands, directives and comments
// dropped, local labels renamed in order of appearance.
func functionInstructions(assembly string) map[string][]string {
	functions := map[string][]string{}
	name := ""
	labels := map[string]string{}
	for _, line := range strings.Split(assembly, "\n") {
		for _, comment := range []string{";", "//"} {
			if at := strings.Index(line, comment); at >= 0 {
				line = line[:at]
			}
		}
		trimmed := strings.TrimSpace(line)
		if trimmed == "" || (strings.HasPrefix(trimmed, ".") && !strings.HasSuffix(trimmed, ":")) {
			continue
		}
		if strings.HasSuffix(trimmed, ":") {
			label := strings.TrimPrefix(strings.TrimSuffix(trimmed, ":"), "_")
			if strings.HasPrefix(label, "oak_q_") || strings.HasPrefix(label, "oak_f_") {
				name, labels = strings.TrimPrefix(label, "oak_"), map[string]string{}
			} else if !strings.HasPrefix(label, "L") && !strings.HasPrefix(label, ".L") {
				name = ""
			}
			continue
		}
		if name == "" {
			continue
		}
		trimmed = asmLocalLabel.ReplaceAllStringFunc(trimmed, func(label string) string {
			if _, seen := labels[label]; !seen {
				labels[label] = "L" + string(rune('a'+len(labels)))
			}
			return labels[label]
		})
		functions[name] = append(functions[name], strings.Join(strings.Fields(trimmed), " "))
	}
	return functions
}

func TestE2EStdlibAtomicNamespaceInstructions(t *testing.T) {
	if runtime.GOARCH != "arm64" {
		t.Skip("the instruction comparison reads AArch64 assembly")
	}
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler on PATH")
	}
	code, err := New().WithPackageDir(atomicModule(t, atomicInstructionProgram)).EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()
	cPath := filepath.Join(dir, "atomic.c")
	if err := os.WriteFile(cPath, []byte(code), 0o644); err != nil {
		t.Fatal(err)
	}
	for _, build := range []struct {
		name, flag string
		// want maps an operation to the mnemonics its body must contain.
		want map[string][]string
	}{
		{"armv8.0 exclusive loops", "-mcpu=cortex-a53", map[string][]string{
			"load": {"ldar"}, "store": {"stlr"},
			"add": {"ldaxr", "add", "stlxr", "cbnz"}, "sub": {"ldaxr", "sub", "stlxr", "cbnz"},
			"and": {"ldaxr", "and", "stlxr", "cbnz"}, "or": {"ldaxr", "orr", "stlxr", "cbnz"},
			"xor": {"ldaxr", "eor", "stlxr", "cbnz"}, "swap": {"ldaxr", "stlxr", "cbnz"},
			"cas": {"ldaxr", "cmp", "stlxr", "cbnz"},
		}},
		{"armv8.1 LSE", "-march=armv8.1-a", map[string][]string{
			"load": {"ldar"}, "store": {"stlr"},
			"add": {"ldaddal"}, "sub": {"ldaddal"}, "and": {"ldclral"}, "or": {"ldsetal"},
			"xor": {"ldeoral"}, "swap": {"swpal"}, "cas": {"casal"},
		}},
	} {
		t.Run(build.name, func(t *testing.T) {
			sPath := filepath.Join(dir, strings.TrimLeft(build.flag, "-")+".s")
			// GCC outlines atomics by default on linux/arm64, replacing the
			// instruction sequence under test with calls to libgcc helpers.
			// Keep the atomics inline so this checks instruction selection.
			if out, err := exec.Command(cc, "-std=c11", "-O2", keepPrivateSymbols, "-S", build.flag, "-mno-outline-atomics", "-Wno-parentheses-equality", "-o", sPath, cPath).CombinedOutput(); err != nil {
				t.Skipf("cc does not accept %s: %s", build.flag, out)
			}
			assembly, err := os.ReadFile(sPath)
			if err != nil {
				t.Fatal(err)
			}
			functions := functionInstructions(string(assembly))
			for operation, mnemonics := range build.want {
				qualified, flat := functions["q_"+operation], functions["f_"+operation]
				if len(qualified) == 0 || len(flat) == 0 {
					t.Fatalf("%s: function bodies not found in the assembly", operation)
				}
				if strings.Join(qualified, "\n") != strings.Join(flat, "\n") {
					t.Errorf("%s: the qualified and flat spellings differ:\n%s\n---\n%s", operation, strings.Join(qualified, "\n"), strings.Join(flat, "\n"))
				}
				for _, mnemonic := range mnemonics {
					found := false
					for _, instruction := range qualified {
						if strings.HasPrefix(instruction, mnemonic+" ") {
							found = true
						}
					}
					if !found {
						t.Errorf("%s: no %s in\n%s", operation, mnemonic, strings.Join(qualified, "\n"))
					}
				}
				// One atomic, a guard, and a return: no call, no helper.
				for _, instruction := range qualified {
					if strings.HasPrefix(instruction, "bl ") && !strings.Contains(instruction, "oak_trap") && !strings.Contains(instruction, "abort") {
						t.Errorf("%s: a call in the body: %s", operation, instruction)
					}
				}
				t.Logf("%-5s %s", operation, strings.Join(qualified, "; "))
			}
		})
	}
}
