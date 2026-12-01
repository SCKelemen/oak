package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/codegen/lean"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/discipline"
	"github.com/SCKelemen/oak/prove"
)

// The source parser keeps its continuations in its frame stack. A call
// cycle that relies on the system compiler's tail calls defeats that bound.
func TestOakParserTailCycles(t *testing.T) {
	model, err := compiler.New().WithPackageDir(filepath.Join("prove", "solver")).Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	for _, d := range model.Diagnostics {
		if d.Code == string(discipline.CodeTailRecursionObligation) && filepath.Base(d.File) == "tree.oak" {
			t.Error(d.PlainText())
		}
	}
}

// TestOakSyntaxAgrees compares the syntax table the serializer written in
// Oak builds for every pending theorem of the corpus with the Go
// serializer's, word for word.
func TestOakSyntaxAgrees(t *testing.T) {
	files, err := filepath.Glob(filepath.Join("spec", "oak", "*.oak"))
	if err != nil || len(files) == 0 {
		t.Fatalf("spec/oak: %v (%d files)", err, len(files))
	}
	for _, file := range files {
		file := file
		if strings.HasSuffix(file, "_lean.oak") {
			continue
		}
		t.Run(filepath.Base(file), func(t *testing.T) {
			source, err := os.ReadFile(file)
			if err != nil {
				t.Fatal(err)
			}
			model, err := compiler.New().WithSyntaxRewrite(prove.Obligations).WithSource(file, string(source)).Check().Get()
			if err != nil {
				t.Fatal(err)
			}
			results, err := prove.TheoremsWith(model, prove.DefaultCases, true)
			if err != nil {
				t.Fatal(err)
			}
			var names []string
			for _, r := range results {
				if r.Status == prove.Pending {
					names = append(names, r.Name)
				}
			}
			dump := filepath.Join(t.TempDir(), "dump.txt")
			t.Setenv("OAK_SOLVER_DUMP", dump)
			code, out := oak(t, "prove", "--solver", "oak", "--cross", "none", file)
			if code != 0 {
				t.Fatalf("exit %d:\n%s", code, out)
			}
			data, _ := os.ReadFile(dump)
			seen := map[int]bool{}
			protocolFile := len(compiler.Protocols(model.Tree)) > 0
			for _, line := range strings.Split(string(data), "\n") {
				fields := strings.Fields(line) // slot k S index n words...
				if len(fields) < 5 || fields[2] != "S" {
					continue
				}
				index, _ := strconv.Atoi(fields[3])
				n, _ := strconv.Atoi(fields[4])
				if seen[index] || index >= len(names) || len(fields) != 5+n {
					continue
				}
				seen[index] = true
				got := make([]uint32, n)
				for i := range got {
					x, _ := strconv.ParseUint(fields[5+i], 10, 32)
					got[i] = uint32(x)
				}
				checkParameterDirectory(t, names[index], got)
				want, ok := prove.GoSyntax(model, names[index])
				if !ok {
					// The Oak side takes more than the Go serializer where a
					// bare variant's type comes from its context.
					if protocolFile {
						t.Logf("%s: serialized in Oak, refused by the Go serializer", names[index])
					} else {
						t.Errorf("%s: serialized in Oak, refused by the Go serializer", names[index])
					}
					continue
				}
				if len(got) != len(want) {
					t.Errorf("%s: %d words in Oak, %d in Go", names[index], len(got), len(want))
				}
				for i := range got {
					if i < len(want) && got[i] != want[i] {
						t.Errorf("%s: word %d is %d in Oak, %d in Go", names[index], i, got[i], want[i])
						break
					}
				}
			}
			// A file with protocol declarations is lowered by the Go
			// compiler into projections the Oak front end does not build
			// yet: its tables are compared where the Oak side produced
			// one, and completeness is not required.
			if !protocolFile {
				for i, name := range names {
					if _, ok := prove.GoSyntax(model, name); ok && !seen[i] {
						t.Errorf("%s: serialized in Go, not in Oak", name)
					}
				}
				if len(seen) == 0 && len(names) > 0 {
					t.Fatalf("no syntax table dumped for %d pending theorems", len(names))
				}
			}
			t.Logf("%d of %d pending theorems compared", len(seen), len(names))
		})
	}
}

// Function parameter starts are prefix sums. The Oak reader uses the last row's
// end as the parameter table size, including when that row has no parameters.
func checkParameterDirectory(t *testing.T, name string, words []uint32) {
	t.Helper()
	const header, row = 16, 8
	if len(words) < header || uint64(words[0]) > uint64((len(words)-header)/row) {
		t.Fatalf("%s: truncated syntax function directory", name)
	}
	var params uint64
	for f := 0; f < int(words[0]); f++ {
		off := header + f*row
		if uint64(words[off]) != params {
			t.Fatalf("%s: function %d starts at parameter %d, want %d", name, f, words[off], params)
		}
		params += uint64(words[off+1])
	}
	// These are the wire section widths from asm/syntax.go. Check that the
	// directory leads all the way to the end of the actual serialized table.
	total := uint64(header) + uint64(words[0])*row + params*4 + uint64(words[6])*8 +
		uint64(words[7])*2 + uint64(words[8])*2 + uint64(words[10])*3 + uint64(words[9]) +
		uint64(words[1])*8 + uint64(words[2])
	if total != uint64(len(words)) {
		t.Fatalf("%s: directory and section counts imply %d words, got %d", name, total, len(words))
	}
}

func TestOakSyntaxParameterDirectoryProof(t *testing.T) {
	leanBin := leanBinary(t)
	model, err := compiler.New().WithPackageDir(filepath.Join("prove", "solver")).Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	const namespace = "Oak.ParameterDirectory"
	worker, err := lean.Emit(model.Tree.Root, model.TypeChecker, namespace, map[string]bool{"syn_param_total": true})
	if err != nil {
		t.Fatal(err)
	}
	proof, err := os.ReadFile(filepath.Join("benchmarks", "solver", "SyntaxParameterDirectory.lean"))
	if err != nil {
		t.Fatal(err)
	}
	path := filepath.Join(t.TempDir(), "ParameterDirectory.lean")
	if err := os.WriteFile(path, append([]byte(worker), proof...), 0600); err != nil {
		t.Fatal(err)
	}
	out, err := exec.CommandContext(t.Context(), leanBin, path).CombinedOutput()
	if err != nil {
		t.Fatalf("parameter directory proof: %v\n%s", err, out)
	}
	if err := cnfAxiomAudit(string(out), namespace, []string{"parameter_total"}); err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
}

func TestOakSyntaxParameterEdges(t *testing.T) {
	file := filepath.Join(t.TempDir(), "mixed.oak")
	source := `pair: (x: u32, y: u32): u32 = x + y
zero: (): u32 = 0
unary: (x: u32): u32 = x
mixed: theorem (x: u32) = pair(unary(x), zero()) == x
mixed_refuted: theorem (x: u32) = pair(unary(x), zero()) == x + u32(1)
mixed_trap: theorem (x: u32) = pair(unary(x), zero()) == x / x
`
	if err := os.WriteFile(file, []byte(source), 0600); err != nil {
		t.Fatal(err)
	}
	for _, solver := range []string{"self", "go"} {
		code, out := oak(t, "prove", "--solver", solver, "--cross", "none", file)
		if code != 1 {
			t.Fatalf("%s exit %d: %s", solver, code, out)
		}
		for _, row := range []string{"decided   mixed:", "refuted   mixed_refuted: counterexample x=0", "refuted   mixed_trap: the body traps at x=0"} {
			if !strings.Contains(out, row) {
				t.Errorf("%s missing %q in:\n%s", solver, row, out)
			}
		}
	}
}
