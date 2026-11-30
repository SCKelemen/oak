package main

import (
	"bytes"
	"context"
	"encoding/binary"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/prove"
)

func encodeSolverTestWords(words []uint32) []byte {
	b := make([]byte, 4*len(words))
	for i, w := range words {
		binary.LittleEndian.PutUint32(b[4*i:], w)
	}
	return b
}

// A one-bit parameter as the theorem's claim. Its negation has one SAT model.
func cnfParameterFrame() []uint32 {
	problem := []uint32{1, 1, 1, 0, 0, 0, 0, 0}
	problem = append(problem, 1) // leaf width, followed by its 64 variable IDs
	problem = append(problem, make([]uint32, 64)...)
	problem = append(problem, 0, 0, 1, 0, 0, 0, 0, 0) // parameter term
	problem = append(problem, 0)                      // root term
	return append([]uint32{uint32(len(problem)), 64, 128, 10}, problem...)
}

func TestOakCNFStreamAdmission(t *testing.T) {
	solver, err := oakSolverBinary()
	if err != nil {
		t.Fatal(err)
	}
	run := func(input []byte, want string) {
		t.Helper()
		ctx, cancel := context.WithTimeout(t.Context(), 5*time.Second)
		defer cancel()
		cmd := exec.CommandContext(ctx, solver)
		cmd.Env = append(os.Environ(), "OAK_SOLVER_MODE=cnf", "OAK_RECORD_FILE=")
		cmd.Stdin = bytes.NewReader(input)
		out, err := cmd.CombinedOutput()
		if err != nil || !strings.HasSuffix(string(out), want) {
			t.Fatalf("CNF frame of %d bytes: %v, got %q, want suffix %q", len(input), err, out, want)
		}
	}
	const unknown = "s UNKNOWN 7\n"
	words := cnfParameterFrame()
	frame := encodeSolverTestWords(words)
	run(frame, "s SATISFIABLE\nv -1 0\n")
	for _, n := range []int{0, 15, 16, 47, 48, len(frame) - 4, len(frame) - 1} {
		run(frame[:n], unknown)
	}
	run(append(append([]byte(nil), frame...), 0), unknown)
	for _, change := range []struct{ word, value uint32 }{
		{0, words[0] + 1}, {1, ^uint32(0)}, {2, 7}, {2, ^uint32(0)},
		{4, 0}, {6, 0}, {8, 1}, {uint32(len(words) - 1), 1},
	} {
		bad := append([]uint32(nil), words...)
		bad[change.word] = change.value
		run(encodeSolverTestWords(bad), unknown)
	}
}

func TestOakCNFRecordFailure(t *testing.T) {
	source, err := os.ReadFile(filepath.Join("prove", "testdata", "solver-backends.oak"))
	if err != nil {
		t.Fatal(err)
	}
	model, err := compiler.New().WithSource("claim.oak", string(source)).SemanticModel().Get()
	if err != nil {
		t.Fatal(err)
	}
	p, reason, err := prove.ProblemFor(model, "advance_mask_bound", "interleaved", asm.NodeBudget)
	if err != nil || reason != "" {
		t.Fatalf("lower theorem: %s, %v", reason, err)
	}
	solver, err := oakSolverBinary()
	if err != nil {
		t.Fatal(err)
	}
	frame := append([]uint32{uint32(len(p.Words)), uint32(asm.NodeBudget), uint32(p.Terms)*6144 + 65536, OakSATBudget}, p.Words...)
	// The failure paths below are reached only by a claim the clause engine
	// has to refute: one the lowering folds to a constant asks for no record.
	// With a record that can be written, this claim must be refuted by search.
	t.Run("recorded", func(t *testing.T) {
		ctx, cancel := context.WithTimeout(t.Context(), 30*time.Second)
		defer cancel()
		cmd := exec.CommandContext(ctx, solver)
		cmd.Env = append(os.Environ(), "OAK_SOLVER_MODE=cnf", "OAK_RECORD_FILE="+filepath.Join(t.TempDir(), "record"))
		cmd.Stdin = bytes.NewReader(encodeSolverTestWords(frame))
		out, err := cmd.CombinedOutput()
		if err != nil || !bytes.Contains(out, []byte("s UNSATISFIABLE")) || bytes.Contains(out, []byte("s CONSTANT")) {
			t.Fatalf("the claim no longer reaches the clause engine, so the record failures below test nothing: %v\n%s", err, out[max(0, len(out)-256):])
		}
	})
	for name, path := range map[string]string{"directory": t.TempDir(), "overlong": strings.Repeat("x", 1100)} {
		t.Run(name, func(t *testing.T) {
			ctx, cancel := context.WithTimeout(t.Context(), 30*time.Second)
			defer cancel()
			cmd := exec.CommandContext(ctx, solver)
			cmd.Env = append(os.Environ(), "OAK_SOLVER_MODE=cnf", "OAK_RECORD_FILE="+path)
			cmd.Stdin = bytes.NewReader(encodeSolverTestWords(frame))
			out, err := cmd.CombinedOutput()
			if err != nil || !bytes.Contains(out, []byte("\nlrat 7 ")) || !bytes.Contains(out, []byte("\ns UNKNOWN 5 ")) || bytes.Contains(out, []byte("s UNSATISFIABLE")) {
				t.Fatalf("record failure did not produce an unknown verdict: %v\n%s", err, out[max(0, len(out)-256):])
			}
		})
	}
}

func TestOakSolverStreamAdmission(t *testing.T) {
	solver, err := oakSolverBinary()
	if err != nil {
		t.Fatal(err)
	}
	// One true constant, one root, one named theorem; no source files.
	p := []uint32{1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0}
	body := append([]uint32{0, 0, 1, uint32(len(p))}, p...)
	body = append(body, 1, uint32('x'))
	words := append([]uint32{1, 1, 4096, uint32(len(body))}, body...)
	good := encodeSolverTestWords(words)
	run := func(name string, input []byte, valid bool) {
		t.Helper()
		t.Run(name, func(t *testing.T) {
			ctx, cancel := context.WithTimeout(t.Context(), 10*time.Second)
			defer cancel()
			cmd := exec.CommandContext(ctx, solver)
			cmd.Env = append(os.Environ(), "OAK_SOLVER_MODE=", "OAK_SOLVER_VARIANT=0", "OAK_SOLVER_CANCEL_FD=")
			cmd.Stdin = bytes.NewReader(input)
			out, err := cmd.CombinedOutput()
			if valid {
				if err != nil || !strings.HasPrefix(string(out), "0 0 ") {
					t.Fatalf("valid stream: %v: %s", err, out)
				}
			} else {
				e, ok := err.(*exec.ExitError)
				if !ok || e.ExitCode() != 2 || len(out) != 0 {
					t.Fatalf("malformed stream: %v: %q", err, out)
				}
			}
		})
	}
	run("valid", good, true)
	for n := 0; n < len(good); n++ {
		run(fmt.Sprintf("truncated-%d", n), good[:n], false)
	}
	run("trailing-byte", append(append([]byte{}, good...), 0), false)
	faults := map[string][2]uint32{
		"body-overflow": {3, ^uint32(0)}, "terms-overflow": {1, ^uint32(0)}, "budget-overflow": {2, ^uint32(0)},
		"file-count": {5, ^uint32(0)}, "variant-count": {6, ^uint32(0)}, "problem-size": {7, ^uint32(0)},
		"small-problem": {7, 1}, "understated-terms": {1, 0}, "name-overflow": {uint32(len(words) - 2), ^uint32(0)},
		"theorem-count": {0, 2},
	}
	for name, f := range faults {
		bad := append([]uint32{}, words...)
		bad[f[0]] = f[1]
		run(name, encodeSolverTestWords(bad), false)
	}
	// File metadata must fit both its input span and the widened parser arena.
	for _, n := range []uint32{^uint32(0), 67108864} {
		run(fmt.Sprintf("source-size-%d", n), encodeSolverTestWords([]uint32{0, 1, 4096, 3, 0, 1, n}), false)
	}
}

// Execute every allocation failure mask on an admitted empty stream. The
// allocator is the only substituted production dependency; reads use a fixed
// complete frame so allocation schedules are deterministic.
func TestOakSolverStreamAllocationFailures(t *testing.T) {
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()
	files, err := filepath.Glob(filepath.Join("prove", "solver", "*.oak"))
	if err != nil {
		t.Fatal(err)
	}
	for _, path := range files {
		if filepath.Base(path) == "main.oak" {
			continue
		}
		b, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		s := string(b)
		if filepath.Base(path) == "driver.oak" {
			s = strings.ReplaceAll(s, `c.extern("malloc")`, `c.extern("lrat_test_malloc")`)
			s = strings.ReplaceAll(s, `c.extern("free")`, `c.extern("lrat_test_free")`)
			s = strings.ReplaceAll(s, `c.extern("read")`, `c.extern("stream_test_read")`)
		}
		if err := os.WriteFile(filepath.Join(dir, filepath.Base(path)), []byte(s), 0600); err != nil {
			t.Fatal(err)
		}
	}
	source := strings.Replace(oakSolverDriverSource, "main: (): i32 {", "driver_unused_main: (): i32 {", 1) + `
reset_stream: (mask: c.UInt32, source: c.UInt32): () = c.extern("stream_test_reset")
reset_sat: (mask: c.UInt32): () = c.extern("sat_test_reset")
reset_cnf: (mask: c.UInt32): () = c.extern("cnf_test_reset")
outstanding: (): c.UInt32 = c.extern("lrat_test_live")
bad: (): c.UInt32 = c.extern("lrat_test_bad")
main: (): i32 {
 mask: u32 = 0
 while mask < u32(1024) {
  reset_stream(c.UInt32(mask), c.UInt32(1))
  result: i32 = stream_main()
  assert(result == (mask == u32(0) ? { i32(0) } | { i32(3) }))
  assert(outstanding() == c.UInt32(0))
  assert(bad() == c.UInt32(0))
  mask = mask + u32(1)
 }
 mask = u32(0)
 while mask < u32(16) {
  reset_stream(c.UInt32(mask), c.UInt32(0))
  assert(stream_main() == (mask == u32(0) ? { i32(0) } | { i32(3) }))
  assert(outstanding() == c.UInt32(0) && bad() == c.UInt32(0))
  mask = mask + u32(1)
 }
 mask = u32(0)
 while mask < u32(8) {
  reset_sat(c.UInt32(mask))
  assert(sat_main() == i32(0))
  write_flush()
  assert(outstanding() == c.UInt32(0) && bad() == c.UInt32(0))
  mask = mask + u32(1)
 }
 mask = u32(0)
 while mask < u32(16) {
  reset_cnf(c.UInt32(mask))
  assert(cnf_main() == i32(0))
  write_flush()
  assert(outstanding() == c.UInt32(0) && bad() == c.UInt32(0))
  mask = mask + u32(1)
 }
 i32(0)
}
`
	if err := os.WriteFile(filepath.Join(dir, "main.oak"), []byte(source), 0600); err != nil {
		t.Fatal(err)
	}
	generated, err := compiler.New().WithPackageDir(dir).EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	shim := strings.Replace(lratAllocationShim, "n > 1048576", "n > 536870912", 1) + `
#include <string.h>
static size_t stream_at;
static const unsigned char stream_bytes[24]={0,0,0,0, 1,0,0,0, 0,16,0,0, 2,0,0,0, 0,0,0,0, 0,0,0,0};
static const unsigned char source_bytes[]={0,0,0,0, 1,0,0,0, 0,16,0,0, 3,0,0,0, 0,0,0,0, 1,0,0,0, 0,0,0,0};
// One variable and one positive unit clause in the little-endian SAT protocol.
static const unsigned char sat_bytes[]={
 'T','B','R','L', 1,0,0,0, 1,0,0,0, 2,0,0,0, 0,0,0,0,
 16,0,0,0, 32,0,0,0, 10,0,0,0, 1,0,0,0, 1,0,0,0
};
static const unsigned char *input;
static size_t length;
void stream_test_reset(uint32_t mask,uint32_t source) {
 lrat_test_reset_mask(mask);stream_at=0;
 input=source?source_bytes:stream_bytes; length=source?sizeof(source_bytes):sizeof(stream_bytes);
}
void sat_test_reset(uint32_t mask) {lrat_test_reset_mask(mask);stream_at=0;input=sat_bytes;length=sizeof(sat_bytes);}
uint64_t stream_test_read(int fd,void *dest,size_t n) {
 if(fd!=0) abort();
 if(n>length-stream_at) n=length-stream_at;
 memcpy(dest,input+stream_at,n);stream_at+=n;return n;
}
`
	var cnfBytes []string
	for _, b := range encodeSolverTestWords(cnfParameterFrame()) {
		cnfBytes = append(cnfBytes, fmt.Sprint(b))
	}
	shim += "static const unsigned char cnf_bytes[]={" + strings.Join(cnfBytes, ",") + "};\n" + `
void cnf_test_reset(uint32_t mask) {lrat_test_reset_mask(mask);stream_at=0;input=cnf_bytes;length=sizeof(cnf_bytes);}
`
	cpath, spath, bin := filepath.Join(dir, "entry.c"), filepath.Join(dir, "shim.c"), filepath.Join(dir, "entry")
	for path, s := range map[string]string{cpath: generated, spath: shim} {
		if err := os.WriteFile(path, []byte(s), 0600); err != nil {
			t.Fatal(err)
		}
	}
	ctx, cancel := context.WithTimeout(t.Context(), 3*time.Minute)
	defer cancel()
	if out, err := exec.CommandContext(ctx, cc, "-std=c99", "-O1", "-o", bin, cpath, spath, "-lm").CombinedOutput(); err != nil {
		t.Fatalf("compile: %v\n%s", err, out)
	}
	cmd := exec.CommandContext(ctx, bin)
	cmd.Env = append(os.Environ(), "OAK_SOLVER_CANCEL_FD=", "OAK_SOLVER_VARIANT=0")
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("failure masks: %v\n%s", err, out)
	} else {
		text := string(out)
		if !strings.Contains(text, "s SATISFIABLE\nv 1 0\n"+strings.Repeat("s UNKNOWN 5 0\n", 7)) ||
			!strings.Contains(text, "s SATISFIABLE\nv -1 0\n") || strings.Count(text, "s UNKNOWN 7\n") != 15 {
			t.Fatalf("unexpected SAT or CNF outcomes across allocation masks:\n%s", out)
		}
	}
}
