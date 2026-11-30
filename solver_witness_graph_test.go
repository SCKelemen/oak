package main

import (
	"bytes"
	"encoding/binary"
	"errors"
	"fmt"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

// Run the actual Oak constructor and check its entire quotient independently.
// For a fixed leaf assignment, induction over the input rows now gives the
// same value at each mapped row: its operator, width, scalar payload and
// already-equal operands agree. This checks every root, including trap roots.
func TestOakWitnessGraph(t *testing.T) {
	source := "package main\n" +
		lratSourceRegion(t, oakLoweringSource, "Lower: type", "// State words.") +
		lratSourceRegion(t, oakSolverSource, "KIND_PARAM:", "// A bounded quantifier") +
		lratSourceRegion(t, oakLoweringSource, "state: (lw:", "set_state: (lw:") +
		lratSourceRegion(t, oakLoweringSource, "witness_graph:", "// witness_pass evaluates") + `
NONE: u32 = 0xffffffff
LS_TERMS_AT: u32 = 11
TERM_WORDS: u32 = 8
read_word: (): c.UInt32 = c.extern("graph_read")
write_word: (x: c.UInt32): () = c.extern("graph_write")
main: (): i32 {
  lw: Lower
  lw.frames_at = u32(16)
  lw.known_at = u32(8208)
  w: [24592]u32
  b: [270336]u32
  n: u32 = u32(read_word())
  base: u32 = u32(read_word())
  w[LS_TERMS_AT] = base
  i: u32 = 0
  while i < n { b[i] = u32(read_word()); i = i + u32(1) }
  ok: Bool = witness_graph(lw, span(&w), span(&b), n)
  write_word(c.UInt32(ok ? { u32(1) } | { u32(0) }))
  i = u32(0)
  while i < n { write_word(c.UInt32(b[i])); i = i + u32(1) }
  ok ? {
    i = u32(0)
    while i < b[0] { write_word(c.UInt32(w[lw.known_at + i])); i = i + u32(1) }
    count: u32 = base + b[n] * TERM_WORDS + b[2]
    i = u32(0)
    while i < count { write_word(c.UInt32(b[n + i])); i = i + u32(1) }
  } | { }
  0
}
`
	engine := solverTestBinary(t, source, `
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
uint32_t graph_read(void) {
	uint32_t n = 0;
	for (unsigned i = 0; i != 4; ++i) {
		int c = getchar(); if (c == EOF) abort();
		n |= (uint32_t)c << (8 * i);
	}
	return n;
}
void graph_write(uint32_t n) {
	for (unsigned i = 0; i != 4; ++i) putchar((n >> (8 * i)) & 255);
}
`)
	const none = ^uint32(0)
	type term = [8]uint32
	check := func(t *testing.T, terms []term, roots []uint32, accepted bool) {
		t.Helper()
		// Header and four dummy leaf words must survive byte for byte.
		head := []uint32{uint32(len(terms)), 0, uint32(len(roots)), 37, 91, 13, 27, 49}
		for i := range 4 {
			head = append(head, uint32(19+i))
		}
		prefix := slices.Clone(head)
		for _, x := range terms {
			prefix = append(prefix, x[:]...)
		}
		prefix = append(prefix, roots...)
		var in bytes.Buffer
		for _, words := range [][]uint32{{uint32(len(prefix)), uint32(len(head))}, prefix} {
			if err := binary.Write(&in, binary.LittleEndian, words); err != nil {
				t.Fatal(err)
			}
		}
		raw := []byte(lratEntryRun(t, engine, in.Bytes()))
		got := make([]uint32, len(raw)/4)
		if len(raw)%4 != 0 || binary.Read(bytes.NewReader(raw), binary.LittleEndian, got) != nil || len(got) <= len(prefix) {
			t.Fatalf("incomplete output: %d bytes", len(raw))
		}
		if got[0] > 1 || (got[0] == 1) != accepted || !slices.Equal(got[1:1+len(prefix)], prefix) {
			t.Fatalf("acceptance %d, input preserved %t", got[0], slices.Equal(got[1:1+len(prefix)], prefix))
		}
		if !accepted {
			return
		}
		rest := got[1+len(prefix):]
		m, out := rest[:len(terms)], rest[len(terms):]
		if len(out) < len(head) || out[0] >= uint32(len(terms)) || len(out) != len(head)+int(out[0])*8+len(roots) || !slices.Equal(out[1:len(head)], head[1:]) {
			t.Fatalf("invalid result header")
		}
		for i, x := range terms {
			if m[i] >= out[0] {
				t.Fatalf("invalid map for row %d", i)
			}
			for k, child := range x {
				isChild := x[0] == 2 && (k == 3 || k == 4) || x[0] == 3 && (k == 3 || k == 4) || x[0] == 4 && (k == 3 || k == 4 || k == 5)
				if isChild && child != none {
					if child >= uint32(i) || m[child] >= m[i] {
						t.Fatalf("row %d does not follow its operand", i)
					}
					x[k] = m[child]
				}
			}
			at := len(head) + 8*int(m[i])
			if !slices.Equal(out[at:at+8], x[:]) {
				t.Fatalf("row %d maps to %v, want %v", i, out[at:at+8], x)
			}
		}
		for i, root := range roots {
			if v := out[len(out)-len(roots)+i]; v != m[root] {
				t.Fatalf("root %d: %d, want %d", i, v, m[root])
			}
		}
	}
	c := term{1, 0, 64, none, none, none, 0xfedcba98, 0x76543210}
	check(t, []term{c, c}, []uint32{1, 0, 1}, true)
	check(t, []term{c}, []uint32{0}, false)
	for _, kind := range []uint32{5, 6, 7, 8} {
		check(t, []term{c, c, {kind}}, []uint32{1}, false)
	}
	check(t, []term{c, c, {2, 0, 64, 1, 3}}, []uint32{2}, false)
	check(t, []term{c, c}, []uint32{2}, false)
	// More distinct payloads than buckets force collisions. Repeated and
	// transitively repeated rows are interspersed with new operands and widths.
	rng := rand.New(rand.NewSource(172947))
	rows := make([]term, 0, 13000)
	for i := range 8200 {
		t := c
		t[6] = uint32(i)
		rows = append(rows, t)
	}
	rows = append(rows, c, c, term{0, 0, 64, 0, none, none, 0, 0})
	for len(rows) < 12000 {
		n := len(rows)
		if n%5 == 0 {
			rows = append(rows, rows[rng.Intn(n)])
			continue
		}
		child := func() uint32 { return uint32(rng.Intn(n)) }
		k := uint32(2 + rng.Intn(3))
		x := term{k, uint32(rng.Intn(8)), uint32(1 + rng.Intn(64)), child(), child(), none, 0, 0}
		if k == 4 {
			x[5] = child()
		} else if k == 2 && n%7 == 0 {
			x[4] = none
		}
		rows = append(rows, x)
	}
	check(t, rows, []uint32{0, 8199, 8202, 10000, 11999, 8202}, true)
}

// Exercise first-input and subsequent-input exits through the normal source
// worker. In each trap case the claim is false at exactly the same assignment.
func TestOakWitnessGraphSourceOrder(t *testing.T) {
	bin, err := oakSolverBinary()
	if err != nil {
		t.Fatal(err)
	}
	var src strings.Builder
	src.WriteString("mix: (x: u32): u32 {\n  v: u32 = x\n")
	var mask uint32
	for i := range 600 {
		m := uint32(i+1) * 0x9e3779b9
		mask ^= m
		fmt.Fprintf(&src, "  v = v ^ u32(%d)\n", m)
	}
	src.WriteString("  v\n}\n")
	// The scalar comparisons retain a large graph in both forms. Its two mix
	// calls supply shared subexpressions while preserving the original row order.
	for _, x := range []int{0, 7} {
		fmt.Fprintf(&src, "refute%d: theorem (x: u32) { (mix(x) == (x ^ u32(%d))) && x != u32(%d) }\n", x, mask, x)
		fmt.Fprintf(&src, "trap%d: theorem (x: u32) { a: [1]u32 = [1]u32{0}; (mix(x) == (x ^ u32(%d))) && (x != u32(%d) || a[x + u32(1)] == mix(x)) && x != u32(%d) }\n", x, mask, x, x)
	}
	src.WriteString("main: (): i32 = 0\n")
	path := filepath.Join(t.TempDir(), "witness-order.oak")
	if err := os.WriteFile(path, []byte(src.String()), 0600); err != nil {
		t.Fatal(err)
	}
	cmd := exec.CommandContext(t.Context(), bin)
	cmd.Env = append(os.Environ(), "OAK_SOLVER_MODE=prove", "OAK_PROVE_FILE="+path, "OAK_PROVE_CASES=16")
	out, err := cmd.CombinedOutput()
	var exit *exec.ExitError
	if !errors.As(err, &exit) || exit.ExitCode() != 1 {
		t.Fatalf("unexpected status %v: %s", err, out)
	}
	want := "refuted   refute0: counterexample x=0\nrefuted   trap0: the body traps at x=0\nrefuted   refute7: counterexample x=7\nrefuted   trap7: the body traps at x=7\noak prove: 4 refuted\n"
	if string(out) != want {
		t.Fatalf("unexpected concrete witness order:\n%s", out)
	}
}
