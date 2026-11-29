package compiler

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
)

// Compile the production upward sift and layout. The heap moves a lower
// variable ID across two parents on an activity tie, then encounters a
// parent that is already first. Check the inverse map on both paths.
func TestNativeSATHeapUpProof(t *testing.T) {
	requireArm64Host(t)
	layout := satHeapProofRegion(t, "SatLayout: type = struct {", "\n}") + "\n}\n"
	sift := satHeapProofRegion(t, "sat_heap_up:", "\nsat_heap_down:")
	main := `
main: (): i32 {
  l: SatLayout
  l.heap_at = u32(0)
  l.heap_pos_at = u32(8)
  l.activity_at = u32(16)
  words: [24]u32
  words[0] = u32(5)
  words[1] = u32(4)
  words[2] = u32(2)
  words[3] = u32(3)
  words[4] = u32(0)
  words[5] = u32(1)
  sat_heap_up(span(&words), l.heap_at, l.heap_pos_at, l.activity_at, u32(0))
  sat_heap_up(span(&words), l.heap_at, l.heap_pos_at, l.activity_at, u32(5))
  sat_heap_up(span(&words), l.heap_at, l.heap_pos_at, l.activity_at, u32(1))
  words[0] == u32(1) && words[1] == u32(5) && words[2] == u32(2) && words[5] == u32(4) &&
    words[9] == u32(1) && words[13] == u32(2) && words[12] == u32(6) ? 42 | 1
}
`
	checkNativeSATHeapSift(t, "sat_heap_up", layout+sift+main)
}

// Two of four children tie at maximal activity. The lower ID moves first,
// then its only child moves. The next sift stops at its
// starting position. Check a zero-size heap with unusable offsets as well.
func TestNativeSATHeapDownProof(t *testing.T) {
	requireArm64Host(t)
	source := satHeapProofRegion(t, "sat_heap_rank:", "\nsat_heap_insert:") + `
main: (): i32 {
  words: [24]u32
  words[0] = u32(5)
  words[1] = u32(1)
  words[2] = u32(4)
  words[3] = u32(3)
  words[4] = u32(0)
  words[5] = u32(2)
  i: u32 = 0
  while i < u32(6) { words[u32(8) + words[i]] = i + u32(1); i = i + u32(1) }
  words[20] = u32(4294967295)
  words[17] = u32(4294967295)
  words[18] = u32(2147483648)
  sat_heap_down(span(&words), u32(99), u32(99), u32(99), u32(0), u32(0))
  sat_heap_down(span(&words), u32(0), u32(8), u32(16), u32(6), u32(0))
  sat_heap_down(span(&words), u32(0), u32(8), u32(16), u32(6), u32(0))
  words[0] == u32(1) && words[1] == u32(2) && words[5] == u32(5) &&
    words[9] == u32(1) && words[10] == u32(2) && words[13] == u32(6) ? 42 | 1
}
`
	checkNativeSATHeapSift(t, "sat_heap_down", source)
}

func satHeapProofRegion(t *testing.T, start, end string) string {
	t.Helper()
	source, err := os.ReadFile(filepath.Join("..", "prove", "solver", "sat.oak"))
	if err != nil {
		t.Fatal(err)
	}
	_, after, ok := strings.Cut(string(source), "\n"+start)
	section, _, closed := strings.Cut(after, end)
	if !ok || !closed {
		t.Fatalf("cannot locate production declarations starting at %s", start)
	}
	return start + section
}

func checkNativeSATHeapSift(t *testing.T, name, source string) {
	t.Helper()
	t.Setenv("OAK_NATIVE_ONLY", name)
	var verdict string
	comp := New().WithSource("heap.oak", source).WithNativeBodies().WithNativeAsm().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
		if d.Source == "native" && strings.Contains(d.Message, "asm unit "+name+":") {
			verdict = d.Message
		}
	})
	_, code, abnormal := buildAndRunFrom(t, name, comp)
	if abnormal || code != 42 {
		t.Fatalf("heap and inverse map: exit %d, abnormal=%v", code, abnormal)
	}
	if !strings.Contains(verdict, "proven equal to its Oak body") || !strings.Contains(verdict, "span memory it writes") {
		t.Fatalf("expected a complete loop and memory proof; got %q", verdict)
	}
}
