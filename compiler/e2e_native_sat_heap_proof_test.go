package compiler

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
)

// Compile the production heap helpers and layout. The heap moves a lower
// variable ID across two parents on an activity tie, then encounters a
// parent that is already first. Check the inverse map on both paths.
func TestNativeSATHeapUpProof(t *testing.T) {
	requireArm64Host(t)
	source, err := os.ReadFile(filepath.Join("..", "prove", "solver", "sat.oak"))
	if err != nil {
		t.Fatal(err)
	}
	section := func(start, end string) string {
		t.Helper()
		_, after, ok := strings.Cut(string(source), "\n"+start)
		section, _, closed := strings.Cut(after, end)
		if !ok || !closed {
			t.Fatalf("cannot locate production declarations starting at %s", start)
		}
		return start + section
	}
	layout := section("SatLayout: type = struct {", "\n}") + "\n}\n"
	helpers := section("sat_heap_before:", "\nsat_heap_down:")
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
  words[3] = u32(1)
  sat_heap_up(span(&words), l.heap_at, l.heap_pos_at, l.activity_at, u32(0))
  sat_heap_up(span(&words), l.heap_at, l.heap_pos_at, l.activity_at, u32(3))
  sat_heap_up(span(&words), l.heap_at, l.heap_pos_at, l.activity_at, u32(1))
  words[0] == u32(1) && words[1] == u32(5) && words[2] == u32(2) && words[3] == u32(4) &&
    words[9] == u32(1) && words[13] == u32(2) && words[12] == u32(4) ? 42 | 1
}
`
	t.Setenv("OAK_NATIVE_ONLY", "sat_heap_before,sat_heap_swap,sat_heap_up")
	var verdict string
	comp := New().WithSource("heap.oak", layout+helpers+main).WithNativeBodies().WithNativeAsm().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
		if d.Source == "native" && strings.Contains(d.Message, "asm unit sat_heap_up:") {
			verdict = d.Message
		}
	})
	_, code, abnormal := buildAndRunFrom(t, "sat_heap_up", comp)
	if abnormal || code != 42 {
		t.Fatalf("heap and inverse map: exit %d, abnormal=%v", code, abnormal)
	}
	if !strings.Contains(verdict, "proven equal to its Oak body") || !strings.Contains(verdict, "span memory it writes") {
		t.Fatalf("expected a complete loop and memory proof; got %q", verdict)
	}
}
