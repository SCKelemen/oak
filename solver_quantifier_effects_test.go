package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestOrderedQuantifierEvidence(t *testing.T) {
	const body = `
later_trap: theorem (unused: u32) = exists (b: Bool) { assert(!b); true }
first_trap: theorem (unused: u32) = forall (b: Bool) { assert(b); true }
touch: (v: [*]u8): Bool { v[0] = v[0] + u8(1); true }
count_once: theorem (unused: u32) {
  n: u8 = 0
  holds: Bool = forall (b: Bool) { n = n + u8(1); true }
  holds && n == u8(1)
}
count_twice: theorem (unused: u32) {
  n: u8 = 0
  holds: Bool = forall (b: Bool) { n = n + u8(1); true }
  holds && n == u8(2)
}
span_once: theorem (unused: u32) {
  a: [1]u8 = [1]u8{ u8(0) }
  holds: Bool = forall (b: Bool) { touch(span(&a)) }
  holds && a[0] == u8(1)
}
pure: theorem (x: u32) = exists (b: Bool) { b == (x == u32(0)) }
main: (): i32 = 0
`
	for _, width := range []string{"wide", "finite"} {
		src := body
		if width == "finite" {
			src = strings.ReplaceAll(src, "unused: u32", "unused: Bool")
		}
		path := filepath.Join(t.TempDir(), "quant.oak")
		if err := os.WriteFile(path, []byte(src), 0600); err != nil {
			t.Fatal(err)
		}
		for _, solver := range []string{"go", "self"} {
			t.Run(width+"/"+solver, func(t *testing.T) {
				code, out := oak(t, "prove", "--solver", solver, "--cross", "none", path)
				if code != 1 {
					t.Fatalf("status %d:\n%s", code, out)
				}
				seen := map[string]string{}
				for _, row := range scalarProofRow.FindAllStringSubmatch(out, -1) {
					seen[row[2]] = row[1]
				}
				for name, want := range map[string]bool{"later_trap": true, "first_trap": false, "count_once": false, "count_twice": true, "span_once": false, "pure": true} {
					got := seen[name]
					if got == "" || want && got == "refuted" || !want && got == "decided" {
						t.Errorf("%s: %s\n%s", name, got, out)
					}
				}
				if seen["pure"] != "decided" {
					t.Fatalf("pure quantification: %s", out)
				}
				if width == "finite" && solver == "go" && (seen["later_trap"] != "decided" || seen["count_once"] != "refuted" || seen["count_twice"] != "decided" || seen["span_once"] != "refuted") {
					t.Fatalf("finite runtime evidence: %s", out)
				}
			})
		}
	}
}
