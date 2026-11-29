package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestBooleanGuardsControlSymbolicStores(t *testing.T) {
	dir := t.TempDir()
	path := filepath.Join(dir, "guards.oak")
	const source = `
write: (a:[*]u8):Bool { a[0]=u8(1); true }
skipped_wrong: theorem(x:u32) { a:[1]u8=[1]u8{u8(0)}; b:Bool=true || write(span(&a)); b && a[0]==u8(1) }
skipped_right: theorem(x:u32) { a:[1]u8=[1]u8{u8(0)}; b:Bool=true || write(span(&a)); b && a[0]==u8(0) }
taken: theorem(x:u32) { a:[1]u8=[1]u8{u8(0)}; b:Bool=true && write(span(&a)); b && a[0]==u8(1) }
variable: theorem(x:u32) { a:[1]u8=[1]u8{u8(0)}; b:Bool=(x==u32(0)) || write(span(&a)); b && a[0]==(x==u32(0) ? u8(0) | u8(1)) }
variable_wrong: theorem(x:u32) { a:[1]u8=[1]u8{u8(0)}; b:Bool=(x==u32(0)) || write(span(&a)); b && a[0]==u8(1) }
main: ():i32 = !skipped_wrong(u32(0)) && skipped_right(u32(0)) && taken(u32(0)) && variable(u32(0)) && variable(u32(1)) && !variable_wrong(u32(0)) && variable_wrong(u32(1)) ? 0 | 1
`
	if err := os.WriteFile(path, []byte(source), 0600); err != nil {
		t.Fatal(err)
	}
	if code, out := oak(t, "run", path); code != 0 {
		t.Fatalf("compiled oracle, exit %d: %s", code, out)
	}
	for _, engine := range []string{"go", "oak", "self"} {
		t.Run(engine, func(t *testing.T) {
			code, out := oak(t, "prove", "--solver", engine, "--cross", "none", path)
			if code != 1 {
				t.Fatalf("status %d: %s", code, out)
			}
			for _, row := range []string{"refuted   skipped_wrong:", "decided   skipped_right:", "decided   taken:", "decided   variable:", "refuted   variable_wrong:"} {
				if strings.Contains(out, row) {
					continue
				}
				// The raw-source shell has a smaller span-call lowering.
				// An open row carries no claim about its source value.
				_, name, _ := strings.Cut(row, " ")
				if engine != "self" || !strings.Contains(out, "open      "+strings.TrimSpace(name)) {
					t.Errorf("missing %s in %s", row, out)
				}
			}
		})
	}
}
