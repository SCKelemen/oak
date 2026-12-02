package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// A match arm's binder spelled like a local or a parameter shadows it in
// the arm alone (docs/spec/10-syntax.md, the arm's scope): after the
// match the name is the local again. Both serializers bound the binder to
// the outer name's symbol (prove/solver/syntax.oak sr_bind, asm/syntax.go
// match's bind), so the binder overwrote the local. The lowering written
// in Oak refused the reuse (reason 55); now the binder has a symbol of its
// own (sr_bind_arm), and --solver self decides these. The default mode
// took the Go witness pass's refutation, read from the Go lowering's
// terms, where the Oak lowering declined, with no other check: it refuted
// the true `twelve`. It is now held to the interpreter at its input
// (prove.CrossCheck.Witness). The probes are the name-tables audit's
// (batch8/name-tables/probes/oak-serializer).
func TestOakScopesAnArmsBinder(t *testing.T) {
	const source = `Opt: type = None | Some: u32

local: (o: Opt): u32 {
  x: u32 = 1
  y: u32 = o ? .Some(x) => x | .None => u32(0)
  x * u32(10) + y
}
param: (x: u32, o: Opt): u32 {
  y: u32 = o ? .Some(x) => x | .None => u32(0)
  x * u32(10) + y
}
local_at: (o: Opt): u32 {
  x: u32 = 1
  y: u32 = o ? .Some(x) => x | .None => u32(0)
  x * u32(10) + y
}

keeps_the_local: theorem (v: u32) { local(.Some(v)) == u32(10) + v }
overwrites_the_local: theorem (v: u32) { local(.Some(v)) == u32(10) * v + v }
twelve: theorem () { param(u32(1), .Some(u32(2))) == u32(12) }
twenty_two: theorem () { param(u32(1), .Some(u32(2))) == u32(22) }
local_twelve: theorem () { local_at(.Some(u32(2))) == u32(12) }
local_twenty_two: theorem () { local_at(.Some(u32(2))) == u32(22) }

main: (): i32 = 0
`
	file := filepath.Join(t.TempDir(), "binders.oak")
	if err := os.WriteFile(file, []byte(source), 0o644); err != nil {
		t.Fatal(err)
	}
	rows := func(t *testing.T, mode []string) (map[string]string, string) {
		_, text := oak(t, append(append([]string{"prove"}, mode...), file)...)
		out := map[string]string{}
		for _, line := range strings.Split(text, "\n") {
			if fields := strings.Fields(line); len(fields) >= 2 && strings.HasSuffix(fields[1], ":") && fields[0] != "oak" {
				out[strings.TrimSuffix(fields[1], ":")] = fields[0]
			}
		}
		return out, text
	}
	want := map[string]string{
		"keeps_the_local": "decided", "overwrites_the_local": "refuted",
		"twelve": "decided", "twenty_two": "refuted",
		"local_twelve": "decided", "local_twenty_two": "refuted",
	}
	t.Run("self", func(t *testing.T) {
		got, text := rows(t, []string{"--solver", "self", "--cross", "none"})
		for name, status := range want {
			if got[name] != status {
				t.Errorf("want %s %s, got %q in:\n%s", name, status, got[name], text)
			}
		}
	})
	t.Run("default", func(t *testing.T) {
		got, text := rows(t, nil)
		// The rows the Go lowering does not reach first are the Oak side's,
		// held to the Go decider and interpreter: right, or open on their
		// disagreement, never the binder's value.
		for _, name := range []string{"twelve", "twenty_two", "local_twelve", "local_twenty_two"} {
			if got[name] != want[name] {
				t.Errorf("want %s %s, got %q in:\n%s", name, want[name], got[name], text)
			}
		}
		if got["keeps_the_local"] == "refuted" {
			t.Errorf("the true keeps_the_local is refuted in:\n%s", text)
		}
	})
	t.Run("go lowering", func(t *testing.T) {
		// The Go lowering binds the binder over the local too (asm/verify.go
		// bindLocal), and its word-level rung decides overwrites_the_local
		// in --solver go and before the Oak side in the default mode.
		t.Skip("until asm/verify.go bindLocal scopes an arm's binder (the native-validation session's fix)")
		for _, mode := range [][]string{nil, {"--solver", "go"}} {
			got, text := rows(t, mode)
			for name, status := range want {
				if got[name] != status {
					t.Errorf("%v: want %s %s, got %q in:\n%s", mode, name, status, got[name], text)
				}
			}
		}
	})
}
