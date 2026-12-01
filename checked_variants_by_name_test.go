package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// A checked form builds Ok or Err of the Result the program resolves, and
// the Overflow variant of its Overflow, by name (docs/spec/20-types.md
// section 11; stdlib/std.oak), as the Wasm and native lanes and the Oak
// prover build them. The interpreter took Result's first declared variant
// for Ok, its second for Err, and Overflow's first, and the Go lowering
// took Overflow's first: with a program's own Result declared Err first,
// the default mode and --solver go read an in-range value as Err and
// refuted the true claims (the name-tables audit, finding 2). Now every
// one finds them by name, and a program whose Result or Overflow lacks
// them is an error the theorem is open on, never a verdict.
func TestCheckedFormsFindTheirVariantsByName(t *testing.T) {
	const source = `Overflow: type = Other: u32 | Overflow

Result[T, E]: type = Err: E | Ok: T

conv: (x: u32): u32 = u8_checked_u32(x) ? .Ok(v) => u32(1) | .Err(e) => (e ? .Overflow => u32(2) | .Other(o) => u32(3))
arith: (x: u8): u32 = u8_checked_add(x, u8(1)) ? .Ok(v) => u32(1) | .Err(e) => (e ? .Overflow => u32(2) | .Other(o) => u32(3))
float: (x: f32): u32 = u8_checked_f32(x) ? .Ok(v) => u32(1) | .Err(e) => (e ? .Overflow => u32(2) | .Other(o) => u32(3))

conv_ok: theorem () { conv(u32(5)) == u32(1) }
conv_ok_f: theorem () { conv(u32(5)) == u32(2) }
conv_err: theorem () { conv(u32(300)) == u32(2) }
conv_err_f: theorem () { conv(u32(300)) == u32(3) }
arith_ok: theorem () { arith(u8(5)) == u32(1) }
arith_ok_f: theorem () { arith(u8(5)) == u32(2) }
arith_err: theorem () { arith(u8(255)) == u32(2) }
arith_err_f: theorem () { arith(u8(255)) == u32(3) }
float_ok: theorem () { float(2.5) == u32(1) }
float_ok_f: theorem () { float(2.5) == u32(2) }
float_err: theorem () { float(300.0) == u32(2) }
float_err_f: theorem () { float(300.0) == u32(3) }

main: (): i32 = 0
`
	const missing = `Overflow: type = | Overflow

Result[T, E]: type = Bad: E | Good: T

f: (x: u32): u32 = u8_checked_u32(x) ? .Good(v) => u32(1) | .Bad(e) => u32(2)

good: theorem () { f(u32(5)) == u32(1) }
bad: theorem () { f(u32(5)) == u32(2) }

main: (): i32 = 0
`
	dir := t.TempDir()
	file, other := filepath.Join(dir, "variants.oak"), filepath.Join(dir, "missing.oak")
	if err := os.WriteFile(file, []byte(source), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(other, []byte(missing), 0o644); err != nil {
		t.Fatal(err)
	}
	rows := func(mode []string, path string) (map[string]string, string) {
		_, text := oak(t, append(append([]string{"prove"}, mode...), path)...)
		out := map[string]string{}
		for _, line := range strings.Split(text, "\n") {
			if fields := strings.Fields(line); len(fields) >= 2 && strings.HasSuffix(fields[1], ":") && fields[0] != "oak" {
				out[strings.TrimSuffix(fields[1], ":")] = fields[0]
			}
		}
		return out, text
	}
	for _, mode := range [][]string{nil, {"--solver", "go"}} {
		got, text := rows(mode, file)
		for _, stem := range []string{"conv_ok", "conv_err", "arith_ok", "arith_err", "float_ok", "float_err"} {
			if got[stem] != "decided" || got[stem+"_f"] != "refuted" {
				t.Errorf("%v: want %s decided and %s_f refuted, got %q and %q in:\n%s", mode, stem, stem, got[stem], got[stem+"_f"], text)
			}
		}
		got, text = rows(mode, other)
		for _, name := range []string{"good", "bad"} {
			if got[name] != "open" {
				t.Errorf("%v: want %s open over a Result without Ok and Err, got %q in:\n%s", mode, name, got[name], text)
			}
		}
	}
	// Self builds its own Result for a checked form, by name: it is never
	// wrong here, and may decline a match over a program's Overflow.
	for _, path := range []string{file, other} {
		got, text := rows([]string{"--solver", "self", "--cross", "none"}, path)
		for name, status := range got {
			if (strings.HasSuffix(name, "_f") || name == "bad") && status == "decided" || !strings.HasSuffix(name, "_f") && name != "bad" && status == "refuted" {
				t.Errorf("self: %s %s in:\n%s", name, status, text)
			}
		}
	}
}
