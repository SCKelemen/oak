package main

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// A checked form builds Ok or Err of the Result the program resolves, and
// the Overflow variant of its Overflow, by name (docs/spec/20-types.md
// section 11; stdlib/std.oak), as the Wasm and native lanes build them.
// The interpreter took Result's first declared variant for Ok, its second
// for Err, and Overflow's first; the Go lowering took Overflow's first; and
// the Oak serializer gave Err a one-variant Overflow of its own, tag 0,
// which a function over the program's Overflow read as its first variant.
// With a program's own Result declared Err first, or its Overflow with
// another variant first, a mode decided a false claim and refuted a true
// one (the name-tables audit, finding 2). Now each finds them by name, and
// a program whose Result or Overflow lacks them gets no verdict.
func TestCheckedFormsFindTheirVariantsByName(t *testing.T) {
	const source = `Overflow: type = Other: u32 | Overflow

Result[T, E]: type = Err: E | Ok: T

outcome: (e: Overflow): u32 = e ? .Overflow => u32(2) | .Other(o) => u32(3)

conv: (x: u32): u32 = u8_checked_u32(x) ? .Ok(v) => u32(1) | .Err(e) => (e ? .Overflow => u32(2) | .Other(o) => u32(3))
arith: (x: u8): u32 = u8_checked_add(x, u8(1)) ? .Ok(v) => u32(1) | .Err(e) => (e ? .Overflow => u32(2) | .Other(o) => u32(3))
float: (x: f32): u32 = u8_checked_f32(x) ? .Ok(v) => u32(1) | .Err(e) => (e ? .Overflow => u32(2) | .Other(o) => u32(3))
passed: (x: u8): u32 = u8_checked_add(x, u8(1)) ? .Ok(v) => u32(1) | .Err(e) => outcome(e)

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
passed_ok: theorem () { passed(u8(5)) == u32(1) }
passed_ok_f: theorem () { passed(u8(5)) == u32(2) }
passed_err: theorem () { passed(u8(255)) == u32(2) }
passed_err_f: theorem () { passed(u8(255)) == u32(3) }

main: (): i32 = 0
`
	// The Result and Overflow of import(std), which the Oak shell does not
	// read: it lays out std's Overflow itself.
	const imported = `import(std)

f: (x: u8): u32 = u8_checked_add(x, u8(1)) ? .Ok(v) => u32(1) | .Err(e) => (e ? .Overflow => u32(2))

in_range: theorem () { f(u8(5)) == u32(1) }
in_range_f: theorem () { f(u8(5)) == u32(2) }
out_of_range: theorem () { f(u8(255)) == u32(2) }
out_of_range_f: theorem () { f(u8(255)) == u32(1) }

main: (): i32 = 0
`
	// Neither of these declares what a checked form names: no verdict,
	// whether the checker refuses the program or every mode leaves it open.
	const missing = `Overflow: type = | Overflow

Result[T, E]: type = Bad: E | Good: T

f: (x: u32): u32 = u8_checked_u32(x) ? .Good(v) => u32(1) | .Bad(e) => u32(2)

good: theorem () { f(u32(5)) == u32(1) }
bad: theorem () { f(u32(5)) == u32(2) }

main: (): i32 = 0
`
	const nameless = `Overflow: type = | Wrapped

Result[T, E]: type = Ok: T | Err: E

f: (x: u32): u32 = u8_checked_u32(x) ? .Ok(v) => u32(1) | .Err(e) => u32(2)

good: theorem () { f(u32(5)) == u32(1) }
bad: theorem () { f(u32(5)) == u32(2) }

main: (): i32 = 0
`
	dir := t.TempDir()
	write := func(name, text string) string {
		path := filepath.Join(dir, name)
		if err := os.WriteFile(path, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
		return path
	}
	decide := []struct {
		path  string
		stems []string
	}{
		{write("variants.oak", source), []string{"conv_ok", "conv_err", "arith_ok", "arith_err", "float_ok", "float_err", "passed_ok", "passed_err"}},
		{write("imported.oak", imported), []string{"in_range", "out_of_range"}},
	}
	others := []string{write("missing.oak", missing), write("nameless.oak", nameless)}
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
	for _, mode := range [][]string{nil, {"--solver", "go"}, {"--solver", "self", "--cross", "go"}} {
		for _, d := range decide {
			got, text := rows(mode, d.path)
			for _, stem := range d.stems {
				if got[stem] != "decided" || got[stem+"_f"] != "refuted" {
					t.Errorf("%v: want %s decided and %s_f refuted, got %q and %q in:\n%s", mode, stem, stem, got[stem], got[stem+"_f"], text)
				}
			}
			if n := 2 * len(d.stems); len(mode) == 4 && !strings.Contains(text, fmt.Sprintf("the Go ladder agrees on %d of %d rows", n, n)) {
				t.Errorf("%v: the Go ladder does not agree on every row of %s:\n%s", mode, filepath.Base(d.path), text)
			}
		}
		for _, other := range others {
			got, text := rows(mode, other)
			for _, name := range []string{"good", "bad"} {
				if got[name] == "decided" || got[name] == "refuted" {
					t.Errorf("%v: %s %s over %s, which does not declare a checked form's variants:\n%s", mode, name, got[name], filepath.Base(other), text)
				}
			}
		}
	}
}
