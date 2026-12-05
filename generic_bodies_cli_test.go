package main

import (
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// A generic function whose body holds a function literal, a quantifier or
// a variant of its type parameter is the function written at the type for
// every command (docs/spec/20-types.md §11.2): `oak vet` accepts it, the C
// lane and the native lane build it to the same program, `oak run` runs
// it, and `oak prove` decides a theorem through it. Each of these commands
// refused the program: `cannot instantiate twice: type arguments must be
// mangleable concrete types`, and `undefined variable: Status` for the
// variant.
func TestGenericBodyOnEveryCommand(t *testing.T) {
	dir := writeTree(t, map[string]string{"bodies.oak": `apply: (f: (u32) -> u32, v: u32): u32 = f(v)

twice[T]: (x: T, v: u32): u32 = apply(fn(n: u32): u32 = n * 2, v)

refl[T]: (x: T): Bool = forall (v: T) { v == v }

Status: type =
  | Ok: u8
  | Bad

make[T]: (v: u8): T = T.Ok(v)

score: (s: Status): u32 = s ? | .Ok(v) => u32(v) | .Bad => u32(0)

literal_doubles: theorem (v: u8) { twice[u8](u8(1), u32(v)) == u32(v) * u32(2) }

every_byte_is_itself: theorem (y: u8) { refl[u8](y) }

variant_keeps_its_payload: theorem (v: u8) { score(make[Status](v)) == u32(v) }

main: (): i32 = refl[Bool](true) ? i32_bits_u32(twice[u8](u8(1), u32(16)) + score(make[Status](u8(10)))) | 1
`})
	file := filepath.Join(dir, "bodies.oak")
	if status, log := oak(t, "vet", file); status != 0 {
		t.Fatalf("oak vet: exit %d:\n%s", status, log)
	}
	out := t.TempDir()
	for _, lane := range [][]string{{"build"}, {"build", "--native"}} {
		binary := filepath.Join(out, "program"+strings.TrimPrefix(lane[len(lane)-1], "--"))
		if status, log := oak(t, append(lane, "-o", binary, file)...); status != 0 {
			t.Fatalf("oak %s: exit %d:\n%s", strings.Join(lane, " "), status, log)
		}
		if status := exitCode(t, exec.Command(binary).Run()); status != 42 {
			t.Errorf("oak %s: the program exits %d, want 42", strings.Join(lane, " "), status)
		}
	}
	if status, log := oak(t, "run", file); status != 42 {
		t.Errorf("oak run: exit %d, want 42:\n%s", status, log)
	}
	status, log := oak(t, "prove", file)
	if status != 0 {
		t.Fatalf("oak prove: exit %d:\n%s", status, log)
	}
	for _, want := range []string{"literal_doubles", "every_byte_is_itself", "variant_keeps_its_payload", "oak prove: 3 decided"} {
		if !strings.Contains(log, want) {
			t.Errorf("oak prove does not say %q:\n%s", want, log)
		}
	}
}

// What a specialization does not carry is refused by every command with
// one diagnostic that says what is in the way and where, and no backend
// runs. The reason was the same sentence about type arguments for each.
func TestGenericFunctionNotSpecializedOnEveryCommand(t *testing.T) {
	dir := writeTree(t, map[string]string{"capture.oak": `apply: (f: (u32) -> u32, v: u32): u32 = f(v)

addx[T]: (x: T, v: u32): u32 = apply(fn(n: u32): u32 = n + u32(x), v)

main: (): i32 = i32_bits_u32(addx[u8](u8(2), u32(20)) + addx[u16](u16(2), u32(18)))
`})
	file := filepath.Join(dir, "capture.oak")
	out := t.TempDir()
	const want = "error[OAK-T1007]: 3:38: the function literal captures x: T, which the generic function addx declares with a type parameter: a specialization has no storage for that capture\n"
	for _, command := range [][]string{
		{"vet", file},
		{"build", "-o", filepath.Join(out, "program"), file},
		{"build", "--emit-c", "-o", filepath.Join(out, "program.c"), file},
		{"build", "--native", "-o", filepath.Join(out, "native"), file},
		{"run", file},
		{"prove", file},
	} {
		t.Run(strings.Join(command[:len(command)-1], " "), func(t *testing.T) {
			status, log := oak(t, command...)
			if status == 0 || strings.Count(log, "error[") != 1 || !strings.Contains(log, placed(want, file)) {
				t.Fatalf("exit %d, want a failure with exactly the diagnostic %q:\n%s", status, placed(want, file), log)
			}
			for _, raw := range []string{"mangleable", "codegen:", "C compilation", "Built "} {
				if strings.Contains(log, raw) {
					t.Fatalf("%q in the output:\n%s", raw, log)
				}
			}
		})
	}
}
