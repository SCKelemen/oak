package compiler

import (
	"strings"
	"testing"
)

// What a call is, the checker says, for every emitter (ast.CallBinding,
// library request D58). A program may declare a refinement under the name
// of a builtin type, `u8: type = u16 where value > 5`; a call of the name
// is then the checked construction of the refinement and no conversion
// (docs/spec/20-types.md section 12), and where a type is written the
// name is still the builtin's.
//
// The Lean extraction and the Metal emitter read the callee's name before
// they asked what the call was. Each program below was extracted, or
// emitted, as the builtin's conversion: `u32(u8(x))` over a u16 became
// `((x.toUInt8).toUInt32)`, a well-typed definition of another function
// than the program's, without the predicate, under which a theorem that
// is false of the program holds; and a kernel that stores `u16(u8(x[gid]))`
// stored 44 on the device where its host realization stored 300.

// namedLikeABuiltin are builtin type names a refinement over u16 is
// declared under, each another type than its base.
var namedLikeABuiltin = []string{"u8", "u32", "u64", "i8", "i16", "i32", "i64"}

// The extraction of a program that declares its refinement under a
// builtin type's name is the extraction of the same program with the
// refinement under a name of its own: the construction with its
// predicate, and a theorem whose parameter is annotated with the builtin
// has no hypothesis the program did not write.
//
// The two tests of the extraction start no toolchain: they read the text
// the compiler extracts. A run that leaves out the tests that need Lean
// selects them by that word in their names, so these two do not carry it.
func TestTheExtractionStatesARefinementConstructionWhateverItsName(t *testing.T) {
	for _, c := range []struct {
		name, source, has string
		// converts is a builtin conversion the source applies: every call
		// of a refinement's name constructs it, so the refinement is not
		// declared under this one.
		converts string
	}{
		{"the result of a function",
			"@: type = u16 where value > 5\nf: (x: u16): u16 = u16(@(x))\nkeeps: theorem (x: u16) { x <= 5 || f(x) == x }\n",
			"if (decide (r1 > (5 : UInt16))) then pure () else none", ""},
		{"the argument of a conversion",
			"@: type = u16 where value > 5\ng: (x: u16): u32 = u32(@(x))\ncut: theorem (x: u16) { x <= 5 || g(x) < 256 }\n",
			"if (decide (r1 > (5 : UInt16))) then pure () else none", "u32"},
		{"an inferred local",
			"@: type = u16 where value > 5\nf: (x: u16): Bool {\n  y := @(x)\n  u16(y) == x\n}\nholds: theorem (x: u16) { x <= 5 || f(x) }\n",
			"if (decide (r1 > (5 : UInt16))) then pure () else none", ""},
		{"a theorem's parameter annotated with the builtin",
			"@: type = u16 where value > 5\nabove: theorem (x: u8) { x > 5 }\n",
			"theorem above_holds (x : UInt8) (fuel : Nat)", ""},
	} {
		t.Run(c.name, func(t *testing.T) {
			extract := func(refinement string) string {
				text, err := New().WithSource("main.oak", strings.ReplaceAll(c.source, "@", refinement)+"main: (): i32 = 0\n").EmitLean("Oak.Named").Get()
				if err != nil {
					t.Fatalf("with the refinement named %s: %v", refinement, err)
				}
				return text
			}
			own := extract("Above")
			if !strings.Contains(own, c.has) {
				t.Fatalf("the extraction under a name of its own does not hold %q:\n%s", c.has, own)
			}
			for _, builtin := range namedLikeABuiltin {
				if builtin == c.converts {
					continue
				}
				// The extraction declares the refinement under its name;
				// nothing else of it may depend on the name.
				want := strings.ReplaceAll(own, "Above", builtin)
				if named := extract(builtin); named != want {
					t.Errorf("the refinement named %s is extracted as another program than the refinement named Above:\n%s\nwant\n%s", builtin, named, want)
				}
			}
		})
	}
}

// A parameter annotated with a refinement under a name of its own still
// carries the predicate as the theorem's hypothesis.
func TestTheExtractionKeepsTheHypothesisOfARefinedParameter(t *testing.T) {
	text, err := New().WithSource("main.oak", "Above: type = u16 where value > 5\nabove: theorem (x: Above) { u16(x) > 5 }\nmain: (): i32 = 0\n").EmitLean("Oak.Named").Get()
	if err != nil {
		t.Fatal(err)
	}
	if want := "theorem above_holds (x : UInt16) (h_x : (decide (x > (5 : UInt16))) = true) (fuel : Nat)"; !strings.Contains(text, want) {
		t.Fatalf("the theorem lost its hypothesis: want %q in\n%s", want, text)
	}
}

// A kernel has no construction of a refinement (docs/spec/56-kernels.md,
// OAK-K0101), whatever the refinement is named: in the kernel's body and
// in a helper it calls. Every command says so at the kernel.
func TestAKernelRefusesARefinementConstructionWhateverItsName(t *testing.T) {
	for _, name := range append([]string{"Above"}, namedLikeABuiltin...) {
		for place, body := range map[string]string{
			"in the kernel": "keep: (gid: u32, x: []u16, out: [*]u16): () (kernel) = {\n  gid < len(out) && gid < len(x) ? { out[gid] = u16(@(x[gid])) }\n}\n",
			"in a helper":   "held: (v: u16): u16 = u16(@(v))\nkeep: (gid: u32, x: []u16, out: [*]u16): () (kernel) = {\n  gid < len(out) && gid < len(x) ? { out[gid] = held(x[gid]) }\n}\n",
		} {
			t.Run(name+" "+place, func(t *testing.T) {
				source := "package main\n\n" + strings.ReplaceAll("@: type = u16 where value > 5\n"+body, "@", name) + "main: (): i32 = 0\n"
				root := writeModule(t, map[string]string{"oak.mod": helloManifest, "main.oak": source})
				want := "the construction " + name + "(...) of a refinement is outside the kernel subset"
				if result, err := New().WithPackageDir(root).EmitMetal().Get(); err == nil {
					t.Fatalf("the kernel is emitted:\n%s", result.Source)
				} else if !strings.Contains(err.Error(), want) {
					t.Fatalf("the Metal emitter says\n%v\nwant %q", err, want)
				}
				_, err := New().WithPackageDir(root).Check().Get()
				if err == nil || !strings.Contains(err.Error(), "OAK-K0101") || !strings.Contains(err.Error(), want) {
					t.Fatalf("a check that generates nothing says\n%v\nwant OAK-K0101 with %q", err, want)
				}
			})
		}
	}
}

// The builtin's conversion in a kernel is the cast it was.
func TestAKernelKeepsTheBuiltinConversion(t *testing.T) {
	source := "package main\n\nwiden: (gid: u32, x: []u8, out: [*]u16): () (kernel) = {\n  gid < len(out) && gid < len(x) ? { out[gid] = u16(x[gid]) }\n}\nmain: (): i32 = 0\n"
	root := writeModule(t, map[string]string{"oak.mod": helloManifest, "main.oak": source})
	result, err := New().WithPackageDir(root).EmitMetal().Get()
	if err != nil {
		t.Fatal(err)
	}
	if want := metalText("$out[$gid] = ((ushort)$x[$gid]);"); !strings.Contains(result.Source, want) {
		t.Fatalf("missing %q in:\n%s", want, result.Source)
	}
}
