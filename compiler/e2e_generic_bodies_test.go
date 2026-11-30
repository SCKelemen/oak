package compiler

import (
	"errors"
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
)

// What a generic body may hold (docs/spec/20-types.md §11.2). The copy a
// specialization is made from had no case for a function literal or a
// quantifier, so a generic function that held one was refused, with a
// message about its type arguments, where the same function written at
// the type built. `T.Variant(v)` was a method call on the argument's name:
// the parser cannot know that a type parameter names a sum type, and the
// pass that rewrites the form for a declared type runs before any function
// is specialized (compiler/variants.go).
//
// Each body is specialized at one type and written at that type under the
// specialization's own symbol. The two agree in what `oak vet` says, in the
// C, in the exit status of the C lane and of the native lane, and in what
// the interpreter returns.

const applyU32 = "apply: (f: (u32) -> u32, v: u32): u32 = f(v)\n"

const wasNotInstantiated = "refused: cannot instantiate: type arguments must be mangleable concrete types"

var genericBodyCases = []specializationCase{
	{
		name:    "function literal",
		generic: applyU32 + "twice[T]: (x: T, v: u32): u32 = apply(fn(n: u32): u32 = n * 2, v)\nmain: (): i32 = i32_bits_u32(twice[u8](u8(1), u32(21)))\n",
		rewrite: []string{"twice[T]: (x: T,", "twice_u8: (x: u8,", "twice[u8](", "twice_u8("},
		want:    42,
		was:     wasNotInstantiated,
	},
	{
		name:    "function literal whose parameter, result and local are the type parameter",
		generic: "apply2[A]: (f: (A) -> A, v: A): A = f(v)\ndbl[T]: (v: T): T = apply2[T](fn(n: T): T {\n  m: T = n + n\n  m\n}, v)\nmain: (): i32 = i32(dbl[u8](u8(21)))\n",
		rewrite: []string{"dbl[T]: (v: T): T = apply2[T](fn(n: T): T {\n  m: T = n + n", "dbl_u8: (v: u8): u8 = apply2[u8](fn(n: u8): u8 {\n  m: u8 = n + n", "dbl[u8](", "dbl_u8("},
		want:    42,
		was:     wasNotInstantiated,
	},
	{
		name:    "function literal bound to a local and called",
		generic: "twice[T]: (x: T, v: u32): u32 {\n  f := fn(n: u32): u32 = n * 2\n  f(v)\n}\nmain: (): i32 = i32_bits_u32(twice[u8](u8(1), u32(21)))\n",
		rewrite: []string{"twice[T]: (x: T,", "twice_u8: (x: u8,", "twice[u8](", "twice_u8("},
		want:    42,
		was:     wasNotInstantiated,
	},
	{
		name:    "function literal bound to a local of a function type over the type parameter",
		generic: "same[T]: (x: T): T {\n  f: (T) -> T = fn(n: T): T = n\n  f(x)\n}\nmain: (): i32 = i32(same[u8](u8(42)))\n",
		rewrite: []string{"same[T]: (x: T): T {\n  f: (T) -> T = fn(n: T): T = n", "same_u8: (x: u8): u8 {\n  f: (u8) -> u8 = fn(n: u8): u8 = n", "same[u8](", "same_u8("},
		want:    42,
		was:     wasNotInstantiated,
	},
	{
		name:    "function literal in two specializations",
		generic: applyU32 + "twice[T]: (x: T, v: u32): u32 = apply(fn(n: u32): u32 = n * 2, v)\nmain: (): i32 = i32_bits_u32(twice[u8](u8(1), u32(10)) + twice[u16](u16(1), u32(11)))\n",
		rewrite: []string{"twice[T]: (x: T, v: u32): u32 = apply(fn(n: u32): u32 = n * 2, v)\n", "twice_u8: (x: u8, v: u32): u32 = apply(fn(n: u32): u32 = n * 2, v)\ntwice_u16: (x: u16, v: u32): u32 = apply(fn(n: u32): u32 = n * 2, v)\n", "twice[u8](", "twice_u8(", "twice[u16](", "twice_u16("},
		want:    42,
		was:     wasNotInstantiated,
	},
	{
		// The capture is passed as an argument of a clone of the callee
		// before any function is specialized (compiler/closures.go), so the
		// template holds no literal. It built before, and is here so that
		// it stays what the function written at the type is.
		name:    "function literal that captures a local of a type that names no type parameter",
		generic: applyU32 + "scale[T]: (x: T, v: u32): u32 {\n  k: u32 = 2\n  apply(fn(n: u32): u32 = n * k, v)\n}\nmain: (): i32 = i32_bits_u32(scale[u8](u8(1), u32(21)))\n",
		rewrite: []string{"scale[T]: (x: T,", "scale_u8: (x: u8,", "scale[u8](", "scale_u8("},
		want:    42,
		was:     "built",
	},
	{
		name:    "quantifier over a type the body names",
		generic: "all[T]: (x: T): Bool = forall (n: u8) { n + u8(1) - u8(1) == n }\nmain: (): i32 = all[u8](u8(1)) ? 42 | 1\n",
		rewrite: []string{"all[T]: (x: T)", "all_u8: (x: u8)", "all[u8](", "all_u8("},
		want:    42,
		was:     wasNotInstantiated,
	},
	{
		name:    "quantifier over the type parameter",
		generic: "refl[T]: (x: T): Bool = forall (v: T) { v == v }\nmain: (): i32 = (refl[u8](u8(1)) && refl[Bool](true)) ? 42 | 1\n",
		rewrite: []string{"refl[T]: (x: T): Bool = forall (v: T) { v == v }\n", "refl_u8: (x: u8): Bool = forall (v: u8) { v == v }\nrefl_Bool: (x: Bool): Bool = forall (v: Bool) { v == v }\n", "refl[u8](", "refl_u8(", "refl[Bool](", "refl_Bool("},
		want:    42,
		was:     wasNotInstantiated,
	},
	{
		name:    "quantifier whose body reads a parameter of the type parameter",
		generic: "has[T]: (x: T): Bool = exists (v: T) { v == x }\nmain: (): i32 = has[u8](u8(7)) ? 42 | 1\n",
		rewrite: []string{"has[T]: (x: T): Bool = exists (v: T)", "has_u8: (x: u8): Bool = exists (v: u8)", "has[u8](", "has_u8("},
		want:    42,
		was:     wasNotInstantiated,
	},
	{
		name:    "quantifier inside a function literal",
		generic: "check: (f: (u8) -> Bool, v: u8): Bool = f(v)\nholds[T]: (x: T, v: u8): Bool = check(fn(n: u8): Bool = forall (m: u8) { m + n == n + m }, v)\nmain: (): i32 = holds[u16](u16(1), u8(3)) ? 42 | 1\n",
		rewrite: []string{"holds[T]: (x: T,", "holds_u16: (x: u16,", "holds[u16](", "holds_u16("},
		want:    42,
		was:     wasNotInstantiated,
	},
	{
		name:    "function literal and quantifier in a function with a constraint",
		generic: applyU32 + "Shape: type = { a: u8 }\nS: type = struct { a: u8 }\ntwice[T: Shape]: (x: T, v: u32): u32 = apply(fn(n: u32): u32 = n * 2, v)\nall[T: Shape]: (x: T): Bool = forall (n: u8) { n + x.a == x.a + n }\nmain: (): i32 = all(S { a: 1 }) ? i32_bits_u32(twice(S { a: 1 }, u32(21))) | 1\n",
		rewrite: []string{"twice[T: Shape]: (x: T,", "twice_S: (x: S,", "twice(S {", "twice_S(S {", "all[T: Shape]: (x: T)", "all_S: (x: S)", "all(S {", "all_S(S {"},
		want:    42,
		was:     wasNotInstantiated,
	},
	{
		name:    "function literal in a function with an extensible-record parameter",
		generic: applyU32 + "S: type = struct { a: u8, b: u8 }\ntwice: (p: { r | a: u8 }, v: u32): u32 = apply(fn(n: u32): u32 = n * 2, v) + u32(p.a)\nmain: (): i32 = i32_bits_u32(twice(S { a: 2, b: 0 }, u32(20)))\n",
		rewrite: []string{"twice: (p: { r | a: u8 },", "twice_S: (p: S,", "twice(S {", "twice_S(S {"},
		want:    42,
		was:     wasNotInstantiated,
	},
	{
		name:    "variant of the type parameter with a payload",
		generic: "Status: type =\n  | Ok: u8\n  | Bad\nmake[T]: (v: u8): T = T.Ok(v)\nmain: (): i32 {\n  s: Status = make[Status](u8(42))\n  s ? | .Ok(v) => i32(v) | .Bad => 1\n}\n",
		rewrite: []string{"make[T]: (v: u8): T = T.Ok(v)", "make_Status: (v: u8): Status = Status.Ok(v)", "make[Status](", "make_Status("},
		want:    42,
		was:     "refused: undefined variable: Status",
	},
	{
		name:    "variant of the type parameter without a payload",
		generic: "Status: type =\n  | Ok: u8\n  | Bad\nbad[T]: (v: u8): T = T.Bad\nmain: (): i32 {\n  s: Status = bad[Status](u8(1))\n  s ? | .Ok(v) => i32(v) | .Bad => 42\n}\n",
		rewrite: []string{"bad[T]: (v: u8): T = T.Bad", "bad_Status: (v: u8): Status = Status.Bad", "bad[Status](", "bad_Status("},
		want:    42,
		was:     "accepted by vet, then the C compiler: use of undeclared identifier 'Status'",
	},
	{
		name:    "variant of the type parameter as an argument and in a match arm",
		generic: "Status: type =\n  | Ok: u8\n  | Bad\nread: (s: Status): u8 = s ? | .Ok(v) => v | .Bad => u8(1)\nflip[T]: (s: T, v: u8): u8 = s ? | T.Ok(n) => read(T.Bad) + n | T.Bad => read(T.Ok(v))\nmain: (): i32 = i32(flip[Status](Status.Bad, u8(40)) + flip[Status](Status.Ok(u8(1)), u8(9)))\n",
		rewrite: []string{"flip[T]: (s: T, v: u8): u8 = s ? | T.Ok(n) => read(T.Bad) + n | T.Bad => read(T.Ok(v))", "flip_Status: (s: Status, v: u8): u8 = s ? | Status.Ok(n) => read(Status.Bad) + n | Status.Bad => read(Status.Ok(v))", "flip[Status](", "flip_Status("},
		want:    42,
		was:     "refused: undefined variable: Status",
	},
}

func TestGenericBodyRunsAsTheFunctionWrittenAtTheType(t *testing.T) {
	for _, c := range genericBodyCases {
		t.Run(c.name, func(t *testing.T) {
			c.agrees(t)
			for form, source := range map[string]string{"generic": c.generic, "concrete": c.concrete()} {
				if code, abnormal := buildNativeAndRun(t, "specialization", New().WithSource("specialization.oak", source)); abnormal || code != c.want {
					t.Errorf("%s: built with the native lane the program exits (%d, abnormal=%v), want %d", form, code, abnormal, c.want)
				}
			}
		})
	}
}

// A generic function of a package, with a function literal and a variant of
// its type parameter, instantiated from another package at two types: each
// specialization has its own literal, and the variant is the argument's,
// which another package declares.
func TestGenericBodyOfAPackage(t *testing.T) {
	root := writeModule(t, map[string]string{
		"oak.mod": helloManifest,
		"lib/lib.oak": `package lib

apply: (f: (u32) -> u32, v: u32): u32 = f(v)

pub twice[T]: (x: T, v: u32): u32 = apply(fn(n: u32): u32 = n * 2, v)

pub make[T]: (v: u8): T = T.Ok(v)

pub small[T]: (x: T): Bool = forall (v: T) { v == v }
`,
		"main.oak": `package main

lib := import("example.com/hello/lib")

Mine: type =
  | Ok: u8
  | Empty

main: (): i32 = {
  a: u32 = lib.twice(u8(1), u32(5))
  b: u32 = lib.twice(u16(1), u32(6))
  m: Mine = lib.make[Mine](u8(19))
  d: u8 = m ? | .Ok(v) => v | .Empty => u8(0)
  ok: Bool = lib.small(u8(1)) && lib.small(true)
  ok ? i32_bits_u32(a + b) + i32(d) + 1 | 1
}
`,
	})
	if code, abnormal := buildPackageAndRun(t, New().WithPackageDir(root)); abnormal || code != 42 {
		t.Fatalf("exit=(%d,%v), want 42", code, abnormal)
	}
}

// notSpecializedCase is a generic function with something a specialization
// does not carry: one OAK-T1007, at the construct in the template or at
// the call for what the call gives, saying which and what to write.
type notSpecializedCase struct {
	name   string
	source string
	at     string // line:column
	title  string
	help   string
	// lines is how many OAK-T1007 the check reports: one, however many
	// calls instantiate the function, unless the message names the
	// argument.
	lines int
}

var notSpecializedCases = []notSpecializedCase{
	{
		name:   "function literal that captures a parameter of the type parameter",
		source: applyU32 + "addx[T]: (x: T, v: u32): u32 = apply(fn(n: u32): u32 = n + u32(x), v)\nmain: (): i32 = i32_bits_u32(addx[u8](u8(2), u32(20)) + addx[u16](u16(2), u32(18)))\n",
		at:     "2:38",
		title:  "the function literal captures x: T, which the generic function addx declares with a type parameter: a specialization has no storage for that capture",
		help:   "pass the value to the callee as a parameter, or declare what the literal reads with a type that names no type parameter",
		lines:  1,
	},
	{
		name:   "function literal that captures a local of the type parameter",
		source: applyU32 + "addk[T]: (x: T, v: u32): u32 {\n  k: T = x\n  apply(fn(n: u32): u32 = n + u32(k), v)\n}\nmain: (): i32 = i32_bits_u32(addk[u8](u8(2), u32(40)))\n",
		at:     "4:9",
		title:  "the function literal captures k: T, which the generic function addk declares with a type parameter: a specialization has no storage for that capture",
		help:   "pass the value to the callee as a parameter",
		lines:  1,
	},
	{
		// The body of a function with a constraint is checked once at
		// its declaration, where the capture was the ordinary rejection,
		// with notes about a shape the source has.
		name:   "function literal that captures a parameter of a constrained type parameter",
		source: applyU32 + "Shape: type = { a: u8 }\nS: type = struct { a: u8 }\nadda[T: Shape]: (x: T, v: u32): u32 = apply(fn(n: u32): u32 = n + u32(x.a), v)\nmain: (): i32 = i32_bits_u32(adda(S { a: 2 }, u32(40)))\n",
		at:     "4:45",
		title:  "the function literal captures x: T, which the generic function adda declares with a type parameter: a specialization has no storage for that capture",
		help:   "pass the value to the callee as a parameter",
		lines:  1,
	},
	{
		name:   "function literal that captures an extensible-record parameter",
		source: applyU32 + "S: type = struct { a: u8, b: u8 }\nadda: (p: { r | a: u8 }, v: u32): u32 = apply(fn(n: u32): u32 = n + u32(p.a), v)\nmain: (): i32 = i32_bits_u32(adda(S { a: 2, b: 0 }, u32(40)))\n",
		at:     "3:47",
		title:  "the function literal captures p: { r | a: u8 }, which the function adda declares with an extensible record type: a specialization has no storage for that capture",
		help:   "pass the value to the callee as a parameter",
		lines:  1,
	},
	{
		name:   "record shape as the argument of an extensible-record parameter",
		source: "keepa: (p: { r | a: u8 }): u8 = p.a\nmain: (): i32 = i32(keepa({ a: u8(42), b: u8(0) }))\n",
		at:     "2:26",
		title:  "the function keepa is not specialized: the type of its extensible-record parameter p is struct{ a: u8, b: u8 } here, and a specialization is named by its type arguments: a record shape that no declaration names has no name",
		help:   "write the function at that type",
		lines:  1,
	},
	{
		name:   "function declared inside the body",
		source: "outer[T]: (x: T, v: u32): u32 {\n  inner: (n: u32): u32 = n * 2\n  inner(v)\n}\nmain: (): i32 = i32_bits_u32(outer[u8](u8(1), u32(10)) + outer[u16](u16(1), u32(11)))\n",
		at:     "2:3",
		title:  "the generic function outer is not specialized: the function inner is declared inside its body, and a specialization does not carry a declaration",
		help:   "declare it at package level",
		lines:  1,
	},
	{
		name:   "parameter with the name of the type parameter",
		source: "f[T]: (T: u8, x: T): u8 = T\nmain: (): i32 = i32(f[u8](u8(42), u8(1)))\n",
		at:     "1:8",
		title:  "the generic function f is not specialized: the parameter T has the name of its type parameter T, which a specialization would read as the type",
		help:   "rename it",
		lines:  1,
	},
	{
		name:   "local with the name of the type parameter",
		source: "f[T]: (x: T): u8 {\n  T: u8 = 42\n  T\n}\nmain: (): i32 = i32(f[u8](u8(1)))\n",
		at:     "2:3",
		title:  "the generic function f is not specialized: the local T has the name of its type parameter T, which a specialization would read as the type",
		help:   "rename it",
		lines:  1,
	},
	{
		name:   "parameter of a function literal with the name of the type parameter",
		source: applyU32 + "f[T]: (x: T, v: u32): u32 = apply(fn(T: u32): u32 = T * 2, v)\nmain: (): i32 = i32_bits_u32(f[u8](u8(1), u32(21)))\n",
		at:     "2:38",
		title:  "the generic function f is not specialized: the parameter of a function literal T has the name of its type parameter T, which a specialization would read as the type",
		help:   "rename it",
		lines:  1,
	},
	{
		name:   "binder with the name of the type parameter",
		source: "f[T]: (x: T): Bool = forall (T: u8) { T == T }\nmain: (): i32 = f[u8](u8(1)) ? 42 | 1\n",
		at:     "1:30",
		title:  "the generic function f is not specialized: the binder T has the name of its type parameter T, which a specialization would read as the type",
		help:   "rename it",
		lines:  1,
	},
	{
		name:   "record constructor where the argument is an application",
		source: "Box[A]: type = struct { v: A }\nmk[T]: (v: u8): T = T { v: v }\nmain: (): i32 {\n  b: Box[u8] = mk[Box[u8]](u8(42))\n  i32(b.v)\n}\n",
		at:     "2:21",
		title:  "the generic function mk is not specialized: T is Box[u8] here, and the constructor of a record literal is written as one name",
		help:   "instantiate it at a type the source writes as one name, or write this without the type where the expected type is known",
		lines:  1,
	},
	{
		name:   "variant where the argument is an application",
		source: "Opt[A]: type =\n  | Some: A\n  | None\nmk[T]: (v: u8): T = T.Some(v)\nmain: (): i32 {\n  o: Opt[u8] = mk[Opt[u8]](u8(42))\n  o ? | .Some(v) => i32(v) | .None => 1\n}\n",
		at:     "4:21",
		title:  "the generic function mk is not specialized: T is Opt[u8] here, and a variant is qualified by a type written as one name",
		help:   "write .Some where the expected type is T",
		lines:  1,
	},
	{
		name:   "type argument that is an array",
		source: "id[T]: (x: T): T = x\nmain: (): i32 {\n  a: [4]u8 = [1, 2, 3, 4]\n  b: [4]u8 = id(a)\n  i32(b[0]) + 41\n}\n",
		at:     "4:16",
		title:  "the generic function id is not specialized: its type parameter T is [4]u8 here, and a specialization is named by its type arguments: an array type has no name",
		help:   "write the function at that type, or declare a record that holds the value and instantiate at the record",
		lines:  1,
	},
	{
		name:   "type argument that is a view",
		source: "count[T]: (v: T): u32 = 42\nmain: (): i32 {\n  a: [4]u8 = [1, 2, 3, 4]\n  i32_bits_u32(count(view(&a)))\n}\n",
		at:     "4:21",
		title:  "the generic function count is not specialized: its type parameter T is []u8 here, and a specialization is named by its type arguments: a view has no name",
		help:   "write the function at that type",
		lines:  1,
	},
	{
		name:   "type argument that is a function type",
		source: "call[F]: (f: F, v: u32): u32 = f(v)\ndbl: (n: u32): u32 = n * 2\nmain: (): i32 = i32_bits_u32(call(dbl, u32(21)))\n",
		at:     "3:34",
		title:  "the generic function call is not specialized: its type parameter F is fn(u32) -> u32 here, and a specialization is named by its type arguments: a function type has no name",
		help:   "write the function at that type",
		lines:  1,
	},
}

// notSpecializedAt is a diagnostic's place as a command prints it.
func notSpecializedAt(d *diagnostic.Diagnostic) string {
	return fmt.Sprintf("%d:%d", d.Range.Start.Line+1, d.Range.Start.Character+1)
}

func TestGenericFunctionNotSpecializedSaysWhatAndWhere(t *testing.T) {
	for _, tt := range notSpecializedCases {
		t.Run(tt.name, func(t *testing.T) {
			// The check every command runs, and the one `oak vet` and a
			// build hold to the code generator.
			for lane, comp := range map[string]Compilation{
				"check": New().WithSource("generic.oak", tt.source),
				"vet":   New().WithSource("generic.oak", tt.source).WithCodegenChecks(),
			} {
				_, err := comp.Check().Get()
				var refused *DiagnosticError
				if !errors.As(err, &refused) || refused.Phase != "typecheck" {
					t.Fatalf("%s: want a rejection by the type checker, got %v", lane, err)
				}
				var reported []string
				for _, d := range refused.Diagnostics {
					if d.Code != "OAK-T1007" {
						continue
					}
					reported = append(reported, d.PlainText())
					if at := notSpecializedAt(d); at != tt.at || d.Title != tt.title {
						t.Errorf("%s: %s %s, want %s %s", lane, at, d.Title, tt.at, tt.title)
					}
					if !strings.Contains(d.PlainText(), "= help: "+tt.help) {
						t.Errorf("%s: the help does not say %q:\n%s", lane, tt.help, d.PlainText())
					}
					if !strings.Contains(d.PlainText(), "docs/spec/") {
						t.Errorf("%s: no note names the section that states the limit:\n%s", lane, d.PlainText())
					}
				}
				if len(reported) != tt.lines {
					t.Errorf("%s: %d OAK-T1007, want %d:\n%s", lane, len(reported), tt.lines, err)
				}
				if strings.Contains(err.Error(), "mangleable") || strings.Contains(err.Error(), "error[OAK-T0401]") {
					t.Errorf("%s: the old message, or the rule for a capture the source already follows:\n%s", lane, err)
				}
			}
		})
	}
}

// A form the copy does not rewrite is what the checker judges where the
// type is declared: `T.Variant(v)` at a type that is no sum type, or that
// has no such variant, says of the argument what the same text says of the
// type.
func TestGenericBodyIsJudgedAsTheTextAtTheType(t *testing.T) {
	for _, tt := range []struct {
		name, generic string
		rewrite       []string
	}{
		{"variant of a type that is no sum type", "make[T]: (v: u8): T = T.Ok(v)\nmain: (): i32 = i32(make[u8](u8(42)))\n",
			[]string{"make[T]: (v: u8): T = T.Ok(v)", "make_u8: (v: u8): u8 = u8.Ok(v)", "make[u8](", "make_u8("}},
		{"variant the sum type does not have", "Status: type =\n  | Ok: u8\n  | Bad\nmake[T]: (v: u8): T = T.Nope(v)\nmain: (): i32 {\n  s: Status = make[Status](u8(42))\n  s ? | .Ok(v) => i32(v) | .Bad => 1\n}\n",
			[]string{"make[T]: (v: u8): T = T.Nope(v)", "make_Status: (v: u8): Status = Status.Nope(v)", "make[Status](", "make_Status("}},
	} {
		t.Run(tt.name, func(t *testing.T) {
			said := func(source string) []string {
				_, err := New().WithSource("generic.oak", source).WithCodegenChecks().Check().Get()
				var refused *DiagnosticError
				if !errors.As(err, &refused) {
					t.Fatalf("want a rejection, got %v\n%s", err, source)
				}
				var lines []string
				for _, d := range refused.Diagnostics {
					lines = append(lines, d.Code+" "+d.Title)
				}
				return lines
			}
			generic, concrete := said(tt.generic), said(strings.NewReplacer(tt.rewrite...).Replace(tt.generic))
			if strings.Join(generic, "\n") != strings.Join(concrete, "\n") {
				t.Errorf("the generic function is told\n  %s\nand the function written at the type\n  %s", strings.Join(generic, "\n  "), strings.Join(concrete, "\n  "))
			}
		})
	}
}
