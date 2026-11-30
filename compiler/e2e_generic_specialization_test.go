package compiler

import (
	"errors"
	"fmt"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/codegen"
	"github.com/SCKelemen/oak/diagnostic"
)

// A generic function instantiated at a type is the same function written at
// that type (docs/spec/20-types.md §11.2). The copy the specialization is
// made from dropped what the parser had recorded on a statement, left a
// type parameter where the syntax holds a type by name, and shared nodes
// with the template (typechecker/genericfn.go has the three properties the
// copy keeps now, and typechecker/genericfn_copy_test.go holds every node
// kind to them). Each body here is one that differed: it is specialized at
// one type and written at that type under the specialization's own symbol,
// and the two must agree in what the checker says, in the C the backend
// emits, and in what the compiled program and the interpreter return.

type specializationCase struct {
	name string
	// generic is the program with the generic function. rewrite turns it
	// into the same program with the function written at the type, named
	// by the specialization's symbol: old, new pairs for strings.NewReplacer.
	generic string
	rewrite []string
	want    int
	// was is what a compiler built from specification @ 5826d2d2 did with
	// the generic program.
	was string
}

var specializationCases = []specializationCase{
	{
		name:    "discard",
		generic: "keep: (n: u32): u32 = n\ndrop[T]: (x: T, n: u32): () { _ = keep(n) }\nmain: (): i32 { drop[u8](u8(1), u32(2)); 42 }\n",
		rewrite: []string{"drop[T]: (x: T,", "drop_u8: (x: u8,", "drop[u8](", "drop_u8("},
		want:    42,
		was:     "refused: function drop_u8: expected return type (), got u32",
	},
	{
		name:    "deferred statement after a valued tail",
		generic: "counter: u32 = 0\nbump: (): () { counter = counter + 1 }\nread[T]: (x: T): u32 {\n  defer bump()\n  counter + 10\n}\nmain: (): i32 {\n  a: u32 = read[u8](u8(1))\n  b: u32 = read[u8](u8(1))\n  i32_bits_u32(a) + i32_bits_u32(b) + i32_bits_u32(counter)\n}\n",
		rewrite: []string{"read[T]: (x: T)", "read_u8: (x: u8)", "read[u8](", "read_u8("},
		want:    23,
		was:     "refused: function read_u8: expected return type u32, got ()",
	},
	{
		name:    "deferred statements in a loop that breaks",
		generic: "hits: u32 = 0\nbump: (n: u32): () { hits = hits * 10 + n }\nrun[T]: (x: T): u32 {\n  i: u32 = 0\n  while i < 3 {\n    defer bump(u32(1))\n    i == 1 ? { break }\n    bump(u32(2))\n    i = i + 1\n  }\n  defer bump(u32(3))\n  hits\n}\nmain: (): i32 {\n  r: u32 = run[u8](u8(1))\n  i32_bits_u32(r % 200) + i32_bits_u32(hits % 50)\n}\n",
		rewrite: []string{"run[T]: (x: T)", "run_u8: (x: u8)", "run[u8](", "run_u8("},
		want:    24,
		was:     "refused: function run_u8: expected return type u32, got ()",
	},
	{
		name:    "store whose value returns",
		generic: "set[T]: (x: T, flag: Bool): u32 {\n  xs: [2]u32 = [1, 2]\n  xs[0] = flag ? { return u32(99) } | { u32(7) }\n  xs[0]\n}\nmain: (): i32 = i32_bits_u32(set[u8](u8(1), false))\n",
		rewrite: []string{"set[T]: (x: T,", "set_u8: (x: u8,", "set[u8](", "set_u8("},
		want:    7,
		was:     "exit 1: the store went to a copy of xs",
	},
	{
		name:    "record field beside a field that returns",
		generic: "Inner: type = struct { x: u8 }\nP: type = struct { inner: Inner, b: u32 }\nmk[T]: (x: T, flag: Bool): u32 {\n  p: P = P { inner: { x: 40 }, b: flag ? { return u32(9) } | { u32(2) } }\n  u32(p.inner.x) + p.b\n}\nmain: (): i32 = i32_bits_u32(mk[u8](u8(1), false))\n",
		rewrite: []string{"mk[T]: (x: T,", "mk_u8: (x: u8,", "mk[u8](", "mk_u8("},
		want:    42,
		was:     "refused: record literal: field inner expects Inner, got struct{ x: int }",
	},
	{
		name:    "continuations of a returning record field",
		generic: returnTracePrelude + "Pair: type = struct { left: i32, right: i32 }\nchoose[T]: (unused: T, b: Bool, c: Bool, set: Bool): i32 {\n  row := Pair {\n    left: b ? {\n      x := set ? { c = true; mark(1) } | i32(0)\n      c ? { return mark(x + 1) }\n      mark(3)\n    } | mark(4),\n    right: mark(5)\n  }\n  row.left + row.right\n}\nmain: (): i32 {\n  assert(choose[u8](u8(0), true, false, false) == 8 && trace == 35)\n  trace = 0\n  assert(choose[u8](u8(0), true, false, true) == 2 && trace == 12)\n  trace = 0\n  assert(choose[u8](u8(0), false, false, false) == 9 && trace == 45)\n  42\n}\n",
		rewrite: []string{"choose[T]: (unused: T,", "choose_u8: (unused: u8,", "choose[u8](", "choose_u8("},
		want:    42,
		was:     "accepted by vet, then the C compiler: initializing 'oak_Pair' with an expression of incompatible type 'i32'",
	},
	{
		name:    "typed array literal",
		generic: "pair[T]: (x: T): [2]T = [2]T{ x, x }\nmain: (): i32 {\n  xs: [2]u8 = pair[u8](u8(21))\n  i32(xs[0]) + i32(xs[1])\n}\n",
		rewrite: []string{"pair[T]: (x: T): [2]T = [2]T{", "pair_u8: (x: u8): [2]u8 = [2]u8{", "pair[u8](", "pair_u8("},
		want:    42,
		was:     "refused: array element 0: expected type T, got u8",
	},
	{
		name:    "record literal constructed by the type parameter",
		generic: "P: type = struct { a: u8, b: u8 }\nmk[T]: (a: u8): T = T { a: a, b: 2 }\nmain: (): i32 {\n  p: P = mk[P](u8(40))\n  i32(p.a) + i32(p.b)\n}\n",
		rewrite: []string{"mk[T]: (a: u8): T = T {", "mk_P: (a: u8): P = P {", "mk[P](", "mk_P("},
		want:    42,
		was:     "refused: type T not found",
	},
	{
		name:    "variant pattern named by the type parameter",
		generic: "Status: type = | Ok: u8 | Bad\nread[T]: (s: T): u8 = s ? | T.Ok(v) => v | T.Bad => u8(1)\nmain: (): i32 = i32(read[Status](Status.Ok(u8(42))))\n",
		rewrite: []string{"read[T]: (s: T): u8 = s ? | T.Ok(v) => v | T.Bad", "read_Status: (s: Status): u8 = s ? | Status.Ok(v) => v | Status.Bad", "read[Status](", "read_Status("},
		want:    42,
		was:     "refused: pattern constructor T.Ok does not belong to scrutinee type Status",
	},
	{
		name:    "try binding annotated with the type parameter",
		generic: "Option[T]: type = | Some: T | None\npass[T]: (o: Option[T]): Option[T] {\n  v: T = try o\n  .Some(v)\n}\nmain: (): i32 {\n  r: Option[u8] = pass[u8](.Some(u8(42)))\n  r ? | .Some(v) => i32(v) | .None => 1\n}\n",
		rewrite: []string{"pass[T]: (o: Option[T]): Option[T] {\n  v: T = try o", "pass_u8: (o: Option[u8]): Option[u8] {\n  v: u8 = try o", "pass[u8](", "pass_u8("},
		want:    42,
		was:     "refused: try binds v: T, but the payload is u8",
	},
	{
		name:    "discard in a constrained generic function",
		generic: "Shape: type = { a: u8 }\nS: type = struct { a: u8 }\nkeep: (n: u32): u32 = n\ndrop[T: Shape]: (x: T, n: u32): () { _ = keep(n) }\nmain: (): i32 { drop(S { a: 1 }, u32(2)); 42 }\n",
		rewrite: []string{"drop[T: Shape]: (x: T,", "drop_S: (x: S,", "drop(S {", "drop_S(S {"},
		want:    42,
		was:     "refused: function drop_S: expected return type (), got u32",
	},
}

func (c specializationCase) concrete() string {
	return strings.NewReplacer(c.rewrite...).Replace(c.generic)
}

// emittedWithoutInlining is the C of a program whose calls are left as the
// source wrote them. The source-level inliner (compiler/inline.go) runs
// before specialization and so reaches a call to a function written at a
// type and not a call to a generic one; that is an optimization the two
// forms do not share, and not part of what a specialization means.
func emittedWithoutInlining(t *testing.T, source string) string {
	t.Helper()
	comp := New().WithSource("specialization.oak", source)
	lowered, err := comp.Lower().Get()
	if err != nil {
		t.Fatalf("no lowered program: %v\n%s", err, source)
	}
	generator := codegen.New(comp.options.PackageName, lowered.Model.TypeChecker)
	generator.SetEntryFunction(lowered.Model.Tree.entryName())
	generator.SetTailGroups(lowered.Model.TailGroups)
	generator.SetSourceFile(lowered.Model.Tree.Source.Path)
	generator.SetSourceText(lowered.Model.Tree.Source.Text)
	emitted, err := generator.Generate(lowered.Root, lowered.Model.TypeChecker)
	if err != nil {
		t.Fatalf("no C: %v\n%s", err, source)
	}
	return emitted
}

// definitionLines is the emitted C without the order of its definitions
// and without the comments that give each one's source range: a
// specialization is emitted after the functions the program declares, and
// the two forms of a signature differ in length.
func definitionLines(text string) []string {
	var lines []string
	for _, line := range strings.Split(text, "\n") {
		if !strings.HasPrefix(strings.TrimSpace(line), "// @source:") {
			lines = append(lines, line)
		}
	}
	sort.Strings(lines)
	return lines
}

// agrees holds the generic program and the same program with the function
// written at the type to one verdict of the check `oak vet` runs, one C,
// one exit status and one result in the interpreter.
func (c specializationCase) agrees(t *testing.T) {
	t.Helper()
	concrete := c.concrete()
	if concrete == c.generic {
		t.Fatal("the rewrite did not change the program")
	}
	var emitted [2]string
	for i, source := range []string{c.generic, concrete} {
		form := [2]string{"generic", "concrete"}[i]
		// What `oak vet` checks: the checker, held to the code
		// generator.
		if _, err := New().WithSource("specialization.oak", source).WithCodegenChecks().Check().Get(); err != nil {
			t.Fatalf("%s: refused: %v\n%s", form, err, source)
		}
		emitted[i] = emittedWithoutInlining(t, source)
	}
	if generic, written := definitionLines(emitted[0]), definitionLines(emitted[1]); strings.Join(generic, "\n") != strings.Join(written, "\n") {
		at := 0
		for at < len(generic) && at < len(written) && generic[at] == written[at] {
			at++
		}
		var differs [2]string
		if at < len(generic) {
			differs[0] = generic[at]
		}
		if at < len(written) {
			differs[1] = written[at]
		}
		t.Errorf("the C of the specialization differs from the C of the function written at the type:\n  generic:  %s\n  concrete: %s", differs[0], differs[1])
	}
	for i, source := range []string{c.generic, concrete} {
		form := [2]string{"generic", "concrete"}[i]
		if code, abnormal := buildAndRun(t, "specialization", source); abnormal || code != c.want {
			t.Errorf("%s: the program exits (%d, abnormal=%v), want %d; before: %s", form, code, abnormal, c.want, c.was)
		}
		if got := interpretChecked(t, source); got != int64(c.want) {
			t.Errorf("%s: the interpreter gives %d, want %d", form, got, c.want)
		}
	}
}

func TestSpecializationRunsAsTheConcreteFunction(t *testing.T) {
	for _, c := range specializationCases {
		t.Run(c.name, func(t *testing.T) { c.agrees(t) })
	}
}

// The order a block declares for the reductions inside it is the block's
// (docs/spec/55-parallelism.md section 4). The specialization lost it, so a
// generic function folded in the default order where the same function
// written at the type folded as declared: the program exited 1, with no
// diagnostic.
func TestSpecializationKeepsTheOrderOfABlock(t *testing.T) {
	const generic = `package main

r := import("reduce")

combine: (a: u32, b: u32): u32 = a * 31 + b

fold[T]: (x: T): u32 {
  xs: [5]u32 = [1, 2, 3, 4, 5]
  folded: u32 = 0
  order left {
    folded = r.reduce(view(&xs), u32(0), combine)
  }
  folded
}

main: (): i32 = {
  left5: u32 = ((((0 * 31 + 1) * 31 + 2) * 31 + 3) * 31 + 4) * 31 + 5
  fold[u8](u8(1)) == left5 ? 42 | 1
}
`
	concrete := strings.NewReplacer("fold[T]: (x: T)", "fold_u8: (x: u8)", "fold[u8](", "fold_u8(").Replace(generic)
	for form, source := range map[string]string{"generic": generic, "concrete": concrete} {
		root := writeModule(t, map[string]string{"oak.mod": helloManifest, "main.oak": source})
		if code, abnormal := buildPackageAndRun(t, New().WithPackageDir(root)); abnormal || code != 42 {
			t.Errorf("%s: exit=(%d,%v), want 42: the left fold", form, code, abnormal)
		}
		emitted, err := New().WithPackageDir(root).EmitC().Get()
		if err != nil {
			t.Fatalf("%s: %v", form, err)
		}
		if !strings.Contains(emitted, "oak_reduce__left_u32(") || strings.Contains(emitted, "oak_reduce__tree_u32(") {
			t.Errorf("%s: the reduction is not the left fold the block declares", form)
		}
	}
}

// Every specialization has its own copy of the template's syntax. The
// tokens of a specialization are stamped with its name, and the checker
// reads the package of a declaration and of a pattern from its token. The
// name a declaration binds and the pattern of a match arm were shared, so
// the second specialization of a library function overwrote the package
// the first had recorded there, and the library's code was judged as the
// root package's. Both programs built with one instantiation and were
// refused with two.
func TestSpecializationsDoNotShareTheTemplatesSyntax(t *testing.T) {
	const manifest = helloManifest
	t.Run("local named like a function of the root package", func(t *testing.T) {
		// `variable rank already declared`, without a file: in the root
		// package the function `rank` is in scope.
		root := writeModule(t, map[string]string{
			"oak.mod":     manifest,
			"lib/lib.oak": "package lib\n\npub bump[T]: (x: T, n: u32): u32 {\n  rank: u32 = n + 1\n  rank\n}\n",
			"main.oak": `package main

lib := import("example.com/hello/lib")

rank: (): u32 = 30

main: (): i32 = {
  a: u32 = lib.bump(u8(1), u32(1))
  b: u32 = lib.bump(u16(1), u32(2))
  c: u32 = lib.bump(u32(1), u32(3))
  i32_bits_u32(a + b + c + rank())
}
`,
		})
		if code, abnormal := buildPackageAndRun(t, New().WithPackageDir(root)); abnormal || code != 39 {
			t.Fatalf("exit=(%d,%v), want 39", code, abnormal)
		}
	})
	t.Run("match on the library's own opaque type", func(t *testing.T) {
		// `OAK-M0110 cannot match opaque type example.com/hello/lib.Box
		// outside its package example.com/hello/lib`, about the package's
		// own function.
		root := writeModule(t, map[string]string{
			"oak.mod":     manifest,
			"lib/lib.oak": "package lib\n\npub(opaque) Box: type = | Full: u32 | Empty\n\npub make: (n: u32): Box = .Full(n)\n\npub read[T]: (b: Box, d: T): u32 = b ? | .Full(n) => n | .Empty => u32(0)\n",
			"main.oak": `package main

lib := import("example.com/hello/lib")

main: (): i32 = {
  a: u32 = lib.read(lib.make(u32(40)), u8(1))
  b: u32 = lib.read(lib.make(u32(2)), u16(1))
  i32_bits_u32(a + b)
}
`,
		})
		if code, abnormal := buildPackageAndRun(t, New().WithPackageDir(root)); abnormal || code != 42 {
			t.Fatalf("exit=(%d,%v), want 42", code, abnormal)
		}
	})
}

// What a specialization does with its own package's `pub(opaque)` type is
// done inside the package, wherever in the body it stands. The stamp that
// names the specialization on its tokens reached the value of a record
// literal's field twice, because the literal holds it by name and in
// written order, and the second time it wrote the specialization alone: the
// token no longer said which package it belongs to, the code was judged as
// the root package's, and a read of the opaque type's field there was
// `OAK-M0110 cannot read a field of opaque type ... outside its package`,
// without a file, for a function of that package. One instantiation was
// enough, in a function generic in a type or in a constant.
func TestSpecializationIsJudgedInItsPackageInEveryPlace(t *testing.T) {
	const box = `package box

pub(opaque) State: type = struct { start: u32 }
pub Box[N: u32]: type = struct { data: [N]u8, state: State }
pub Range: type = struct { start: u32, end: u32 }
pub(opaque) Mark: type = | Set: u32 | Clear
pub Held: type = struct { state: State, mark: Mark, n: u32 }

`
	const main = `package main

box := import("example.com/hello/box")

main: (): i32 {
  b: [1]box.Box[4]
%s
}
`
	for _, tt := range []struct {
		name, function, body string
	}{
		{"field read as the value of a record literal's field",
			"pub whole[N: u32]: (b: [*]Box[N]): Range {\n  Range { start: b[0].state.start, end: N }\n}\n",
			"  r: box.Range = box.whole(span(&b))\n  r.end == u32(4) && r.start == u32(0) ? 42 | 1"},
		{"field read of a local as the value of a record literal's field",
			"pub whole[N: u32]: (b: [*]Box[N]): Range {\n  s: State = b[0].state\n  Range { start: s.start, end: N }\n}\n",
			"  r: box.Range = box.whole(span(&b))\n  r.end == u32(4) ? 42 | 1"},
		{"in a function generic in a type",
			"pub whole[T]: (b: [*]Box[4], x: T): Range {\n  Range { start: b[0].state.start, end: 4 }\n}\n",
			"  r: box.Range = box.whole(span(&b), u8(1))\n  r.end == u32(4) ? 42 | 1"},
		{"construction and match as the values of a record literal's fields",
			"pub held[N: u32]: (b: [*]Box[N], m: Mark): Held {\n  Held { state: State { start: 7 }, mark: Mark.Set(35), n: m ? | .Set(v) => v | .Clear => N }\n}\npub clear: (): Mark = .Clear\npub total: (h: Held): u32 = h.state.start + h.n + (h.mark ? | .Set(v) => v | .Clear => u32(0))\n",
			"  box.total(box.held(span(&b), box.clear())) == u32(46) ? 42 | 1"},
	} {
		t.Run(tt.name, func(t *testing.T) {
			root := writeModule(t, map[string]string{
				"oak.mod":     helloManifest,
				"box/box.oak": box + tt.function,
				"main.oak":    fmt.Sprintf(main, tt.body),
			})
			if code, abnormal := buildPackageAndRun(t, New().WithPackageDir(root)); abnormal || code != 42 {
				t.Fatalf("exit=(%d,%v), want 42", code, abnormal)
			}
		})
	}
}

// A diagnostic in a specialization names the file and the place it is
// about, whichever specialization it is. A pattern was shared between the
// specializations, so after the second one a diagnostic at it had no file;
// and a type parameter that is the whole type of a declaration left the
// argument's spelling there, which has no position, so a diagnostic about
// that type had neither file nor line.
func TestSpecializationDiagnosticsNameTheirPlace(t *testing.T) {
	find := func(t *testing.T, files map[string]string, code string) *diagnostic.Diagnostic {
		t.Helper()
		files["oak.mod"] = helloManifest
		_, err := New().WithPackageDir(writeModule(t, files)).EmitC().Get()
		var rejected *DiagnosticError
		if !errors.As(err, &rejected) {
			t.Fatalf("want a rejection, got %v", err)
		}
		for _, d := range rejected.Diagnostics {
			if d.Code == code {
				return d
			}
		}
		t.Fatalf("no %s in %v", code, err)
		return nil
	}
	at := func(t *testing.T, d *diagnostic.Diagnostic, file string, line, column int) {
		t.Helper()
		if !strings.HasSuffix(d.File, file) || d.Range.Start.Line+1 != line || d.Range.Start.Character+1 != column {
			t.Errorf("%s is at %q %d:%d, want %s:%d:%d: %s", d.Code, d.File, d.Range.Start.Line+1, d.Range.Start.Character+1, file, line, column, d.Title)
		}
	}
	t.Run("pattern of the third specialization", func(t *testing.T) {
		d := find(t, map[string]string{
			"lib/lib.oak": "package lib\n\npub big[T]: (x: T): u32 = x ? | 300 => u32(1) | _ => u32(0)\n",
			"main.oak":    "package main\n\nlib := import(\"example.com/hello/lib\")\n\nmain: (): i32 = {\n  a: u32 = lib.big(u32(300))\n  b: u32 = lib.big(u16(300))\n  c: u32 = lib.big(u8(1))\n  i32_bits_u32(a + b + c)\n}\n",
		}, "OAK-T1501")
		at(t, d, "lib/lib.oak", 3, 33)
	})
	t.Run("value of a record literal's field", func(t *testing.T) {
		// The literal holds the value by name and in written order, and
		// the stamp of the specialization reached its tokens twice: the
		// second time it took their package and file away.
		d := find(t, map[string]string{
			"lib/lib.oak": "package lib\n\npub Pair: type = struct { a: u32, b: u32 }\n\npub pair[T]: (x: T, v: u32): Pair {\n  Pair { a: missing + v, b: v }\n}\n",
			"main.oak":    "package main\n\nlib := import(\"example.com/hello/lib\")\n\nmain: (): i32 = {\n  p: lib.Pair = lib.pair(u8(1), u32(2))\n  i32_bits_u32(p.a)\n}\n",
		}, "OAK-T1001")
		at(t, d, "lib/lib.oak", 6, 13)
	})
	t.Run("type that is the type parameter", func(t *testing.T) {
		d := find(t, map[string]string{
			"lib/lib.oak": "package lib\n\npub hold[T]: (n: u32): u32 {\n  slot: T\n  n\n}\n",
			"main.oak":    "package main\n\nlib := import(\"example.com/hello/lib\")\n\nMarker: type = struct { }\n\nmain: (): i32 = {\n  a: u32 = lib.hold[u32](u32(1))\n  c: u32 = lib.hold[Marker](u32(1))\n  i32_bits_u32(a + c)\n}\n",
		}, "OAK-T0901")
		at(t, d, "lib/lib.oak", 4, 9)
	})
}

// A specialization is named in a message as the source applies its
// template, `bad[u8]`, and not by its symbol, `bad_u8`, which the program
// did not write (docs/spec/15-diagnostics.md section 4).
func TestSpecializationIsNamedAsItsApplication(t *testing.T) {
	_, err := New().WithSource("named.oak", "bad[T]: (x: T, n: u32): () { n }\nmain: (): i32 {\n  bad[u8](u8(1), u32(2))\n  0\n}\n").Check().Get()
	if err == nil || !strings.Contains(err.Error(), "function bad[u8]: expected return type (), got u32") || strings.Contains(err.Error(), "bad_u8") {
		t.Fatalf("want the specialization named bad[u8], got: %v", err)
	}
	root := writeModule(t, map[string]string{
		"oak.mod":     helloManifest,
		"lib/lib.oak": "package lib\n\npub bad[T]: (x: T, n: u32): () { n }\n",
		"main.oak":    "package main\n\nlib := import(\"example.com/hello/lib\")\n\nmain: (): i32 = {\n  lib.bad(u8(1), u32(2))\n  0\n}\n",
	})
	_, err = New().WithPackageDir(root).Check().Get()
	if err == nil || !strings.Contains(err.Error(), "function example.com/hello/lib.bad[u8]: expected return type (), got u32") {
		t.Fatalf("want the specialization named example.com/hello/lib.bad[u8], got: %v", err)
	}
}
