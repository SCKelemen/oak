package compiler

import (
	"context"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"sync"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/target"
	"github.com/SCKelemen/oak/typechecker"
)

// An instance of a generic function is a function of the program, and the
// call that made it is a call of that function and of nothing else
// (docs/spec/20-types.md section 11.2).
//
// The checker rewrites the call to an identifier spelled as the instance's
// symbol, `same(u32(1))` to `same_u32(u32(1))`, and every stage after it
// finds the callee by that spelling, the checker itself first when it
// types the call again. So whatever else could hold the spelling took the
// call: a builtin (the instance of `u8_trunc[T]` at `u32` is spelled like
// the conversion `u8_trunc_u32`, and the C lane ran the conversion: 44
// for 7), a function declared in the body beside the call (101 for 1 on
// every lane), a parameter or a local of that name (refused, "attempting
// to call non-function type"). With it, three more names a stage read by
// spelling: a binding that holds a function, spelled like a builtin, whose
// type was inferred; a function declared in a body under a refinement's
// name; a function with a body spelled like a layout query.
//
// The table below is the family: a program for each thing that can hold a
// spelling, with an instance whose symbol has it, and the two candidates
// giving different values.

// instanceCell is one program of the table.
type instanceCell struct {
	// group is what holds the spelling, name the case.
	group, name string
	// want is the value of `f()` as the source reads. When refuses is set
	// the language refuses the program, under that code.
	want    int
	refuses string
	// left is set for a program the compiler does not build yet although
	// the source reads as want: the code it stops with.
	left string
	// buildLeft is set for a program that is checked as the source reads
	// and that a build stops at: the code it stops with. interpreterLeft
	// is set for one the interpreter does not run: what it says.
	buildLeft       string
	interpreterLeft string
	// other is the value of the candidate the source does not mean, which
	// a twin of the program states in a false theorem (later_names_test.go).
	other int
	// files is the program: one file, or the files of a module directory
	// when it has an oak.mod.
	files map[string]string
	// lanes marks a program that is written out for the command-line
	// lanes (OAK_INSTANCE_SYMBOL_CELLS); the others are too many to run
	// there, and are held here.
	lanes bool
	// built asks for the C program to be compiled and run, not only
	// emitted.
	built bool
}

func (c instanceCell) compilation(t *testing.T) Compilation {
	t.Helper()
	if _, isModule := c.files["oak.mod"]; isModule {
		return New().WithPackageDir(writeModule(t, c.files))
	}
	return New().WithSource("cell.oak", c.files["cell.oak"])
}

// instanceProgram is a one-file program: the body, a theorem that states
// the value, and a main that exits with it.
func instanceProgram(want int, body string) map[string]string {
	return map[string]string{"cell.oak": fmt.Sprintf("%s\nmeans: theorem () { f() == u32(%d) }\n\nmain: (): i32 {\n  i32_bits_u32(f())\n}\n", body, want)}
}

// instanceRefused is a one-file program the language refuses: it states no
// theorem.
func instanceRefused(body string) map[string]string {
	return map[string]string{"cell.oak": body + "\nmain: (): i32 {\n  i32_bits_u32(f())\n}\n"}
}

var instancePrimitives = map[string]bool{"u8": true, "u16": true, "u32": true, "u64": true, "u128": true, "i8": true, "i16": true, "i32": true, "i64": true}

// instanceOfBuiltinName is the program in which an instance's symbol is
// the builtin's name: the name is split at its last underscore into a
// generic function and its type argument, `u8_trunc_u32` into `u8_trunc[T]`
// at `u32`, `atomic_load_relaxed` into `atomic_load[T]` at a record
// `relaxed`. The function returns 7 whatever it is given. ok is false for
// a name with no underscore, which no instance has. prefix, when not
// empty, is put before the function's name: the same program with a
// symbol nothing else has, which says whether the split is a program at
// all.
func instanceOfBuiltinName(name, prefix string) (source string, ok bool) {
	at := strings.LastIndex(name, "_")
	if at <= 0 || at == len(name)-1 {
		return "", false
	}
	template, argument := prefix+name[:at], name[at+1:]
	var out strings.Builder
	value := argument + "(1)"
	if !instancePrimitives[argument] {
		fmt.Fprintf(&out, "%s: type = struct { v: u32 }\n\n", argument)
		value = argument + " { v: 1 }"
	}
	fmt.Fprintf(&out, "%s[T]: (x: T): u32 = u32(7)\n\nf: (): u32 = %s(%s)\n", template, template, value)
	return out.String(), true
}

// instanceLaneNames are builtin names whose program is written out for the
// command-line lanes beside the first of each family: a truncation, a
// saturating conversion and a reinterpretation. Each was typed as the
// conversion where the instance's argument was the conversion's source,
// and the program ran the conversion.
var instanceLaneNames = map[string]bool{"u8_trunc_u32": true, "u16_saturating_u64": true, "u32_bits_i32": true}

// instanceBuiltinCells is a program for every builtin name an instance can
// be spelled like, by the checker's own lists (everyBuiltinName).
func instanceBuiltinCells() []instanceCell {
	families := everyBuiltinName()
	order := make([]string, 0, len(families))
	for family := range families {
		order = append(order, family)
	}
	sort.Strings(order)
	var cells []instanceCell
	for _, family := range order {
		first := true
		for _, name := range families[family] {
			source, ok := instanceOfBuiltinName(name, "")
			if !ok {
				continue
			}
			lanes := first || instanceLaneNames[name]
			cells = append(cells, instanceCell{group: "builtin: " + family, name: name, want: 7, files: instanceProgram(7, source), lanes: lanes, built: lanes})
			first = false
		}
	}
	return cells
}

const instanceSame = "same[T]: (x: T): T = x\n\n"

// instanceHolderCells is a program for each other thing that can hold the
// spelling of an instance's symbol.
func instanceHolderCells() []instanceCell {
	cell := func(group, name string, want int, body string) instanceCell {
		return instanceCell{group: group, name: name, want: want, files: instanceProgram(want, body), lanes: true, built: true}
	}
	refused := func(group, name, code, body string) instanceCell {
		return instanceCell{group: group, name: name, refuses: code, files: instanceRefused(body), lanes: true, built: true}
	}
	left := func(group, name string, want int, code, body string) instanceCell {
		return instanceCell{group: group, name: name, want: want, left: code, files: instanceProgram(want, body), lanes: true, built: true}
	}
	cells := []instanceCell{
		// A function instance, against what a body or the package holds
		// under its symbol.
		cell("function instance", "a function declared in the body", 1, instanceSame+`f: (): u32 {
  same_u32: (x: u32): u32 = x + u32(100)
  same(u32(1))
}
`),
		cell("function instance", "a function declared in the body after the call", 1, instanceSame+`f: (): u32 {
  r: u32 = same(u32(1))
  same_u32: (x: u32): u32 = x + u32(100)
  r + same_u32(u32(0)) - u32(100)
}
`),
		cell("function instance", "a parameter", 7, instanceSame+`g: (same_u32: u32): u32 = same(same_u32)

f: (): u32 = g(u32(7))
`),
		cell("function instance", "a local", 7, instanceSame+`f: (): u32 {
  same_u32: u32 = u32(7)
  same(same_u32)
}
`),
		cell("function instance", "a local that holds a function", 1, instanceSame+`other: (x: u32): u32 = x + u32(100)

f: (): u32 {
  same_u32: (u32) -> u32 = other
  same(u32(1)) + same_u32(u32(0)) - u32(100)
}
`),
		cell("function instance", "a parameter that holds a function", 1, instanceSame+`other: (x: u32): u32 = x + u32(100)

g: (same_u32: (u32) -> u32): u32 = same(u32(1)) + same_u32(u32(0)) - u32(100)

f: (): u32 = g(other)
`),
		// The spelling is a conversion's as well: a binder that holds a
		// function takes the internal name of a function declared under a
		// builtin's name, and the instance has a name of its own.
		cell("function instance", "a parameter that holds a function, spelled like a conversion", 9, `u8_trunc[T]: (x: T): u32 = u32(7)

inc: (x: u32): u32 = x + u32(1)

g: (u8_trunc_u32: (u32) -> u32): u32 = u8_trunc(u32(300)) + u8_trunc_u32(u32(1))

f: (): u32 = g(inc)
`),
		cell("function instance", "a local with an inferred type that holds a function, spelled like a conversion", 9, `u8_trunc[T]: (x: T): u32 = u32(7)

inc: (x: u32): u32 = x + u32(1)

f: (): u32 {
  u8_trunc_u32 := inc
  u8_trunc(u32(300)) + u8_trunc_u32(u32(1))
}
`),
		cell("function instance", "a function of the package, spelled like a conversion", 108, `u8_trunc[T]: (x: T): u32 = u32(7)

u8_trunc_u32: (x: u32): u32 = x + u32(100)

f: (): u32 = u8_trunc(u32(1)) + u8_trunc_u32(u32(1))
`),
		cell("function instance", "the binder of an arm", 50, "Opt: type = None | Some: u32\n\n"+instanceSame+`g: (o: Opt): u32 = o ? .Some(same_u32) => same(same_u32) | .None => u32(0)

f: (): u32 = g(.Some(u32(50)))
`),
		cell("function instance", "the binder of a quantifier", 1, instanceSame+`f: (): u32 {
  all: Bool = forall (same_u8: u8) { same(same_u8) == same_u8 }
  all ? u32(1) | u32(0)
}
`),
		cell("function instance", "a parameter of a literal", 8, instanceSame+`apply: (g: (u32) -> u32, x: u32): u32 = g(x)

f: (): u32 = apply(fn(same_u32: u32): u32 = same(same_u32) + u32(1), u32(7))
`),
		cell("function instance", "a function of the package", 101, instanceSame+`same_u32: (x: u32): u32 = x + u32(100)

f: (): u32 = same(u32(1)) + same_u32(u32(0))
`),
		cell("function instance", "a binding of the package", 6, instanceSame+`same_u32: u32 = 5

f: (): u32 = same(u32(1)) + same_u32
`),
		cell("function instance", "a type of the package", 3, instanceSame+`same_u32: type = struct { v: u32 }

f: (): u32 {
  p := same_u32 { v: 2 }
  same(u32(1)) + p.v
}
`),
		cell("function instance", "a refinement of the package", 6, instanceSame+`same_u32: type = u32 where value < 10

f: (): u32 {
  s: same_u32 = same_u32(u32(5))
  same(u32(1)) + u32(s)
}
`),
		cell("function instance", "a method called on a value, and a function of the body", 1, `Vec: type = struct { x: u32, y: u32 }

first[T]: (v: T): u32 = u32(1)

f: (): u32 {
  v := Vec { x: 1, y: 2 }
  first_Vec: (w: Vec): u32 = u32(100)
  v.first()
}
`),
		cell("function instance", "a field that holds a function", 1, `Vec: type = struct { x: u32, first_Vec: (u32) -> u32 }

other: (x: u32): u32 = x + u32(100)

first[T]: (v: T): u32 = u32(1)

f: (): u32 {
  v := Vec { x: 1, first_Vec: other }
  v.first()
}
`),
		cell("function instance", "the name of the instance as a value", 2, instanceSame+`apply: (g: (u32) -> u32, x: u32): u32 = g(x)

f: (): u32 {
  same_u32: (x: u32): u32 = x + u32(100)
  apply(same, u32(2))
}
`),
		cell("function instance", "two instances and a function declared in the body", 3, instanceSame+`f: (): u32 {
  same_u8: (x: u8): u8 = x + u8(100)
  u32(same(u8(1))) + same(u32(2))
}
`),
		cell("function instance", "a generic function that calls another, and a function of the body", 1, instanceSame+`twice[T]: (x: T): T = same(same(x))

f: (): u32 {
  same_u32: (x: u32): u32 = x + u32(100)
  twice_u32: (x: u32): u32 = x + u32(1000)
  twice(u32(1))
}
`),

		// A binding that holds a function, spelled like a builtin, is what
		// a call of the name means in its scope, however its type was
		// found (docs/spec/83-modules.md section 3.4).
		cell("function binding", "a local with an inferred type, spelled like a fixed name", 99, `other: (x: [3]u8): u32 = u32(99)

f: (): u32 {
  a: [3]u8 = [1, 2, 3]
  len := other
  len(a)
}
`),
		cell("function binding", "the binder of an arm, spelled like a conversion", 45, `Fn: type = None | Some: (u32) -> u32

inc: (x: u32): u32 = x + u32(1)

g: (o: Fn): u32 = o ? .Some(u8_trunc_u32) => u32(u8_trunc_u32(u32(300))) | .None => u32(0)

f: (): u32 = g(.Some(inc)) % u32(256)
`),
		cell("function binding", "a local with an inferred type, spelled like a conversion", 45, `inc: (x: u32): u32 = x + u32(1)

f: (): u32 {
  u8_trunc_u32 := inc
  u32(u8_trunc_u32(u32(300))) % u32(256)
}
`),
		cell("function binding", "a local bound to the result of a call, spelled like a fixed name", 99, `other: (x: [3]u8): u32 = u32(99)

pick: (): ([3]u8) -> u32 = other

f: (): u32 {
  a: [3]u8 = [1, 2, 3]
  len := pick()
  len(a)
}
`),
		cell("function binding", "a local with an inferred type, read before its declaration", 102, `other: (x: [3]u8): u32 = u32(99)

f: (): u32 {
  a: [3]u8 = [1, 2, 3]
  before: u32 = len(a)
  len := other
  before + len(a)
}
`),
		cell("function binding", "a local that holds no function, spelled like a fixed name", 6, `f: (): u32 {
  a: [3]u8 = [1, 2, 3]
  len := u32(3)
  len(a) + len
}
`),
		cell("function binding", "a local with an inferred type, passed on as a value", 99, `other: (x: [3]u8): u32 = u32(99)

apply: (g: ([3]u8) -> u32, a: [3]u8): u32 = g(a)

f: (): u32 {
  a: [3]u8 = [1, 2, 3]
  len := other
  apply(len, a)
}
`),

		// A refinement is constructed by a call of its name
		// (docs/spec/20-types.md section 12).
		refused("refinement", "a function declared in a body under a refinement's name", "OAK-T1003", `Small: type = u32 where value < 10

f: (): u32 {
  Small: (x: u32): u32 = x + u32(100)
  s := Small(u32(5))
  u32(s)
}
`),
		cell("refinement", "a refinement constructed in a body that declares other functions", 5, `Small: type = u32 where value < 10

f: (): u32 {
  small: (x: u32): u32 = x + u32(100)
  s := Small(u32(5))
  u32(s)
}
`),

		// A layout query is written with a type argument, and a function
		// with a body under its name keeps its form
		// (docs/spec/83-modules.md section 3.4).
		cell("layout query", "a function with a body, called plainly", 4, `size_of: (n: u32): u32 = n + u32(1)

f: (): u32 = size_of(u32(3))
`),
		cell("layout query", "a function with a body beside the query", 8, `size_of: (n: u32): u32 = n + u32(1)

f: (): u32 = size_of(u32(3)) + size_of[u32]()
`),
		// The label of a uniform call names what an identifier of its
		// spelling names at the call (docs/spec/10-syntax.md section 13):
		// the function, under the name the compiler has for it.
		cell("layout query", "a function with a body, called by uniform call syntax", 42, `Vec: type = struct { x: u32, y: u32 }

size_of: (v: Vec): u32 = v.x + v.y

f: (): u32 {
  v := Vec { x: 40, y: 2 }
  v.size_of()
}
`),
		cell("layout query", "a function with a body, named as a value", 4, `size_of: (n: u32): u32 = n + u32(1)

apply: (g: (u32) -> u32, x: u32): u32 = g(x)

f: (): u32 = apply(size_of, u32(3))
`),
		refused("layout query", "a function with a body that calls itself", "OAK-D0101", `size_of: (n: u32): u32 = n == u32(0) ? u32(0) | u32(1) + size_of(n - u32(1))

f: (): u32 = size_of(u32(3))
`),
		cell("layout query", "a function with a body under another query's name", 12, `Pair: type = struct { a: u32, b: u32 }

offset_of: (n: u32): u32 = n + u32(5)

f: (): u32 = offset_of(u32(3)) + offset_of[Pair](b)
`),

		// A type instance, against what holds its symbol.
		cell("type instance", "a type of the package", 3, `Box[T]: type = struct { v: T }

Box_u8: type = struct { w: u32 }

f: (): u32 {
  b: Box[u8] = Box { v: 1 }
  c := Box_u8 { w: 2 }
  u32(b.v) + c.w
}
`),
		cell("type instance", "a function of the package", 3, `Box[T]: type = struct { v: T }

Box_u8: (x: u32): u32 = x + u32(1)

f: (): u32 {
  b: Box[u8] = Box { v: 1 }
  u32(b.v) + Box_u8(u32(1))
}
`),
		cell("type instance", "a function declared in a body", 3, `Box[T]: type = struct { v: T }

f: (): u32 {
  Box_u8: (x: u32): u32 = x + u32(1)
  b: Box[u8] = Box { v: 1 }
  u32(b.v) + Box_u8(u32(1))
}
`),
		cell("type instance", "a local", 3, `Box[T]: type = struct { v: T }

f: (): u32 {
  Box_u8: u32 = 2
  b: Box[u8] = Box { v: 1 }
  u32(b.v) + Box_u8
}
`),
		// An instance of a generic refinement is a declaration of the
		// package under its symbol (docs/spec/20-types.md section 12.1),
		// which a body cannot then declare anything under: these two are
		// refused, and the source reads as 5.
		left("type instance", "a generic refinement and a function declared in a body", 5, "OAK-T1003", `Below[N: u32]: type = u32 where value < N

f: (): u32 {
  Below_10: (x: u32): u32 = x + u32(100)
  s: Below[10] = Below[10](u32(5))
  u32(s)
}
`),
		left("type instance", "a generic refinement and a local that holds a function", 5, "OAK-T1003", `Below[N: u32]: type = u32 where value < N

other: (x: u32): u32 = x + u32(100)

f: (): u32 {
  Below_10: (u32) -> u32 = other
  s: Below[10] = Below[10](u32(5))
  u32(s)
}
`),
		cell("type instance", "a generic refinement and a function of the package", 105, `Below[N: u32]: type = u32 where value < N

Below_10: (x: u32): u32 = x + u32(100)

f: (): u32 {
  s: Below[10] = Below[10](u32(5))
  u32(s) + Below_10(u32(0))
}
`),
		// A generic function the compiler has under an internal name: one
		// declared under a builtin's name, or with a body under a layout
		// query's. Its instance is spelled from the name the program gave
		// the function, and what else has that spelling keeps it: under
		// the internal name the instance was `0fn_len_u32`, nothing asked
		// whether that was free, and the two functions had one symbol in C.
		cell("renamed template", "a function of the package under the spelling of the instance", 42, `len[T]: (x: T, n: u32): u32 = n + u32(1)

len_u32: (x: u32, n: u32): u32 = n + u32(2)

f: (): u32 = len(u32(5), u32(30)) + len_u32(u32(5), u32(9))
`),
		cell("renamed template", "an instance of another function under the spelling of the instance", 42, `b_c: type = u32 where value < 1000
c: type = u32 where value < 1000

len[T]: (x: T, n: u32): u32 = n + u32(1)

len_b[T]: (x: T, n: u32): u32 = n + u32(2)

f: (): u32 = len(b_c(u32(5)), u32(30)) + len_b(c(u32(5)), u32(9))
`),
		cell("renamed template", "a layout query's name, and a function under the spelling of the instance", 42, `size_of[T]: (x: T, n: u32): u32 = n + u32(1)

size_of_u32: (x: u32, n: u32): u32 = n + u32(2)

f: (): u32 = size_of(u32(5), u32(30)) + size_of_u32(u32(5), u32(9))
`),
		cell("renamed template", "two instances of one function", 42, `len[T]: (x: T, n: u32): u32 = n + u32(1)

f: (): u32 = len(u32(5), u32(30)) + len(u64(5), u32(10))
`),
	}
	// A member of an imported package: the importer names it under the
	// alias, or binds it by a selective import.
	geo := "package geo\n\npub same_u32: (x: u32): u32 = x + u32(100)\n"
	manifest := "module example.com/instances\noak 0.1.0\n"
	tail := "\nmeans: theorem () { f() == u32(%d) }\n\nmain: (): i32 {\n  i32_bits_u32(f())\n}\n"
	cells = append(cells,
		instanceCell{group: "function instance", name: "a member of an imported package", want: 102, lanes: true, built: true, files: map[string]string{
			"oak.mod":     manifest,
			"geo/geo.oak": geo,
			"main.oak":    "package main\n\ngeo := import(\"example.com/instances/geo\")\n\n" + instanceSame + "f: (): u32 = same(u32(1)) + geo.same_u32(u32(1))\n" + fmt.Sprintf(tail, 102),
		}},
		instanceCell{group: "function instance", name: "a member bound by a selective import", want: 102, lanes: true, built: true, files: map[string]string{
			"oak.mod":     manifest,
			"geo/geo.oak": geo,
			"main.oak":    "package main\n\n{ same_u32 } := import(\"example.com/instances/geo\")\n\n" + instanceSame + "f: (): u32 = same(u32(1)) + same_u32(u32(1))\n" + fmt.Sprintf(tail, 102),
		}},
		instanceCell{group: "layout query", name: "a function with a body in a package's second file", want: 8, lanes: true, built: true, files: map[string]string{
			"oak.mod":  manifest,
			"size.oak": "package main\n\nsize_of: (n: u32): u32 = n + u32(1)\n",
			"main.oak": "package main\n\nf: (): u32 = size_of(u32(3)) + size_of[u32]()\n" + fmt.Sprintf(tail, 8),
		}},
		instanceCell{group: "layout query", name: "a function with a body in a package's second file, called by uniform call syntax", want: 42, lanes: true, built: true, files: map[string]string{
			"oak.mod":  manifest,
			"size.oak": "package main\n\nVec: type = struct { x: u32, y: u32 }\n\nsize_of: (v: Vec): u32 = v.x + v.y\n",
			"main.oak": "package main\n\nf: (): u32 {\n  v := Vec { x: 40, y: 2 }\n  v.size_of()\n}\n" + fmt.Sprintf(tail, 42),
		}},
		instanceCell{group: "function binding", name: "a local with an inferred type, in a package's second file", want: 99, lanes: true, built: true, files: map[string]string{
			"oak.mod":   manifest,
			"other.oak": "package main\n\nother: (x: [3]u8): u32 = u32(99)\n",
			"main.oak":  "package main\n\nf: (): u32 {\n  a: [3]u8 = [1, 2, 3]\n  len := other\n  len(a)\n}\n" + fmt.Sprintf(tail, 99),
		}},
		instanceCell{group: "function instance", name: "a function declared in a body of a package's second file", want: 1, lanes: true, built: true, files: map[string]string{
			"oak.mod":  manifest,
			"same.oak": "package main\n\n" + instanceSame,
			"main.oak": "package main\n\nf: (): u32 {\n  same_u32: (x: u32): u32 = x + u32(100)\n  same(u32(1))\n}\n" + fmt.Sprintf(tail, 1),
		}},
	)
	return cells
}

var instanceCode = regexp.MustCompile(`OAK-[A-Z]\d{4}`)

// instanceOutcome is what the compiler does with a program: "refused
// OAK-..." when the check `oak vet` makes, or the emitter, stops; else
// the value the interpreter gives on the checked tree, and with built the
// value the C program exits with ("C stops" when the C compiler refuses
// what was emitted).
func instanceOutcome(t *testing.T, comp Compilation, built bool) (interpreted, compiled string) {
	t.Helper()
	refusal := func(err error) string {
		if code := instanceCode.FindString(err.Error()); code != "" {
			return "refused " + code
		}
		return "refused: " + strings.SplitN(err.Error(), "\n", 2)[0]
	}
	model, err := comp.WithCodegenChecks().Check().Get()
	if err != nil {
		return refusal(err), refusal(err)
	}
	if alike := printedAlike(model); alike != "" {
		t.Errorf("%s", alike)
	}
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	interpreted = "no value"
	if e, isErr := evaluator.Eval(model.Tree.Root, env).(*object.Error); isErr {
		interpreted = "the interpreter stops: " + e.Message
	} else {
		switch result := evaluator.Eval(parser.New(layout.New(scanner.New("main()"))).ParseProgram(), env).(type) {
		case *object.Integer:
			interpreted = fmt.Sprint(result.Value)
		case *object.Error:
			interpreted = "the interpreter stops: " + result.Message
		}
	}
	emitted, err := comp.EmitC().Get()
	if err != nil {
		return interpreted, refusal(err)
	}
	if !built {
		return interpreted, "emitted"
	}
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler on PATH")
	}
	dir := t.TempDir()
	source, binary := filepath.Join(dir, "cell.c"), filepath.Join(dir, "cell")
	if err := os.WriteFile(source, []byte(emitted), 0o644); err != nil {
		t.Fatal(err)
	}
	if _, err := exec.Command(cc, "-std=c99", "-O1", "-ffp-contract=off", "-o", binary, source).CombinedOutput(); err != nil {
		return interpreted, "C stops"
	}
	ctx, cancel := context.WithTimeout(context.Background(), runDeadline)
	defer cancel()
	err = exec.CommandContext(ctx, binary).Run()
	if exit, exited := err.(*exec.ExitError); exited {
		return interpreted, fmt.Sprint(exit.ExitCode())
	}
	if err != nil {
		return interpreted, "does not run"
	}
	return interpreted, "0"
}

// printedAlike reports two functions of a checked program that have one
// name where the compiler prints a function: the spelling its internal
// name is made from (ast.SourceSpelling), which is also what the function's
// C symbol is made from (codegen.CFunctionName). Two functions that shared
// it would be one symbol in C and one line in a message, so no program of
// the table has two.
func printedAlike(model *SemanticModel) string {
	printed := map[string]string{}
	note := func(name string) string {
		spelled := ast.SourceSpelling(name)
		if other, taken := printed[spelled]; taken && other != name {
			return fmt.Sprintf("%s and %s are two functions, and both are printed as %s", other, name, spelled)
		}
		printed[spelled] = name
		return ""
	}
	for _, stmt := range model.Tree.Root.Statements {
		if fn, isFunction := stmt.(*ast.FunctionStatement); isFunction && fn.Name != nil && fn.Receiver == nil && len(fn.TypeParams) == 0 {
			if alike := note(fn.Name.Value); alike != "" {
				return alike
			}
		}
	}
	for _, fn := range model.TypeChecker.InstantiatedFunctions() {
		if alike := note(fn.Name.Value); alike != "" {
			return alike
		}
	}
	return ""
}

// instanceCellFile is the name a cell is written under for the lanes a
// test of this package does not drive.
func instanceCellFile(c instanceCell) string {
	return strings.NewReplacer(" ", "-", ",", "", "'", "", ":", "").Replace(c.group + "--" + c.name)
}

// TestAnInstanceSymbolMeansItsInstance is the table. Every program is
// checked as `oak vet` checks it, run in the interpreter on the checked
// tree and emitted as C; the programs of the holders, and the first of
// each family of builtins, are compiled and run as well. With
// OAK_INSTANCE_SYMBOL_CELLS set to a directory the test writes those out
// for the command-line lanes (`oak vet`, `oak prove` with each solver,
// `--native`, `oak run`), each under a line that says what the source
// gives; with OAK_INSTANCE_SYMBOL_OUTCOMES set to a file it writes what
// the compiler did with every program, one line each, whatever the test
// then says of it.
func TestAnInstanceSymbolMeansItsInstance(t *testing.T) {
	dump := os.Getenv("OAK_INSTANCE_SYMBOL_CELLS")
	outcomes := os.Getenv("OAK_INSTANCE_SYMBOL_OUTCOMES")
	var lock sync.Mutex
	var lines []string
	cells := append(instanceBuiltinCells(), instanceHolderCells()...)
	if len(cells) < 100 {
		t.Fatalf("%d programs, want the families of the checker's builtins and the holders", len(cells))
	}
	t.Run("programs", func(t *testing.T) {
		for _, cell := range cells {
			t.Run(cell.group+"/"+cell.name, func(t *testing.T) {
				t.Parallel()
				header := fmt.Sprintf("// want: %d\n", cell.want)
				if cell.refuses != "" {
					header = "// want: refused\n"
				}
				if dump != "" && cell.lanes {
					target := filepath.Join(dump, instanceCellFile(cell))
					if single, isFile := cell.files["cell.oak"]; isFile {
						if err := os.WriteFile(target+".oak", []byte(header+single), 0o644); err != nil {
							t.Fatal(err)
						}
					} else {
						for name, text := range cell.files {
							path := filepath.Join(target, filepath.FromSlash(name))
							if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
								t.Fatal(err)
							}
							if name == "main.oak" {
								text = header + text
							}
							if err := os.WriteFile(path, []byte(text), 0o644); err != nil {
								t.Fatal(err)
							}
						}
					}
				}
				interpreted, compiled := instanceOutcome(t, cell.compilation(t), cell.built)
				lock.Lock()
				lines = append(lines, fmt.Sprintf("%s\t%s\t%s\t%s\t%s", cell.group, cell.name, header[len("// want: "):len(header)-1], interpreted, compiled))
				lock.Unlock()
				stopped := cell.refuses
				if stopped == "" {
					stopped = cell.left
				}
				if stopped != "" {
					if interpreted != "refused "+stopped {
						t.Errorf("the program is not refused with %s: the interpreter %s, the C lane %s\n%s", stopped, interpreted, compiled, cell.files["cell.oak"])
					}
					return
				}
				want := fmt.Sprint(cell.want)
				if interpreted != want {
					t.Errorf("the interpreter: %s, and the source gives %s\n%s", interpreted, want, cell.files["cell.oak"])
				}
				if compiled != want && compiled != "emitted" {
					t.Errorf("the C lane: %s, and the source gives %s\n%s", compiled, want, cell.files["cell.oak"])
				}
			})
		}
	})
	if outcomes != "" {
		sort.Strings(lines)
		if err := os.WriteFile(outcomes, []byte(strings.Join(lines, "\n")+"\n"), 0o644); err != nil {
			t.Fatal(err)
		}
	}
}

// Every program of a builtin's family is a program: with the generic
// function under a name nothing else has, it gives 7. A split of a name
// that is no program (the argument is a word the language keeps) would
// say nothing about the instance.
func TestInstanceSymbolProgramsAreTheirTwins(t *testing.T) {
	for family, names := range everyBuiltinName() {
		t.Run(family, func(t *testing.T) {
			t.Parallel()
			twins := 0
			for _, name := range names {
				source, ok := instanceOfBuiltinName(name, "zq_")
				if !ok {
					continue
				}
				twins++
				interpreted, compiled := instanceOutcome(t, New().WithSource("twin.oak", instanceProgram(7, source)["cell.oak"]), false)
				if interpreted != "7" || compiled != "emitted" {
					t.Errorf("%s: the same program with the function named zq_... is not one: the interpreter %s, the C lane %s\n%s", name, interpreted, compiled, source)
				}
			}
			t.Logf("%s: %d of %d names can be an instance's symbol", family, twins, len(names))
		})
	}
	// The lists are the checker's, so a family it adds is in the table.
	if typechecker.CallBuiltinName("u8_trunc_u32") == false {
		t.Fatal("the checker no longer reads u8_trunc_u32 as a conversion: the table's premise is gone")
	}
}

// The name an instance has in C and in a message is its spelling, as it
// was before the instance had a name of its own (docs/spec/20-types.md
// section 11.2): the emitted function is `oak_same_u32`, and a diagnostic
// in an instance names it as the source applies the template.
func TestAnInstanceKeepsItsSpellingInCAndInAMessage(t *testing.T) {
	code, err := New().WithSource("cell.oak", instanceSame+"u8_trunc[T]: (x: T): u32 = u32(7)\n\nmain: (): i32 = i32_bits_u32(same(u32(1)) + u8_trunc(u32(300)))\n").EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	for _, symbol := range []string{"oak_same_u32(", "oak_u8_trunc_u32("} {
		if !strings.Contains(code, symbol) {
			t.Errorf("the emitted C has no %s", symbol)
		}
	}
	if strings.Contains(code, "0spec") {
		t.Errorf("the emitted C holds the name the compiler keeps an instance under")
	}

	const refused = "keep: (n: u32): u32 = n\n\ndrop[T]: (x: T, n: u32): () { keep(n) }\n\nmain: (): i32 {\n  drop[u8](u8(1), u32(2))\n  0\n}\n"
	_, err = New().WithSource("cell.oak", refused).Check().Get()
	if err == nil {
		t.Fatalf("a generic function that drops a value is accepted\n%s", refused)
	}
	if message := err.Error(); !strings.Contains(message, "drop[u8]") || strings.Contains(message, "0spec") || strings.Contains(message, "drop_u8") {
		t.Errorf("the diagnostic does not name the instance as the source applies the template:\n%s", message)
	}
}

// The binder the checker renames is renamed in its own scope and nowhere
// else. A helper that calls the builtin is not spliced into a caller that
// declares the builtin's name (inline.go), so the call it makes stays the
// builtin's when the caller's binder, whose type the checker inferred,
// takes the name for the rest of its scope: 3 and 99 here, and the
// truncation of 300 beside the binder's function of 0.
func TestAHelpersBuiltinIsNotTheCallersBinder(t *testing.T) {
	for name, program := range map[string]struct {
		want int
		body string
	}{
		"a local with an inferred type": {102, `other: (x: [3]u8): u32 = u32(99)

count: (v: [3]u8): u32 = len(v)

f: (): u32 {
  a: [3]u8 = [1, 2, 3]
  len := other
  count(a) + len(a)
}
`},
		"the binder of an arm": {45, `Fn: type = None | Some: (u32) -> u32

inc: (x: u32): u32 = x + u32(1)

low: (x: u32): u32 = u32(u8_trunc_u32(x))

g: (o: Fn): u32 = o ? .Some(u8_trunc_u32) => low(u32(300)) + u8_trunc_u32(u32(0)) | .None => u32(0)

f: (): u32 = g(.Some(inc))
`},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			cell := instanceCell{want: program.want, files: instanceProgram(program.want, program.body)}
			interpreted, compiled := instanceOutcome(t, cell.compilation(t), true)
			if want := fmt.Sprint(program.want); interpreted != want || compiled != want {
				t.Errorf("the interpreter: %s, the C lane: %s, and the source gives %s\n%s", interpreted, compiled, want, cell.files["cell.oak"])
			}
		})
	}
}

// An instance whose flat spelling a declaration of the package owns takes
// a generated spelling, which holds `__` (typechecker/mono.go). No program
// can declare such a name: a package, and a file given alone, are held to
// the reservation (OAK-M0108, docs/spec/83-modules.md section 7). A file
// oak itself wrote is not (compiler/reserved_names.go), and in a single
// file a function declared in a body under the generated spelling took the
// instance's call: 51 for 1. The instance has a name of its own under that
// spelling too.
func TestAnInstanceUnderItsGeneratedSpellingIsNotTheBodysFunction(t *testing.T) {
	cell := instanceCell{want: 1, files: instanceProgram(1, instanceSame+`same_u32: (x: u32): u32 = x + u32(100)

f: (): u32 {
  __oak_spec__same__u32__: (x: u32): u32 = x + u32(50)
  same(u32(1))
}
`)}
	if interpreted, compiled := instanceOutcome(t, cell.compilation(t), true); interpreted != "refused OAK-M0108" || compiled != "refused OAK-M0108" {
		t.Errorf("given alone: the interpreter: %s, the C lane: %s, and the file declares a reserved name, which is OAK-M0108\n%s", interpreted, compiled, cell.files["cell.oak"])
	}
	generated := cell.compilation(t).WithGeneratedSource()
	interpreted, compiled := instanceOutcome(t, generated, true)
	if interpreted != "1" || compiled != "1" {
		t.Errorf("as a file oak wrote: the interpreter: %s, the C lane: %s, and the call is of the instance, which gives 1\n%s", interpreted, compiled, cell.files["cell.oak"])
	}
	if !hostAsmArch(target.Host()) {
		return
	}
	if _, exit, abnormal := buildAndRunFrom(t, "generated_instance", generated.WithNativeBodies().WithNativeAsm().WithEntryReachable()); abnormal || exit != 1 {
		t.Errorf("as a file oak wrote, the native lane: the built program exits %d (abnormal %v), want 1", exit, abnormal)
	}
}
