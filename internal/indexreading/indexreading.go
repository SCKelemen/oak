// Package indexreading generates programs that read a value whose name a
// type of the program has.
//
// A sum type, a generic type and a type that is another type are not in
// the scope of values, so a parameter, a local or the binder of a pattern
// may carry the name of one, and `bytes[i]` under `bytes: type = i64` is
// an element of the parameter `bytes`. The type checker is the stage that
// decides what an index expression is: it has the scope and the declared
// types, and writes what it read on the expression (ast.IndexReading). A
// stage that asks a table of names instead can read another thing than
// the checker: the interpreter read the type, `oak prove` refuted a
// theorem that the built program satisfies, and a session printed another
// value (library request D84).
//
// A program is one binder, which is how the value comes by its name,
// under one kind of type, with a function for each position the value is
// read in. The function `t_<position>` gives 1 when the read is right,
// `main` gives 42 when all do, and a theorem `th_<position>` says that
// the function gives 1. The twin is the same program with the type under
// a name of its own, or, for a type of the standard library, the binder
// under one. A test holds the checker, the interpreter and the emitted C
// of a program to its twin's (compiler), another the provers' verdicts
// (the root package), and the same programs are written out and run
// through the commands to make the table of the change (TestWritePrograms).
package indexreading

import (
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strings"
)

// The names of the table.
const (
	// Name is the name the value and the type share, and Own the name the
	// twin gives the type.
	Name, Own = "zq", "zqown"
	// Library is a type that `import(std)` binds without a qualifier, and
	// LibraryOwn the name the twin gives the binder.
	Library, LibraryOwn = "Result", "resultown"
	// Module is the module of a program of two packages.
	Module = "example.com/table"
)

// The places of the interpreter a program asks.
const (
	// Index is a name before a bracket with a name in the brackets.
	Index = "index"
	// Member is a name in the brackets that is spelled like a member.
	Member = "member"
	// Value is the value read without brackets, and FieldOf its field.
	Value   = "value"
	FieldOf = "fieldof"
	// Callee is an element of the value that is called.
	Callee = "callee"
	// Variant is a variant of the type, written with a dot, where a
	// value has the type's name.
	Variant = "variant"
	// Kernel is an index that the host form of a kernel writes.
	Kernel = "kernel"
)

// A Program is one binder under one kind of type.
type Program struct {
	// ID names the program, Place the place of the interpreter it asks,
	// Binder how the value comes by its name, and Kind the kind of type
	// that has the name.
	ID, Place, Binder, Kind string
	// Refusal is the code the checker refuses the program with, or ""
	// where it accepts it. The twin is accepted either way.
	Refusal string
	// Positions are the positions the value is read in, in the order of
	// the program's functions.
	Positions []string
	// Shared is the one name the program and its twin differ in, as the
	// program writes it, and Apart as the twin does: the type's name, or
	// for a type of the standard library and for the name of a member
	// the value's.
	Shared, Apart string

	named, twin string
	// packaged is the name of the type the package of a program of two
	// packages declares, for the program and for its twin; both are ""
	// for a program of one file.
	packagedNamed, packagedTwin string
}

// Target names what a command is given, below the directory the programs
// are written to: the file of a program of one file, and the directory of
// a program of two packages.
func (p Program) Target(twin bool) string {
	name := p.ID
	if twin {
		name += ".twin"
	}
	if p.packagedNamed == "" {
		return name + ".oak"
	}
	return name
}

// Files returns the files of the program, or of its twin, by their paths
// below the directory the programs are written to.
func (p Program) Files(twin bool) map[string]string {
	text, packaged := p.named, p.packagedNamed
	if twin {
		text, packaged = p.twin, p.packagedTwin
	}
	target := p.Target(twin)
	if packaged == "" {
		return map[string]string{target: text}
	}
	return map[string]string{
		target + "/oak.mod":         "module " + Module + "\noak 0.1.0\n",
		target + "/kinds/kinds.oak": strings.ReplaceAll(packageText, "{T}", packaged),
		target + "/main.oak":        text,
	}
}

// Main returns the text a session of the program reads: the file of a
// program of one file, and the file `main.oak` of a program of two
// packages without its package line.
func (p Program) Main(twin bool) string {
	text := p.named
	if twin {
		text = p.twin
	}
	return strings.TrimPrefix(text, "package main\n")
}

// Packaged reports whether the program is one of two packages, which a
// command is given as a directory.
func (p Program) Packaged() bool { return p.packagedNamed != "" }

// head is what every program of one binder declares before its functions.
const head = `P: type = struct { x: u8, y: u8 }
Cmd: type = Feed: u8 | Stop
Hold: type = Keep: [4]u8
Num: type = Val: u32
step: (c: Cmd): u32 = c ? | .Feed(b) => (b < u8(128) ? 1 | 0) | .Stop => 0
take: (b: u8): u32 = (b < u8(128) ? 1 | 0)
`

// packageText is the package of a program of two packages, with {T} the
// name of its type.
const packageText = `package kinds

pub {T}: type = ZqFirst | ZqSecond

pub first: (): {T} = .ZqFirst

pub rank: (s: {T}): u32 = s ? | .ZqFirst => 2 | .ZqSecond => 3
`

// A position is one way a read stands: the statements before the
// expression, and the expression. In both, {R} is the read with a name
// for its index, {R0} the read with a literal, {Rc} the read with a
// computed index, and {N} the value itself.
type position struct {
	name       string
	statements []string
	expression string
}

var positions = []position{
	{"operand", nil, "({R} < u8(128) ? 1 | 0)"},
	{"equality", nil, "({R} == u8(1) ? 1 | 0)"},
	{"argument", nil, "take({R})"},
	{"conversion", nil, "(u32({R}) == 1 ? 1 | 0)"},
	{"payload", nil, "step(.Feed({R}))"},
	{"unreadpayload", []string{"c: Cmd = .Feed({R})"}, "(c ? | .Feed(_) => 1 | .Stop => 0)"},
	{"element", []string{"a: [2]u8 = [{R}, {R}]"}, "take(a[0])"},
	{"fieldvalue", []string{"p: P = P { x: {R}, y: 0 }"}, "take(p.x)"},
	{"scrutinee", nil, "({R} ? | 1 => 1 | _ => 0)"},
	{"initializer", []string{"b: u8 = {R}"}, "take(b)"},
	{"indexofindex", []string{"other: [4]u8 = [9, 1, 1, 1]"}, "take(other[{R}])"},
	{"stored", []string{"out: [1]u8 = [0]", "out[0] = {R}"}, "take(out[0])"},
	// The same value read without a name in the brackets.
	{"literalindex", nil, "take({R0})"},
	{"computedindex", nil, "take({Rc})"},
	{"length", nil, "(len({N}) == 4 ? 1 | 0)"},
}

// A kind is a kind of type a value can be asked to share its name with:
// the declaration, with {T} the type's name.
type kind struct {
	name, declaration string
}

var kinds = []kind{
	{"alias", "{T}: type = i64\n"},
	{"aliasofstruct", "{T}: type = P\n"},
	{"sum", "{T}: type = ZqFirst | ZqSecond\n"},
	{"generic", "{T}[E]: type = ZqFull: E | ZqEmpty\n"},
	{"instance", "ZqBox[E]: type = ZqFull: E | ZqEmpty\n{T}: type = ZqBox[u8]\n"},
	// A type of an imported package, three ways: one of the standard
	// library that `import(std)` binds without a qualifier, and one of a
	// package of the program's own module that a selective import or an
	// open one binds without a qualifier.
	{"library", ""},
	{"selective", ""},
	{"open", ""},
	// The checker binds the names of these three in the scope of values.
	{"struct", "{T}: type = struct { v: u8 }\n"},
	{"refinement", "{T}: type = u8 where value < u8(200)\n"},
	{"composition", "{T}: type = P & { z: u32 }\n"},
}

// imports is what a program of two packages says first, by kind.
var imports = map[string]string{
	"selective": "{ {T}, first, rank } := import(\"" + Module + "/kinds\")\n",
	"open":      "open import(\"" + Module + "/kinds\")\n",
}

// KindDescriptions says what each kind of type is.
var KindDescriptions = map[string]string{
	"alias":         "a type that is another type",
	"aliasofstruct": "a type that is a record type of the program",
	"sum":           "a sum type",
	"generic":       "a generic sum type",
	"instance":      "a type that is an instance of a generic type",
	"library":       "a type of the standard library that `import(std)` binds without a qualifier",
	"selective":     "a type of a package of the module that a selective import binds",
	"open":          "a type of a package of the module that an open import binds",
	"struct":        "a record type",
	"refinement":    "a refinement",
	"composition":   "a composition of record types",
	"raw":           "no type: the name of a member, `raw`",
	"private":       "a type under the name the host form gives a local that is private to its lane",
	"lane":          "a type under the name of an array the kernel reads by its lane",
	"shuffle":       "a type under the name the host form gives the temporary of a shuffle",
}

// BinderDescriptions says how each binder gives the value its name.
var BinderDescriptions = map[string]string{
	"parameter":     "a parameter",
	"local":         "a local",
	"patternbinder": "the binder of a pattern",
	"field":         "a field of a record",
	"global":        "a binding of the package",
	"hostform":      "a name the host form of a kernel writes",
}

// header returns the first lines of a program: its imports and the
// declarations every position uses.
func header(kind, typeName string) string {
	if kind == "library" {
		return "import(std)\n" + head
	}
	if imp, packaged := imports[kind]; packaged {
		return "package main\n\n" + strings.ReplaceAll(imp, "{T}", typeName) + "\n" + head + "pick: (): " + typeName + " = first()\n"
	}
	return head
}

// mainFunction gives 42 when every position gives 1, and uses every name
// a program of two packages imports.
func mainFunction(kind string, rows []string) string {
	calls := make([]string, 0, len(rows)+1)
	for _, row := range rows {
		calls = append(calls, "t_"+row+"()")
	}
	total := len(rows)
	if _, packaged := imports[kind]; packaged {
		calls = append(calls, "rank(pick())")
		total += 2
	}
	return fmt.Sprintf("main: (): i32 = %s == %d ? 42 | 7\n", strings.Join(calls, " + "), total)
}

func theorems(rows []string) string {
	var out strings.Builder
	for _, row := range rows {
		fmt.Fprintf(&out, "th_%s: theorem (k: u8) { t_%s() == 1 }\n", row, row)
	}
	return out.String()
}

func body(statements []string, expression string) string {
	var out strings.Builder
	for _, statement := range statements {
		out.WriteString("  " + statement + "\n")
	}
	out.WriteString("  " + expression + "\n")
	return out.String()
}

func substitute(text string, pairs ...string) string {
	return strings.NewReplacer(pairs...).Replace(text)
}

func substituteAll(texts []string, pairs ...string) []string {
	out := make([]string, len(texts))
	for i, text := range texts {
		out[i] = substitute(text, pairs...)
	}
	return out
}

// indexProgram is a program of the place Index: the value read in every
// position.
func indexProgram(binder, kind, declaration, valueName, typeName string) (string, []string) {
	var out strings.Builder
	out.WriteString(header(kind, typeName))
	switch binder {
	case "field":
		fmt.Fprintf(&out, "S: type = struct { %s: [4]u8 }\n", valueName)
	case "global":
		fmt.Fprintf(&out, "%s: [4]u8 = [1, 2, 3, 4]\n", valueName)
	}
	var rows []string
	for _, p := range positions {
		value := valueName
		if binder == "field" {
			value = "s." + valueName
		}
		reads := []string{"{R0}", value + "[0]", "{Rc}", value + "[i + 0]", "{R}", value + "[i]", "{N}", value}
		inner := body(substituteAll(p.statements, reads...), substitute(p.expression, reads...))
		fn := "f_" + p.name
		switch binder {
		case "parameter":
			fmt.Fprintf(&out, "%s: (%s: []u8, i: u32): u32 {\n%s}\n", fn, valueName, inner)
			fmt.Fprintf(&out, "t_%s: (): u32 {\n  text: [4]u8 = [1, 2, 3, 4]\n  %s(view(&text), 0)\n}\n", p.name, fn)
		case "local":
			fmt.Fprintf(&out, "%s: (i: u32): u32 {\n  %s: [4]u8 = [1, 2, 3, 4]\n%s}\n", fn, valueName, inner)
			fmt.Fprintf(&out, "t_%s: (): u32 = %s(0)\n", p.name, fn)
		case "patternbinder":
			fmt.Fprintf(&out, "%s: (h: Hold, i: u32): u32 = h ? | .Keep(%s) => {\n%s}\n", fn, valueName, inner)
			fmt.Fprintf(&out, "t_%s: (): u32 = %s(.Keep([1, 2, 3, 4]), 0)\n", p.name, fn)
		case "field":
			fmt.Fprintf(&out, "%s: (s: S, i: u32): u32 {\n%s}\n", fn, inner)
			fmt.Fprintf(&out, "t_%s: (): u32 = %s(S { %s: [1, 2, 3, 4] }, 0)\n", p.name, fn, valueName)
		case "global":
			fmt.Fprintf(&out, "%s: (i: u32): u32 {\n%s}\n", fn, inner)
			fmt.Fprintf(&out, "t_%s: (): u32 = %s(0)\n", p.name, fn)
		default:
			panic("indexreading: no binder " + binder)
		}
		rows = append(rows, p.name)
	}
	out.WriteString(mainFunction(kind, rows))
	out.WriteString(theorems(rows))
	out.WriteString(strings.ReplaceAll(declaration, "{T}", typeName))
	return out.String(), rows
}

// memberProgram is a program of the place Member: an element read whose
// index is a name spelled like a member.
func memberProgram(binder, index string) (string, []string) {
	var out strings.Builder
	out.WriteString(head)
	var rows []string
	for _, p := range positions {
		switch p.name {
		case "literalindex", "computedindex", "length":
			continue
		}
		reads := []string{"{R}", "v[" + index + "]"}
		inner := body(substituteAll(p.statements, reads...), substitute(p.expression, reads...))
		fn := "f_" + p.name
		var call string
		switch binder {
		case "parameter":
			fmt.Fprintf(&out, "%s: (v: []u8, %s: u32): u32 {\n%s}\n", fn, index, inner)
			call = fn + "(view(&text), 0)"
		case "local":
			fmt.Fprintf(&out, "%s: (v: []u8): u32 {\n  %s: u32 = 0\n%s}\n", fn, index, inner)
			call = fn + "(view(&text))"
		case "patternbinder":
			fmt.Fprintf(&out, "%s: (v: []u8, n: Num): u32 = n ? | .Val(%s) => {\n%s}\n", fn, index, inner)
			call = fn + "(view(&text), .Val(0))"
		default:
			panic("indexreading: no binder " + binder)
		}
		fmt.Fprintf(&out, "t_%s: (): u32 {\n  text: [4]u8 = [1, 2, 3, 4]\n  %s\n}\n", p.name, call)
		rows = append(rows, p.name)
	}
	out.WriteString(mainFunction("", rows))
	out.WriteString(theorems(rows))
	return out.String(), rows
}

// A valuePosition is a read of the value without brackets, in a function
// of one parameter: the parameter, the statements, the expression, and
// the argument the function is called with. {N} is the value.
type valuePosition struct {
	name, parameter string
	statements      []string
	expression      string
	argument        string
}

// The readings of a value under a type's name that no place of the
// interpreter takes for the type.
var valuePositions = []valuePosition{
	{"callee", "{N}: (u8) -> u32", nil, "{N}(u8(1))", "take"},
	{"receiver", "{N}: Cmd", nil, "{N}.weight()", ".Feed(1)"},
	{"operand", "{N}: u8", nil, "({N} == u8(1) ? 1 | 0)", "1"},
	{"payload", "{N}: u8", nil, "step(.Feed({N}))", "1"},
	{"argument", "{N}: u8", nil, "take({N})", "1"},
	{"fieldvalue", "{N}: u8", []string{"p: P = P { x: {N}, y: 0 }"}, "take(p.x)", "1"},
	{"scrutinee", "{N}: u8", nil, "({N} ? | 1 => 1 | _ => 0)", "1"},
	{"quantified", "n: u8", nil, "((forall ({N}: u8) { {N} + n == n + {N} }) ? 1 | 0)", "3"},
}

// The same read written with a dot: a field of a record under a type's
// name.
var fieldOfPositions = []valuePosition{
	{"fieldread", "{N}: P", nil, "take({N}.x)", "P { x: 1, y: 2 }"},
	{"fieldscrutinee", "{N}: P", nil, "({N}.x ? | 1 => 1 | _ => 0)", "P { x: 1, y: 2 }"},
}

func valueProgram(from []valuePosition, kind, declaration, valueName, typeName string) (string, []string) {
	var out strings.Builder
	out.WriteString(header(kind, typeName))
	out.WriteString("weight: (c: Cmd): u32 = c ? | .Feed(b) => u32(b) | .Stop => 0\n")
	var rows []string
	for _, p := range from {
		names := []string{"{N}", valueName}
		inner := body(substituteAll(p.statements, names...), substitute(p.expression, names...))
		fmt.Fprintf(&out, "f_%s: (%s): u32 {\n%s}\n", p.name, substitute(p.parameter, names...), inner)
		fmt.Fprintf(&out, "t_%s: (): u32 = f_%s(%s)\n", p.name, p.name, p.argument)
		rows = append(rows, p.name)
	}
	out.WriteString(mainFunction(kind, rows))
	out.WriteString(theorems(rows))
	out.WriteString(strings.ReplaceAll(declaration, "{T}", typeName))
	return out.String(), rows
}

// boundFieldProgram is a program of the place FieldOf whose value is the
// binder of a pattern: the field of a record the arm binds, read with a
// dot. A pattern's binder is the one value that may carry the name of a
// record type.
func boundFieldProgram(kind, declaration, valueName, typeName string) (string, []string) {
	var out strings.Builder
	out.WriteString(header(kind, typeName))
	out.WriteString("Pair: type = Both: P\n")
	var rows []string
	for _, p := range fieldOfPositions {
		names := []string{"{N}", valueName}
		inner := body(substituteAll(p.statements, names...), substitute(p.expression, names...))
		fmt.Fprintf(&out, "f_%s: (h: Pair): u32 = h ? | .Both(%s) => {\n%s}\n", p.name, valueName, inner)
		fmt.Fprintf(&out, "t_%s: (): u32 = f_%s(.Both(%s))\n", p.name, p.name, p.argument)
		rows = append(rows, p.name)
	}
	out.WriteString(mainFunction(kind, rows))
	out.WriteString(theorems(rows))
	out.WriteString(strings.ReplaceAll(declaration, "{T}", typeName))
	return out.String(), rows
}

// calleeProgram is a program of the place Callee: an element of the
// value that is called, `zq[i](x)`. index is the name in the brackets.
func calleeProgram(kind, declaration, valueName, typeName, index string) (string, []string) {
	var out strings.Builder
	out.WriteString(header(kind, typeName))
	fmt.Fprintf(&out, "f_elementcall: (%s: [](u8) -> u32, %s: u32): u32 {\n  %s[%s](u8(1))\n}\n", valueName, index, valueName, index)
	out.WriteString("t_elementcall: (): u32 {\n  fs: [2](u8) -> u32 = [take, take]\n  f_elementcall(view(&fs), 0)\n}\n")
	rows := []string{"elementcall"}
	out.WriteString(mainFunction(kind, rows))
	out.WriteString(theorems(rows))
	out.WriteString(strings.ReplaceAll(declaration, "{T}", typeName))
	return out.String(), rows
}

// variantProgram is a program of the place Variant: the dot form after
// the type's name, in a function whose parameter has the name the program
// gives the type.
func variantProgram(kind, declaration, typeName string) (string, []string) {
	var out strings.Builder
	out.WriteString(header(kind, typeName))
	out.WriteString(strings.ReplaceAll(declaration, "{T}", typeName))
	fmt.Fprintf(&out, "order: (s: %s): u32 = s ? | .ZqFirst => 1 | .ZqSecond => 0\n", typeName)
	fmt.Fprintf(&out, "f_variantofname: (%s: []u8, i: u32): u32 {\n  order(%s.ZqFirst)\n}\n", Name, typeName)
	out.WriteString("t_variantofname: (): u32 {\n  text: [4]u8 = [1, 2, 3, 4]\n  f_variantofname(view(&text), 0)\n}\n")
	rows := []string{"variantofname"}
	out.WriteString(mainFunction(kind, rows))
	out.WriteString(theorems(rows))
	return out.String(), rows
}

// The kernels of the place Kernel (docs/spec/56-kernels.md section 2a).
// The host runs a kernel that uses lanes in a form of its own, which the
// interpreter writes where it evaluates the kernel: a local that lives
// across a barrier is an array indexed by the lane counter, so is the
// temporary of a shuffle, and `lane(G)` in the brackets of an array of
// the kernel is the counter's name. {T} is the name of a type the program
// declares. For the first and the third kernel it is the spelling the
// host form's array had when the table was made, `oak_priv_<name>` and
// `oak_sh<n>`: the arrays are spelled as no declaration can be since
// (ast.CompilerBinder), so in those two the type meets nothing, and the
// rows stay as programs that declare a type under the old spelling.
var kernels = []struct {
	kind, typeName, text string
}{
	{"private", "oak_priv_v", `{T}: type = i64

reverse_blocks: (gid: u32, x: []f32, out: [*]f32): () (kernel) = {
  tile: [4]f32 (threadgroup)
  i: u32 = gid * 4 + lane(4)
  v: f32 = 0.0
  i < len(x) ? {
    tile[lane(4)] = x[i]
    v = x[i] * 10.0
  }
  barrier()
  i < len(out) ? { out[i] = tile[3 - lane(4)] + v }
}

t_kernel: (): u32 = {
  xs: [8]f32 = [1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0]
  ys: [8]f32 = [0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0]
  g: u32 = 0
  while g < 2 {
    reverse_blocks(g, view(&xs), span(&ys))
    g = g + 1
  }
  ys[0] == 14.0 && ys[1] == 23.0 && ys[3] == 41.0 && ys[4] == 58.0 && ys[7] == 85.0 ? 1 | 0
}
`},
	{"lane", "tile", `{T}: type = i64

scaled: (gid: u32, x: []f32, out: [*]f32): () (kernel) = {
  tile: [4]f32 (threadgroup)
  i: u32 = gid * 4 + lane(4)
  i < len(x) ? { tile[lane(4)] = x[i] }
  barrier()
  i < len(out) ? { out[i] = tile[lane(4)] * 11.0 }
}

t_kernel: (): u32 = {
  xs: [8]f32 = [1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0]
  ys: [8]f32 = [0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0]
  g: u32 = 0
  while g < 2 {
    scaled(g, view(&xs), span(&ys))
    g = g + 1
  }
  ys[0] == 11.0 && ys[1] == 22.0 && ys[3] == 44.0 && ys[4] == 55.0 && ys[7] == 88.0 ? 1 | 0
}
`},
	{"shuffle", "oak_sh1", `{T}: type = i64

block_sums: (gid: u32, x: []f32, out: [*]f32): () (kernel) = {
  i: u32 = gid * 8 + lane(8)
  v: f32 = 0.0
  i < len(x) ? { v = x[i] }
  v = v + simd_shuffle_xor(v, 4)
  v = v + simd_shuffle_xor(v, 2)
  v = v + simd_shuffle_xor(v, 1)
  lane(8) == 0 && gid < len(out) ? { out[gid] = v }
}

t_kernel: (): u32 = {
  xs: [16]f32 = [16777216.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0]
  ys: [2]f32 = [0.0, 0.0]
  g: u32 = 0
  while g < 2 {
    block_sums(g, view(&xs), span(&ys))
    g = g + 1
  }
  ys[0] == 16777222.0 && ys[1] == 36.0 ? 1 | 0
}
`},
}

// refusal is the code the checker refuses a program with, or "".
//
// The names of record types, of compositions and of refinements are in the
// scope of values, so a parameter or a local may not carry one
// (OAK-T1003), and the binder of a pattern may; a binding of
// the package may not carry the name of any declaration of the package
// (OAK-M0103), of the standard library (OAK-T1003) or of an import
// (OAK-M0107, OAK-M0115). A name before a dot that a declared type has is
// the type, so the field of a record under the name of one is a variant
// the type does not have (OAK-T1401). A capitalized name in a pattern is
// a variant by the grammar, so no binder of a pattern is spelled `Result`
// (OAK-T0000).
func refusal(place, binder, kind string) string {
	bound := kind == "struct" || kind == "refinement" || kind == "composition"
	switch {
	case binder == "global":
		switch kind {
		case "library":
			return "OAK-T1003"
		case "selective":
			return "OAK-M0107"
		case "open":
			return "OAK-M0115"
		}
		return "OAK-M0103"
	case binder == "patternbinder":
		switch {
		case kind == "library":
			return "OAK-T0000"
		case place == FieldOf && !bound:
			return "OAK-T1401"
		}
		return ""
	case binder == "field":
		return ""
	case bound:
		return "OAK-T1003"
	case place == FieldOf:
		return "OAK-T1401"
	}
	return ""
}

// Programs returns the programs of the table, in its order.
func Programs() []Program {
	var out []Program
	add := func(p Program, kind string) {
		if _, packaged := imports[kind]; packaged {
			p.packagedNamed, p.packagedTwin = Name, Own
		}
		switch {
		case p.Shared != "":
		case kind == "library":
			p.Shared, p.Apart = Library, LibraryOwn
		case kind == "raw":
			p.Shared, p.Apart = "raw", "rawown"
		default:
			p.Shared, p.Apart = Name, Own
		}
		p.Refusal = refusal(p.Place, p.Binder, p.Kind)
		out = append(out, p)
	}
	// names returns the value's name and the type's, for the program and
	// for its twin.
	names := func(kind string) (value, typ, twinValue, twinType string) {
		if kind == "library" {
			return Library, Library, LibraryOwn, Library
		}
		return Name, Name, Name, Own
	}
	for _, family := range []struct {
		place string
		from  []valuePosition
	}{{Value, valuePositions}, {FieldOf, fieldOfPositions}} {
		for _, k := range kinds {
			value, typ, twinValue, twinType := names(k.name)
			named, rows := valueProgram(family.from, k.name, k.declaration, value, typ)
			twin, _ := valueProgram(family.from, k.name, k.declaration, twinValue, twinType)
			add(Program{ID: family.place + "-parameter-" + k.name, Place: family.place, Binder: "parameter", Kind: k.name, Positions: rows, named: named, twin: twin}, k.name)
		}
	}
	for _, binder := range []string{"parameter", "local", "patternbinder", "field", "global"} {
		for _, k := range kinds {
			value, typ, twinValue, twinType := names(k.name)
			named, rows := indexProgram(binder, k.name, k.declaration, value, typ)
			twin, _ := indexProgram(binder, k.name, k.declaration, twinValue, twinType)
			add(Program{ID: "index-" + binder + "-" + k.name, Place: Index, Binder: binder, Kind: k.name, Positions: rows, named: named, twin: twin}, k.name)
		}
	}
	for _, binder := range []string{"parameter", "local", "patternbinder"} {
		named, rows := memberProgram(binder, "raw")
		twin, _ := memberProgram(binder, "rawown")
		add(Program{ID: "member-" + binder + "-raw", Place: Member, Binder: binder, Kind: "raw", Positions: rows, named: named, twin: twin}, "raw")
	}
	for _, k := range kinds {
		value, typ, twinValue, twinType := names(k.name)
		named, rows := calleeProgram(k.name, k.declaration, value, typ, "i")
		twin, _ := calleeProgram(k.name, k.declaration, twinValue, twinType, "i")
		add(Program{ID: "callee-parameter-" + k.name, Place: Callee, Binder: "parameter", Kind: k.name, Positions: rows, named: named, twin: twin}, k.name)
	}
	{
		named, rows := calleeProgram("", "", "v", "", "raw")
		twin, _ := calleeProgram("", "", "v", "", "rawown")
		add(Program{ID: "callee-parameter-raw", Place: Callee, Binder: "parameter", Kind: "raw", Positions: rows, named: named, twin: twin}, "raw")
	}
	for _, k := range kinds {
		value, typ, twinValue, twinType := names(k.name)
		named, rows := boundFieldProgram(k.name, k.declaration, value, typ)
		twin, _ := boundFieldProgram(k.name, k.declaration, twinValue, twinType)
		add(Program{ID: "fieldof-patternbinder-" + k.name, Place: FieldOf, Binder: "patternbinder", Kind: k.name, Positions: rows, named: named, twin: twin}, k.name)
	}
	for _, k := range kinds {
		switch k.name {
		case "sum", "selective", "open":
		default:
			continue
		}
		named, rows := variantProgram(k.name, k.declaration, Name)
		twin, _ := variantProgram(k.name, k.declaration, Own)
		add(Program{ID: "variant-parameter-" + k.name, Place: Variant, Binder: "parameter", Kind: k.name, Positions: rows, named: named, twin: twin}, k.name)
	}
	for _, k := range kernels {
		rows := []string{"kernel"}
		tail := mainFunction("", rows) + theorems(rows)
		add(Program{ID: "kernel-hostform-" + k.kind, Place: Kernel, Binder: "hostform", Kind: k.kind, Positions: rows,
			Shared: k.typeName, Apart: k.typeName + "own",
			named: strings.ReplaceAll(k.text, "{T}", k.typeName) + tail,
			twin:  strings.ReplaceAll(k.text, "{T}", k.typeName+"own") + tail}, k.kind)
	}
	return out
}

// Write writes the programs and their twins below dir, and the list of
// them, manifest.tsv: a line for each program with its id, the place it
// asks, the binder, the kind of type, what the checker says of it, and
// its positions.
func Write(dir string, programs []Program) error {
	var manifest strings.Builder
	manifest.WriteString("program\tplace\tbinder\tkind\texpected of the checker\tpositions\n")
	for _, p := range programs {
		for _, twin := range []bool{false, true} {
			files := p.Files(twin)
			paths := make([]string, 0, len(files))
			for path := range files {
				paths = append(paths, path)
			}
			sort.Strings(paths)
			for _, path := range paths {
				full := filepath.Join(dir, filepath.FromSlash(path))
				if err := os.MkdirAll(filepath.Dir(full), 0o755); err != nil {
					return err
				}
				if err := os.WriteFile(full, []byte(files[path]), 0o644); err != nil {
					return err
				}
			}
		}
		expected := "accepts"
		if p.Refusal != "" {
			expected = "refuses: " + p.Refusal
		}
		fmt.Fprintf(&manifest, "%s\t%s\t%s\t%s\t%s\t%s\n", p.ID, p.Place, p.Binder, p.Kind, expected, strings.Join(p.Positions, " "))
	}
	return os.WriteFile(filepath.Join(dir, "manifest.tsv"), []byte(manifest.String()), 0o644)
}
