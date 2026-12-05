package compiler

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// The programs of the library mark (docs/notes/library-language-requests-2026-11.md
// D46). A library's name steps aside for a binding of its spelling
// (docs/spec/92-ffi.md section 2), so for each of the three names and each
// thing a program can bind under one, a program here calls a member of its
// own through the binding: a method of a sum type, or a function that takes
// a record first (docs/spec/10-syntax.md section 13), named like a member
// of the library. Where a body can hold both, the same body calls the
// library first, where the binding is not yet in scope.
//
// The checker is held to them in TestLibraryMarkPrograms: the call through
// the binding carries no mark of a library call, and the call of the
// library carries one. They are also the programs every lane is run on
// when a reader of the mark changes: OAK_LIBRARY_MARK_PROGRAMS=<directory>
// writes them there, one file for each, a directory for the two kinds that
// take a module.

// libraryMember is one member of a compiler-known library and the member of
// its own a program declares under the same name.
type libraryMember struct {
	library, name string
	// params and result are the program's member after its receiver, and
	// body its value: UNIT stands for an expression of type u32 that is 1,
	// read off the receiver.
	params, result, body string
	// before computes y: u32 = x through calls of the library, as
	// statements of a body with a parameter x: u32.
	before []string
	// own is the call of the program's member: RECV stands for the
	// receiver and ARG for a u32, and the call's value is ARG + 1.
	own string
	// misread is what the call would be if RECV named the library and ARG
	// were 1, for the members that have a value there; "" for the others.
	misread string
}

// libraryReceivers names the type a program declares to bind under each
// library's name.
var libraryReceivers = map[string]string{"arm64": "Arm", "simd": "Vec", "c": "Abi"}

// libraryZero is a call of each library that gives 0: what a body holds
// after a block whose local had the library's name.
var libraryZero = map[string]string{
	"arm64": "arm64.rev32(u32(0))",
	"simd":  "simd.popcount_u32(u32(0))",
	"c":     "u32_bits_i32(i32(c.Int(i32(0))))",
}

// libraryMembers are a one-operand and a two-operand instruction function,
// a read and a write of a system register, a barrier, an operation of
// `simd` and a conversion of `c`. The register the library's call reads is
// one a process may read, and its call of the write stands in a loop that
// does not run: a process may not write the register.
var libraryMembers = []libraryMember{
	{"arm64", "rev32", "x: u32", "u32", "x + UNIT",
		[]string{"y: u32 = arm64.rev32(arm64.rev32(x))"},
		"RECV.rev32(ARG)", "u32(16777216)"},
	{"arm64", "rorv32", "x: u32, n: u32", "u32", "x + n * UNIT",
		[]string{"y: u32 = arm64.rorv32(arm64.rorv32(x, u32(8)), u32(24))"},
		"RECV.rorv32(ARG, u32(1))", "u32(2147483648)"},
	{"arm64", "read_cntvct_el0", "", "u64", "u64(UNIT)",
		[]string{"t: u64 = arm64.read_cntvct_el0()", "y: u32 = x + u32_trunc_u64(t - t)"},
		"ARG + u32_trunc_u64(RECV.read_cntvct_el0())", ""},
	{"arm64", "write_cnthp_ctl_el2", "w: u64", "u64", "w + u64(UNIT)",
		[]string{"y: u32 = x", "while y > u32(4294967280) {", "  arm64.write_cnthp_ctl_el2(u64(0))", "  y = u32(0)", "}"},
		"u32_trunc_u64(RECV.write_cnthp_ctl_el2(u64(ARG)))", ""},
	{"arm64", "isb", "", "u32", "UNIT",
		[]string{"arm64.isb()", "y: u32 = x"},
		"ARG + RECV.isb()", ""},
	{"simd", "add_u32x4", "p: u32, q: u32", "u32", "p + q * UNIT",
		[]string{"va: simd.U32x4 = simd.splat_u32x4(x)", "vs: simd.U32x4 = simd.add_u32x4(va, va)",
			"y: u32 = simd.all_u32x4(simd.eq_u32x4(vs, simd.splat_u32x4(x + x))) ? x | u32(0)"},
		"RECV.add_u32x4(ARG, u32(1))", ""},
	{"c", "Int", "k: i32", "i32", "k + i32_bits_u32(UNIT)",
		[]string{"y: u32 = u32_bits_i32(i32(c.Int(i32_bits_u32(x))))"},
		"u32_bits_i32(RECV.Int(i32_bits_u32(ARG)))", ""},
}

// The things a program can bind under a library's name. The first seven
// take a receiver of a sum type or of a record type; the others have no
// receiver of either.
var (
	libraryBindingKinds = []string{"local", "block", "parameter", "literal", "arm", "loop", "global"}
	libraryOtherKinds   = []string{"function", "bodyfunction", "sumtype", "recordtype"}
	libraryModuleKinds  = []string{"alias", "module"}
)

var libraryKindDescriptions = map[string]string{
	"local":        "a local of the body, declared after a call of the library",
	"block":        "a local of a block inside the body, between two calls of the library",
	"parameter":    "a parameter of the function",
	"literal":      "a parameter of a function literal",
	"arm":          "the binder of a match arm",
	"loop":         "a local a loop assigns",
	"global":       "a binding of the package",
	"function":     "a function of the package",
	"bodyfunction": "a function declared in the body",
	"sumtype":      "a sum type with a variant named like the member",
	"recordtype":   "a record type",
	"alias":        "the alias of an import",
	"module":       "a nested module",
}

// libraryProgram is one generated program.
type libraryProgram struct {
	// name is the file's, or the directory's for a program of a module.
	name string
	// kind is what the program binds under the library's name, shape the
	// receiver's ("sum", "record" or ""), and member what it calls.
	kind, shape string
	member      libraryMember
	// files are the program's files by their path under name; a program
	// of one file has the one entry "".
	files map[string]string
	// accepted reports a program the front end is to accept, own the calls
	// through the binding that stay written as a member of the library's
	// name once checked (a method of a sum type; a call of a function is
	// rewritten to the function's name), and library the calls of the
	// library.
	accepted     bool
	own, library int
}

func (m libraryMember) call(receiver, argument string) string {
	return strings.NewReplacer("RECV", receiver, "ARG", argument).Replace(m.own)
}

// libraryCalls counts the calls of the library in the statements before.
func (m libraryMember) libraryCalls() int {
	count := 0
	for _, line := range m.before {
		count += strings.Count(line, m.library+".")
	}
	// A type of the library is written with the same prefix and is no call.
	for _, line := range m.before {
		count -= strings.Count(line, ": "+m.library+".")
	}
	return count
}

func indented(lines []string) []string {
	out := make([]string, len(lines))
	for i, line := range lines {
		out[i] = "  " + line
	}
	return out
}

// receiverDeclarations declares the receiver's type and the program's own
// member: a method of the sum type, or a function that takes the record
// first.
func (m libraryMember) receiverDeclarations(shape string) []string {
	t := libraryReceivers[m.library]
	if shape == "sum" {
		return []string{
			fmt.Sprintf("%s: type = | Big | Little", t), "",
			fmt.Sprintf("fn (a: %s) %s(%s) -> %s { %s }", t, m.name, m.params, m.result, strings.ReplaceAll(m.body, "UNIT", "u32(1)")),
		}
	}
	params := ""
	if m.params != "" {
		params = ", " + m.params
	}
	return []string{
		fmt.Sprintf("%s: type = struct { v: u32 }", t), "",
		fmt.Sprintf("%s: (a: %s%s): %s = %s", m.name, t, params, m.result, strings.ReplaceAll(m.body, "UNIT", "a.v")),
	}
}

// receiverValue is a value of the receiver's type: the one the member's
// value is read off, or another.
func (m libraryMember) receiverValue(shape string, on bool) string {
	t := libraryReceivers[m.library]
	switch {
	case shape == "sum" && on:
		return t + ".Big"
	case shape == "sum":
		return t + ".Little"
	case on:
		return t + " { v: 1 }"
	}
	return t + " { v: 0 }"
}

// claims are the program's theorems and its main: the call through the
// binding adds 1, which a theorem states and the exit status shows, and it
// is not the library's member, which a theorem states where the member has
// a value. call is the call of f, ARG its argument.
func (m libraryMember) claims(call string) []string {
	at := func(argument string) string { return strings.ReplaceAll(call, "ARG", argument) }
	lines := []string{"", fmt.Sprintf("own_call: theorem (x: u8) { %s == u32(x) + u32(1) }", at("u32(x)"))}
	if m.misread != "" {
		lines = append(lines, "", fmt.Sprintf("not_the_library: theorem () { %s == %s }", at("u32(1)"), m.misread))
	}
	return append(lines, "", fmt.Sprintf("main: (): i32 = %s == u32(42) ? 42 | 1", at("u32(41)")), "")
}

// libraryProgramOf writes the program of one kind, member and shape.
func libraryProgramOf(kind string, m libraryMember, shape string) libraryProgram {
	lib, t := m.library, libraryReceivers[m.library]
	p := libraryProgram{kind: kind, shape: shape, member: m, accepted: true, library: m.libraryCalls()}
	head := fmt.Sprintf("// %s: `%s` is %s; the member is `%s`", kind, lib, libraryKindDescriptions[kind], m.name)
	if shape != "" {
		head += ", the receiver a " + shape
		p.name = fmt.Sprintf("%s-%s-%s-%s.oak", lib, m.name, kind, shape)
	} else {
		p.name = fmt.Sprintf("%s-%s-%s.oak", lib, m.name, kind)
	}
	lines := []string{head + "."}
	// A method of a sum type stays written as it is; a call of a function
	// through uniform call syntax is rewritten to the function's name.
	if shape == "sum" {
		p.own = 1
	}
	function := func(body []string) []string {
		return append(append([]string{"", "f: (x: u32): u32 {"}, indented(body)...), "}")
	}
	join := func(parts ...[]string) []string {
		var out []string
		for _, part := range parts {
			out = append(out, part...)
		}
		return out
	}
	call := "f(ARG)"
	switch kind {
	case "local":
		body := join(m.before, []string{fmt.Sprintf("%s: %s = %s", lib, t, m.receiverValue(shape, true)), m.call(lib, "y")})
		lines = join(lines, m.receiverDeclarations(shape), function(body))
	case "block":
		body := join(m.before, []string{"r: u32 = 0", "{",
			fmt.Sprintf("  %s: %s = %s", lib, t, m.receiverValue(shape, true)),
			fmt.Sprintf("  r = %s", m.call(lib, "y")), "}",
			"r + " + libraryZero[lib]})
		lines = join(lines, m.receiverDeclarations(shape), function(body))
		p.library++
	case "parameter":
		lines = join(lines, m.receiverDeclarations(shape), []string{"",
			fmt.Sprintf("f: (%s: %s, x: u32): u32 = %s", lib, t, m.call(lib, "x")), "",
			"pass: (x: u32): u32 {"}, indented(join(m.before, []string{"y"})), []string{"}"})
		call = fmt.Sprintf("f(%s, pass(ARG))", m.receiverValue(shape, true))
	case "literal":
		body := join(m.before, []string{
			fmt.Sprintf("g: (%s, u32) -> u32 = fn(%s: %s, j: u32): u32 { %s }", t, lib, t, m.call(lib, "j")),
			fmt.Sprintf("g(%s, y)", m.receiverValue(shape, true))})
		lines = join(lines, m.receiverDeclarations(shape), function(body))
	case "arm":
		body := join(m.before, []string{
			fmt.Sprintf("s: Slot = Slot.Has(%s)", m.receiverValue(shape, true)), "s ?",
			fmt.Sprintf("  | .Has(%s) => %s", lib, m.call(lib, "y")), "  | .Empty => y"})
		lines = join(lines, m.receiverDeclarations(shape), []string{"", fmt.Sprintf("Slot: type = | Has: %s | Empty", t)}, function(body))
	case "loop":
		body := join(m.before, []string{
			fmt.Sprintf("%s: %s = %s", lib, t, m.receiverValue(shape, false)), "i: u32 = 0", "while i < u32(1) {",
			fmt.Sprintf("  %s = %s", lib, m.receiverValue(shape, true)),
			fmt.Sprintf("  y = %s", m.call(lib, "y")), "  i = i + u32(1)", "}", "y"})
		lines = join(lines, m.receiverDeclarations(shape), function(body))
	case "global":
		// A binding of a sum type is written without an initializer. Its
		// value is then the first variant, which is the one the call
		// needs, and a variant is no constant initializer: the compiled
		// lanes run none before main, so a compilation held to what the
		// code generator lowers refuses `arm64: Arm = Arm.Big` (OAK-T0501,
		// docs/spec/60-effects-allocation.md section 10a), where the
		// checker used to warn and only the code generator refused.
		binding := fmt.Sprintf("%s: %s = %s", lib, t, m.receiverValue(shape, true))
		if shape == "sum" {
			binding = fmt.Sprintf("%s: %s", lib, t)
		}
		lines = join(lines, m.receiverDeclarations(shape), []string{"",
			binding, "",
			fmt.Sprintf("f: (x: u32): u32 = %s", m.call(lib, "x"))})
		p.library = 0
	case "function", "bodyfunction":
		// The receiver is a function: the member is a function of the
		// package that takes a function first.
		params := ""
		if m.params != "" {
			params = ", " + m.params
		}
		taker := fmt.Sprintf("%s: (g: () -> u32%s): %s = %s", m.name, params, m.result, strings.ReplaceAll(m.body, "UNIT", "g()"))
		if kind == "function" {
			lines = join(lines, []string{fmt.Sprintf("%s: (): u32 = u32(1)", lib), "", taker, "",
				fmt.Sprintf("f: (x: u32): u32 = %s", m.call(lib, "x"))})
			p.library = 0
			break
		}
		body := join(m.before, []string{fmt.Sprintf("%s: (): u32 = u32(1)", lib), m.call(lib, "y")})
		lines = join(lines, []string{taker}, function(body))
	case "sumtype":
		// `library.member(x)` is the variant of the type: no call is left.
		body := []string{fmt.Sprintf("v: %s = %s.%s(x)", lib, lib, m.name), "v ?",
			fmt.Sprintf("  | .%s(p) => p + u32(1)", m.name), "  | .Other => u32(0)"}
		lines = join(lines, []string{fmt.Sprintf("%s: type = | %s: u32 | Other", lib, m.name)}, function(body))
		p.library = 0
	case "recordtype":
		// The type takes the name: the call of the library is refused.
		body := join([]string{fmt.Sprintf("a: %s = %s { v: 1 }", lib, lib)}, m.before, []string{"y + a.v"})
		lines = join(lines, []string{fmt.Sprintf("%s: type = struct { v: u32 }", lib)}, function(body))
		p.accepted = false
	default:
		panic("no program of kind " + kind)
	}
	p.files = map[string]string{"": strings.Join(join(lines, m.claims(call)), "\n")}
	return p
}

// libraryModuleProgramOf writes the program of a kind that takes a module:
// the alias of an import, and a nested module. Both are refused: neither
// may take the name of a compiler-known library.
func libraryModuleProgramOf(kind string, m libraryMember) libraryProgram {
	lib := m.library
	member := fmt.Sprintf("pub %s: (%s): %s = %s", m.name, m.params, m.result, strings.ReplaceAll(m.body, "UNIT", "u32(1)"))
	p := libraryProgram{name: fmt.Sprintf("%s-%s-%s", lib, m.name, kind), kind: kind, member: m}
	lines := []string{fmt.Sprintf("// %s: `%s` is %s; the member is `%s`.", kind, lib, libraryKindDescriptions[kind], m.name), "package main", ""}
	p.files = map[string]string{"oak.mod": "module example.org/m\noak 0.1.0\n"}
	if kind == "alias" {
		p.files["lib/lib.oak"] = "package lib\n\n" + member + "\n"
		lines = append(lines, fmt.Sprintf("%s := import(%q)", lib, "example.org/m/lib"))
	} else {
		lines = append(lines, fmt.Sprintf("module %s {", lib), "  "+member, "}")
	}
	lines = append(lines, "", fmt.Sprintf("f: (x: u32): u32 = %s", m.call(lib, "x")))
	p.files["main.oak"] = strings.Join(append(lines, m.claims("f(ARG)")...), "\n")
	return p
}

// libraryPrograms are the generated programs: each member with each kind of
// binding and each shape of receiver, and one member of each library with
// the two kinds that take a module.
func libraryPrograms() []libraryProgram {
	var programs []libraryProgram
	for _, m := range libraryMembers {
		for _, kind := range libraryBindingKinds {
			for _, shape := range []string{"sum", "record"} {
				programs = append(programs, libraryProgramOf(kind, m, shape))
			}
		}
		for _, kind := range libraryOtherKinds {
			programs = append(programs, libraryProgramOf(kind, m, ""))
		}
	}
	for _, name := range []string{"rev32", "add_u32x4", "Int"} {
		for _, m := range libraryMembers {
			if m.name != name {
				continue
			}
			for _, kind := range libraryModuleKinds {
				programs = append(programs, libraryModuleProgramOf(kind, m))
			}
		}
	}
	return programs
}

// writeLibraryPrograms writes the programs under dir, as the lanes are run
// on them.
func writeLibraryPrograms(t *testing.T, dir string, programs []libraryProgram) {
	t.Helper()
	for _, p := range programs {
		for path, text := range p.files {
			file := filepath.Join(dir, p.name, filepath.FromSlash(path))
			if path == "" {
				file = filepath.Join(dir, p.name)
			}
			if err := os.MkdirAll(filepath.Dir(file), 0o755); err != nil {
				t.Fatal(err)
			}
			if err := os.WriteFile(file, []byte(text), 0o644); err != nil {
				t.Fatal(err)
			}
		}
	}
}
