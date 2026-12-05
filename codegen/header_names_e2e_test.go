package codegen_test

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"testing"
	"time"

	"github.com/SCKelemen/oak/compiler"
)

// A name the program chose must not meet a name of the C library
// (docs/spec/90-backend.md, "C identifier mangling"; library request D73).
// The names of a C library are not the emitter's to list: every target's
// headers define their own, and a `c.const` brings any header into a
// unit. The tests of this file therefore ask the host's own preprocessor
// what the headers of an emitted unit define, and hold the emitted C to
// two rules that need no list:
//
//   - a call through a value is written `(callee)( args )`, so that no
//     function-like macro of a header takes it;
//   - every header of a unit is included before the first line that comes
//     from the program, so that a declaration and its uses are read under
//     one set of macros.
//
// What they do not hold yet is listed in the chapter: a value written as
// the program wrote it still meets an object-like macro.

// envHeaderNames is the switch of the long form of these tests. With
// OAK_HEADER_NAMES=all the call test takes every function-like macro the
// host's preprocessor reports for the unit, instead of the sample below.
const envHeaderNames = "OAK_HEADER_NAMES"

// headerNamesBase is a program whose unit holds every header the C emitter
// writes for a hosted target: the host boundary's packages, the native
// clocks, the pages, the entropy source, the process inputs, floats,
// vectors and atomics. Every name of its own carries zq or Zq, which is
// how the tests tell the program's lines from the emitter's.
const headerNamesBase = `package main

import("host")
import("streamnative")
import("timenative")
import("time")
import("pagesnative")
import("entropynative")
import("processnative")

zq_counter: Atomic[u64]

zq_bump: (): u64 = atomic_fetch_add_relaxed(zq_counter, u64(1))

zq_fds: (): i64 = host.host_stdout() + streamnative.streamnative_stdin()

zq_clock: (): Bool {
  zq_source: [1]time.TimeSource
  timenative.timenative_refresh(span(&zq_source))
}

zq_entropy: (zq_dst: [*]u8): Bool effects { Host.Entropy } = entropynative.entropynative_fill(zq_dst)

zq_args: (): u64 effects { Host.Read } = processnative.processnative_args_size()

zq_pages: (zq_p: c.Ptr): Bool effects { Memory.Allocate } = pagesnative.pagesnative_unmap(zq_p, u32(4096))

zq_norm: (zq_a: f32, zq_b: f32): f32 {
  sqrt(zq_a * zq_a + zq_b * zq_b)
}

zq_fill16: (zq_s: [*]u8): () {
  simd.store_u8x16(zq_s, u32(0), simd.splat_u8x16(u8(66)))
}

ZqSlot: type = ZqFull: u32 | ZqEmpty
`

// maxCallArity is the largest number of arguments a cell calls with. A
// macro of more parameters is called with this many: the C preprocessor
// must not take the call whatever the count.
const maxCallArity = 6

// macrosThatTookACall are the function-like macros that took a call
// through a value on darwin/arm64 at the commit before the rule
// (4ea6009bc), with the number of their parameters: the program built,
// and ran with another value than under any other name, or wrote to
// standard output, or read standard input. They are a record of what was
// found, not the rule: on a host that does not define one of them the
// cell is an ordinary name, and OAK_HEADER_NAMES=all asks the host for
// every macro it has.
var macrosThatTookACall = map[string]int{
	// <stdio.h>
	"getchar_unlocked": 0, "putc_unlocked": 2, "putchar_unlocked": 1, "CAST_USER_ADDR_T": 1,
	// <stdlib.h>, <unistd.h> and what they include
	"htonl": 1, "htonll": 1, "htons": 1, "ntohl": 1, "ntohll": 1, "ntohs": 1,
	"HTONL": 1, "HTONLL": 1, "HTONS": 1, "NTOHL": 1, "NTOHLL": 1, "NTOHS": 1,
	"WCOREDUMP": 1, "WEXITSTATUS": 1, "WIFCONTINUED": 1, "WIFEXITED": 1, "WIFSIGNALED": 1,
	"WIFSTOPPED": 1, "WSTOPSIG": 1, "WTERMSIG": 1, "W_EXITCODE": 2, "W_STOPCODE": 1,
	"sigmask": 1, "FD_ISSET": 2,
	// <arm_neon.h>
	"vqshlb_n_s8": 2, "vqshlb_n_u8": 2, "vqshld_n_s64": 2, "vqshld_n_u64": 2,
	"vqshlh_n_s16": 2, "vqshlh_n_u16": 2, "vqshls_n_s32": 2, "vqshls_n_u32": 2,
	"vqshlub_n_s8": 2, "vqshlud_n_s64": 2, "vqshluh_n_s16": 2, "vqshlus_n_s32": 2,
	"vshld_n_s64": 2, "vshld_n_u64": 2, "vslid_n_s64": 3, "vslid_n_u64": 3,
}

// calledCell is a name that holds a function and is called, in one cell
// of a program: the name, the number of arguments of its call, and the
// cell's number, which is also the argument it is called with.
type calledCell struct {
	name  string
	arity int
	index int
}

func (c calledCell) functionType() string {
	return "(" + strings.TrimSuffix(strings.Repeat("u32, ", c.arity), ", ") + ") -> u32"
}

// arguments is the argument list of the cell's call, first written as
// first: the cell's number, or the parameter that carries it.
func (c calledCell) arguments(first string) string {
	if c.arity == 0 {
		return ""
	}
	return first + strings.Repeat(", 0", c.arity-1)
}

// value is what the cell's call gives when the function the name holds is
// the one called: zq_inc<arity> adds one to its first argument, and
// zq_inc0 gives one.
func (c calledCell) value() int {
	if c.arity == 0 {
		return 1
	}
	return c.index + 1
}

// calledPosition is one way a name holds a function and is called by it.
// lines gives the top-level lines of a cell; the last of them define
// zq_c<index>, whose value is the call's.
type calledPosition struct {
	name  string
	lines func(c calledCell) []string
}

// calledThroughAParameter is the position of a parameter that holds a
// function: parameterClause is the effect clause of the parameter's
// function type, functionClause the clause of the function that calls it.
func calledThroughAParameter(name, parameterClause, functionClause string) calledPosition {
	return calledPosition{name: name, lines: func(c calledCell) []string {
		return []string{
			fmt.Sprintf("zq_d%d: (%s: %s%s, zq_x: u32): u32%s = %s(%s)", c.index, c.name, c.functionType(), parameterClause, functionClause, c.name, c.arguments("zq_x")),
			fmt.Sprintf("zq_c%d: (): u32 { zq_d%d(zq_inc%d, %d) }", c.index, c.index, c.arity, c.index),
		}
	}}
}

var calledPositions = []calledPosition{
	{name: "a local", lines: func(c calledCell) []string {
		// `name: () -> u32 = f` is read as a local function of no
		// parameter, so a function of no argument is held by an inferred
		// local.
		declaration := fmt.Sprintf("  %s: %s = zq_inc%d", c.name, c.functionType(), c.arity)
		if c.arity == 0 {
			declaration = fmt.Sprintf("  %s := zq_inc0", c.name)
		}
		return []string{
			fmt.Sprintf("zq_c%d: (): u32 {", c.index),
			declaration,
			fmt.Sprintf("  %s(%s)", c.name, c.arguments(fmt.Sprint(c.index))),
			"}",
		}
	}},
	calledThroughAParameter("a parameter", "", ""),
	{name: "a binder", lines: func(c calledCell) []string {
		return []string{
			fmt.Sprintf("zq_c%d: (): u32 {", c.index),
			fmt.Sprintf("  zq_f: ZqFn%d = .ZqHeld%d(zq_inc%d)", c.arity, c.arity, c.arity),
			"  zq_o: u32 = zq_f ?",
			fmt.Sprintf("    | .ZqHeld%d(%s) => %s(%s)", c.arity, c.name, c.name, c.arguments(fmt.Sprint(c.index))),
			fmt.Sprintf("    | .ZqNo%d => 0", c.arity),
			"  zq_o",
			"}",
		}
	}},
	// The same call in a function that says what it does. The effect
	// discipline reads the Oak program, where the call is a call of the
	// function the parameter holds; the built program must do no more
	// (docs/spec/60-effects-allocation.md section 2). Before the rule the
	// C preprocessor made it a write to standard output, or a read of
	// standard input, in a function that declares no effect and in one
	// that forbids that effect.
	calledThroughAParameter("a parameter of a function without effects", " effects { }", " effects { }"),
	calledThroughAParameter("a parameter of a function that forbids Host.Write", " effects { }", " forbids { Host.Write }"),
	calledThroughAParameter("a parameter of a function that forbids Host.Read", " effects { }", " forbids { Host.Read }"),
}

// calledProgram is the base program with the cells of a position, and a
// main that exits 0 when every cell has its value and 1 otherwise. owner
// maps a line of the program to the cell it belongs to.
func calledProgram(position calledPosition, cells []calledCell) (source string, owner map[int]string) {
	lines := strings.Split(strings.TrimRight(headerNamesBase, "\n"), "\n")
	lines = append(lines, "")
	for arity := 0; arity <= maxCallArity; arity++ {
		var parameters []string
		for i := 1; i <= arity; i++ {
			parameters = append(parameters, fmt.Sprintf("zq_a%d: u32", i))
		}
		body := "zq_a1 + 1"
		if arity == 0 {
			body = "1"
		}
		c := calledCell{arity: arity}
		lines = append(lines,
			fmt.Sprintf("zq_inc%d: (%s): u32 effects { } = %s", arity, strings.Join(parameters, ", "), body),
			fmt.Sprintf("ZqFn%d: type = ZqHeld%d: %s | ZqNo%d", arity, arity, c.functionType(), arity),
			"")
	}
	owner = map[int]string{}
	for _, c := range cells {
		for _, line := range position.lines(c) {
			lines = append(lines, line)
			owner[len(lines)] = c.name
		}
		lines = append(lines, "")
	}
	lines = append(lines, "main: (): i32 {", "  zq_first: u32 = 0")
	for i := len(cells) - 1; i >= 0; i-- {
		lines = append(lines, fmt.Sprintf("  zq_first = zq_c%d() == %d ? zq_first | %d", cells[i].index, cells[i].value(), cells[i].index))
	}
	lines = append(lines, "  zq_status: u32 = zq_first == 0 ? 0 | 1", "  i32_bits_u32(zq_status)", "}")
	return strings.Join(lines, "\n") + "\n", owner
}

// emitProgram gives the C of a program. One that imports packages of the
// library begins with a package clause and is compiled as a module in
// dir, which is how a file given to `oak build` is loaded; the others are
// compiled as a source by itself.
func emitProgram(dir, source string) (string, error) {
	if !strings.HasPrefix(source, "package ") {
		return compiler.New().WithSource("header_names.oak", source).EmitC().Get()
	}
	module := filepath.Join(dir, "module")
	if err := os.MkdirAll(module, 0o755); err != nil {
		return "", err
	}
	for name, text := range map[string]string{"oak.mod": "module example.com/header-names\noak 0.1.0\n", "main.oak": source} {
		if err := os.WriteFile(filepath.Join(module, name), []byte(text), 0o600); err != nil {
			return "", err
		}
	}
	return compiler.New().WithPackageDir(module).EmitC().Get()
}

// hostCompiler is the C compiler of the host, as `oak build` drives it.
func hostCompiler(t *testing.T) string {
	t.Helper()
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler on PATH")
	}
	return cc
}

// runC builds emitted C as `oak build` does (strict C99, -O1) and runs it
// with nothing on standard input. It returns the exit status, what the
// program wrote, and the C compiler's words when it stopped.
func runC(t *testing.T, cc, dir, name, generated string) (status int, output string, stopped string) {
	t.Helper()
	input, binary := filepath.Join(dir, name+".c"), filepath.Join(dir, name)
	if err := os.WriteFile(input, []byte(generated), 0o600); err != nil {
		t.Fatal(err)
	}
	ctx, cancel := context.WithTimeout(context.Background(), 10*time.Minute)
	defer cancel()
	if words, err := exec.CommandContext(ctx, cc, "-std=c99", "-O1", "-w", input, "-o", binary, "-lm").CombinedOutput(); err != nil {
		return -1, "", firstLines(string(words), 30)
	}
	ctx, cancel = context.WithTimeout(context.Background(), time.Minute)
	defer cancel()
	command := exec.CommandContext(ctx, binary)
	var written bytes.Buffer
	command.Stdout, command.Stderr = &written, &written
	err := command.Run()
	if ctx.Err() != nil {
		t.Fatalf("%s did not finish: %v", name, ctx.Err())
	}
	var exit *exec.ExitError
	if errors.As(err, &exit) {
		return exit.ExitCode(), written.String(), ""
	}
	if err != nil {
		t.Fatalf("running %s: %v", name, err)
	}
	return 0, written.String(), ""
}

var macroDefinition = regexp.MustCompile(`^#define ([A-Za-z_][A-Za-z0-9_]*)(\(([^)]*)\))?(?: (.*))?$`)

// unitMacros asks the host's preprocessor for the macros of an emitted
// unit: for each, whether it is function-like, the number of its
// parameters, and its definition. A compiler that does not answer gives
// no macros.
func unitMacros(t *testing.T, cc, dir, generated string) map[string]unitMacro {
	t.Helper()
	input := filepath.Join(dir, "macros.c")
	if err := os.WriteFile(input, []byte(generated), 0o600); err != nil {
		t.Fatal(err)
	}
	ctx, cancel := context.WithTimeout(context.Background(), 5*time.Minute)
	defer cancel()
	out, err := exec.CommandContext(ctx, cc, "-std=c99", "-dM", "-E", input).Output()
	if err != nil {
		t.Logf("the C compiler does not list the macros of a unit (%v)", err)
		return nil
	}
	macros := map[string]unitMacro{}
	for _, line := range strings.Split(string(out), "\n") {
		m := macroDefinition.FindStringSubmatch(line)
		if m == nil {
			continue
		}
		macro := unitMacro{functionLike: m[2] != "", definition: strings.TrimSpace(m[4])}
		for _, parameter := range strings.Split(m[3], ",") {
			if strings.TrimSpace(parameter) != "" {
				macro.parameters++
			}
		}
		macros[m[1]] = macro
	}
	return macros
}

type unitMacro struct {
	functionLike bool
	parameters   int
	definition   string
}

var plainName = regexp.MustCompile(`^[A-Za-z][A-Za-z0-9_]*$`)

// A call through a value calls the function the value holds, whatever the
// value is named: in each position where a name holds a function and is
// called, each function-like macro of the unit's headers and a twin under
// a name no header has, built and run. Before the rule 99 cells of this
// table built with another value on darwin/arm64: `putchar_unlocked(5)`
// wrote a byte to standard output and gave 5 where the function gives 6.
func TestACallThroughAValueIsNotAMacroOfAHeader(t *testing.T) {
	cc := hostCompiler(t)
	dir := t.TempDir()
	base, _ := calledProgram(calledPositions[0], nil)
	baseC, err := emitProgram(dir, base)
	if err != nil {
		t.Fatalf("the base program does not compile: %v", err)
	}
	if status, output, stopped := runC(t, cc, dir, "base", baseC); status != 0 || output != "" {
		t.Fatalf("the base program: status %d, output %q\n%s", status, output, stopped)
	}
	macros := unitMacros(t, cc, dir, baseC)

	arities := map[string]int{}
	for name, arity := range macrosThatTookACall {
		arities[name] = arity
	}
	hostHas := 0
	for name, macro := range macros {
		if !macro.functionLike || !plainName.MatchString(name) || strings.Contains(name, "__") {
			continue
		}
		if _, sampled := macrosThatTookACall[name]; sampled {
			hostHas++
			arities[name] = min(macro.parameters, maxCallArity)
		} else if os.Getenv(envHeaderNames) == "all" {
			arities[name] = min(macro.parameters, maxCallArity)
		}
	}
	var names []string
	for name := range arities {
		names = append(names, name)
	}
	sort.Strings(names)
	t.Logf("%d names, %d of the %d recorded ones are function-like macros of this host's unit", len(names), hostHas, len(macrosThatTookACall))

	for _, position := range calledPositions {
		position := position
		t.Run(position.name, func(t *testing.T) {
			var cells []calledCell
			for i, name := range names {
				if position.name == "a binder" && name[0] >= 'A' && name[0] <= 'Z' {
					// A capitalized binder is a variant pattern
					// (docs/spec/10-syntax.md): the name cannot stand there.
					continue
				}
				cells = append(cells,
					calledCell{name: name, arity: arities[name], index: 2*i + 1},
					calledCell{name: fmt.Sprintf("zq_t%d", i), arity: arities[name], index: 2*i + 2})
			}
			emit := func(group []calledCell) (string, error) {
				source, _ := calledProgram(position, group)
				return emitProgram(dir, source)
			}
			// The names the front end accepts in the position: a
			// capitalized binder is a variant pattern, a name may be an
			// Oak keyword. What it refuses is found by halving; a twin is
			// never refused.
			var accepted []calledCell
			var sift func(group []calledCell)
			sift = func(group []calledCell) {
				if len(group) == 0 {
					return
				}
				if _, err := emit(group); err == nil {
					accepted = append(accepted, group...)
					return
				} else if len(group) == 1 {
					if strings.HasPrefix(group[0].name, "zq_t") {
						t.Fatalf("the twin %s is refused: %v", group[0].name, err)
					}
					return
				}
				sift(group[:len(group)/2])
				sift(group[len(group)/2:])
			}
			const groupSize = 64
			for start := 0; start < len(cells); start += groupSize {
				sift(cells[start:min(start+groupSize, len(cells))])
			}
			if len(accepted) < len(cells)/2 {
				t.Fatalf("only %d of %d cells are accepted", len(accepted), len(cells))
			}
			runs := func(group []calledCell) (bool, string) {
				generated, err := emit(group)
				if err != nil {
					return false, fmt.Sprintf("the front end refuses the cells together: %v", err)
				}
				status, output, stopped := runC(t, cc, dir, "cells", generated)
				if stopped != "" {
					return false, "the C compiler stops:\n" + stopped
				}
				if status != 0 || output != "" {
					return false, fmt.Sprintf("exit status %d, %d byte(s) written", status, len(output))
				}
				return true, ""
			}
			// A program holds a part of the cells: the time of a build
			// grows faster than the number of its functions. In a part
			// that does not run at its values the cells are named by
			// halving, until a cell fails by itself.
			const partSize = 512
			found, failing := 0, 0
			var narrow func(group []calledCell)
			narrow = func(group []calledCell) {
				ok, what := runs(group)
				if ok {
					return
				}
				if len(group) == 1 {
					found++
					definition := ""
					if macro, isMacro := macros[group[0].name]; isMacro {
						definition = "; the host defines it as " + macro.definition
					}
					t.Errorf("%s called by its name as %s: %s%s", group[0].name, position.name, what, definition)
					return
				}
				narrow(group[:len(group)/2])
				narrow(group[len(group)/2:])
			}
			for start := 0; start < len(accepted); start += partSize {
				part := accepted[start:min(start+partSize, len(accepted))]
				if ok, _ := runs(part); ok {
					continue
				}
				failing++
				before := found
				narrow(part)
				if found == before {
					t.Errorf("the %d cells from %s fail together and each half runs", len(part), part[0].name)
				}
			}
			if failing == 0 {
				t.Logf("%d of %d cells built and ran at their values", len(accepted), len(cells))
			}
		})
	}
}

// includeLine and programMark read an emitted unit: a header it includes,
// and a line that holds a name of the program (every name of the test
// programs carries zq, in one case or the other).
var (
	includeLine = regexp.MustCompile(`^\s*#\s*include\s*<([^>]+)>`)
	programMark = regexp.MustCompile(`(?i)zq`)
	cLiteral    = regexp.MustCompile(`"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'`)
	cComment    = regexp.MustCompile(`/\*.*?\*/|//.*$`)
)

// lateHeaders returns the headers a unit includes for the first time
// after the first line that comes from the program, with the number of
// that line.
func lateHeaders(generated string) (late []string, firstProgramLine int) {
	seen := map[string]bool{}
	for number, line := range strings.Split(generated, "\n") {
		if m := includeLine.FindStringSubmatch(line); m != nil {
			if firstProgramLine != 0 && !seen[m[1]] {
				late = append(late, fmt.Sprintf("<%s> at line %d", m[1], number+1))
			}
			seen[m[1]] = true
			continue
		}
		if firstProgramLine == 0 && programMark.MatchString(cComment.ReplaceAllString(cLiteral.ReplaceAllString(line, ""), "")) {
			firstProgramLine = number + 1
		}
	}
	return late, firstProgramLine
}

// lateHeaderPrograms have a declaration of the program before a section
// of the emitter that needs a header: a record before the measured
// constants' hook, before the atomic cells, before the helpers of a byte
// view.
var lateHeaderPrograms = map[string]string{
	"measured constant": `
ZQ_KNOB: u32 (measured: 1, 1024) = 128

ZqPair: type = struct {
  zq_first: u32
  zq_second: u32
}

main: (): i32 {
  zq_p: ZqPair = ZqPair { zq_first: 1, zq_second: 2 }
  i32_bits_u32(zq_p.zq_first + zq_p.zq_second * 10 + ZQ_KNOB - 128)
}
`,
	"atomic cell": `
ZqPair: type = struct {
  zq_first: u32
  zq_second: u32
}

zq_counter: Atomic[u64]

main: (): i32 {
  zq_p: ZqPair = ZqPair { zq_first: 1, zq_second: 2 }
  atomic_store_release(zq_counter, u64(20))
  i32_bits_u32(zq_p.zq_first + u32_trunc_u64(atomic_load_acquire(zq_counter)))
}
`,
	"byte view": `
ZqPair: type = struct {
  zq_first: u32
  zq_second: u32
}

zq_sum: (zq_v: []u8): u32 {
  u32(zq_v[0]) + u32(zq_v[1])
}

main: (): i32 {
  zq_raw: [3]u8 = [1, 2, 3]
  zq_p: ZqPair = ZqPair { zq_first: 18, zq_second: 0 }
  i32_bits_u32(zq_sum(view(&zq_raw)) + zq_p.zq_first)
}
`,
}

// Every header of a unit is included before the first line that comes
// from the program. A header first included after a declaration of the
// program changes what the names of that declaration mean from there on:
// the measured constants' section stands after the program's types and
// included <stdlib.h> there, and where that header defines one name as
// another (`#define sv_onstack sv_flags`) a record with both fields was
// declared with two and read as if it had one, so the built program read
// the wrong field.
func TestEveryHeaderOfAUnitComesBeforeTheProgram(t *testing.T) {
	programs := map[string]string{"features": reservedNamesProgram}
	for name, source := range helperPrograms {
		programs["helpers: "+name] = source
	}
	for name, source := range lateHeaderPrograms {
		programs[name] = source
	}
	base, _ := calledProgram(calledPositions[0], []calledCell{{name: "zq_held", arity: 1, index: 1}})
	programs["every header"] = base
	dir := t.TempDir()
	for name, source := range programs {
		generated, err := emitProgram(dir, source)
		if err != nil {
			t.Errorf("%s: the program does not compile: %v", name, err)
			continue
		}
		late, first := lateHeaders(generated)
		if first == 0 {
			t.Errorf("%s: no line of the unit holds a name of the program; the reading is broken", name)
		}
		if len(late) != 0 {
			t.Errorf("%s: the program's first line is %d, and the unit first includes after it: %s", name, first, strings.Join(late, ", "))
		}
	}
}

var plainIdentifier = regexp.MustCompile(`^\(?\s*([A-Za-z][A-Za-z0-9_]*)\s*\)?$`)

// Two fields of a record are two fields in the built program. For every
// object-like macro of the host that is another plain identifier, a
// record that has a field of each name, in a unit whose header for that
// macro belongs to a section the emitter writes after the types: the
// program must not run with another value than under any other name. On
// darwin/arm64 it ran 22 for 21 with `sv_onstack` beside `sv_flags`.
//
// With every header first, the C compiler sees the two fields as one
// member twice and stops. That stop is the state this test accepts until
// a name of the program that a header defines is refused by a diagnostic
// of its own (the chapter lists it as open); what it does not accept is a
// program that builds and reads the wrong field.
func TestTwoFieldsAreNotReadAsOneBehindALateHeader(t *testing.T) {
	cc := hostCompiler(t)
	dir := t.TempDir()
	program := func(first, second string) string {
		source := strings.ReplaceAll(lateHeaderPrograms["measured constant"], "zq_first", first)
		return strings.ReplaceAll(source, "zq_second", second)
	}
	generated, err := compiler.New().WithSource("header_names.oak", program("zq_first", "zq_second")).EmitC().Get()
	if err != nil {
		t.Fatalf("the program does not compile: %v", err)
	}
	if status, output, stopped := runC(t, cc, dir, "twin", generated); status != 21 || output != "" {
		t.Fatalf("the twin: status %d, output %q, want 21\n%s", status, output, stopped)
	}
	macros := unitMacros(t, cc, dir, generated)
	pairs := 0
	for name, macro := range macros {
		m := plainIdentifier.FindStringSubmatch(macro.definition)
		if macro.functionLike || m == nil || !plainName.MatchString(name) || strings.Contains(name, "__") {
			continue
		}
		other := m[1]
		if _, isMacro := macros[other]; isMacro || strings.Contains(other, "__") || other == name {
			continue
		}
		generated, err := compiler.New().WithSource("header_names.oak", program(other, name)).EmitC().Get()
		if err != nil {
			// A name the front end refuses as a field is no cell.
			continue
		}
		pairs++
		status, output, stopped := runC(t, cc, dir, "pair", generated)
		switch {
		case stopped != "":
			t.Logf("fields %s and %s (the host has `#define %s %s`): the C compiler stops", other, name, name, macro.definition)
		case status != 21 || output != "":
			t.Errorf("fields %s and %s (the host has `#define %s %s`): the program runs %d, and its twin 21", other, name, name, macro.definition, status)
		}
	}
	t.Logf("%d macros of this host's unit are another plain identifier", pairs)
}

// The controls of the effect rows above: the same two clauses on a
// function that writes through the library are refused, so a row that
// passes says something. A declaration without effects that reaches
// Host.Write is OAK-E0107, a function that forbids what it reaches
// OAK-E0101 (docs/spec/60-effects-allocation.md section 2).
func TestTheEffectClausesOfTheCallRowsAreChecked(t *testing.T) {
	for clause, code := range map[string]string{"effects { }": "OAK-E0107", "forbids { Host.Write }": "OAK-E0101"} {
		source := `package main

import("host")

zq_say: (zq_bytes: []u8): i64 ` + clause + ` = host.host_write(host.host_stdout(), zq_bytes)

main: (): i32 {
  zq_text: []u8 = str_bytes("x")
  zq_say(zq_text) == i64(1) ? i32(0) | i32(1)
}
`
		_, err := emitProgram(t.TempDir(), source)
		if err == nil || !strings.Contains(err.Error(), code) {
			t.Errorf("a function with `%s` that writes through the library: got %v, want %s", clause, err, code)
		}
	}
}
