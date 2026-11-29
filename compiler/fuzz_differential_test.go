package compiler

import (
	"fmt"
	"math/rand"
	"os"
	"strconv"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/internal/wasmtest"
)

// Generated-program differential witness: seeded, type-directed random Oak
// programs — fixed-width wrapping arithmetic on u8/u32/u64/i32 locals,
// comparison-driven value and statement conditionals, counted loops with a
// dedicated counter, owned arrays with constant and bounded dynamic indices and
// records with field reads and writes. The checked interpreter supplies the
// full 32-bit result for both the hosted C backend and direct Core Wasm.
// A divergence prints the seed and program for reproduction.
//
// OAK_FUZZ_PROGRAMS scales the run (default 24); OAK_FUZZ_SEED offsets the
// seeds so a longer campaign explores new programs.

type fuzzType string

const (
	tU8  fuzzType = "u8"
	tU32 fuzzType = "u32"
	tU64 fuzzType = "u64"
	tI32 fuzzType = "i32"
)

var fuzzTypes = []fuzzType{tU8, tU32, tU64, tI32}

func (t fuzzType) unsigned() bool { return t != tI32 }
func (t fuzzType) width() int {
	switch t {
	case tU8:
		return 8
	case tU64:
		return 64
	}
	return 32
}

type fuzzVar struct {
	name string
	typ  fuzzType
}

type fuzzGen struct {
	r        *rand.Rand
	vars     []fuzzVar // scalar locals in scope
	arrays   []fuzzVar // owned arrays of 4 elements, typed by element
	records  []string  // locals of the record type P (fields a, b: u32)
	counters map[string]bool
	next     int
	out      strings.Builder
}

func (g *fuzzGen) fresh(prefix string) string {
	g.next++
	return fmt.Sprintf("%s%d", prefix, g.next)
}

func (g *fuzzGen) line(indent int, format string, args ...interface{}) {
	g.out.WriteString(strings.Repeat("  ", indent))
	g.out.WriteString(fmt.Sprintf(format, args...))
	g.out.WriteString("\n")
}

func (g *fuzzGen) pick(vars []fuzzVar, typ fuzzType) (fuzzVar, bool) {
	var of []fuzzVar
	for _, v := range vars {
		if v.typ == typ && !g.counters[v.name] {
			of = append(of, v)
		}
	}
	if len(of) == 0 {
		return fuzzVar{}, false
	}
	return of[g.r.Intn(len(of))], true
}

// literal is a typed constant; signed values may be negative through a
// subtraction from zero (Oak literals are non-negative).
func (g *fuzzGen) literal(typ fuzzType) string {
	var v int64
	switch g.r.Intn(4) {
	case 0:
		v = int64(g.r.Intn(4))
	case 1:
		v = int64(g.r.Intn(300))
	case 2:
		v = int64(g.r.Intn(1 << 16))
	default:
		v = int64(g.r.Int31())
	}
	if typ == tU8 {
		v %= 256
	}
	if typ == tI32 && g.r.Intn(3) == 0 {
		return fmt.Sprintf("(i32(0) - i32(%d))", v)
	}
	return fmt.Sprintf("%s(%d)", typ, v)
}

// expr is a well-typed expression of typ with bounded depth.
// Keep dynamic indices in bounds while exercising reads and writes in loops.
func (g *fuzzGen) arrayIndex() string {
	if g.r.Intn(2) == 0 {
		if v, ok := g.pick(g.vars, tU32); ok {
			return fmt.Sprintf("(%s & u32(3))", v.name)
		}
	}
	return strconv.Itoa(g.r.Intn(4))
}

func (g *fuzzGen) expr(typ fuzzType, depth int) string {
	if depth <= 0 || g.r.Intn(4) == 0 {
		if v, ok := g.pick(g.vars, typ); ok && g.r.Intn(3) != 0 {
			return v.name
		}
		if typ == tU32 && len(g.arrays) > 0 && g.r.Intn(4) == 0 {
			arr := g.arrays[g.r.Intn(len(g.arrays))]
			if arr.typ == tU32 {
				return fmt.Sprintf("%s[%s]", arr.name, g.arrayIndex())
			}
		}
		if typ == tU32 && len(g.records) > 0 && g.r.Intn(4) == 0 {
			return fmt.Sprintf("%s.%s", g.records[g.r.Intn(len(g.records))], []string{"a", "b"}[g.r.Intn(2)])
		}
		return g.literal(typ)
	}
	switch g.r.Intn(10) {
	case 0, 1, 2:
		op := []string{"+", "-", "*"}[g.r.Intn(3)]
		return fmt.Sprintf("(%s %s %s)", g.expr(typ, depth-1), op, g.expr(typ, depth-1))
	case 3, 4:
		if !typ.unsigned() {
			return fmt.Sprintf("(%s - %s)", g.expr(typ, depth-1), g.expr(typ, depth-1))
		}
		op := []string{"&", "|", "^"}[g.r.Intn(3)]
		return fmt.Sprintf("(%s %s %s)", g.expr(typ, depth-1), op, g.expr(typ, depth-1))
	case 5:
		if !typ.unsigned() {
			return fmt.Sprintf("(%s + %s)", g.expr(typ, depth-1), g.literal(typ))
		}
		// Shift counts are constants below the width: total on both sides.
		op := []string{"<<", ">>"}[g.r.Intn(2)]
		return fmt.Sprintf("(%s %s %s(%d))", g.expr(typ, depth-1), op, typ, g.r.Intn(typ.width()))
	case 6, 7:
		// A value-position conditional; both arms parenthesized so the arm
		// separator is unambiguous.
		return fmt.Sprintf("(%s ? (%s) | (%s))", g.condition(depth-1), g.expr(typ, depth-1), g.expr(typ, depth-1))
	case 8:
		// A conversion from another width or signedness.
		switch typ {
		case tU32:
			switch g.r.Intn(3) {
			case 0:
				return fmt.Sprintf("u32(%s)", g.expr(tU8, depth-1))
			case 1:
				return fmt.Sprintf("u32_trunc_u64(%s)", g.expr(tU64, depth-1))
			default:
				return fmt.Sprintf("u32_bits_i32(%s)", g.expr(tI32, depth-1))
			}
		case tU64:
			return fmt.Sprintf("u64(%s)", g.expr(tU32, depth-1))
		case tI32:
			return fmt.Sprintf("i32_bits_u32(%s)", g.expr(tU32, depth-1))
		case tU8:
			return fmt.Sprintf("u8_trunc_u32(%s)", g.expr(tU32, depth-1))
		}
	}
	return g.literal(typ)
}

// condition is a Bool expression: a comparison, or comparisons joined.
func (g *fuzzGen) condition(depth int) string {
	typ := fuzzTypes[g.r.Intn(len(fuzzTypes))]
	cmp := []string{"<", "<=", ">", ">=", "==", "!="}[g.r.Intn(6)]
	c := fmt.Sprintf("%s %s %s", g.expr(typ, depth), cmp, g.expr(typ, depth))
	if depth > 0 && g.r.Intn(4) == 0 {
		return fmt.Sprintf("(%s) %s (%s)", c, []string{"&&", "||"}[g.r.Intn(2)], g.condition(depth-1))
	}
	return c
}

// statementCondition is a condition whose first token is a variable.
func (g *fuzzGen) statementCondition() string {
	typ := fuzzTypes[g.r.Intn(len(fuzzTypes))]
	v, ok := g.pick(g.vars, typ)
	if !ok {
		v = g.vars[0]
		typ = v.typ
	}
	cmp := []string{"<", "<=", ">", ">=", "==", "!="}[g.r.Intn(6)]
	c := fmt.Sprintf("%s %s %s", v.name, cmp, g.expr(typ, 2))
	if g.r.Intn(3) == 0 {
		return fmt.Sprintf("%s %s (%s)", c, []string{"&&", "||"}[g.r.Intn(2)], g.condition(1))
	}
	return c
}

// statement emits one statement at the given indent; loops may nest once.
func (g *fuzzGen) statement(indent int, inLoop bool) {
	switch g.r.Intn(10) {
	case 0, 1:
		typ := fuzzTypes[g.r.Intn(len(fuzzTypes))]
		name := g.fresh("v")
		g.line(indent, "%s: %s = %s", name, typ, g.expr(typ, 3))
		if !inLoop {
			g.vars = append(g.vars, fuzzVar{name, typ})
		}
	case 2, 3, 4:
		typ := fuzzTypes[g.r.Intn(len(fuzzTypes))]
		if v, ok := g.pick(g.vars, typ); ok {
			g.line(indent, "%s = %s", v.name, g.expr(typ, 3))
		}
	case 5:
		if len(g.arrays) > 0 {
			arr := g.arrays[g.r.Intn(len(g.arrays))]
			g.line(indent, "%s[%s] = %s", arr.name, g.arrayIndex(), g.expr(arr.typ, 2))
		}
	case 6:
		if len(g.records) > 0 {
			g.line(indent, "%s.%s = %s", g.records[g.r.Intn(len(g.records))], []string{"a", "b"}[g.r.Intn(2)], g.expr(tU32, 2))
		}
	case 7:
		// A statement-level conditional with an assignment in each arm. The
		// condition starts with a variable, never `(`: a line opening with a
		// parenthesis continues the previous statement as a call.
		typ := fuzzTypes[g.r.Intn(len(fuzzTypes))]
		if v, ok := g.pick(g.vars, typ); ok {
			w, _ := g.pick(g.vars, typ)
			g.line(indent, "%s ? { %s = %s } | { %s = %s }", g.statementCondition(), v.name, g.expr(typ, 2), w.name, g.expr(typ, 2))
		}
	case 8, 9:
		if inLoop {
			return
		}
		// A counted loop over its own counter, never assigned in the body.
		counter := g.fresh("i")
		g.counters[counter] = true
		g.vars = append(g.vars, fuzzVar{counter, tU32})
		g.line(indent, "%s: u32 = u32(0)", counter)
		g.line(indent, "while %s < u32(%d) {", counter, 1+g.r.Intn(6))
		for n := 1 + g.r.Intn(3); n > 0; n-- {
			g.statement(indent+1, true)
		}
		g.line(indent+1, "%s = %s + u32(1)", counter, counter)
		g.line(indent, "}")
	}
}

const generatedMain = "main: (): i32 = generated_result()\n"

// fuzzProgram generates the body shared by all three executions. Mixing
// both halves of u64 locals also exercises values above the host exit range.
func fuzzProgram(seed int64) string {
	g := &fuzzGen{r: rand.New(rand.NewSource(seed)), counters: map[string]bool{}}
	g.line(0, "P: type = struct {")
	g.line(1, "a: u32")
	g.line(1, "b: u32")
	g.line(0, "}")
	g.line(0, "")
	g.line(0, "generated_result: (): i32 {")
	for _, typ := range fuzzTypes {
		name := g.fresh("v")
		g.line(1, "%s: %s = %s", name, typ, g.literal(typ))
		g.vars = append(g.vars, fuzzVar{name, typ})
	}
	g.line(1, "arr: [4]u32")
	g.arrays = append(g.arrays, fuzzVar{"arr", tU32})
	g.line(1, "p: P = P { a: %s, b: %s }", g.expr(tU32, 1), g.expr(tU32, 1))
	g.records = append(g.records, "p")
	for n := 4 + g.r.Intn(8); n > 0; n-- {
		g.statement(1, false)
	}
	// Fold initialized record fields, every array element and every scalar.
	parts := []string{"p.a", "p.b", "arr[0]", "arr[1]", "arr[2]", "arr[3]"}
	for _, v := range g.vars {
		switch v.typ {
		case tU32:
			parts = append(parts, v.name)
		case tU8:
			parts = append(parts, "u32("+v.name+")")
		case tU64:
			parts = append(parts, "u32_trunc_u64("+v.name+")", "u32_trunc_u64("+v.name+" >> u64(32))")
		case tI32:
			parts = append(parts, "u32_bits_i32("+v.name+")")
		}
	}
	g.line(1, "digest: u32 = %s", strings.Join(parts, " ^ "))
	g.line(1, "i32_bits_u32(digest)")
	g.line(0, "}")
	return g.out.String()
}

func generatedProgramRange() (int64, int) {
	count := 24
	if env := os.Getenv("OAK_FUZZ_PROGRAMS"); env != "" {
		if n, err := strconv.Atoi(env); err == nil && n > 0 {
			count = n
		}
	}
	base := int64(1)
	if env := os.Getenv("OAK_FUZZ_SEED"); env != "" {
		if n, err := strconv.ParseInt(env, 10, 64); err == nil {
			base = n
		}
	}
	return base, count
}

func TestWasmGeneratedPrograms(t *testing.T) {
	skipInShort(t)
	engine := wasmtest.Require(t)
	base, count := generatedProgramRange()
	for i := 0; i < count; i++ {
		seed := base + int64(i)
		t.Run(fmt.Sprintf("seed_%d", seed), func(t *testing.T) {
			src := fuzzProgram(seed) + generatedMain
			t.Cleanup(func() {
				if t.Failed() {
					t.Log(src)
				}
			})
			want := interpretChecked(t, src)
			module := emitWasmSource(t, "generated.oak", src)
			runWasmCases(t, engine, module, []wasmCase{{Export: "main", Args: []string{}, Want: fmt.Sprint(want)}})
		})
	}
}

func TestDifferentialGeneratedPrograms(t *testing.T) {
	skipInShort(t)
	base, count := generatedProgramRange()
	for i := 0; i < count; i++ {
		seed := base + int64(i)
		body := fuzzProgram(seed)
		src := body + generatedMain
		t.Run(fmt.Sprintf("seed_%d", seed), func(t *testing.T) {
			t.Cleanup(func() {
				if t.Failed() {
					t.Log(src)
				}
			})
			want := interpretChecked(t, src)
			// A process exit carries only eight bits. Compare the entire
			// result inside the compiled program and return its pass/fail.
			entry := fmt.Sprintf("main: (): i32 = u32_bits_i32(generated_result()) == u32(%d) ? i32(0) | i32(1)\n", uint32(want))
			code, abnormal := buildAndRun(t, fmt.Sprintf("fuzz_%d", seed), body+entry)
			if abnormal || code != 0 {
				t.Fatalf("compiled comparison against 0x%08x failed (exit %d, abnormal %v)", uint32(want), code, abnormal)
			}
		})
	}
}
