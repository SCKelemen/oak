package compiler

// Differential test for NaN bit patterns (docs/spec/20-types.md section
// 11.3.3, NaN payloads): an operation that only copies a float, reinterprets
// its bits, or edits its sign bit keeps the whole pattern — the sign, the
// quiet bit, and the payload — so a signaling NaN stays signaling. Every
// case is evaluated by a reference over the bit patterns, the compiled C
// program, the native lane on an arm64 host, and the interpreter, and the
// four must agree bit for bit. A conversion between formats or an
// arithmetic operation is an operation: its NaN result is a quiet NaN whose
// payload is unspecified, so those cases compare as "a quiet NaN" in the
// interpreter and as "a NaN" in the compiled lanes, where the C compiler
// may remove an operation that changes nothing but a signaling NaN's quiet
// bit (x * 1.0, a widening narrowed again) and the f16/bf16 widening helper
// shifts the fraction without setting it; the test logs how many did.

import (
	"fmt"
	"runtime"
	"strconv"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// nanShape describes one IEEE binary format by its field positions.
type nanShape struct {
	width    int
	fraction uint // fraction bits: 23 or 52
}

func (s nanShape) signBit() uint64  { return uint64(1) << uint(s.width-1) }
func (s nanShape) quietBit() uint64 { return uint64(1) << (s.fraction - 1) }
func (s nanShape) exponent() uint64 { return (s.signBit() - 1) &^ (uint64(1)<<s.fraction - 1) }
func (s nanShape) isNaN(bits uint64) bool {
	return bits&s.exponent() == s.exponent() && bits&(uint64(1)<<s.fraction-1) != 0
}
func (s nanShape) isQuietNaN(bits uint64) bool { return s.isNaN(bits) && bits&s.quietBit() != 0 }

// totalOrderKey is the IEEE 754-2019 totalOrder key over a bit pattern:
// negative patterns reverse, so the keys compare as signed integers.
func (s nanShape) totalOrderKey(bits uint64) int64 {
	if bits&s.signBit() != 0 {
		return -int64(bits&^s.signBit()) - 1
	}
	return int64(bits)
}

// patterns are the leaves: quiet and signaling NaNs of both signs over
// several payloads (the smallest, the largest, an alternating one, and for
// a signaling NaN the bit just below the quiet bit), with the infinities,
// a zero, and a number as controls that no case may disturb.
func (s nanShape) patterns() []uint64 {
	payloadMask := s.quietBit() - 1
	alternating := uint64(0x5555555555555555) & payloadMask
	var out []uint64
	for _, sign := range []uint64{0, s.signBit()} {
		for _, payload := range []uint64{0, 1, alternating, payloadMask} {
			out = append(out, sign|s.exponent()|s.quietBit()|payload)
		}
		for _, payload := range []uint64{1, s.quietBit() >> 1, alternating << 1 & payloadMask, payloadMask} {
			out = append(out, sign|s.exponent()|payload)
		}
		out = append(out, sign|s.exponent()) // infinity
		out = append(out, sign)              // zero
	}
	one := s.exponent() >> s.fraction >> 1 << s.fraction
	return append(out, one, one|s.signBit())
}

// nanCase is one function of the generated program. exact gives the bit
// pattern every lane must produce; a nil exact marks an operation, whose
// NaN result is only required to be a quiet NaN of the result shape.
type nanCase struct {
	name  string
	body  string // Oak body over the parameter p (the pattern as an integer)
	exact func(s nanShape, p uint64) uint64
}

func nanIdentity(_ nanShape, p uint64) uint64 { return p }

// nanCases are the operations under test, written over $T (the float type),
// $U (its integer carrier), $W (the width), and $V/$v (the vector type and
// its operation suffix), substituted per shape.
var nanCases = []nanCase{
	{name: "bits", exact: nanIdentity, body: `$U_bits_$T($T_bits_$U(p))`},
	{name: "move", exact: nanIdentity, body: `x: $T = $T_bits_$U(p)
  y: $T = x
  z: $T = y
  $U_bits_$T(z)`},
	{name: "assign", exact: nanIdentity, body: `x: $T = 1.5
  x = $T_bits_$U(p)
  $U_bits_$T(x)`},
	{name: "select", exact: nanIdentity, body: `x: $T = $T_bits_$U(p)
  y: $T = p == $U(12345) ? 1.5 | x
  $U_bits_$T(y)`},
	{name: "call", exact: nanIdentity, body: `$U_bits_$T(pass$W($T_bits_$U(p)))`},
	{name: "call_twice", exact: nanIdentity, body: `$U_bits_$T(pass$W(pass$W($T_bits_$U(p))))`},
	{name: "record", exact: nanIdentity, body: `c: Cell$W = Cell$W { tag: u8(1), x: $T_bits_$U(p) }
  d: Cell$W = pass_cell$W(c)
  $U_bits_$T(d.x)`},
	{name: "array", exact: nanIdentity, body: `a: [3]$T
  a[1] = $T_bits_$U(p)
  b: $T = a[1]
  $U_bits_$T(b)`},
	{name: "view", exact: nanIdentity, body: `a: [3]$T
  a[1] = $T_bits_$U(p)
  $U_bits_$T(second$W(view(&a)))`},
	{name: "span_store", exact: nanIdentity, body: `a: [3]$T
  put_second$W(span(&a), $T_bits_$U(p))
  $U_bits_$T(a[1])`},
	{name: "neg", exact: func(s nanShape, p uint64) uint64 { return p ^ s.signBit() }, body: `$U_bits_$T(-$T_bits_$U(p))`},
	{name: "neg_neg", exact: nanIdentity, body: `x: $T = $T_bits_$U(p)
  $U_bits_$T(-(-x))`},
	{name: "abs", exact: func(s nanShape, p uint64) uint64 { return p &^ s.signBit() }, body: `$U_bits_$T(abs($T_bits_$U(p)))`},
	{name: "neg_abs", exact: func(s nanShape, p uint64) uint64 { return p | s.signBit() }, body: `$U_bits_$T(-abs($T_bits_$U(p)))`},
	{name: "copysign_minus", exact: func(s nanShape, p uint64) uint64 { return p | s.signBit() }, body: `m: $T = -1.0
  $U_bits_$T(copysign($T_bits_$U(p), m))`},
	{name: "copysign_plus", exact: func(s nanShape, p uint64) uint64 { return p &^ s.signBit() }, body: `m: $T = 1.0
  $U_bits_$T(copysign($T_bits_$U(p), m))`},
	{name: "copysign_from", exact: func(s nanShape, p uint64) uint64 {
		two := uint64(0x40000000)
		if s.width == 64 {
			two = 0x4000000000000000
		}
		return two | p&s.signBit()
	}, body: `m: $T = 2.0
  $U_bits_$T(copysign(m, $T_bits_$U(p)))`},
	{name: "is_nan", exact: func(s nanShape, p uint64) uint64 {
		if s.isNaN(p) {
			return 1
		}
		return 0
	}, body: `is_nan($T_bits_$U(p)) ? $U(1) | $U(0)`},
	{name: "self_unequal", exact: func(s nanShape, p uint64) uint64 {
		if s.isNaN(p) {
			return 1
		}
		return 0
	}, body: `x: $T = $T_bits_$U(p)
  x != x ? $U(1) | $U(0)`},
	// Vector lanes hold patterns: splat, insert, and extract copy them, and
	// the lane-wise neg and abs are the sign-bit operations.
	{name: "simd_splat", exact: nanIdentity, body: `$U_bits_$T(simd.extract_$v(simd.splat_$v($T_bits_$U(p)), 1))`},
	{name: "simd_insert", exact: nanIdentity, body: `o: $T = 1.0
  v: simd.$V = simd.insert_$v(simd.splat_$v(o), 1, $T_bits_$U(p))
  $U_bits_$T(simd.extract_$v(v, 1))`},
	{name: "simd_neg", exact: func(s nanShape, p uint64) uint64 { return p ^ s.signBit() }, body: `$U_bits_$T(simd.extract_$v(simd.neg_$v(simd.splat_$v($T_bits_$U(p))), 0))`},
	{name: "simd_abs", exact: func(s nanShape, p uint64) uint64 { return p &^ s.signBit() }, body: `$U_bits_$T(simd.extract_$v(simd.abs_$v(simd.splat_$v($T_bits_$U(p))), 1))`},
	// Operations: a NaN result is quiet, its payload unspecified.
	{name: "add_zero", body: `z: $T = 0.0
  $U_bits_$T($T_bits_$U(p) + z)`},
	{name: "mul_one", body: `o: $T = 1.0
  $U_bits_$T($T_bits_$U(p) * o)`},
	{name: "sqrt", body: `$U_bits_$T(sqrt(abs($T_bits_$U(p))))`},
	{name: "floor", body: `$U_bits_$T(floor($T_bits_$U(p)))`},
	{name: "trunc", body: `$U_bits_$T(trunc($T_bits_$U(p)))`},
	{name: "round_even", body: `$U_bits_$T(round_even($T_bits_$U(p)))`},
	{name: "min", body: `o: $T = 1.0
  $U_bits_$T(min($T_bits_$U(p), o))`},
}

// nanConversionCases cross the formats, so they are written once: f32
// patterns widened, f64 patterns narrowed, and the two round trips.
var nanConversionCases = []struct {
	name   string
	source int // width of the parameter
	result int // width of the returned pattern
	body   string
}{
	{"widen", 32, 64, `u64_bits_f64(f64(f32_bits_u32(p)))`},
	{"narrow", 64, 32, `u32_bits_f32(f32_round_f64(f64_bits_u64(p)))`},
	{"widen_narrow", 32, 32, `u32_bits_f32(f32_round_f64(f64(f32_bits_u32(p))))`},
	{"narrow_widen", 64, 64, `u64_bits_f64(f64(f32_round_f64(f64_bits_u64(p))))`},
}

var nanShapes = []nanShape{{width: 32, fraction: 23}, {width: 64, fraction: 52}}

// nanStorageFormats are the storage formats (section 11.3.1), which only
// load, store, and reinterpret: every pattern survives those, in the
// program and in a folded global. E4M3 has one NaN per sign and no
// infinity; its patterns are that NaN and its neighbors.
var nanStorageFormats = []struct {
	name     string
	shape    nanShape
	patterns []uint64
}{
	{name: "f16", shape: nanShape{width: 16, fraction: 10}},
	{name: "bf16", shape: nanShape{width: 16, fraction: 7}},
	{name: "f8e5m2", shape: nanShape{width: 8, fraction: 2}},
	{name: "f8e4m3", shape: nanShape{width: 8, fraction: 3}, patterns: []uint64{0x7F, 0xFF, 0x7E, 0xFE, 0x78, 0x38, 0x00, 0x80}},
}

// nanStorageCases are written over $F (the format) and $U (its carrier).
var nanStorageCases = []struct{ name, body string }{
	{"bits", `$U_bits_$F($F_bits_$U(p))`},
	{"move", `x: $F = $F_bits_$U(p)
  y: $F = x
  $U_bits_$F(y)`},
	{"call", `$U_bits_$F(pass_$F($F_bits_$U(p)))`},
	{"array", `a: [3]$F
  a[1] = $F_bits_$U(p)
  b: $F = a[1]
  $U_bits_$F(b)`},
}

func shapeOfWidth(width int) nanShape {
	if width == 32 {
		return nanShapes[0]
	}
	return nanShapes[1]
}

// nanProbe is one printed line of the program: a call, and what it must
// produce.
type nanProbe struct {
	call   string // Oak expression of type u64
	label  string
	exact  bool
	want   uint64   // when exact
	source nanShape // the shape of the input pattern
	input  uint64
	shape  nanShape // the shape of the result
}

// check reports why got is wrong for the probe, or "". An operation over a
// NaN yields a NaN, and a quiet one when quiet is set; its non-NaN controls
// are held to the compiled C lane by the caller.
func (p nanProbe) check(got uint64, quiet bool) string {
	switch {
	case p.exact:
		if got != p.want {
			return fmt.Sprintf("got %0*x, want %0*x", p.shape.width/4, got, p.shape.width/4, p.want)
		}
	case !p.source.isNaN(p.input):
	case !p.shape.isNaN(got):
		return fmt.Sprintf("got %0*x, want a NaN", p.shape.width/4, got)
	case quiet && !p.shape.isQuietNaN(got):
		return fmt.Sprintf("got %0*x, want a quiet NaN", p.shape.width/4, got)
	}
	return ""
}

// nanProgram builds the program and its probes.
func nanProgram() (string, []nanProbe) {
	var src strings.Builder
	src.WriteString(`putchar: (ch: c.Int): c.Int = c.extern("putchar")

hex: (v: u64): () {
  shift: u64 = 64
  i: u32 = 0
  while i < 16 {
    shift = shift - 4
    d: u64 = (v >> shift) & 15
    ch: u64 = d < 10 ? d + 48 | d + 87
    _ = putchar(c.Int(i32_bits_u32(u32_trunc_u64(ch))))
    i = i + 1
  }
  _ = putchar(c.Int(10))
}

`)
	var probes []nanProbe
	substitute := func(text string, s nanShape) string {
		w := strconv.Itoa(s.width)
		vector := "f32x4"
		if s.width == 64 {
			vector = "f64x2"
		}
		return strings.NewReplacer("$T", "f"+w, "$U", "u"+w, "$W", w, "$S", strconv.Itoa(s.width-1),
			"$V", strings.ToUpper(vector[:1])+vector[1:], "$v", vector).Replace(text)
	}
	for _, s := range nanShapes {
		src.WriteString(substitute(`Cell$W: type = struct { tag: u8, x: $T }

pass$W: (x: $T): $T = x

pass_cell$W: (c: Cell$W): Cell$W = c

second$W: (v: []$T): $T = v[u32(1)]

put_second$W: (v: [*]$T, x: $T): () {
  v[u32(1)] = x
}

total_order$W: (a: $U, b: $U): u64 = total_order($T_bits_$U(a), $T_bits_$U(b)) ? u64(1) | u64(0)

// The ordering a library writes when it sorts floats by their bits: the
// sign-magnitude pattern compared as a signed key.
key_order$W: (a: $U, b: $U): u64 {
  x: $T = $T_bits_$U(a)
  y: $T = $T_bits_$U(b)
  ka: $U = $U_bits_$T(x)
  kb: $U = $U_bits_$T(y)
  na: Bool = (ka >> $U($S)) != $U(0)
  nb: Bool = (kb >> $U($S)) != $U(0)
  na != nb ? (na ? u64(1) | u64(0)) | (na ? (ka >= kb ? u64(1) | u64(0)) | (ka <= kb ? u64(1) | u64(0)))
}

`, s))
		for _, c := range nanCases {
			src.WriteString(c.name + substitute("_$W: (p: $U): $U {\n  ", s))
			src.WriteString(substitute(c.body, s) + "\n}\n\n")
		}
	}
	for _, c := range nanConversionCases {
		fmt.Fprintf(&src, "%s: (p: u%d): u%d {\n  %s\n}\n\n", c.name, c.source, c.result, c.body)
	}

	widen := func(expr string, width int) string {
		if width == 32 {
			return "u64(" + expr + ")"
		}
		return expr
	}
	for _, s := range nanShapes {
		w := s.width
		patterns := s.patterns()
		for _, c := range nanCases {
			for _, p := range patterns {
				probe := nanProbe{
					call:   widen(fmt.Sprintf("%s_%d(u%d(%d))", c.name, w, w, p), w),
					label:  fmt.Sprintf("%s over f%d %0*x", c.name, w, w/4, p),
					source: s, input: p, shape: s,
				}
				if c.exact != nil {
					probe.exact, probe.want = true, c.exact(s, p)
				}
				probes = append(probes, probe)
			}
		}
		// Constants: the same reinterpretation and sign operations with the
		// pattern written in the source, in a body and in a global
		// initializer, where the compiler folds them.
		for k, p := range patterns {
			fmt.Fprintf(&src, "K%d_%d: f%d = f%d_bits_u%d(u%d(%d))\n\n", w, k, w, w, w, w, p)
			fmt.Fprintf(&src, "global_%d_%d: (): u%d = u%d_bits_f%d(K%d_%d)\n\n", w, k, w, w, w, w, k)
			fmt.Fprintf(&src, "literal_%d_%d: (): u%d = u%d_bits_f%d(f%d_bits_u%d(u%d(%d)))\n\n", w, k, w, w, w, w, w, w, p)
			fmt.Fprintf(&src, "literal_neg_%d_%d: (): u%d = u%d_bits_f%d(-f%d_bits_u%d(u%d(%d)))\n\n", w, k, w, w, w, w, w, w, p)
			for _, constant := range []struct {
				name string
				want uint64
			}{{"global", p}, {"literal", p}, {"literal_neg", p ^ s.signBit()}} {
				probes = append(probes, nanProbe{
					call:  widen(fmt.Sprintf("%s_%d_%d()", constant.name, w, k), w),
					label: fmt.Sprintf("%s constant f%d %0*x", constant.name, w, w/4, p),
					exact: true, want: constant.want, source: s, input: p, shape: s,
				})
			}
		}
		// Total order, as the intrinsic and as a comparison keyed on the
		// bits, over every pair: signaling and quiet NaNs order by their
		// patterns, identically in every lane.
		for _, a := range patterns {
			for _, b := range patterns {
				want := uint64(0)
				if s.totalOrderKey(a) <= s.totalOrderKey(b) {
					want = 1
				}
				for _, fn := range []string{"total_order", "key_order"} {
					probes = append(probes, nanProbe{
						call:  fmt.Sprintf("%s%d(u%d(%d), u%d(%d))", fn, w, w, a, w, b),
						label: fmt.Sprintf("%s(f%d %0*x, %0*x)", fn, w, w/4, a, w/4, b),
						exact: true, want: want, source: s, input: a, shape: s,
					})
				}
			}
		}
	}
	for _, format := range nanStorageFormats {
		shape, w := format.shape, format.shape.width
		patterns := format.patterns
		if patterns == nil {
			patterns = shape.patterns()
		}
		replace := strings.NewReplacer("$F", format.name, "$U", "u"+strconv.Itoa(w))
		src.WriteString(replace.Replace("pass_$F: (x: $F): $F = x\n\n"))
		for _, c := range nanStorageCases {
			src.WriteString(replace.Replace("storage_" + c.name + "_$F: (p: $U): $U {\n  " + c.body + "\n}\n\n"))
			for _, p := range patterns {
				probes = append(probes, nanProbe{
					call:  fmt.Sprintf("u64(storage_%s_%s(u%d(%d)))", c.name, format.name, w, p),
					label: fmt.Sprintf("%s over %s %0*x", c.name, format.name, w/4, p),
					exact: true, want: p, source: shape, input: p, shape: shape,
				})
			}
		}
		for k, p := range patterns {
			src.WriteString(replace.Replace(fmt.Sprintf("K_$F_%d: $F = $F_bits_$U($U(%d))\n\nstorage_global_$F_%d: (): $U = $U_bits_$F(K_$F_%d)\n\n", k, p, k, k)))
			probes = append(probes, nanProbe{
				call:  fmt.Sprintf("u64(storage_global_%s_%d())", format.name, k),
				label: fmt.Sprintf("global constant %s %0*x", format.name, w/4, p),
				exact: true, want: p, source: shape, input: p, shape: shape,
			})
		}
		if format.patterns != nil {
			continue
		}
		// Widening to f32 is the format's one conversion: a NaN arrives a
		// NaN (quiet in the interpreter), a number exactly.
		src.WriteString(replace.Replace("storage_widen_$F: (p: $U): u32 = u32_bits_f32(f32($F_bits_$U(p)))\n\n"))
		for _, p := range patterns {
			probes = append(probes, nanProbe{
				call:   fmt.Sprintf("u64(storage_widen_%s(u%d(%d)))", format.name, w, p),
				label:  fmt.Sprintf("widen over %s %0*x", format.name, w/4, p),
				source: shape, input: p, shape: nanShapes[0],
			})
		}
	}
	for _, c := range nanConversionCases {
		source, result := shapeOfWidth(c.source), shapeOfWidth(c.result)
		for _, p := range source.patterns() {
			probes = append(probes, nanProbe{
				call:   widen(fmt.Sprintf("%s(u%d(%d))", c.name, c.source, p), c.result),
				label:  fmt.Sprintf("%s over f%d %0*x", c.name, c.source, c.source/4, p),
				source: source, input: p, shape: result,
			})
		}
	}

	// main prints the probes in chunks, so no single body is enormous.
	const chunk = 200
	for start := 0; start < len(probes); start += chunk {
		fmt.Fprintf(&src, "print_%d: (): () {\n", start/chunk)
		for _, probe := range probes[start:min(start+chunk, len(probes))] {
			fmt.Fprintf(&src, "  hex(%s)\n", probe.call)
		}
		src.WriteString("}\n\n")
	}
	src.WriteString("main: (): i32 {\n")
	for start := 0; start < len(probes); start += chunk {
		fmt.Fprintf(&src, "  print_%d()\n", start/chunk)
	}
	src.WriteString("  0\n}\n")
	return src.String(), probes
}

func TestDifferentialFloatNaNBits(t *testing.T) {
	source, probes := nanProgram()

	// reportLane checks one lane's results against the probes and, for the
	// operations, against the compiled C lane's non-NaN results. It returns
	// how many operations left a NaN signaling.
	reportLane := func(lane string, got, compiled []uint64, quiet bool) int {
		t.Helper()
		wrong, signaling := 0, 0
		for k, probe := range probes {
			if !probe.exact && probe.shape.isNaN(got[k]) && !probe.shape.isQuietNaN(got[k]) {
				signaling++
			}
			reason := probe.check(got[k], quiet)
			if reason == "" && !probe.exact && compiled != nil && !probe.source.isNaN(probe.input) && got[k] != compiled[k] {
				reason = fmt.Sprintf("got %x, the compiled C program %x", got[k], compiled[k])
			}
			if reason == "" {
				continue
			}
			wrong++
			if wrong <= 25 {
				t.Errorf("%s: %s: %s", lane, probe.label, reason)
			}
		}
		if wrong != 0 {
			t.Errorf("%s: %d of %d NaN cases are wrong", lane, wrong, len(probes))
		}
		return signaling
	}
	runCompiled := func(name string, comp Compilation) []uint64 {
		t.Helper()
		stdout, code, abnormal := buildAndRunFrom(t, name, comp)
		if abnormal || code != 0 {
			t.Fatalf("%s: the program exited (%d, abnormal=%v)", name, code, abnormal)
		}
		lines := strings.Fields(stdout)
		if len(lines) != len(probes) {
			t.Fatalf("%s: the program printed %d results, want %d", name, len(lines), len(probes))
		}
		out := make([]uint64, len(lines))
		for k, line := range lines {
			value, err := strconv.ParseUint(line, 16, 64)
			if err != nil {
				t.Fatalf("%s: line %d: bad hex %q", name, k, line)
			}
			out[k] = value
		}
		return out
	}

	compiled := runCompiled("nanbits", New().WithSource("nanbits.oak", source))
	lanes := "the reference, compiled C"
	if signaling := reportLane("compiled C", compiled, nil, false); signaling != 0 {
		t.Logf("compiled C: %d operations returned a signaling NaN", signaling)
	}

	if runtime.GOARCH == "arm64" {
		native := runCompiled("nanbits_native", New().WithSource("nanbits.oak", source).WithNativeBodies().WithNativeAsm())
		if signaling := reportLane("native", native, compiled, false); signaling != 0 {
			t.Logf("native: %d operations returned a signaling NaN", signaling)
		}
		lanes += ", the native lane"
	}

	model, err := New().WithSource("nanbits.oak", source).Check().Get()
	if err != nil {
		t.Fatalf("check failed: %v", err)
	}
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	if result := evaluator.Eval(model.Tree.Root, env); result != nil {
		if e, isErr := result.(*object.Error); isErr {
			t.Fatalf("interpreter error evaluating program: %s", e.Message)
		}
	}
	interpreted := make([]uint64, len(probes))
	for k, probe := range probes {
		call := parser.New(layout.New(scanner.New(probe.call))).ParseProgram()
		result := evaluator.Eval(call, env)
		if e, isErr := result.(*object.Error); isErr {
			t.Fatalf("interpreter error in %s: %s", probe.label, e.Message)
		}
		integer, ok := result.(*object.Integer)
		if !ok {
			t.Fatalf("%s returned %s", probe.label, result.Inspect())
		}
		interpreted[k] = uint64(integer.Value)
	}
	reportLane("interpreter", interpreted, compiled, true)
	t.Logf("NaN bit patterns: %d cases agree across %s, and the interpreter", len(probes), lanes)
}
