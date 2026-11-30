package compiler

import (
	"bytes"
	"context"
	"encoding/base64"
	"encoding/json"
	"fmt"
	"math/big"
	"strings"
	"testing"
	"time"

	"github.com/SCKelemen/oak/internal/wasmtest"
	"github.com/SCKelemen/oak/wasm"
)

// wasmCase is one export call and its independently computed Oak result:
// decimal for integers, true/false for Bool, () for Unit, comma-joined leaves
// for a flattened multi-value result, or "trap".
type wasmCase struct {
	Export string   `json:"export"`
	Args   []string `json:"args"`
	Want   string   `json:"want"`
}

// runWasmCases executes actual module bytes in an independent engine. JS sees
// only Wasm's signed i32/i64 carriers; the harness re-reads every result at
// the export's retained Oak type before comparing it with the reference, and
// passes arguments as raw carrier bits so out-of-range guards are reachable.
func runWasmCases(t *testing.T, engine wasmtest.Engine, module wasm.Module, cases []wasmCase) {
	t.Helper()
	manifest := map[string]wasm.Export{}
	for _, export := range module.Exports {
		manifest[export.Name] = export
	}
	for _, c := range cases {
		if _, ok := manifest[c.Export]; !ok {
			t.Fatalf("case names missing export %s", c.Export)
		}
	}
	payload, err := json.Marshal(map[string]any{"manifest": manifest, "cases": cases})
	if err != nil {
		t.Fatal(err)
	}
	script := `const text=typeof Deno!=="undefined"?await new Response(Deno.stdin.readable).text():require("node:fs").readFileSync(0,"utf8");
const encoded=typeof Deno!=="undefined"?Deno.args[0]:process.argv[1];
const bytes=Uint8Array.from(atob(encoded),c=>c.charCodeAt(0));
if(!WebAssembly.validate(bytes))throw Error("engine rejected module");
const module=new WebAssembly.Module(bytes);
if(WebAssembly.Module.imports(module).length)throw Error("unexpected imports");
const e=new WebAssembly.Instance(module,{}).exports;
const {manifest,cases}=JSON.parse(text);
const shape=t=>{const m=/^([ui])(8|16|32|64)$/.exec(t);return m?{signed:m[1]==="i",bits:Number(m[2])}:null};
function argument(t,v){const s=shape(t);if(s&&s.bits===64)return BigInt.asIntN(64,BigInt(v));return Number(BigInt.asIntN(32,BigInt(v)))}
function render(t,r){
  if(t==="()"){if(r!==undefined)throw Error("Unit export returned "+r);return "()"}
  if(t==="Bool"){if(r!==0&&r!==1)throw Error("Bool carrier "+r);return r===1?"true":"false"}
  const s=shape(t);if(!s)throw Error("unknown type "+t);
  return String((s.signed?BigInt.asIntN:BigInt.asUintN)(s.bits,BigInt(r)));
}
let checked=0;
for(const c of cases){
  const sig=manifest[c.export];let got;
  try{const r=e[c.export](...(c.args||[]).map((v,i)=>argument(sig.parameters[i],v)));
    if(sig.results){if(!Array.isArray(r)||r.length!==sig.results.length)throw Error("multi-value arity");got=sig.results.map((t,i)=>render(t,r[i])).join(",")}
    else got=render(sig.result,r)}
  catch(err){if(!(err instanceof WebAssembly.RuntimeError))throw err;got="trap"}
  if(got!==c.want)throw Error(c.export+"("+c.args.join(",")+") = "+got+", want "+c.want);
  checked++;
}
console.log(checked+" export calls matched independent reference results");`
	script = "(async()=>{" + script + "})().catch(e=>{console.error(e);if(typeof Deno!==\"undefined\")Deno.exit(1);else process.exit(1);});"
	ctx, cancel := context.WithTimeout(t.Context(), 60*time.Second)
	defer cancel()
	cmd := engine.Command(ctx, script, base64.StdEncoding.EncodeToString(module.Bytes))
	cmd.Stdin = bytes.NewReader(payload)
	output, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("independent engine: %v\n%s", err, output)
	}
	t.Log(strings.TrimSpace(string(output)))
}

// emitWasmSource compiles source through the production path and requires
// independent byte admission and an unverified translation claim.
func emitWasmSource(t *testing.T, name, source string) wasm.Module {
	t.Helper()
	module, err := New().WithSource(name, source).EmitWasm().Get()
	if err != nil {
		t.Fatalf("%s: %v", name, err)
	}
	if module.TranslationVerified || module.ByteValidation == nil || module.Profile != wasm.Profile {
		t.Fatalf("%s: missing byte admission or false verification claim", name)
	}
	return module
}

func requireWasmRefusal(t *testing.T, name, source, reason string) {
	t.Helper()
	_, err := New().WithSource(name, source).EmitWasm().Get()
	if err == nil || !strings.Contains(err.Error(), reason) {
		t.Fatalf("%s: want refusal containing %q, got %v", name, reason, err)
	}
}

// oakInteger is the reference model of an Oak fixed-width integer type.
type oakInteger struct {
	name   string
	bits   uint
	signed bool
}

func (typ oakInteger) wrap(v *big.Int) *big.Int {
	modulus := new(big.Int).Lsh(big.NewInt(1), typ.bits)
	r := new(big.Int).Mod(v, modulus)
	if typ.signed && r.Bit(int(typ.bits)-1) == 1 {
		r.Sub(r, modulus)
	}
	return r
}

func (typ oakInteger) min() *big.Int {
	if !typ.signed {
		return big.NewInt(0)
	}
	return new(big.Int).Neg(new(big.Int).Lsh(big.NewInt(1), typ.bits-1))
}

func (typ oakInteger) max() *big.Int {
	if !typ.signed {
		return new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), typ.bits), big.NewInt(1))
	}
	return new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), typ.bits-1), big.NewInt(1))
}

func (typ oakInteger) clamp(v *big.Int) *big.Int {
	if v.Cmp(typ.min()) < 0 {
		return typ.min()
	}
	if v.Cmp(typ.max()) > 0 {
		return typ.max()
	}
	return new(big.Int).Set(v)
}

// edges are every value class at which wrapping, sign, division overflow or
// shift-count behavior changes for the type.
func (typ oakInteger) edges() []*big.Int {
	var out []*big.Int
	seen := map[string]bool{}
	add := func(v *big.Int) {
		v = typ.clamp(v)
		if !seen[v.String()] {
			seen[v.String()] = true
			out = append(out, v)
		}
	}
	for _, small := range []int64{0, 1, 2, 3, 7, int64(typ.bits) - 1, int64(typ.bits), int64(typ.bits) + 1, -1, -2, -7} {
		add(big.NewInt(small))
	}
	for _, delta := range []int64{0, 1, 2} {
		add(new(big.Int).Sub(typ.max(), big.NewInt(delta)))
		add(new(big.Int).Add(typ.min(), big.NewInt(delta)))
	}
	half := new(big.Int).Rsh(new(big.Int).Sub(typ.max(), typ.min()), 1)
	add(new(big.Int).Add(typ.min(), half))
	return out
}

var (
	wasmU8  = oakInteger{"u8", 8, false}
	wasmU16 = oakInteger{"u16", 16, false}
	wasmU32 = oakInteger{"u32", 32, false}
	wasmU64 = oakInteger{"u64", 64, false}
	wasmI8  = oakInteger{"i8", 8, true}
	wasmI16 = oakInteger{"i16", 16, true}
	wasmI32 = oakInteger{"i32", 32, true}
	wasmI64 = oakInteger{"i64", 64, true}
)

// TestWasmNarrowIntegerExecution checks u8/u16/i8/i16 carried in i32 with
// normalization, checked shifts at every width, prefix complement, widening
// casts and the trunc/saturating/bits conversions against big.Int reference
// semantics of docs/spec/20-types.md section 11.1 and 10-syntax.md section 3b.
func TestWasmNarrowIntegerExecution(t *testing.T) {
	engine := wasmtest.Require(t)
	var source strings.Builder
	var cases []wasmCase
	bools := func(v bool) string { return fmt.Sprint(v) }
	for _, typ := range []oakInteger{wasmU8, wasmU16, wasmI8, wasmI16} {
		n := typ.name
		fmt.Fprintf(&source, "add_%s: (x: %s, y: %s): %s = x + y\n", n, n, n, n)
		fmt.Fprintf(&source, "sub_%s: (x: %s, y: %s): %s = x - y\n", n, n, n, n)
		fmt.Fprintf(&source, "mul_%s: (x: %s, y: %s): %s = x * y\n", n, n, n, n)
		fmt.Fprintf(&source, "div_%s: (x: %s, y: %s): %s = x / y\n", n, n, n, n)
		fmt.Fprintf(&source, "rem_%s: (x: %s, y: %s): %s = x %% y\n", n, n, n, n)
		fmt.Fprintf(&source, "neg_%s: (x: %s): %s = -x\n", n, n, n)
		fmt.Fprintf(&source, "lt_%s: (x: %s, y: %s): Bool = x < y\n", n, n, n)
		fmt.Fprintf(&source, "eq_%s: (x: %s, y: %s): Bool = x == y\n", n, n, n)
		for _, x := range typ.edges() {
			arg := x.String()
			cases = append(cases, wasmCase{"neg_" + n, []string{arg}, typ.wrap(new(big.Int).Neg(x)).String()})
			for _, y := range typ.edges() {
				args := []string{arg, y.String()}
				cases = append(cases,
					wasmCase{"add_" + n, args, typ.wrap(new(big.Int).Add(x, y)).String()},
					wasmCase{"sub_" + n, args, typ.wrap(new(big.Int).Sub(x, y)).String()},
					wasmCase{"mul_" + n, args, typ.wrap(new(big.Int).Mul(x, y)).String()},
					wasmCase{"lt_" + n, args, bools(x.Cmp(y) < 0)},
					wasmCase{"eq_" + n, args, bools(x.Cmp(y) == 0)})
				if y.Sign() == 0 {
					cases = append(cases, wasmCase{"div_" + n, args, "trap"}, wasmCase{"rem_" + n, args, "trap"})
					continue
				}
				// Truncating quotient and dividend-signed remainder; MIN / -1
				// wraps to MIN (docs/spec/20-types.md section 11.1).
				cases = append(cases,
					wasmCase{"div_" + n, args, typ.wrap(new(big.Int).Quo(x, y)).String()},
					wasmCase{"rem_" + n, args, typ.wrap(new(big.Int).Rem(x, y)).String()})
			}
		}
		// Export arguments outside the Oak range trap, like non-0/1 Bools.
		below, above := new(big.Int).Sub(typ.min(), big.NewInt(1)), new(big.Int).Add(typ.max(), big.NewInt(1))
		cases = append(cases, wasmCase{"neg_" + n, []string{below.String()}, "trap"}, wasmCase{"neg_" + n, []string{above.String()}, "trap"})
	}
	for _, typ := range []oakInteger{wasmU8, wasmU16, wasmU32, wasmU64} {
		n := typ.name
		fmt.Fprintf(&source, "shl_%s: (x: %s, c: %s): %s = x << c\n", n, n, n, n)
		fmt.Fprintf(&source, "shr_%s: (x: %s, c: %s): %s = x >> c\n", n, n, n, n)
		fmt.Fprintf(&source, "inv_%s: (x: %s): %s = ^x\n", n, n, n)
		fmt.Fprintf(&source, "mask_%s: (x: %s, y: %s): %s = (x & y) | (x ^ y)\n", n, n, n, n)
		fmt.Fprintf(&source, "width_%s: (x: %s): %s { n: %s = %d; x << n }\n", n, n, n, n, typ.bits)
		cases = append(cases, wasmCase{"width_" + n, []string{"1"}, "trap"})
		// Constants exercise the direct stack form, including wrap at the top bit.
		for _, shift := range []uint{0, typ.bits - 1} {
			left, right := fmt.Sprintf("shl_%s_%d", n, shift), fmt.Sprintf("shr_%s_%d", n, shift)
			fmt.Fprintf(&source, "%s: (x: %s): %s = x << %s(%d)\n", left, n, n, n, shift)
			fmt.Fprintf(&source, "%s: (x: %s): %s = x >> %s(%d)\n", right, n, n, n, shift)
			for _, x := range typ.edges() {
				args := []string{x.String()}
				cases = append(cases,
					wasmCase{left, args, typ.wrap(new(big.Int).Lsh(x, shift)).String()},
					wasmCase{right, args, new(big.Int).Rsh(x, shift).String()})
			}
		}
		for _, x := range typ.edges() {
			cases = append(cases, wasmCase{"inv_" + n, []string{x.String()}, new(big.Int).Xor(x, typ.max()).String()})
			for _, y := range typ.edges() {
				args := []string{x.String(), y.String()}
				cases = append(cases, wasmCase{"mask_" + n, args, new(big.Int).Or(new(big.Int).And(x, y), new(big.Int).Xor(x, y)).String()})
				// A count reaching the width traps; it is never reduced
				// modulo the width as Wasm's own shifts would.
				if y.Cmp(big.NewInt(int64(typ.bits))) >= 0 {
					cases = append(cases, wasmCase{"shl_" + n, args, "trap"}, wasmCase{"shr_" + n, args, "trap"})
					continue
				}
				count := uint(y.Uint64())
				cases = append(cases,
					wasmCase{"shl_" + n, args, typ.wrap(new(big.Int).Lsh(x, count)).String()},
					wasmCase{"shr_" + n, args, new(big.Int).Rsh(x, count).String()})
			}
		}
	}
	type conversion struct {
		name, kind     string
		source, target oakInteger
	}
	var conversions []conversion
	all := []oakInteger{wasmU8, wasmU16, wasmU32, wasmU64, wasmI8, wasmI16, wasmI32, wasmI64}
	for _, s := range all {
		for _, d := range all {
			switch {
			case s.signed == d.signed && d.bits < s.bits:
				conversions = append(conversions,
					conversion{fmt.Sprintf("%s_trunc_%s", d.name, s.name), "trunc", s, d},
					conversion{fmt.Sprintf("%s_saturating_%s", d.name, s.name), "saturating", s, d})
			case s.signed != d.signed && d.bits == s.bits:
				conversions = append(conversions, conversion{fmt.Sprintf("%s_bits_%s", d.name, s.name), "bits", s, d})
			}
			if (s.signed == d.signed && s.bits < d.bits) || (!s.signed && d.signed && s.bits < d.bits) {
				conversions = append(conversions, conversion{fmt.Sprintf("widen_%s_%s", s.name, d.name), "widen", s, d})
			}
		}
	}
	for _, c := range conversions {
		if c.kind == "widen" {
			fmt.Fprintf(&source, "%s: (x: %s): %s = %s(x)\n", c.name, c.source.name, c.target.name, c.target.name)
		} else {
			fmt.Fprintf(&source, "conv_%s: (x: %s): %s = %s(x)\n", c.name, c.source.name, c.target.name, c.name)
		}
		export := c.name
		if c.kind != "widen" {
			export = "conv_" + c.name
		}
		for _, x := range c.source.edges() {
			var want *big.Int
			switch c.kind {
			case "trunc", "bits":
				want = c.target.wrap(x)
			case "saturating":
				want = c.target.clamp(x)
			case "widen":
				want = x
			}
			cases = append(cases, wasmCase{export, []string{x.String()}, want.String()})
		}
	}
	module := emitWasmSource(t, "narrow.oak", source.String())
	runWasmCases(t, engine, module, cases)
}

// TestWasmDeclarationAdmission admits type, record and tag declarations and
// folds never-written constant globals (docs/spec/90-backend.md section 8a),
// while every binding the import-free profile cannot represent refuses at
// the declaration or at its first read.
func TestWasmDeclarationAdmission(t *testing.T) {
	engine := wasmtest.Require(t)
	module := emitWasmSource(t, "declarations.oak", `
json: tag = { name: string }
Point: type = struct { x: i32, y: i32 }
Shape: type = | Circle: i32 | Empty
Option[T]: type = Some: T | None
TABLE: [4]u8 = [u8(1), u8(2), u8(3), u8(4)]
ROWS: u32 = 6
COLS: u32 = 7
CELLS: u32 = ROWS * COLS
NEG: i64 = -5000000000
BIG: u64 = 18446744073709551615
SMALL: i8 = -128
WIDE: u16 = 65535
ON: Bool = true
ZERO: i32
OFF: Bool
cells: (): u32 = CELLS
neg: (): i64 = NEG
big: (): u64 = BIG
small: (): i8 = SMALL
wide: (): u16 = WIDE
on: (): Bool = ON && !OFF
zero: (): i32 = ZERO
scaled: (x: u32): u32 = x * ROWS + COLS
`)
	runWasmCases(t, engine, module, []wasmCase{
		{"cells", nil, "42"}, {"neg", nil, "-5000000000"}, {"big", nil, "18446744073709551615"},
		{"small", nil, "-128"}, {"wide", nil, "65535"}, {"on", nil, "true"}, {"zero", nil, "0"},
		{"scaled", []string{"5"}, "37"}, {"scaled", []string{"4294967295"}, "1"},
	})
	for _, tc := range []struct{ name, source, reason string }{
		{"written global", "counter: i32 = 0\nbump: (): i32 { counter = counter + 1\n counter }", "assignment to nonlocal counter"},
		{"read of written global", "counter: i32 = 0\nset: (): () { counter = 5 }\nget: (): i32 = counter", "assignment to nonlocal counter"},
		{"measured", "TILE: u32 (measured: 2, 8) = 4\ntiles: (): u32 = TILE", "measured constant TILE is supplied at load"},
		{"load-time initializer", "f: (): i32 = 41\nG: i32 = f()\nmain: (): i32 = 42", "needs load-time initialization (OAK-T0501)"},
		{"section", "ring: [8]u64 (section: \"shared\")\nmain: (): i32 = 42", "placed in section"},
		{"nested array global read", "TABLE: [2][2]u8 = [[u8(1), u8(2)], [u8(3), u8(4)]]\nfirst: (): u8 = TABLE[0][0]", "TABLE is not a flattened [2][2]u8 binding"},
	} {
		t.Run(tc.name, func(t *testing.T) { requireWasmRefusal(t, tc.name+".oak", tc.source, tc.reason) })
	}
}

// TestWasmStatementAdmission covers bare, order and unsafe blocks, deferred
// statements, zero-initialized locals, break (including the parser's lowering
// of return inside a loop) and the always-on assert, each against a reference
// computed here.
func TestWasmStatementAdmission(t *testing.T) {
	engine := wasmtest.Require(t)
	module := emitWasmSource(t, "statements.oak", `
scoped: (x: i32): i32 {
  // A line ending in a bare identifier followed by a brace would continue
  // as a record literal, so each block follows a non-identifier line.
  total: i32 = x + 1
  {
    y: i32 = 41
    total = total + y
  }
  {
    y: i32 = 100
    total = total - y
  }
  order tree {
    total = total + 1
  }
  unsafe {
    total = total * 2
  }
  total
}
deferred: (x: i32): i32 {
  log: i32 = x + 1
  {
    defer log = log * 10
    log = log + 2
  }
  log
}
zeros: (n: u32): i64 {
  count: u32
  seen: Bool
  sum: i64
  while count < n {
    seen = true
    sum = sum + i64(count)
    count = count + u32(1)
  }
  seen ? sum | i64(-1)
}
first_square: (n: u32, want: u32): u32 {
  i: u32 = u32(0)
  while i < n {
    i * i == want ? { return i }
    i = i + u32(1)
  }
  u32(99)
}
nested: (limit: i32): i32 {
  total: i32 = 0
  i: i32 = 0
  while i < 10 {
    j: i32 = 0
    while true {
      j == i ? { break }
      total = total + 1
      j = j + 1
    }
    i == limit ? {
      total = total + 100
      break
    }
    total = total + 1000
    i = i + 1
  }
  total * 16 + i
}
cleanup: (stop: i32): i32 {
  log: i32 = 0
  i: i32 = 0
  while i < 10 {
    defer log = log + 1
    i = i + 1
    i == stop ? { break }
    {
      probe: i32 = i
      probe > 7 ? { break }
    }
    log = log + 100
  }
  log * 16 + i
}
checked: (n: i32): i32 {
  assert(n > 0)
  assert(n < 1000)
  n * 2
}
checked_loop: (n: u32): u32 {
  i: u32 = u32(0)
  while i < n {
    assert(i != u32(5))
    i = i + u32(1)
  }
  i
}
`)
	var cases []wasmCase
	for _, x := range []int32{0, 1, -7, 2147483647} {
		cases = append(cases,
			wasmCase{"scoped", []string{fmt.Sprint(x)}, fmt.Sprint((x + 1 + 41 - 100 + 1) * 2)},
			wasmCase{"deferred", []string{fmt.Sprint(x)}, fmt.Sprint((x + 1 + 2) * 10)})
	}
	for _, n := range []uint32{0, 1, 2, 10, 100} {
		want := int64(-1)
		if n > 0 {
			want = int64(n) * int64(n-1) / 2
		}
		cases = append(cases, wasmCase{"zeros", []string{fmt.Sprint(n)}, fmt.Sprint(want)})
	}
	for _, tc := range [][3]uint32{{10, 49, 7}, {5, 49, 99}, {0, 0, 99}, {1, 0, 0}, {100, 81, 9}} {
		cases = append(cases, wasmCase{"first_square", []string{fmt.Sprint(tc[0]), fmt.Sprint(tc[1])}, fmt.Sprint(tc[2])})
	}
	reference := func(limit int32) (int32, int32) {
		total, i := int32(0), int32(0)
		for i < 10 {
			for j := int32(0); j != i; j++ {
				total++
			}
			if i == limit {
				total += 100
				break
			}
			total += 1000
			i++
		}
		return total, i
	}
	for _, limit := range []int32{-1, 0, 3, 7, 9, 10} {
		total, i := reference(limit)
		cases = append(cases, wasmCase{"nested", []string{fmt.Sprint(limit)}, fmt.Sprint(total*16 + i)})
	}
	cleanup := func(stop int32) int32 {
		log, i := int32(0), int32(0)
		for i < 10 {
			i++
			if i == stop {
				log++
				break
			}
			if i > 7 {
				log++
				break
			}
			log += 100
			log++
		}
		return log*16 + i
	}
	for _, stop := range []int32{-1, 1, 4, 8, 11} {
		cases = append(cases, wasmCase{"cleanup", []string{fmt.Sprint(stop)}, fmt.Sprint(cleanup(stop))})
	}
	cases = append(cases,
		wasmCase{"checked", []string{"21"}, "42"}, wasmCase{"checked", []string{"0"}, "trap"},
		wasmCase{"checked", []string{"1000"}, "trap"}, wasmCase{"checked", []string{"-3"}, "trap"},
		wasmCase{"checked_loop", []string{"5"}, "5"}, wasmCase{"checked_loop", []string{"6"}, "trap"},
		wasmCase{"checked_loop", []string{"0"}, "0"})
	runWasmCases(t, engine, module, cases)
}

// TestWasmAggregateExecution covers records and non-recursive sums flattened
// to scalar leaves: construction, field access and assignment, nested
// aggregates, flattened parameters with tag guards, multi-value results,
// generic instantiations, matches over sums and integers (value and statement
// position, including loops), all against references computed here.
func TestWasmAggregateExecution(t *testing.T) {
	engine := wasmtest.Require(t)
	module := emitWasmSource(t, "aggregates.oak", `
Point: type = struct { x: i32, y: i32 }
Pair: type = struct { first: Point, tag: u8 }
Shape: type = | Circle: i32 | Square: i32 | Empty
Color: type = Red | Green | Blue
Option[T]: type = Some: T | None
Holder: type = struct { shape: Shape, weight: u16 }
Box: type = struct { v: i32 }
Status: type = Ok: 200 | NotFound: 404
Overflow: type = | Overflow
Result[T, E]: type = Ok: T | Err: E
check_u8: (x: u32): Result[u8, Overflow] = u8_checked_u32(x)
check_i16: (x: i64): Result[i16, Overflow] = i16_checked_i64(x)
status_code: (k: u32): i32 {
  s: Status = k == u32(0) ? .Ok | .NotFound
  s ? | .Ok => 1 | .NotFound => 2
}
operator(+) add_box: (a: Box, b: Box): Box = Box { v: a.v + b.v }
shift: (p: Point, dx: i32): Point = Point { x: p.x + dx, y: p.y }
swap: (p: Point): Point = Point { y: p.x, x: p.y }
sum_point: (p: Point): i32 = p.x + p.y
boxed: (a: i32, b: i32): i32 = (Box { v: a } + Box { v: b }).v
pair_total: (x: i32, y: i32, t: u8): i32 {
  pair: Pair = Pair { first: shift(Point { x: x, y: y }, 9), tag: t }
  pair.first.x + pair.first.y + i32(pair.tag)
}
walk: (n: u32): i32 {
  p: Point
  i: u32 = u32(0)
  while i < n {
    p = shift(p, 2)
    p.y = p.y - 1
    i = i + u32(1)
  }
  p.x * 1000 + p.y
}
area: (s: Shape): i32 = s ?
  | .Circle(r) -> r * 3
  | .Square(w) -> w * w
  | .Empty -> 0
make_shape: (k: u32, v: i32): Shape = k ?
  | 0 => .Circle(v)
  | 1 => .Square(v)
  | _ => .Empty
roundtrip: (k: u32, v: i32): i32 = area(make_shape(k, v))
color_code: (k: u32): i32 {
  c: Color = k == u32(0) ? .Red | (k == u32(1) ? .Green | .Blue)
  c ? | .Red => 1 | .Green => 42 | _ => 7
}
first_even: (a: u32, b: u32): Option[u32] {
  a % u32(2) == u32(0) ? { .Some(a) } | {
    b % u32(2) == u32(0) ? { .Some(b) } | { .None }
  }
}
even_or: (a: u32, b: u32): u32 = first_even(a, b) ? | .Some(n) => n | .None => u32(99)
heavy: (h: Holder): u32 = h.shape ? | .Circle(r) => u32(h.weight) + u32_bits_i32(r) | other => u32(h.weight)
classify: (n: i32): i32 = n ?
  | 0 -> 100
  | 7 -> 300
  | 0 -> 999
  | m -> m * 2
tally: (n: u32): i32 {
  i: u32 = u32(0)
  total: i32 = 0
  while i < n {
    s: Shape = make_shape(i % u32(3), i32_bits_u32(i))
    s ? | .Circle(r) => { total = total + r } | .Square(w) => { total = total - w } | .Empty => { total = total + 1000 }
    i = i + u32(1)
  }
  total
}
`)
	var cases []wasmCase
	add := func(export, want string, args ...any) {
		strs := make([]string, len(args))
		for i, a := range args {
			strs[i] = fmt.Sprint(a)
		}
		cases = append(cases, wasmCase{export, strs, want})
	}
	wrap := func(v int64) int32 { return int32(v) }
	for _, p := range [][2]int32{{0, 0}, {11, 31}, {-5, 7}, {2147483647, -2147483648}} {
		add("shift", fmt.Sprintf("%d,%d", wrap(int64(p[0])+9), p[1]), p[0], p[1], 9)
		add("swap", fmt.Sprintf("%d,%d", p[1], p[0]), p[0], p[1])
		add("sum_point", fmt.Sprint(wrap(int64(p[0])+int64(p[1]))), p[0], p[1])
		add("boxed", fmt.Sprint(wrap(int64(p[0])+int64(p[1]))), p[0], p[1])
		for _, tag := range []uint8{0, 3, 255} {
			add("pair_total", fmt.Sprint(wrap(int64(p[0])+9+int64(p[1])+int64(tag))), p[0], p[1], tag)
		}
	}
	add("pair_total", "trap", 1, 2, 256) // narrow leaf guard
	for _, n := range []uint32{0, 1, 5, 100} {
		add("walk", fmt.Sprint(int32(2*n)*1000-int32(n)), n)
	}
	areaOf := func(tag uint32, r, w int32) string {
		switch tag {
		case 0:
			return fmt.Sprint(wrap(int64(r) * 3))
		case 1:
			return fmt.Sprint(wrap(int64(w) * int64(w)))
		case 2:
			return "0"
		}
		return "trap" // a tag naming no variant is refused at entry
	}
	for _, tag := range []uint32{0, 1, 2, 3, 4294967295} {
		for _, v := range []int32{0, 5, -4, 1 << 20} {
			add("area", areaOf(tag, v, v+1), tag, v, v+1)
		}
	}
	for k := uint32(0); k < 4; k++ {
		for _, v := range []int32{0, 6, -9} {
			tag := k
			if tag > 2 {
				tag = 2
			}
			leaves := map[uint32]string{0: fmt.Sprintf("0,%d,0", v), 1: fmt.Sprintf("1,0,%d", v), 2: "2,0,0"}[tag]
			add("make_shape", leaves, k, v)
			add("roundtrip", areaOf(tag, v, v), k, v)
		}
	}
	for k, want := range map[uint32]string{0: "1", 1: "42", 2: "7", 9: "7"} {
		add("color_code", want, k)
	}
	// Checked conversions: Result[T, Overflow] flattens to (tag, Ok, Overflow tag).
	for _, x := range []uint64{0, 200, 255, 256, 4294967295} {
		want := "1,0,0"
		if x <= 255 {
			want = fmt.Sprintf("0,%d,0", x)
		}
		add("check_u8", want, x)
	}
	for _, x := range []int64{-32769, -32768, -1, 0, 32767, 32768, -9223372036854775808, 9223372036854775807} {
		want := "1,0,0"
		if x >= -32768 && x <= 32767 {
			want = fmt.Sprintf("0,%d,0", x)
		}
		add("check_i16", want, x)
	}
	// Constructor literals are metadata, not discriminants.
	add("status_code", "1", 0)
	add("status_code", "2", 5)
	for _, ab := range [][2]uint32{{4, 7}, {3, 8}, {3, 5}, {0, 1}, {4294967295, 4294967294}} {
		var leaves string
		var even uint32
		switch {
		case ab[0]%2 == 0:
			leaves, even = fmt.Sprintf("0,%d", ab[0]), ab[0]
		case ab[1]%2 == 0:
			leaves, even = fmt.Sprintf("0,%d", ab[1]), ab[1]
		default:
			leaves, even = "1,0", 99
		}
		add("first_even", leaves, ab[0], ab[1])
		add("even_or", fmt.Sprint(even), ab[0], ab[1])
	}
	// Holder flattens to (shape tag, circle, square, weight).
	add("heavy", "17", 0, 7, 0, 10)
	add("heavy", "4294967295", 0, -1, 0, 0)
	add("heavy", "10", 1, 0, 3, 10)
	add("heavy", "65535", 2, 0, 0, 65535)
	add("heavy", "trap", 3, 0, 0, 1)
	add("heavy", "trap", 0, 0, 0, 65536)
	for n, want := range map[int32]int32{0: 100, 7: 300, -1: -2, 5: 10, -2147483648: 0} {
		add("classify", fmt.Sprint(want), n)
	}
	tally := func(n uint32) int32 {
		total := int32(0)
		for i := uint32(0); i < n; i++ {
			switch i % 3 {
			case 0:
				total += int32(i)
			case 1:
				total -= int32(i)
			default:
				total += 1000
			}
		}
		return total
	}
	for _, n := range []uint32{0, 1, 2, 3, 10, 50} {
		add("tally", fmt.Sprint(tally(n)), n)
	}
	runWasmCases(t, engine, module, cases)
	for _, tc := range []struct{ name, source, reason string }{
		{"checked conversion without Overflow shape", "Overflow: type = | Overflow | Underflow\nResult[T, E]: type = Ok: T | Err: E\nmain: (): i32 = u8_checked_u32(u32(300)) ? | .Ok(v) => i32(v) | .Err(e) => 0", "needs Result[u8, Overflow]"},
		{"record equality", "Point: type = struct { x: i32, y: i32 }\nsame: (a: Point, b: Point): Bool = a == b", "outside the scalar OptIR subset"},
		{"array field over leaf limit", "Named: type = struct { bytes: [65]u8, id: u32 }\nid: (n: Named): u32 = n.id", "fixed-size OptIR profile"},
	} {
		t.Run(tc.name, func(t *testing.T) { requireWasmRefusal(t, tc.name+".oak", tc.source, tc.reason) })
	}
}

func TestWasmFixedArrayExecution(t *testing.T) {
	const source = `Record: type = struct { data: [2]u8, counter: u32 }
read: (x: Record): u8 = x.data[1]
pair: (x: u8): [2]u8 = [2]u8{x, u8(7)}
from_call: (x: u8): u8 = pair(x)[0]
indexed: (i: i64): i32 { a: [3]i32 = [12, 16, 42]
  a[i] }
sized: (a: [3]u16): u32 = len(a)
field_length: (a: Record): u32 = len(a.data)
row_length: (i: i32): u32 { a: [2][3]u8; len(a[i]) }
checked_pair: (x: u8): [2]u8 { assert(x > u8(0)); pair(x) }
call_length: (x: u8): u32 = len(checked_pair(x))
row: (i: u8): [2]u8 { a: [2][2]u8 = [[u8(2), u8(3)], [u8(5), u8(7)]]
  a[i] }
update: (x: Record): Record {
  x.data[1] = x.data[0]
  x
}
write: (x: Record, i: i64, v: u8): Record {
  x.data[i] = v
  x
}
nested: (i: u8, j: u64): [2][2]u8 {
  a: [2][2]u8 = [[u8(2), u8(3)], [u8(5), u8(7)]]
  a[i][j] = u8(43)
  a
}
replace_row: (i: u32): [2][2]u8 {
  a: [2][2]u8 = [[u8(2), u8(3)], [u8(5), u8(7)]]
  a[i] = a[u32(1) - i]
  a
}
fill: (n: u32): [4]u32 {
  a: [4]u32
  i: u32 = 0
  while i < n { a[i] = i + u32(11); i = i + u32(1) }
  a
}
copy: (x: Record): u8 {
  changed: Record = update(x)
  x.data[1] + changed.data[1]
}
loop: (count: u32): u32 {
  values: [2]u32
  i: u32 = 0
  while i < count {
    values[0] = values[1]
    values[1] = values[0] + u32(1)
    i = i + u32(1)
  }
  values[0] + values[1]
}
main: (): i32 {
  a: [2]i32 = [40, 2]
  a[0] + a[1]
}`
	engine := wasmtest.Require(t)
	module, err := New().WithSource("array.oak", source).EmitWasm().Get()
	if err != nil {
		t.Fatal(err)
	}
	runWasmCases(t, engine, module, []wasmCase{
		{"main", []string{}, "42"},
		{"from_call", []string{"250"}, "250"},
		{"indexed", []string{"0"}, "12"},
		{"indexed", []string{"1"}, "16"},
		{"indexed", []string{"2"}, "42"},
		{"indexed", []string{"3"}, "trap"},
		{"indexed", []string{"-1"}, "trap"},
		{"indexed", []string{"4294967296"}, "trap"},
		{"write", []string{"2", "3", "17", "0", "251"}, "251,3,17"},
		{"write", []string{"2", "3", "17", "1", "251"}, "2,251,17"},
		{"write", []string{"2", "3", "17", "-1", "251"}, "trap"},
		{"write", []string{"2", "3", "17", "4294967296", "251"}, "trap"},
		{"nested", []string{"0", "1"}, "2,43,5,7"},
		{"nested", []string{"1", "0"}, "2,3,43,7"},
		{"nested", []string{"2", "0"}, "trap"},
		{"nested", []string{"1", "4294967296"}, "trap"},
		{"replace_row", []string{"0"}, "5,7,5,7"},
		{"replace_row", []string{"1"}, "2,3,2,3"},
		{"fill", []string{"0"}, "0,0,0,0"},
		{"fill", []string{"3"}, "11,12,13,0"},
		{"fill", []string{"5"}, "trap"},
		{"sized", []string{"1", "2", "3"}, "3"},
		{"field_length", []string{"2", "3", "4"}, "2"},
		{"row_length", []string{"1"}, "3"},
		{"row_length", []string{"2"}, "trap"},
		{"call_length", []string{"1"}, "2"},
		{"call_length", []string{"0"}, "trap"},
		{"row", []string{"1"}, "5,7"},
		{"row", []string{"2"}, "trap"},
		{"pair", []string{"250"}, "250,7"},
		{"read", []string{"1", "250", "6"}, "250"},
		{"read", []string{"1", "256", "6"}, "trap"},
		{"update", []string{"37", "250", "6"}, "37,37,6"},
		{"copy", []string{"37", "250", "6"}, "31"},
		{"loop", []string{"0"}, "0"},
		{"loop", []string{"4"}, "7"},
	})
}

func TestWasmImmutableScalarTables(t *testing.T) {
	const source = `BASE: u32 = u32(11)
YES: [4]Bool = [4]Bool{ true, false, true, false }
TABLE: [4]u32 = [4]u32{ BASE, u32(0xffffffff), u32(29), BASE + u32(2) }
SIGNED: [3]i16 = [3]i16{ -32768, 0, 32767 }
get: (i: u64): u32 = TABLE[i]
flag: (i: u32): Bool = YES[i]
signed_get: (i: i32): i16 = SIGNED[i]
copy_change: (): u32 {
  copy: [4]u32 = TABLE
  copy[1] = u32(4)
  copy[1]
}
main: (): i32 = i32_bits_u32(get(u64(2)) + get(u64(3)))`
	boundary := "CONTEXT: [4]u8 = [u8(1), u8(2), u8(3), u8(4)]\nfirst: (): u8 = CONTEXT[0]\n" +
		"ONE: [1]u64 = [1]u64{0xffffffffffffffff}\n" +
		"LAST: [64]u8 = [64]u8{" + strings.Repeat("0,", 63) + "251}\n" +
		"one: (i: u64): u64 = ONE[i]\nlast: (i: u64): u8 = LAST[i]\n"
	module, err := New().WithSource("table.oak", boundary+source).EmitWasm().Get()
	if err != nil {
		t.Fatal(err)
	}
	runWasmCases(t, wasmtest.Require(t), module, []wasmCase{
		{"first", []string{}, "1"}, {"one", []string{"0"}, "18446744073709551615"}, {"one", []string{"1"}, "trap"},
		{"last", []string{"62"}, "0"}, {"last", []string{"63"}, "251"}, {"last", []string{"64"}, "trap"},
		{"get", []string{"0"}, "11"}, {"get", []string{"1"}, "4294967295"},
		{"get", []string{"2"}, "29"}, {"get", []string{"3"}, "13"},
		{"get", []string{"4"}, "trap"}, {"get", []string{"4294967297"}, "trap"},
		{"get", []string{"18446744073709551615"}, "trap"},
		{"flag", []string{"0"}, "true"}, {"flag", []string{"1"}, "false"},
		{"signed_get", []string{"0"}, "-32768"}, {"signed_get", []string{"2"}, "32767"}, {"signed_get", []string{"-1"}, "trap"},
		{"copy_change", []string{}, "4"}, {"get", []string{"1"}, "4294967295"}, {"main", []string{}, "42"},
	})
	oversize := "TABLE: [65]u8 = [65]u8{" + strings.Repeat("0,", 64) + "1}\nget: (): u8 = TABLE[0]"
	requireWasmRefusal(t, "oversize.oak", oversize, "fixed-size OptIR profile")
	requireWasmRefusal(t, "written.oak", `TABLE: [2]u8 = [2]u8{1, 2}
get: (i: u32): u8 = TABLE[i]
set: (x: u8): () { TABLE[0] = x }`, "TABLE")
}

func TestWasmConstantTableLiteralIndex(t *testing.T) {
	table := "TABLE: [64]u32 = [64]u32{" + strings.Repeat("0,", 63) + "694}\n"
	folded, err := New().WithSource("take.oak", table+"take: (): u32 = TABLE[63]").EmitWasm().Get()
	if err != nil {
		t.Fatal(err)
	}
	literal, err := New().WithSource("take.oak", "take: (): u32 = u32(694)").EmitWasm().Get()
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(folded.Bytes, literal.Bytes) {
		t.Fatalf("constant-index table read emitted %x, direct literal emitted %x", folded.Bytes, literal.Bytes)
	}
}

func TestWasmRecursiveTailCalls(t *testing.T) {
	const source = `Pair: type = struct { a: u32, b: u32 }
sum_to: (n: u64, acc: u64): u64 = n == u64(0) ? acc | sum_to(n - u64(1), acc + n)
even: (n: u32): Bool = n == u32(0) ? true | odd(n - u32(1))
odd: (n: u32): Bool = n == u32(0) ? false | even(n - u32(1))
rotate: (n: u32, a: u32, b: u32): Pair = n == u32(0) ? Pair { a: a, b: b } | rotate(n - u32(1), b, a)
countdown: (n: u32): () { n > u32(0) ? { countdown(n - u32(1)) } }
trap_arg: (n: u32, step: u32): u32 = n == u32(0) ? n | trap_arg(n - u32(1), u32(1) / step)
after: (n: u32): u32 {
  r: u32 = sum32(n)
  assert(n != u32(9))
  r
}
sum32: (n: u32): u32 = n == u32(0) ? n | sum32(n - u32(1))
main: (): i32 = 0`
	module, err := New().WithSource("tail.oak", source).EmitWasm().Get()
	if err != nil {
		t.Fatal(err)
	}
	if module.Profile != wasm.TailCallProfile || module.ByteValidation == nil || module.TranslationVerified {
		t.Fatalf("unexpected tail-call admission: %+v", module.ByteValidation)
	}
	runWasmCases(t, wasmtest.Require(t), module, []wasmCase{
		{"sum_to", []string{"10000000", "0"}, "50000005000000"},
		{"even", []string{"4000000"}, "true"},
		{"odd", []string{"4000000"}, "false"},
		{"rotate", []string{"1000001", "11", "22"}, "22,11"},
		{"countdown", []string{"1000000"}, "()"},
		{"trap_arg", []string{"0", "0"}, "0"},
		{"trap_arg", []string{"3", "0"}, "trap"},
		{"after", []string{"100000"}, "0"},
		{"after", []string{"9"}, "trap"},
	})
	module.Profile = wasm.Profile
	if _, err := module.ValidateBytes(); err == nil {
		t.Fatal("v2 manifest accepted a v3 tail call")
	}
}
