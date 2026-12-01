package compiler

import (
	"bytes"
	"encoding/base64"
	"fmt"
	"strconv"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/internal/wasmtest"
	"github.com/SCKelemen/oak/wasm"
	"github.com/SCKelemen/oak/wasm/check"
)

func TestWasmDirectByteViews(t *testing.T) {
	const source = guardedScanSource + `
at: (s: []u8, i: u64): u8 = s[i]
at_i8: (s: []u8, i: i8): u8 = s[i]
at_i16: (s: []u8, i: i16): u8 = s[i]
len_of: (s: []u8): u32 = len(s)
sum: (s: []u8): u32 {
  n: u32 = 0
  i: u32 = 0
  while i < len(s) { n = n + u32(at(s,u64(i))); i = i + 1 }
  n
}
`
	module, err := New().WithSource("bytes.oak", source).EmitWasm().Get()
	if err != nil {
		t.Fatal(err)
	}
	if module.Profile != wasm.MemoryProfile || module.TranslationVerified || module.ByteValidation == nil {
		t.Fatalf("unexpected module profile %s", module.Profile)
	}
	if _, err := check.Validate(module.Bytes); err == nil {
		t.Fatal("scalar validator admitted linear memory")
	}
	engine := wasmtest.Require(t)
	const script = `
const arg = typeof Deno === "undefined" ? process.argv[1] : Deno.args[0];
const module = new WebAssembly.Module(Uint8Array.from(atob(arg), c => c.charCodeAt(0)));
if (WebAssembly.Module.imports(module).length) throw Error("unexpected import");
const {memory, sum, at, at_i8, at_i16, len_of, and_scan, or_scan} = new WebAssembly.Instance(module).exports;
new Uint8Array(memory.buffer).set([2,251,3],65533);
if (sum(65533,3)!==256 || sum(65536,0)!==0) throw Error("incorrect byte sum");
if(at_i8(65533,3,1)!==251 || at_i16(65533,3,2)!==3) throw Error("signed positive index");
const mustTrap = [()=>at_i8(0,256,-1),()=>at_i8(0,256,-128),()=>at_i16(0,65536,-1),()=>at(65533,3,3n),()=>at(65533,3,1n<<32n),()=>len_of(0xffffffff,3),()=>len_of(65536,1)];
new Uint8Array(memory.buffer).set([1, 2, 0], 32);
// With a shorter view the terminator is in memory but outside the view.
for (const n of [0, 2]) {
  if (and_scan(0, 32, n) !== 0 || or_scan(1, 32, n) !== 1) throw Error("skipped scan");
  mustTrap.push(() => and_scan(1, 32, n), () => or_scan(0, 32, n));
}
if (and_scan(1, 32, 3) !== 1 || or_scan(0, 32, 3) !== 1) throw Error("terminated scan");
for (const f of mustTrap) {
  let trapped = false;
  try {f()} catch(e) {if (!(e instanceof WebAssembly.RuntimeError)) throw e; trapped=true}
  if (!trapped) throw Error("expected bounds trap");
}
memory.grow(1);
new Uint8Array(memory.buffer)[65536]=77;
if (sum(65536,1)!==77) throw Error("wrong limit after growth");
`
	if out, err := engine.Command(t.Context(), script, base64.StdEncoding.EncodeToString(module.Bytes)).CombinedOutput(); err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
}

func runStorageModule(t *testing.T, source, script string) wasm.Module {
	t.Helper()
	return runStorageCompilation(t, New().WithSource("scanner.oak", source), script)
}

func runStorageCompilation(t *testing.T, comp Compilation, script string) wasm.Module {
	t.Helper()
	module, err := comp.EmitWasm().Get()
	if err != nil {
		t.Fatal(err)
	}
	if module.Profile != wasm.StorageProfile || module.TranslationVerified || module.ByteValidation == nil {
		t.Fatalf("unexpected storage module %s", module.Profile)
	}
	if _, err := check.ValidateProfile(module.Bytes, wasm.MemoryProfile); err == nil {
		t.Fatal("byte-view profile admitted storage module")
	}
	const setup = `
const arg = typeof Deno === "undefined" ? process.argv[1] : Deno.args[0];
const mod = new WebAssembly.Module(Uint8Array.from(atob(arg), c => c.charCodeAt(0)));
if (WebAssembly.Module.imports(mod).length) throw Error("unexpected import");
const e = new WebAssembly.Instance(mod).exports;
const base = e.__heap_base.value;
function trap(f) {
  try { f() } catch (err) { if (err instanceof WebAssembly.RuntimeError) return; throw err }
  throw Error("expected Wasm trap");
}
`
	engine := wasmtest.Require(t)
	if out, err := engine.Command(t.Context(), setup+script, base64.StdEncoding.EncodeToString(module.Bytes)).CombinedOutput(); err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
	return module
}

// Run the same full standard-library fixture as the native backend, then
// independently check the exported API on unaligned host-owned input.
func TestWasmDirectLiteralsScanner(t *testing.T) {
	runStorageModule(t, "package main\n"+literalsProgram, `
if (e.main() !== 0) throw Error("count/find/stream disagreement in Oak fixture");
for (const n of [0,1,15,16,17,0xfffffff0,0xfffffff1,0xffffffff]) {
  if(e.literals_teddy_groups_of(n)!==Math.ceil(n/16)) throw Error("group count "+n);
}
const text = "x".repeat(63) + "GET POST PUT DELETE Host: User-Agent Content-Length Content-Type " +
  "Accept: Cookie: HTTP/1.1 Connection Referer: Location: Set-Cookie X-Forwarded";
const patterns = ["GET ", "POST ", "PUT ", "DELETE ", "Host: ", "User-Agent", "Content-Length",
  "Content-Type", "Accept: ", "Cookie: ", "HTTP/1.1", "Connection", "Referer: ", "Location: ",
  "Set-Cookie", "X-Forwarded"];
const at = base + 97;
const bytes = new Uint8Array(e.memory.buffer);
bytes.set(new TextEncoder().encode(text),at);
for (let n=0;n<=text.length;n++) {
  const prefix=text.slice(0,n);
  const hits=patterns.flatMap(p=>{const i=prefix.indexOf(p);return i<0?[]:[i]}).sort((a,b)=>a-b);
  if (e.http_count(at,n)!==hits.length) throw Error("prefix count "+n);
  const i=hits[0] ?? n;
  if (e.http_find(at,n,0)!==i) throw Error("first match "+n);
}
for (let chunk of [1,15,16,17,63,64,65]) {
  const empty=e.http_carry();
  bytes.copyWithin(base,empty,empty+68);
  let total=0;
  for(let i=0;i<text.length;i+=chunk) {
    const n=Math.min(chunk,text.length-i);
    total+=e.http_feed(base,1,at+i,n);
    const suffix=text.slice(Math.max(0,i+n-13),i+n);
    if(new DataView(bytes.buffer).getUint32(base+64,true)!==suffix.length) throw Error("carry length");
    for(let j=0;j<64;j++) {
      if(bytes[base+j] !== (suffix.charCodeAt(j)||0)) throw Error("carry contents");
    }
  }
  if(total!==patterns.length) throw Error("streaming chunks of "+chunk);
}
trap(()=>e.http_count(base-1,2));
if(e.http_count(0,0)!==0 || e.main()!==0) throw Error("invalid result after a trap");
`)
}

func TestWasmDirectLiteralOverlaps(t *testing.T) {
	const source = `package main
Hits: literals = { "aaa", "aaaa", "aaab", "aba", "bab", "abc", "abcd", "abx", "aaaba" }
`
	runStorageModule(t, source, `
const pats=["aaa","aaaa","aaab","aba","bab","abc","abcd","abx","aaaba"];
const heap=new Uint8Array(e.memory.buffer), data=new TextEncoder();
for(const n of [0,1,2,3,15,16,17,18,19,31,32,33,34,47,48,49,50,63,64,65,66,67,127,128,129,130]) {
  for(const pos of [0,14,15,16,30,31,32,46,47,48,62,63,64]) {
    const txt=("z".repeat(pos)+"aaaaababcabcdaba".repeat(9)+"abc").slice(0,n);
    const at=heap.length-txt.length;
    heap.set(data.encode(txt),at);
    const hits=[];
    for(let i=0;i<txt.length;i++) for(const pat of pats) if(txt.startsWith(pat,i)) hits.push(i);
    if(e.hits_count(at,txt.length)!==hits.length) throw Error("overlap count "+[n,pos]);
    for(const start of [0,pos,pos+1,txt.length,0xffffffff]) {
      const first=hits.find(i=>i>=start) ?? txt.length;
      if(e.hits_find(at,txt.length,start)!==first) throw Error("overlap find "+[n,pos,start]);
    }
  }
}
`)
}

func TestWasmDirectLiteralCrossingCounts(t *testing.T) {
	const short = `"aaa", "aaaa", "aaab", "aab", "aba", "πa", "漢字"`
	source := "package main\nhits_literal_pairs: u32 = u32(42)\nHits: literals = { " + short + ", \"" + strings.Repeat("a", 63) + "b\" }\n"
	runStorageModule(t, source, `
const enc=new TextEncoder();
const pats=["aaa","aaaa","aaab","aab","aba","πa","漢字","a".repeat(63)+"b"].map(p=>enc.encode(p));
const text=enc.encode("a".repeat(64)+"baababa"+"a".repeat(63)+"baaiaaπa漢字");
const bytes=new Uint8Array(e.memory.buffer), at=base+96;
bytes.set(text,at);
const ends=Array(text.length+1).fill(0);
for(let i=0;i<text.length;i++) for(const p of pats) {
  if(p.every((b,k)=>text[i+k]===b)) ends[i+p.length]++;
}
function run(sizes) {
  const empty=e.hits_carry();
  bytes.copyWithin(base,empty,empty+68);
  let pos=0;
  for(const size of sizes) {
    const stop=Math.min(text.length,pos+size);
    const want=ends.slice(pos+1,stop+1).reduce((sum,n)=>sum+n,0);
    const got=e.hits_feed(base,1,at+pos,stop-pos);
    if(got!==want) throw Error("crossing count "+[pos,stop,got,want]);
    pos=stop;
  }
  if(pos!==text.length) throw Error("incomplete fixture");
}
for(let split=0;split<=text.length;split++) run([split,0,text.length]);
run(Array(text.length).fill(1));
run([0,1,63,0,1,2,0,63,text.length]);
`)
}

// Exercise the first multi-group case and the maximum supported pattern count.
func TestWasmDirectLiteralGroups(t *testing.T) {
	for _, count := range []int{17, 256} {
		t.Run(strconv.Itoa(count), func(t *testing.T) {
			runStorageModule(t, bigLiteralsProgram(count, 8192), `if(e.main()!==0) throw Error("multi-group scanner disagrees with scalar reference");`)
		})
	}
}

// Build runtime tables for arbitrary binary literals, including the last
// bucket of a group and a partial final group. Put the input at the end of
// memory so reading past a short tail traps immediately.
func TestWasmDirectLiteralBinaryTails(t *testing.T) {
	runStorageModule(t, `package main
Seed: literals = { "abc" }
`, `
const bytes=new Uint8Array(e.memory.buffer), view=new DataView(bytes.buffer);
const data=base, starts=base+2048, tables=base+4096;
for(const total of [0,1,8,16,17,33,256]) {
  const pats=[];
  let end=0;
  for(let j=0;j<total;j++) {
    // The first literal of group two extends the first literal of group one.
    // A single candidate position must contribute to both group counts.
    const p=j===16 ? [...pats[0],0] : [(j*71)&255, 255-(j&15), (j^128)&255];
    if(j%2) p.push(0);
    pats.push(p);
    view.setUint32(starts+j*4,end,true);
    bytes.set(p,data+end);
    end+=p.length;
  }
  view.setUint32(starts+total*4,end,true);
  const groups=Math.ceil(total/16), args=[data,end,starts,total+1,total,tables,groups*96];
  e.literals_teddy_build(...args);
  if(total===0) {
    const carry=base+8192, empty=e.seed_carry();
    bytes.copyWithin(carry,empty,empty+68);
    for(const n of [0,3,64,130]) {
      if(e.literals_teddy_feed(carry,1,bytes.length-n,n,...args)!==0 ||
         view.getUint32(carry+64,true)!==0) throw Error("empty literal set retained a suffix");
    }
  }
  if(total===1) {
    const carry=base+8192, empty=e.seed_carry();
    bytes.copyWithin(carry,empty,empty+68);
    for(const n of [0,1,2,3]) {
      trap(()=>e.literals_teddy_feed(carry,1,bytes.length-n,n,data,end,starts,2,1,tables,0));
    }
  }
  function check(n, at) {
    const hits=[];
    for(let i=0;i<n;i++) for(const p of pats) {
      if(i+p.length<=n && p.every((x,k)=>bytes[at+i+k]===x)) hits.push(i);
    }
    if(e.literals_teddy_count(at,n,...args)!==hits.length) throw Error("binary tail count "+[total,n]);
    for(const start of [0,1,4,5,63,n,0xffffffff]) {
      const first=hits.find(i=>i>=start) ?? n;
      if(e.literals_teddy_find_from(at,n,start,...args)!==first) throw Error("binary tail find "+[total,n,start]);
    }
  }
  for(const n of [0,1,2,3,4,15,16,17,18,19,31,32,33,34,49,50,63,64,65,66,67,128,129,130]) {
    const at=bytes.length-n;
    bytes.fill(0xcc,at);
    check(n,at);
    for(const j of new Set([0,7,15,16,total-1])) {
      if(j<0 || j>=total) continue;
      const p=pats[j];
      if(n<p.length) continue;
      bytes.fill(0xcc,at);
      bytes.set(p,at+n-p.length);
      if(n>=p.length+7) bytes.set(p,at+4);
      if(j===16 && n>=68) bytes.set(p,at+63);
      check(n,at);
      if(p.length===4) {
        bytes[at+n-1]^=255;
        check(n,at);
      }
    }
  }
  // Place a three-byte literal in each complete prefix of the final
  // window. With 17 bytes its last valid start is handled by the scalar loop.
  if(total===17) {
    for(const [start,n] of [[0,16],[0,17],[16,32],[16,33]]) {
      const at=bytes.length-n;
      for(let pos=start;pos+3<=n;pos++) {
        bytes.fill(0xcc,at);
        bytes.set(pats[0],at+pos);
        check(n,at);
        bytes[at+pos+2]^=1;
        check(n,at);
      }
      bytes.fill(0xcc,at);
      bytes.set(pats[0].slice(0,2),bytes.length-2);
      check(n,at);
    }
  }
}
`)
}

func TestWasmByteMaskAndBitCounts(t *testing.T) {
	const source = `mask: (src: []u8): u32 = simd.movemask_u8x16(simd.load_u8x16(src, u32(0)))
ones: (word: u32): u32 = simd.popcount_u32(word)
zeros: (word: u32): u32 = simd.ctz_u32(word)`
	runStorageModule(t, source, `
const mem = new Uint8Array(e.memory.buffer);
const at = mem.length - 16;
for (let i = 0; i < 32; ++i) if (e.zeros(1 << i) !== i) throw Error("ctz bit " + i);
function ones(x) {
  let n = 0;
  while (x) { x &= x - 1; ++n; }
  return n;
}
for (let m = 0; m < 65536; ++m) {
  for (let i = 0; i < 16; ++i) mem[at+i] = (m >> i & 1) * 128 + ((m + i) & 127);
  if (e.mask(at,16) !== m) throw Error("lane mask " + m);
  const word = m | ((m * 40503) << 16);
  if (e.zeros(word) !== (word ? 31-Math.clz32(word & -word) : 32)) throw Error("ctz " + word);
  if (e.ones(word) !== ones(word)) throw Error("popcount " + word);
}
`)
}

func TestWasmStorageValuesAndBounds(t *testing.T) {
	const source = `Pair: type = struct { value: u32 }
make: (x: u32): Pair = Pair { value: x }
mix: (a: Pair, b: Pair): u32 = a.value * u32(10) + b.value
change: (a: Pair): u32 { a.value = u32(99); a.value }
owned: (): u32 {
  p: Pair = make(u32(4))
  n: u32 = change(p)
  n + p.value + mix(make(u32(2)), make(u32(3)))
}
wide: (v: []u32, index: u64): u32 = v[index]
put: (s: [*]u8, i: i8): () { s[i] = u8(91) }
part: (v: []u32, start: u32, size: u32): u32 = len(subslice(v,start,size))
fill16: (s: [*]u8, off: u32, shift: u32): () = simd.store_u8x16(s,off,simd.shr_u8x16(simd.splat_u8x16(u8(240)),shift))
`
	runStorageModule(t, source, `
const a=new Uint8Array(e.memory.buffer);
const end=a.length;
new DataView(a.buffer).setUint32(base+1,0xedadbab1,true);
if(e.wide(base+1,1,0n)>>>0 !== 0xedadbab1) throw Error("unaligned read");
if(e.owned()!==126 || e.part(end-4,1,1,0)!==0) throw Error("copy or empty suffix");
e.put(base,256,127);
if(a[base+127]!==91) throw Error("signed positive store");
trap(()=>e.put(base,256,-1));
if(a[base+255]!==0) throw Error("negative index wrote into the span");
for (const f of [()=>e.wide(base,1,1n<<32n),()=>e.part(end-4,2,0,0),
    ()=>e.part(base,3,4,0),()=>e.part(base,3,2,2),()=>e.change(base-1),
    ()=>e.change(end-1),()=>e.fill16(end-16,15,0,0),()=>e.fill16(end-16,16,0xffffffff,0),
    ()=>e.fill16(end-16,16,0,8)]) trap(f);
if (a[end-1]!==0) throw Error("trapping store modified memory");
e.fill16(end-16,16,0,4);
if (!a.slice(end-16).every(x=>x===15)) throw Error("SIMD store or shift");
`)
}

// Compare fixed-size moves in the actual Wasm memory with a host snapshot,
// including unaligned addresses and the last byte of a page.
func TestWasmSmallObjectCopy(t *testing.T) {
	var source strings.Builder
	for _, n := range []int{1, 2, 3, 4, 8, 15, 16, 17} {
		fmt.Fprintf(&source, "Bytes%d: type = struct { data: [%d]u8 }\n", n, n)
		fmt.Fprintf(&source, "copy%d: (dst: [*]Bytes%d, src: []Bytes%d): () { dst[0] = src[0] }\n", n, n, n)
	}
	runStorageModule(t, source.String(), `
const mem = new Uint8Array(e.memory.buffer);
for (const n of [1, 2, 3, 4, 8, 15, 16, 17]) {
  const copy = e["copy" + n];
  const start = mem.length - 64;
  const region = mem.subarray(start);
  for (const [dst, src] of [[1, 32], [64-n, 1], [1, 64-n], [1, 2], [2, 1], [3, 3]]) {
    for (let i = 0; i < region.length; i++) region[i] = i * 7 + 11;
    const expected = region.slice();
    expected.copyWithin(dst, src, src + n);
    copy(start + dst, 1, start + src, 1);
    if (!region.every((v, i) => v === expected[i])) throw Error("copy " + [n, dst, src]);
  }
  const before = region.slice();
  trap(() => copy(mem.length - n + 1, 1, start, 1));
  trap(() => copy(start, 1, mem.length - n + 1, 1));
  if (!region.every((v, i) => v === before[i])) throw Error("partial write " + n);
}
`)
}

func TestWasmLocalByteArrayInitializer(t *testing.T) {
	source := `
take: (s: [*]u8): u8 {
  value: u8 = s[0]
  s[0] = value + u8(1)
  value
}
make: (s: [*]u8, i: u32): [52]u8 {
  a: [52]u8 = [` + strings.Repeat("u8(9), ", 32) + `take(s), 0, 1, 32, 63, 127, 128, 254, 255, 255, 254, 253, 252, 3, 2, 1, 128, s[i], take(s), 61]
  a
}
`
	runStorageModule(t, source, `
const mem=new Uint8Array(e.memory.buffer);
mem[base]=19;
for(const n of [19,21]) {
  const addr=e.make(base,1,0);
  const want=[...Array(32).fill(9),n,0,1,32,63,127,128,254,255,255,254,253,252,3,2,1,128,n+1,n+1,61];
  if(!want.every((v,i)=>mem[addr+i]===v) || mem[base]!==n+2) throw Error("byte initializer");
  mem.fill(0,addr,addr+want.length);
}
trap(()=>e.make(base,1,1));
if(mem[base]!==24) throw Error("effect order before the trapping element");
trap(()=>e.make(base,0,0));
`)
}

func TestWasmByteArrayTemplates(t *testing.T) {
	// Mix contextual literals and explicit byte constructors in two locals.
	data := make([]byte, 97)
	elements := make([]string, len(data))
	for i := range elements {
		data[i] = byte(91*i + 37)
		elements[i] = strconv.Itoa(int(data[i]))
		if i%2 == 0 {
			elements[i] = "u8(" + elements[i] + ")"
		}
	}
	const decl = "a: [97]u8 = [%s]"
	source := fmt.Sprintf(`make: (i: u32, value: u8): [97]u8 {
		`+decl+`
		a[i] = value
		a
	}
	original: (i: u32): u8 {
		`+decl+`
		v: []u8 = view(&a)
		v[i]
	}
	zeroes: (): [41]u8 = [%s]
	swap: (): u8 {
		p: [2]u8 = [17,33]
		p = [p[1], p[0]]
		p[1]
	}`, strings.Join(elements, ","), strings.Join(elements, ","), strings.Repeat("u8(0),", 40)+"0")
	module := runStorageModule(t, source, `
const mem = new Uint8Array(e.memory.buffer);
const expected = i => (91*i + 37) & 255;
for(const k of [0, 96, 48]) {
  const at = e.make(k, 255);
  for(let i = 0; i < 97; i++)
    if(mem[at+i] !== (i === k ? 255 : expected(i))) throw Error("owned result at "+i);
  mem.fill(0, at, at+97);
  for(let i = 0; i < 97; i++)
    if(e.original(i) !== expected(i)) throw Error("modified template at "+i);
  const zero = e.zeroes();
  if(!mem.subarray(zero, zero+41).every(x => x === 0)) throw Error("stale zero array");
  mem.fill(255, zero, zero+41);
}
trap(() => e.make(97, 1));
if(e.swap() !== 17) throw Error("assignment overwrote its own initializer");
`)
	if count := bytes.Count(module.Bytes, data); count != 1 {
		t.Fatalf("module contains %d copies of the byte template, want one", count)
	}
}

func TestWasmLargeLocalByteInitializer(t *testing.T) {
	// Per-word stores for this array alone exceed the structured node limit.
	const length = 32768
	var source strings.Builder
	fmt.Fprintf(&source, "at: (i: u32): u8 { a: [%d]u8 = [", length)
	for i := range length {
		if i > 0 {
			source.WriteByte(',')
		}
		source.WriteString(strconv.Itoa((i*37 + i/256) & 255))
	}
	source.WriteString("]; v: []u8 = view(&a); v[i] }")
	module := runStorageModule(t, source.String(), `
for(let i = 0; i < 32768; i += 31)
  if(e.at(i) !== ((i*37+(i>>>8)) & 255)) throw Error("byte at "+i);
if(e.at(32767) !== ((32767*37+127) & 255)) throw Error("final byte");
trap(() => e.at(32768));
`)
	if len(module.Bytes) > length+512 {
		t.Fatalf("32 KiB table module is %d bytes, want at most %d", len(module.Bytes), length+512)
	}
}

func TestWasmVectorCallPreservesEvaluation(t *testing.T) {
	const source = `
combine: (x: simd.U8x16, y: simd.U8x16, unused: simd.U8x16): simd.U8x16 =
  simd.or_u8x16(simd.shr_u8x16(x,u32(4)), y)
shift: (x: simd.U8x16, bits: u32): simd.U8x16 {
  discarded: simd.U8x16 = simd.shr_u8x16(x,bits)
  x
}
scan: (s: []u8, dst: [*]u8, off: u32, bits: u32): () {
  x: simd.U8x16 = simd.load_u8x16(s,u32(0))
  y: simd.U8x16 = simd.load_u8x16(s,u32(16))
  v: simd.U8x16 = combine(x,y,simd.load_u8x16(s,off))
  simd.store_u8x16(dst,u32(0),shift(v,bits))
}
`
	runStorageModule(t, source, `
const a=new Uint8Array(e.memory.buffer);
for(let i=0;i<32;i++) a[base+i]=(i*19+67)&255;
const original=a.slice(base,base+32);
trap(()=>e.scan(base,32,base,32,17,4));
trap(()=>e.scan(base,32,base,32,16,8));
if(!original.every((v,i)=>v===a[base+i])) throw Error("store ran after trapping argument or shift");
e.scan(base,32,base,32,16,7);
for(let i=0;i<16;i++) if(a[base+i]!==((original[i]>>>4)|original[i+16])) throw Error("wrong vector operands");
`)
}

func TestWasmStorageRefusals(t *testing.T) {
	for _, test := range []struct{ src, want string }{
		{`recur: (n: u32): u32 {
           data: [1]u32 = [n]
           v: []u32 = view(&data)
           n == u32(0) ? v[u32(0)] | recur(n - u32(1))
       }`, "recursive function"},
		{`Pair: type = struct(packed) { small: u8, wide: u32 }
          first: (s: []Pair): u32 = s[u32(0)].wide`, "no supported linear-memory layout"},
	} {
		_, err := New().WithSource("refuse.oak", test.src).EmitWasm().Get()
		if err == nil || !strings.Contains(err.Error(), test.want) {
			t.Errorf("expected %q, got %v", test.want, err)
		}
	}
}

func TestWasmBytesFindLast(t *testing.T) {
	const source = `package main
import("bytes")
pub last: (data: []u8, target: u8): u32 =
  bytes.find_last(data, target) ? | .Some(i) => i + u32(1) | .None => u32(0)
pub mask: (dst: [*]u8, src: []u8, target: u8): () =
  simd.store_u8x16(dst, u32(0), simd.eq_u8x16(simd.load_u8x16(src, u32(0)), simd.splat_u8x16(target)))
main: (): i32 = 0
`
	dir := writeModule(t, map[string]string{"oak.mod": "module example.com/reverse\n", "main.oak": source})
	runStorageCompilation(t, New().WithPackageDir(dir), `
const mem = new Uint8Array(e.memory.buffer);
const src = mem.subarray(base + 33, base + 130);
src.set(Array.from(src, (_, i) => (17 * i) % 31));
for (let off = 0; off < 16; off++) {
  for (let end = off; end <= src.length; end++) {
    const part = src.subarray(off, end);
    for (const needle of [0, 7, 30, 255]) {
      if (e.last(src.byteOffset + off, part.length, needle) !== part.lastIndexOf(needle) + 1)
        throw Error("reverse search at " + [off, end, needle]);
    }
  }
}
for (let i = 0; i < 16; i++) src[i] = i % 3 ? 0x80 : 0xff;
e.mask(base, 16, src.byteOffset, 16, 255);
for (let i = 0; i < 16; i++)
  if (mem[base+i] !== (i % 3 ? 0 : 255)) throw Error("equality mask lane " + i);
`)
}

func TestWasmBytesMatch(t *testing.T) {
	const source = `package main
import("bytes")
pub matches: (src: []u8, pattern: []u8, offset: u32): Bool = bytes.match_at(src, pattern, offset)
pub prefix: (src: []u8, pattern: []u8): Bool = bytes.has_prefix(src, pattern)
pub suffix: (src: []u8, pattern: []u8): Bool = bytes.has_suffix(src, pattern)
pub order_bytes: (a: []u8, b: []u8): i32 = bytes.compare(a, b)
main: (): i32 = 0
`
	dir := writeModule(t, map[string]string{"oak.mod": "module example.com/bytematch\n", "main.oak": source})
	runStorageCompilation(t, New().WithPackageDir(dir), `
const mem = new Uint8Array(e.memory.buffer);
for (let size = 0; size <= 65; size++) {
  // Both live views end at the edge of linear memory. A vector load past
  // the final partial block traps even when neighboring bytes look equal.
  const start = mem.length - size;
  for (let i = 0; i < size; i++) mem[start+i] = (31*i+size) & 255;
  for (let len = 0; len <= size; len++) {
    const pattern = mem.length - len;
    const equalAt = off => off+len <= size &&
      mem.subarray(pattern).every((b,i) => b === mem[start+off+i]);
    for (const off of [0, size-len, size, 0xffffffff]) {
      if (!!e.matches(start, size, pattern, len, off) !== equalAt(off)) throw Error("offset match");
    }
    if (!!e.prefix(start, size, pattern, len) !== equalAt(0)) throw Error("prefix");
    if (!e.suffix(start, size, pattern, len)) throw Error("suffix");
    if (e.order_bytes(start, size, start, len) !== (size > len ? 1 : 0)) throw Error("prefix order");
    if (len) {
      // Mismatch in an independent copy, including in the final short tail.
      mem.set(mem.subarray(pattern), base);
      const lane = size % len;
      mem[base + lane] ^= 255;
      const sign = mem[base + lane] < mem[pattern + lane] ? -1 : 1;
      if (e.order_bytes(base, len, pattern, len) !== sign ||
          e.order_bytes(pattern, len, base, len) !== -sign) throw Error("order at " + [size, len, lane]);
      if (e.suffix(start, size, base, len) || e.matches(start, size, base, len, size-len))
        throw Error("differing byte at " + [size, len, lane]);
    }
  }
}
`)
}
