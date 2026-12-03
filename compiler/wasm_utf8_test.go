package compiler

import (
	"bytes"
	"encoding/base64"
	"fmt"
	"strconv"
	"strings"
	"testing"
	"unicode/utf8"
)

func TestWasmDirectUTF8(t *testing.T) {
	const src = `package main
import("utf8")
valid_bytes: (v: []u8): Bool = utf8.valid(v)
valid_builtin: (v: []u8): Bool = is_valid_utf8(v)
locate_byte: (v: []u8): u32 = utf8.locate(v)
locate_at: (v: []u8, start: u32): u32 = utf8.first_error_at(v, start)
count_bytes: (v: []u8): u32 = utf8.count(v) ? | .Ok(n) => n | .Err(reason) => u32(4294967295)
`
	var script strings.Builder
	script.WriteString(`
const mem = new Uint8Array(e.memory.buffer);
function check(encoded, errors, scalarCount) {
  const firstError = errors[0];
  const data = Uint8Array.from(atob(encoded), c => c.charCodeAt(0));
  // Move every sequence through the 16-byte and 64-byte block boundaries.
  // A nonempty suffix also exercises resumption after a bad block.
  for (let prefix = 0; prefix < 80; prefix++) for (const suffix of [0, 1, 64]) {
    const length = prefix + data.length + suffix;
    const at = mem.length - length;
    mem.fill(0x41, at);
    mem.set(data, at + prefix);
    const valid = firstError === data.length;
    for (let i = 0; i < errors.length; i++) {
      const expected = errors[i] === data.length ? length : prefix + errors[i];
      const actual = e.locate_at(at, length, prefix + i);
      if (actual !== expected) throw Error("UTF-8 offset " + [encoded, prefix, suffix, i, actual, expected]);
    }
    for (const start of [length, length + 1, 0xffffffff]) {
      if (e.locate_at(at, length, start) !== length) throw Error("past-end start " + start);
    }
    const wantCount = valid ? prefix + scalarCount + suffix : 0xffffffff;
    const want = valid ? length : prefix + firstError;
    if (e.valid_bytes(at, length) !== Number(valid) || e.valid_builtin(at, length) !== Number(valid) ||
        e.locate_byte(at, length) !== want || e.locate_at(at, length, 0) !== want || (e.count_bytes(at, length) >>> 0) !== wantCount) {
      throw Error("UTF-8 disagreement " + [encoded, prefix, suffix, want, wantCount]);
    }
  }
}
`)
	for _, data := range utf8PackageCases {
		errors := make([]string, len(data)+1)
		for start := range errors {
			errors[start] = strconv.Itoa(utf8OracleFirstError(data, start))
		}
		fmt.Fprintf(&script, "check(%q,[%s],%d);\n", base64.StdEncoding.EncodeToString(data), strings.Join(errors, ","), utf8.RuneCount(data))
	}
	// Put the last byte at the physical end of memory. Exercise every lead
	// entry with an exact four-byte window and each truncated prefix.
	var offsets []byte
	for lead := range 256 {
		window := [4]byte{byte(lead), 0x90, 0x80, 0x80}
		for length := 1; length <= len(window); length++ {
			offsets = append(offsets, byte(utf8OracleFirstError(window[:length], 0)))
		}
	}
	fmt.Fprintf(&script, `
const offsets = Uint8Array.from(atob(%q), c => c.charCodeAt(0));
for (let lead = 0; lead < 256; lead++) {
  const window = Uint8Array.of(lead, 0x90, 0x80, 0x80);
  for (let n = 1; n <= window.length; n++) {
    const at = mem.length - n;
    mem.set(window.subarray(0, n), at);
    const got = e.locate_at(at, n, 0), want = offsets[4 * lead + n - 1];
    if (got !== want) throw Error("UTF-8 end-of-memory window " + [lead, n, got, want]);
  }
}
`, base64.StdEncoding.EncodeToString(offsets))
	// Each multibyte lead selects one Table 3-7 row. Check its entire
	// second-byte alphabet with only the required bytes left in memory.
	script.WriteString(`
const decoder = new TextDecoder("utf-8", {fatal: true});
for (let lead = 0xc2; lead <= 0xf4; lead++) {
  const width = lead < 0xe0 ? 2 : lead < 0xf0 ? 3 : 4;
  const at = mem.length - width, window = mem.subarray(at);
  window.fill(0x80);
  window[0] = lead;
  for (let second = 0; second <= 255; second++) {
    window[1] = second;
    let valid = true;
    try { decoder.decode(window); } catch (err) {
      if (!(err instanceof TypeError)) throw err;
      valid = false;
    }
    const count = e.count_bytes(at, width), stop = e.locate_at(at, width, 0);
    if (count !== (valid ? 1 : -1) || stop !== (valid ? width : 0)) {
      throw Error("UTF-8 second byte " + [lead, second, count, stop, valid]);
    }
  }
}
`)
	root := writeModule(t, map[string]string{"oak.mod": helloManifest, "main.oak": src})
	runStorageCompilation(t, New().WithPackageDir(root), script.String())
}

func TestWasmUTF8BuiltinStandardLibraryBinding(t *testing.T) {
	const body = `valid: (v: []u8): Bool = is_valid_utf8(v)`
	root := writeModule(t, map[string]string{"oak.mod": helloManifest, "main.oak": "package main\n" + body})
	runStorageCompilation(t, New().WithPackageDir(root), `
const bytes = new Uint8Array(e.memory.buffer);
bytes.set([0xc2,0x80,0xff],base);
if (e.valid(base,2)!==1 || e.valid(base,3)!==0) throw Error("implicit validator");
`)
	// A bare source has no stdlib binding, and cannot make one: the
	// validator's internal name is a spelling no source may write
	// (docs/spec/83-modules.md section 7), in a file that compiles alone as
	// in a package.
	_, err := New().WithSource("bare.oak", body).EmitWasm().Get()
	if err == nil || !strings.Contains(err.Error(), "requires the standard library utf8 package") {
		t.Fatalf("unbound validation builtin: %v", err)
	}
	_, err = New().WithSource("bare.oak", "utf8__valid: (v: []u8): Bool = true\n"+body).EmitWasm().Get()
	if err == nil || !strings.Contains(err.Error(), CodeReservedIdentifier) {
		t.Fatalf("a source that spells the validator's internal name: %v, want %s", err, CodeReservedIdentifier)
	}
}

func TestWasmPreviousBytes(t *testing.T) {
	var src, script strings.Builder
	src.WriteString(`previous: (s: []u8, dst: [*]u8, n: u32): () =
  simd.store_u8x16(dst, u32(0), simd.prev_u8x16(simd.load_u8x16(s,u32(0)), simd.load_u8x16(s,u32(16)), n))
`)
	// Check both emitted paths against all lanes of the concatenated input.
	script.WriteString(`
const mem = new Uint8Array(e.memory.buffer);
const end = mem.length, input = end - 32, dst = base + 7;
for (let i=0; i<32; i++) mem[input+i] = (i*31+127)&255;
function check(fn, n) {
  mem.fill(0, dst, dst+16);
  fn(input,32,dst,16,n);
  for (let i=0; i<16; i++) if (mem[dst+i] !== mem[input+16-n+i]) throw Error("prev lane "+[n,i]);
}
`)
	for n := 0; n <= 16; n++ {
		fmt.Fprintf(&src, `prev%d: (s: []u8, dst: [*]u8): () =
  simd.store_u8x16(dst, u32(0), simd.prev_u8x16(simd.load_u8x16(s,u32(0)), simd.load_u8x16(s,u32(16)), u32(%d)))
`, n, n)
		fmt.Fprintf(&script, "check(e.prev%d,%d); check(e.previous,%d);\n", n, n, n)
	}
	script.WriteString(`
mem.fill(0xA5, dst, dst+16);
for (const n of [17,255,256,0xffffffff]) trap(()=>e.previous(input,32,dst,16,n));
trap(()=>e.prev16(input,31,dst,16));
trap(()=>e.prev0(input,31,dst,16));
if (!mem.slice(dst,dst+16).every(x=>x===0xA5)) throw Error("trapping operation wrote to the output");
`)
	module := runStorageModule(t, src.String(), script.String())
	// The three hot windows in utf8.check_block should each be one shuffle.
	for n := byte(1); n <= 3; n++ {
		shuffle := []byte{0xfd, 13}
		for lane := range byte(16) {
			shuffle = append(shuffle, 16-n+lane)
		}
		if !bytes.Contains(module.Bytes, shuffle) {
			t.Fatalf("missing immediate shuffle for prev(%d)", n)
		}
	}
}
