package compiler

import (
	"strings"
	"testing"
)

func TestWasmRecordPayloadValues(t *testing.T) {
	runStorageModule(t, `package main
Pair: type = struct { base: u32, length: u32, address: u32, small: u8, wide: u64 }
R: type = | Ok: Pair | Err: u32
touch: (dst: [*]u8): u32 = len(dst)
pack: (p: Pair): R = .Ok(p)
make: (n: u32): R = .Ok(Pair{ wide: u64(n), small: u8(7), address: n + u32(2), base: n, length: n + u32(1) })
unpack: (r: R): Pair = r ? | .Ok(p) => p | .Err(n) => Pair{base: n, length: n, address: n, small: u8(0), wide: u64(0)}
first: (n: u32): u32 {
  p: Pair = Pair{base: n, length: n, address: n, small: u8(1), wide: u64(n)}
  saved: R = .Ok(p)
  p.base = u32(777)
  later: R = pack(p)
  a: u32 = saved ? | .Ok(p) => p.base | .Err(n) => n
  b: u32 = later ? | .Ok(p) => p.base | .Err(n) => n
  a + b + p.base
}
`, `
const bytes = new Uint8Array(e.memory.buffer), data = new DataView(bytes.buffer);
function eq(got, expected) {
  if (got.length !== expected.length || got.some((v, i) => v !== expected[i])) throw Error("payload: " + got);
}
data.setUint32(base, 4, true);
data.setUint32(base + 4, 9, true);
data.setUint32(base + 8, 2, true);
bytes[base + 12] = 201;
bytes.fill(0xff, base + 13, base + 16);
data.setBigUint64(base + 16, 0x123456789abcdn, true);
const saved = e.pack(base);
eq(saved, [0, 4, 9, 2, 201, 0x123456789abcdn, 0]);
bytes.fill(0, base, base + 24);
eq(e.make(77), [0, 77, 78, 79, 7, 77n, 0]);
function read(p) {
  return [data.getUint32(p, true), data.getUint32(p+4, true), data.getUint32(p+8, true),
          bytes[p+12], ...bytes.slice(p+13, p+16), data.getBigUint64(p+16, true)];
}
eq(read(e.unpack(...saved)), [4, 9, 2, 201, 0, 0, 0, 0x123456789abcdn]);
eq(read(e.unpack(1, 0, 0, 0, 0, 0n, 19)), [19, 19, 19, 0, 0, 0, 0, 0n]);
if (e.first(42) !== 42 + 777 + 777) throw Error("snapshot or shadowed binding");
trap(() => e.unpack(2, 0, 0, 0, 0, 0n, 0));
trap(() => e.unpack(0, 0, 0, 0, 256, 0n, 0));
trap(() => e.pack(base - 1));
trap(() => e.pack(bytes.length - 23));
`)
}

func TestWasmRecordPayloadRefusals(t *testing.T) {
	for _, tc := range []struct{ field, want string }{
		{"[2]u8", "non-integer field"},
		{"Nested", "non-integer field"},
	} {
		src := `package main
Nested: type = struct { x: u32 }
Pair: type = struct { field: ` + tc.field + ` }
R: type = | Some: Pair | None
touch: (dst: [*]u8): u32 = len(dst)
pack: (p: Pair): R = .Some(p)
`
		_, err := New().WithSource("payload.oak", src).EmitWasm().Get()
		if err == nil || !strings.Contains(err.Error(), tc.want) {
			t.Errorf("field %s: got %v, want %q", tc.field, err, tc.want)
		}
	}
}
