package compiler

import (
	"bytes"
	"reflect"
	"strings"
	"testing"
)

func TestWasmSelectedStringExports(t *testing.T) {
	const src = `package main
import("strings")
valid_text: (src: []u8): Bool = strings.utf8_validate(src)
count_text: (src: []u8): u32 = strings.utf8_count(src) ? | .Ok(n) => n | .Err(reason) => u32(4294967295)
utf32_units: (src: []u8): u32 = strings.utf8_to_utf32_size(src) ? | .Ok(n) => n | .Err(reason) => u32(4294967295)
utf16_units: (src: []u8): u32 = strings.utf8_to_utf16_size(src) ? | .Ok(n) => n | .Err(reason) => u32(4294967295)
utf16_bytes: (src: []u8): u32 = strings.utf8_to_utf16_bytes_size(src) ? | .Ok(n) => n | .Err(reason) => u32(4294967295)
valid_builtin: (src: []u8): Bool = is_valid_utf8(src)
`
	root := writeModule(t, map[string]string{"oak.mod": helloManifest, "main.oak": src})
	comp := New().WithPackageDir(root)
	module := runStorageCompilation(t, comp.WithWasmExports("valid_text", "count_text", "valid_builtin", "utf32_units", "utf16_bytes", "utf16_units"), `
const keys = Object.keys(e).sort().join(",");
if (keys !== "__heap_base,count_text,memory,utf16_bytes,utf16_units,utf32_units,valid_builtin,valid_text") throw Error(keys);
const bytes = new Uint8Array(e.memory.buffer);
bytes.fill(65, base+1, base+34);
bytes.set([0xe2,0x82,0xac], base+17);
if (!e.valid_text(base+1,33) || !e.valid_builtin(base+1,33) || e.count_text(base+1,33)!==31 || e.utf32_units(base+1,33)!==31) throw Error("valid");
bytes[base+19]=0xff;
if (e.valid_text(base+1,33) || e.valid_builtin(base+1,33) || e.count_text(base+1,33)!==-1 || e.utf32_units(base+1,33)!==-1) throw Error("invalid");
if (!e.valid_text(0,0) || e.count_text(0,0)!==0 || e.utf32_units(0,0)!==0) throw Error("empty");
// Place each view at the end of linear memory. Include both sides of the
// three-extra-byte shortcut and a supplementary scalar ending at the last byte.
for (const [data, units] of [
  [[],0], [[65,0,66],3], [[0xc2,0xa2],1], [[0xe2,0x82,0xac],1],
  [[0xf0,0x90,0x80,0x80],2], [[0x61,0xf4,0x8f,0xbf,0xbf],3],
  [[0xf0,0x9f,0x98,0x80,0x61,0xe2,0x82,0xac],4],
  [[0xc2,0xa2,0xc2,0xa2,0xc2,0xa2],3], [[0xf4,0x90,0x80,0x80],-1],
  [[65,0xf0,0x90,0x80],-1]
]) {
  const at = bytes.length - data.length;
  bytes.set(data,at);
  if (e.utf16_units(at,data.length)!==units || e.utf16_bytes(at,data.length)!==(units<0?-1:2*units)) throw Error("UTF-16 size "+data);
}
trap(()=>e.count_text(base-1,1));
`)
	reordered, err := comp.WithWasmExports("utf16_units", "utf32_units", "count_text", "valid_builtin", "utf16_bytes", "valid_text").EmitWasm().Get()
	if err != nil || !bytes.Equal(module.Bytes, reordered.Bytes) || !reflect.DeepEqual(module.Exports, reordered.Exports) {
		t.Fatal("export ordering changed module", err)
	}
}

func TestWasmSelectedExportsRefusals(t *testing.T) {
	const src = `keep: (): u32 = u32(7)
float_value: (x: f64): f64 = x
uses_float: (): Bool = float_value(1.0) == 1.0
`
	comp := New().WithSource("roots.oak", src)
	for _, names := range [][]string{{"missing"}, {"keep", "keep"}, {"uses_float"}, {""}} {
		got, err := comp.WithWasmExports(names...).EmitWasmWithReport().Get()
		if err == nil || len(got.Module.Bytes) != 0 || len(got.Pipeline.Steps) != 0 {
			t.Errorf("%q unexpectedly admitted: %v", names, err)
		}
	}
	names := []string{"keep"}
	selected := comp.WithWasmExports(names...)
	names[0] = "uses_float"
	if _, err := selected.EmitWasm().Get(); err != nil {
		t.Fatalf("selecting keep: %v", err)
	}
	if _, err := comp.EmitWasm().Get(); err == nil {
		t.Error("whole-module emission admitted f64")
	}
	bad := New().WithSource("invalid.oak", src+"broken: (): u32 = missing_name\n")
	if _, err := bad.WithWasmExports("keep").EmitWasm().Get(); err == nil || !strings.Contains(err.Error(), "missing_name") {
		t.Errorf("expected frontend diagnostic in unselected function, got %v", err)
	}
}
