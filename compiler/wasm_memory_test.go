package compiler

import (
	"encoding/base64"
	"testing"

	"github.com/SCKelemen/oak/internal/wasmtest"
	"github.com/SCKelemen/oak/wasm"
	"github.com/SCKelemen/oak/wasm/check"
)

func TestDirectWasmByteViews(t *testing.T) {
	const source = `
at: (s: []u8, i: u64): u8 = s[i]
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
const {memory, sum, at, len_of} = new WebAssembly.Instance(module).exports;
new Uint8Array(memory.buffer).set([2,251,3],65533);
if (sum(65533,3)!==256 || sum(65536,0)!==0) throw Error("incorrect byte sum");
for (const f of [()=>at(65533,3,3n),()=>at(65533,3,1n<<32n),()=>len_of(0xffffffff,3),()=>len_of(65536,1)]) {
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
