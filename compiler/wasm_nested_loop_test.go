package compiler

import (
	"context"
	"encoding/base64"
	"encoding/json"
	"os"
	"testing"
	"time"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/internal/wasmtest"
	"github.com/SCKelemen/oak/optir"
	"github.com/SCKelemen/oak/target"
	"github.com/SCKelemen/oak/wasm"
)

// Previous structured modules were emitted by recipe v9 at 4ac851d0.
var wasmNestedLoopCases = []struct {
	name, source, v9Hex         string
	wantBytes, wantInstructions int
}{
	{"nested", "main: (n: u32): u32 { i: u32 = 0; total: u32 = 0; while i < n { j: u32 = 0; while j < i { total = total + u32(1); j = j + u32(1) }; i = i + u32(1) }; total }",
		"0061736d0100000001060160017f017f03020100070801046d61696e00000aaa0101a70117017f017f017f017f017f017f017f017f017f017f017f017f017f017f017f017f017f017f017f017f017f017f017f410021014100210220012002210a210902400340200920004921052005450d01410021082008200a21152114024003402014200949210d200d450d0141012110201520106a211141012112201420126a211320132011211521140c000b0b41012116200920166a211720172015210a21090c000b0b200a0b", 135, 44},
	{"branch", "main: (n: u32): u32 { i: u32 = 0; total: u32 = 0; while i < n { j: u32 = 0; while j < i { total = total + ((j & u32(1)) == u32(0) ? u32(1) | u32(2)); j = j + u32(1) }; i = i + u32(1) }; total }",
		"0061736d0100000001060160017f017f03020100070801046d61696e00000ade0101db011d017f017f017f017f017f017f017f017f017f017f017f017f017f017f017f017f017f017f017f017f017f017f017f017f017f017f017f017f017f410021014100210220012002210a210902400340200920004921052005450d01410021082008200a21152114024003402014200949210d200d450d014101211020142010712111410021122011201246211320130440410121182018211a05410221192019211a0b2015201a6a211b4101211c2014201c6a211d201d201b211521140c000b0b41012116200920166a211720172015210a21090c000b0b200a0b", 157, 56},
}

func rawWasmSourceProjection(t *testing.T, source string) wasm.Module {
	t.Helper()
	comp := New().WithSource("nested-loop.oak", source).WithTarget(target.Target{OS: target.OSCore, Arch: target.ArchWasm32})
	model, err := comp.Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	planner := newOptIRCallEffectPlanner(model.Tree.Root, model.TypeChecker, nil)
	var cfgs []optir.CFG
	for _, statement := range model.Tree.Root.Statements {
		function, ok := statement.(*ast.FunctionStatement)
		if !ok {
			t.Fatalf("unexpected statement %T", statement)
		}
		checked, err := planner.lowerRoot(function)
		if err != nil {
			t.Fatal(err)
		}
		cfgs = append(cfgs, checked.cfg)
	}
	module, err := wasm.Emit(cfgs)
	if err != nil {
		t.Fatal(err)
	}
	return module
}

func wasmNestedLoopFixtures(t *testing.T) []byte {
	t.Helper()
	type fixture struct {
		Name       string `json:"name"`
		Dispatcher string `json:"dispatcher"`
		Previous   string `json:"previous"`
		Structured string `json:"structured"`
	}
	var fixtures []fixture
	for _, test := range wasmNestedLoopCases {
		dispatcher := rawWasmSourceProjection(t, test.source)
		structured, err := New().WithSource("nested-loop.oak", test.source).EmitWasm().Get()
		if err != nil {
			t.Fatal(err)
		}
		if structured.ByteValidation == nil || dispatcher.ByteValidation == nil || structured.TranslationVerified {
			t.Fatal("nested-loop output bypassed byte-only admission")
		}
		if len(structured.Bytes) != test.wantBytes || structured.ByteValidation.Instructions != test.wantInstructions {
			t.Fatalf("%s: %d bytes/%d instructions, want %d/%d", test.name,
				len(structured.Bytes), structured.ByteValidation.Instructions, test.wantBytes, test.wantInstructions)
		}
		if len(structured.Bytes) >= len(dispatcher.Bytes) || structured.ByteValidation.Instructions >= dispatcher.ByteValidation.Instructions {
			t.Fatalf("%s structured lowering did not improve dispatcher: bytes %d/%d, instructions %d/%d",
				test.name, len(structured.Bytes), len(dispatcher.Bytes), structured.ByteValidation.Instructions, dispatcher.ByteValidation.Instructions)
		}
		t.Logf("%s bytes %d -> %d; instructions %d -> %d", test.name, len(dispatcher.Bytes), len(structured.Bytes), dispatcher.ByteValidation.Instructions, structured.ByteValidation.Instructions)
		fixtures = append(fixtures, fixture{Name: test.name, Previous: base64.StdEncoding.EncodeToString(wasmSizeBaseline(t, test.v9Hex)),
			Dispatcher: base64.StdEncoding.EncodeToString(dispatcher.Bytes), Structured: base64.StdEncoding.EncodeToString(structured.Bytes)})
	}
	data, err := json.Marshal(fixtures)
	if err != nil {
		t.Fatal(err)
	}
	return data
}

func TestWasmNestedLoopStructuredLowering(t *testing.T) {
	data := wasmNestedLoopFixtures(t)
	engine := wasmtest.Require(t)
	script := `
for(const f of JSON.parse(typeof Deno!=="undefined"?Deno.args[0]:process.argv[1])){
  const load=s=>new WebAssembly.Instance(new WebAssembly.Module(Uint8Array.from(atob(s),c=>c.charCodeAt(0))),{}).exports.main;
  const lanes=[f.dispatcher,f.previous,f.structured].map(load);
  for(const n of [...Array(100).keys(),255,1024]){
    let want=0;
    for(let i=0;i<n;i++)for(let j=0;j<i;j++)want+=f.name==="branch"?(j%2?2:1):1;
    want|=0;
    if(lanes.some(fn=>fn(n)!==want))throw Error(f.name+" nested-loop mismatch at "+n);
  }
}
`
	ctx, cancel := context.WithTimeout(t.Context(), 20*time.Second)
	defer cancel()
	if out, err := engine.Command(ctx, script, string(data)).CombinedOutput(); err != nil {
		t.Fatalf("nested structured/dispatcher execution: %v\n%s", err, out)
	}
}

func TestWasmNestedLoopTiming(t *testing.T) {
	if os.Getenv("OAK_WASM_BENCHMARKS") != "1" {
		t.Skip("opt-in engine timings; no noisy CI threshold")
	}
	engine := wasmtest.Require(t)
	script := `
const fixtures = JSON.parse(typeof Deno !== "undefined" ? Deno.args[0] : process.argv[1]);
const load = s => new WebAssembly.Instance(new WebAssembly.Module(Uint8Array.from(atob(s), c => c.charCodeAt(0))), {}).exports.main;
const sizes = Array.from({length: 8}, (_, j) => 1000 + 7*j);
for (const f of fixtures) {
  const lanes = [f.dispatcher, f.previous, f.structured].map(load);
  const samples = lanes.map(() => []);
  const expected = sizes.map(n => {
    let sum = 0;
    for (let i = 0; i < n; i++) for (let j = 0; j < i; j++) sum += f.name === "branch" && j%2 ? 2 : 1;
    return sum | 0;
  });
  function batch(lane) {
    for (let j = 0; j < sizes.length; j++) {
      if (lanes[lane](sizes[j]) !== expected[j]) throw Error(f.name + " timing mismatch");
    }
  }
  for (let k = 0; k < 6; k++) for (let lane = 0; lane < lanes.length; lane++) batch(lane);
  for (let round = 0; round < 9; round++) {
    for (let j = 0; j < lanes.length; j++) {
      const lane = (round + j) % lanes.length;
      const start = performance.now();
      batch(lane);
      samples[lane].push(performance.now() - start);
    }
  }
  console.log(JSON.stringify({fixture:f.name, engine:typeof Deno !== "undefined" ? Deno.version : process.versions,
    sizes, warmupBatches:6, dispatcher_ms:samples[0], v9_ms:samples[1], v10_ms:samples[2]}));
}
`
	ctx, cancel := context.WithTimeout(t.Context(), 30*time.Second)
	defer cancel()
	if out, err := engine.Command(ctx, script, string(wasmNestedLoopFixtures(t))).CombinedOutput(); err != nil {
		t.Fatalf("nested-loop timing: %v\n%s", err, out)
	} else {
		t.Log(string(out))
	}
}

func TestWasmNestedLoopEffectsAndLaziness(t *testing.T) {
	engine := wasmtest.Require(t)
	const source = `
divide: (d: u32): u32 = u32(12) / d
noop: (): () = {}
discard: (d: u32): () { unused: u32 = divide(d); noop() }
main: (n: u32, p: Bool, d: u32): u32 {
  i: u32 = 0
  total: u32 = 0
  while i < n {
    j: u32 = 0
    while j < i { total = total + (p ? divide(d) | u32(1)); j = j + u32(1) }
    i = i + u32(1)
  }
  total
}
carry: (n: u32, a: i64, b: i64): i64 {
  left: i64 = a; right: i64 = b; i: u32 = 0
  while i < n {
    j: u32 = 0
    while j < i {
      old: i64 = left; left = right + i64(3); right = old * i64(5); j = j + u32(1)
    }
    i = i + u32(1)
  }
  left - right
}
unit: (n: u32, p: Bool, d: u32): () {
  i: u32 = 0
  while i < n {
    j: u32 = 0
    while j < i { unused: () = p ? discard(d) | noop(); j = j + u32(1) }
    i = i + u32(1)
  }
  noop()
}
`
	module, err := New().WithSource("nested-effects.oak", source).EmitWasm().Get()
	if err != nil {
		t.Fatal(err)
	}
	script := `
const bytes=Uint8Array.from(atob(typeof Deno!=="undefined"?Deno.args[0]:process.argv[1]),c=>c.charCodeAt(0));
const e=new WebAssembly.Instance(new WebAssembly.Module(bytes),{}).exports;
const equal=(a,b)=>{if(a!==b)throw Error(a+" != "+b)};
const trap=f=>{try{f()}catch(err){if(err instanceof WebAssembly.RuntimeError)return;throw err}throw Error("lost nested trap")};
for(const n of [0,1,2,3,10]){
  const iterations=n*(n-1)/2;
  equal(e.main(n,0,0),iterations);equal(e.unit(n,0,0),undefined);
  if(iterations){equal(e.main(n,1,3),4*iterations);equal(e.unit(n,1,3),undefined);trap(()=>e.main(n,1,0));trap(()=>e.unit(n,1,0))}
  else {equal(e.main(n,1,0),0);equal(e.unit(n,1,0),undefined)}
}
for (const n of [0,1,2,3,10,31]) for (const seed of [0n,1n,-1n,(1n<<63n)-1n]) {
  let left=seed, right=~seed;
  for (let i=0;i<n;i++) for (let j=0;j<i;j++) [left,right]=[BigInt.asIntN(64,right+3n),BigInt.asIntN(64,left*5n)];
  equal(e.carry(n,seed,~seed),BigInt.asIntN(64,left-right));
}
trap(()=>e.main(0,2,3));trap(()=>e.unit(0,-1,3));
`
	ctx, cancel := context.WithTimeout(t.Context(), 20*time.Second)
	defer cancel()
	if out, err := engine.Command(ctx, script, base64.StdEncoding.EncodeToString(module.Bytes)).CombinedOutput(); err != nil {
		t.Fatalf("nested effects execution: %v\n%s", err, out)
	}
}
