package testrunner

import (
	"encoding/binary"
	"math"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/codegen/metal"
	"github.com/SCKelemen/oak/codegen/metal/gpu"
)

// Launch targets (docs/spec/110-testing.md, "Launch targets"): test_launch
// runs the kernel on the host and records the launch; the runner replays
// it on the device and compares, or says why it skipped.
func TestLaunchTargets(t *testing.T) {
	files := map[string]string{
		"kernels.oak": `package main
clamp_relu: (x: f32): f32 = x < 0.0 ? 0.0 | x
relu: (gid: u32, x: []f32, y: [*]f32): () (kernel) = {
  gid < len(y) ? { y[gid] = clamp_relu(x[gid]) }
}
axpy: (gid: u32, a: f32, x: []f32, y: [*]f32, tile: u32): () (kernel) = {
  base: u32 = gid * tile
  k: u32 = 0
  while k < tile {
    i: u32 = base + k
    i < len(y) ? { y[i] = a * x[i] + y[i] }
    k = k + 1
  }
}
main: (): i32 = 0
`,
		"a_test.oak": `package main
import(testing)
LaunchRelu: (): () {
  x: [4]f32 = [-1.0, 2.0, -3.0, 4.0]
  y: [4]f32 = [0.0, 0.0, 0.0, 0.0]
  test_launch(relu, 4, view(&x), span(&y))
  test_check(y[0] == 0.0 && y[1] == 2.0 && y[2] == 0.0 && y[3] == 4.0, u32(1))
  a: f32 = 2.0
  test_launch(axpy, 2, a, view(&x), span(&y), u32(2))
  test_check(y[1] == 6.0 && y[3] == 12.0, u32(2))
}
TestPlain: (): () { test_check(true, u32(3)) }
`,
		"oak.mod": "module example.com/launch\noak 0.1.0\n",
	}
	dir := fixture(t, files)
	code, results, stderr := runCLI(t, "--run", "LaunchRelu", dir)
	if code != 0 || len(results) != 1 || results[0].Status != "pass" || results[0].Kind != "launch" || results[0].Launches != 2 {
		t.Fatalf("launch target: %d %+v %s", code, results, stderr)
	}
	if reason := gpu.Available(); reason == "" {
		if strings.HasPrefix(results[0].Device, "skipped") || results[0].Device == "" {
			t.Fatalf("with a device the launches replay on it: %+v", results[0])
		}
	} else if !strings.HasPrefix(results[0].Device, "skipped: ") {
		t.Fatalf("without a device the result says why: %+v", results[0])
	}
	// --device=false records and counts but does not replay.
	code, results, stderr = runCLI(t, "--device=false", "--run", "LaunchRelu", dir)
	if code != 0 || len(results) != 1 || results[0].Launches != 2 || results[0].Device != "skipped: --device=false" {
		t.Fatalf("launch target without device: %d %+v %s", code, results, stderr)
	}
	// A plain test in the same package records no launches.
	code, results, _ = runCLI(t, "--run", "TestPlain", dir)
	if code != 0 || len(results) != 1 || results[0].Launches != 0 || results[0].Device != "" {
		t.Fatalf("plain test: %d %+v", code, results)
	}
}

// A kernel's scalar parameter is recorded as a scalar beside a struct the
// program declares under the scalar's name: where a type is written the
// name is the builtin type (docs/spec/20-types.md section 11.0c; requests
// note, D70). The launch's record asked for a record of the name first
// and wrote the struct's fields of a `u32`, so `oak vet` accepted the
// package and the test host's C stopped in the C compiler ("member
// reference base type 'u32' is not a structure or union").
func TestLaunchRecordsAScalarBesideAStructOfItsName(t *testing.T) {
	files := map[string]string{
		"kernels.oak": `package main
u32: type = struct { a: u64 }
scale: (gid: u32, k: u32, x: []u32, y: [*]u32): () (kernel) = {
  gid < len(y) ? { y[gid] = x[gid] * k }
}
main: (): i32 = 0
`,
		"a_test.oak": `package main
import(testing)
LaunchScale: (): () {
  x: [2]u32 = [10, 20]
  y: [2]u32 = [0, 0]
  test_launch(scale, 2, 3, view(&x), span(&y))
  test_check(y[0] == 30 && y[1] == 60, 1)
}
`,
		"oak.mod": "module example.com/launchscalar\noak 0.1.0\n",
	}
	dir := fixture(t, files)
	code, results, stderr := runCLI(t, "--device=false", "--run", "LaunchScale", dir)
	if code != 0 || len(results) != 1 || results[0].Status != "pass" || results[0].Kind != "launch" || results[0].Launches != 1 {
		t.Fatalf("launch of a kernel with a scalar parameter beside a struct of its name: %d %+v %s", code, results, stderr)
	}
}

// The divergence text names the launch, the span, and the first differing
// element in the element's type.
func TestLaunchDivergenceText(t *testing.T) {
	host := make([]byte, 8)
	device := make([]byte, 8)
	binary.LittleEndian.PutUint32(host[0:], math.Float32bits(1))
	binary.LittleEndian.PutUint32(host[4:], math.Float32bits(2.5))
	binary.LittleEndian.PutUint32(device[0:], math.Float32bits(1))
	binary.LittleEndian.PutUint32(device[4:], math.Float32bits(2.75))
	text := describeDivergence(3, "axpy", launchArg{Name: "y", Kind: "span", Element: "f32", Out: host}, device)
	if text != "launch 3 of axpy: span y element 1: device 2.75, host 2.5" {
		t.Fatalf("divergence text: %q", text)
	}
	// A Bool has the host's size, and the text spells the whole of it: a
	// device that left another byte of the element than the lowest
	// differs in the text as it does in the bytes.
	size, known := gpu.ElementSize("Bool")
	if !known {
		t.Fatal("a Bool has no size at the boundary")
	}
	host, device = make([]byte, 2*size), make([]byte, 2*size)
	host[0], device[0], host[size] = 1, 1, 1
	want := "launch 1 of flip: span z element 1: device 0, host 1"
	if size > 1 {
		device[size+1] = 1
		want = "launch 1 of flip: span z element 1: device 256, host 1"
	}
	if text := describeDivergence(1, "flip", launchArg{Name: "z", Kind: "span", Element: "Bool", Out: host}, device); text != want {
		t.Fatalf("divergence text of a Bool: %q, want %q", text, want)
	}
	// The harness records an element as the program wrote it, and the
	// text counts and spells it as the type the descriptor has: a span of
	// rune in elements of four bytes, not in bytes.
	host, device = make([]byte, 8), make([]byte, 8)
	binary.LittleEndian.PutUint32(host[4:], 0x1F600)
	binary.LittleEndian.PutUint32(device[4:], 0x1F601)
	copyRunes := metal.Kernel{Name: "copy_runes", Params: []metal.Param{{Name: "gid", Kind: "grid"}, {Name: "y", Kind: "span", Element: "u32", Buffers: []int{0, 1}}}}
	recorded := launchArg{Name: "y", Kind: "span", Element: "rune", Out: host}
	if text := describeDivergence(2, "copy_runes", describedAs(copyRunes, recorded), device); text != "launch 2 of copy_runes: span y element 1: device 128513, host 128512" {
		t.Fatalf("divergence text of a rune: %q", text)
	}
}

// A Launch target takes every type of a kernel across the boundary
// (docs/spec/56-kernels.md section 5): the harness records the host's
// memory, and the device reads each element at the size the host gives
// it. Until 2026-12-04 a kernel with a Bool scalar or a Bool field could
// not be launched ("scalar s takes 1 bytes, got 4": the harness recorded
// the host's four bytes and the device's runner sized a Bool at one), and
// a view or a span of Bool diverged, the device reading one byte an
// element (docs/notes/library-language-requests-2026-11.md, D68).
func TestLaunchTargetsTakeABool(t *testing.T) {
	files := map[string]string{
		"kernels.oak": `package main
Flags: type = struct {
  on: Bool
  scale: u32
}
pick: (gid: u32, s: Bool, x: []u32, y: [*]u32): () (kernel) = {
  gid < len(y) ? { y[gid] = s ? x[gid] | 0 }
}
mask: (gid: u32, m: []Bool, x: []u32, y: [*]u32): () (kernel) = {
  gid < len(y) ? { y[gid] = m[gid] ? x[gid] | len(m) }
}
above: (gid: u32, x: []u32, z: [*]Bool): () (kernel) = {
  gid < len(z) ? { z[gid] = x[gid] > 10 }
}
flip: (gid: u32, z: [*]Bool): () (kernel) = {
  gid < len(z) ? { z[gid] = !z[gid] }
}
scaled: (gid: u32, f: Flags, x: []u32, y: [*]u32): () (kernel) = {
  gid < len(y) ? { y[gid] = f.on ? x[gid] * f.scale | 0 }
}
copy_runes: (gid: u32, x: []rune, y: [*]rune): () (kernel) = {
  gid < len(y) ? { y[gid] = x[gid] }
}
copy_bytes: (gid: u32, x: []byte, y: [*]byte): () (kernel) = {
  gid < len(y) ? { y[gid] = x[gid] }
}
assert: (gid: u32, x: []u32, y: [*]u32): () (kernel) = {
  gid < len(y) ? { y[gid] = x[gid] + 1 }
}
main: (): i32 = 0
`,
		"a_test.oak": `package main
import(testing)
LaunchBool: (): () {
  x: [4]u32 = [5, 20, 7, 40]
  y: [4]u32 = [0, 0, 0, 0]
  on: Bool = true
  test_launch(pick, 4, on, view(&x), span(&y))
  test_check(y[0] == 5 && y[1] == 20 && y[2] == 7 && y[3] == 40, u32(1))
  off: Bool = false
  test_launch(pick, 4, off, view(&x), span(&y))
  test_check(y[0] == 0 && y[1] == 0 && y[2] == 0 && y[3] == 0, u32(2))
  m: [4]Bool = [true, true, false, true]
  test_launch(mask, 4, view(&m), view(&x), span(&y))
  test_check(y[0] == 5 && y[1] == 20 && y[2] == 4 && y[3] == 40, u32(3))
  z: [4]Bool = [false, false, false, false]
  test_launch(above, 4, view(&x), span(&z))
  test_check(!z[0] && z[1] && !z[2] && z[3], u32(4))
  test_launch(flip, 4, span(&z))
  test_check(z[0] && !z[1] && z[2] && !z[3], u32(5))
  f: Flags = Flags { on: true, scale: 3 }
  test_launch(scaled, 4, f, view(&x), span(&y))
  test_check(y[0] == 15 && y[1] == 60 && y[2] == 21 && y[3] == 120, u32(6))
}
LaunchAliases: (): () {
  r: [3]rune = [97, 128512, 98]
  s: [3]rune = [0, 0, 0]
  test_launch(copy_runes, 3, view(&r), span(&s))
  test_check(s[0] == 97 && s[1] == 128512 && s[2] == 98, u32(7))
  b: [3]byte = [1, 200, 3]
  c: [3]byte = [0, 0, 0]
  test_launch(copy_bytes, 3, view(&b), span(&c))
  test_check(c[0] == 1 && c[1] == 200 && c[2] == 3, u32(8))
}
LaunchUnderABuiltinsName: (): () {
  x: [2]u32 = [5, 9]
  y: [2]u32 = [0, 0]
  test_launch(assert, 2, view(&x), span(&y))
  test_check(y[0] == 6 && y[1] == 10, u32(9))
}
`,
		"oak.mod": "module example.com/launchbool\noak 0.1.0\n",
	}
	dir := fixture(t, files)
	for target, launches := range map[string]int{"LaunchBool": 6, "LaunchAliases": 2, "LaunchUnderABuiltinsName": 1} {
		code, results, stderr := runCLI(t, "--run", target, dir)
		if code != 0 || len(results) != 1 || results[0].Status != "pass" || results[0].Kind != "launch" || results[0].Launches != launches {
			t.Errorf("%s: exit %d, %+v\n%s", target, code, results, stderr)
			continue
		}
		if reason := gpu.Available(); reason == "" {
			if strings.HasPrefix(results[0].Device, "skipped") || results[0].Device == "" {
				t.Errorf("%s: with a device the launches replay on it: %+v", target, results[0])
			}
		} else if !strings.HasPrefix(results[0].Device, "skipped: ") {
			t.Errorf("%s: without a device the result says why: %+v", target, results[0])
		}
	}
}

// A Launch target with an empty span passes: the span has no elements on
// the host and none on the device. Until 2026-12-04 the device's runner
// handed back the bytes it binds for a buffer of none, and the target
// failed: "span z has 16 bytes on the device, 0 on the host".
func TestLaunchTargetWithAnEmptySpan(t *testing.T) {
	files := map[string]string{
		"kernels.oak": `package main
fill: (gid: u32, z: [*]u32, y: [*]u32): () (kernel) = {
  gid < len(z) ? { z[gid] = 7 }
  gid < len(y) ? { y[gid] = len(z) + 1000 }
}
main: (): i32 = 0
`,
		"a_test.oak": `package main
import(testing)
LaunchFill: (): () {
  z: [0]u32 = []
  y: [1]u32 = [0]
  test_launch(fill, 1, span(&z), span(&y))
  test_check(y[0] == 1000, u32(1))
}
`,
		"oak.mod": "module example.com/launchempty\noak 0.1.0\n",
	}
	dir := fixture(t, files)
	code, results, stderr := runCLI(t, "--run", "LaunchFill", dir)
	if code != 0 || len(results) != 1 || results[0].Status != "pass" || results[0].Kind != "launch" || results[0].Launches != 1 {
		t.Fatalf("a launch with an empty span: exit %d, %+v\n%s", code, results, stderr)
	}
	// The target passes on the host alone where there is no device, and
	// then it holds nothing of the span that comes back: with a device
	// the launch is replayed on it.
	if reason := gpu.Available(); reason == "" {
		if strings.HasPrefix(results[0].Device, "skipped") || results[0].Device == "" {
			t.Fatalf("with a device the launch replays on it: %+v", results[0])
		}
	} else if !strings.HasPrefix(results[0].Device, "skipped: ") {
		t.Fatalf("without a device the result says why: %+v", results[0])
	}
}
