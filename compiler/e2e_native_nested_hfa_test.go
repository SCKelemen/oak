package compiler

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// Clang independently classifies the nested aggregate as two float-register
// arguments and results. A native caller and callee sharing the same wrong
// integer classification can otherwise agree and pass the source verifier.
func TestDarwinNestedHomogeneousFloatABI(t *testing.T) {
	requireDarwinArm64Host(t)
	const source = `
Inner: type = struct { x: f32 }
Outer: type = struct { inner: Inner, y: f32 }
Mixed: type = struct { inner: Inner, tag: u32 }
Five: type = struct { inner: Inner, tail: [4]f32 }
get: (v: Outer): f32 = v.inner.x + v.y
make: (a: f32, b: f32): Outer = Outer { inner: Inner { x: a + 5.0 }, y: b + 1.0 }
tag: (v: Mixed): u32 = v.tag
first: (v: Five): f32 = v.inner.x
`
	comp := New().WithSource("nested_float.oak", source).WithNativeBodies().WithNativeAsm()
	model, err := comp.Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	for _, name := range []string{"get", "make"} {
		if !strings.Contains(model.NativeFallbacks[name], "homogeneous floating-point aggregate") {
			t.Fatalf("%s must use the platform float-register ABI: %v", name, model.NativeFallbacks)
		}
	}
	for _, name := range []string{"tag", "first"} {
		if _, present := model.NativeVerdicts[name]; !present {
			t.Fatalf("non-HFA %s lost its native realization: %v", name, model.NativeFallbacks)
		}
	}
	native, err := comp.EmitNative(HostObjectFormat()).Get()
	if err != nil {
		t.Fatal(err)
	}
	const driver = `
#include <stdint.h>
typedef struct {float x;} Inner;
typedef struct {Inner inner; float y;} Outer;
typedef struct {Inner inner; uint32_t tag;} Mixed;
typedef struct {Inner inner; float tail[4];} Five;
extern float oak_get(Outer);
extern Outer oak_make(float,float);
extern uint32_t oak_tag(Mixed);
extern float oak_first(Five);
int main(void) {
    Outer outer={{3.0f},4.0f};
    Outer returned=oak_make(3.0f,4.0f);
    Mixed mixed={{2.0f},61};
    Five five={{9.0f},{1.0f,2.0f,3.0f,4.0f}};
    return oak_get(outer)==7.0f && returned.inner.x==8.0f && returned.y==5.0f &&
           oak_tag(mixed)==61 && oak_first(five)==9.0f ? 0 : 1;
}
`
	dir := t.TempDir()
	for name, data := range map[string][]byte{"generated.c": []byte(native.C), "native.o": native.Object, "caller.c": []byte(driver)} {
		if err := os.WriteFile(filepath.Join(dir, name), data, 0600); err != nil {
			t.Fatal(err)
		}
	}
	cmd := exec.Command("clang", "-std=c99", "-O2", "-Wno-parentheses-equality", "generated.c", "caller.c", "native.o", "-o", "check")
	cmd.Dir = dir
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("clang: %v\n%s", err, out)
	}
	if err := exec.Command(filepath.Join(dir, "check")).Run(); err != nil {
		t.Fatalf("Clang caller and Oak callees: %v", err)
	}
}
