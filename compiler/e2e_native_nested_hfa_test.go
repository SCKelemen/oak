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
P: type = struct(align: 16) { x: u32, y: u32 }
aligned_probe: (a:u64,b:u64,c:u64,d:u64,e:u64,f:u64,g:u64,h:u64,q:u8,p:P,tail:u8): u32 =
    u32(q) + 2*p.x + 3*p.y + 4*u32(tail)
Inner: type = struct { x: f32 }
Outer: type = struct { inner: Inner, y: f32 }
Mixed: type = struct { inner: Inner, tag: u32 }
Five: type = struct { inner: Inner, tail: [4]f32 }
Direct: type = struct { lanes: [4]f32 }
Four: type = struct { rows: [2]Inner, tail: [2]f32 }
FiveRows: type = struct { rows: [5]Inner }
Doubles: type = struct { lanes: [2]f64 }
NestedDoubles: type = struct { d: Doubles }
TwoWidths: type = struct { left: Inner, right: NestedDoubles }
get: (v: Outer): f32 = v.inner.x + v.y
make: (a: f32, b: f32): Outer = Outer { inner: Inner { x: a + 5.0 }, y: b + 1.0 }
tag: (v: Mixed): u32 = v.tag
first: (v: Five): f32 = v.inner.x
direct: (v: Direct): f32 = v.lanes[3]
four: (v: Four): f32 = v.rows[1].x + v.tail[1]
five_rows: (v: FiveRows): f32 = v.rows[4].x
double_pair: (v: NestedDoubles): f64 = v.d.lanes[1]
mixed_widths: (v: TwoWidths): f32 = v.left.x
`
	comp := New().WithSource("nested_float.oak", source).WithNativeBodies().WithNativeAsm()
	model, err := comp.Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(model.NativeFallbacks["aligned_probe"], "over-aligned record") {
		t.Fatalf("aligned aggregate requires the platform ABI: %v", model.NativeFallbacks)
	}
	for _, name := range []string{"get", "make", "direct", "four", "double_pair"} {
		if !strings.Contains(model.NativeFallbacks[name], "homogeneous floating-point aggregate") {
			t.Fatalf("%s must use the platform float-register ABI: %v", name, model.NativeFallbacks)
		}
	}
	for _, name := range []string{"tag", "first", "five_rows", "mixed_widths"} {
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
typedef struct __attribute__((aligned(16))) { uint32_t x, y; } P;
extern uint32_t oak_aligned_probe(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint8_t,P,uint8_t);
typedef struct {float x;} Inner;
typedef struct {Inner inner; float y;} Outer;
typedef struct {Inner inner; uint32_t tag;} Mixed;
typedef struct {Inner inner; float tail[4];} Five;
typedef struct {float lanes[4];} Direct;
typedef struct {Inner rows[2]; float tail[2];} Four;
typedef struct {Inner rows[5];} FiveRows;
typedef struct {double lanes[2];} Doubles;
typedef struct {Doubles d;} NestedDoubles;
typedef struct {Inner left; NestedDoubles right;} TwoWidths;
extern float oak_direct(Direct);
extern float oak_four(Four);
extern float oak_five_rows(FiveRows);
extern double oak_double_pair(NestedDoubles);
extern float oak_mixed_widths(TwoWidths);
extern float oak_get(Outer);
extern Outer oak_make(float,float);
extern uint32_t oak_tag(Mixed);
extern float oak_first(Five);
int main(void) {
    P p={2,3};
    if (oak_aligned_probe(0,0,0,0,0,0,0,0,1,p,4)!=30) return 3;
    Outer outer={{3.0f},4.0f};
    Outer returned=oak_make(3.0f,4.0f);
    Mixed mixed={{2.0f},61};
    Five five={{9.0f},{1.0f,2.0f,3.0f,4.0f}};
    Direct direct={{1,2,3,4}};
    Four four={{{1},{2}},{3,4}};
    FiveRows rows={{{1},{2},{3},{4},{5}}};
    NestedDoubles doubles={{{8,11}}};
    TwoWidths widths={{7},{{{8,9}}}};
    if (oak_direct(direct)!=4 || oak_four(four)!=6 || oak_five_rows(rows)!=5 ||
        oak_double_pair(doubles)!=11 || oak_mixed_widths(widths)!=7) return 2;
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
