package compiler

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// Call Oak's actual Mach-O object from a separate assembler translation unit.
// Distinct full-width sentinels expose a missing restore, an exchanged pair,
// and an accidental w/s restore of a preserved x/d register.
func TestDarwinARM64NativePreservedRegisters(t *testing.T) {
	requireDarwinArm64Host(t)
	source := nativeCallerHomesProgram + `
pressure_f: (a:f64,b:f64,c:f64,d:f64,e:f64,f:f64,g:f64,h:f64): f64 {
  r0: f64 = a + 1.0
  r1: f64 = b + 2.0
  r2: f64 = c + 3.0
  r3: f64 = d + 4.0
  r4: f64 = e + 5.0
  r5: f64 = f + 6.0
  r6: f64 = g + 7.0
  r7: f64 = h + 8.0
  r0 + r1 + r2 + r3 + r4 + r5 + r6 + r7
}
`
	native, err := New().WithSource("pressure.oak", source).WithNativeBodies().WithNativeAsm().EmitNative(HostObjectFormat()).Get()
	if err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()
	obj := filepath.Join(dir, "pressure.o")
	if err := os.WriteFile(obj, native.Object, 0600); err != nil {
		t.Fatal(err)
	}
	var code strings.Builder
	code.WriteString(".text\n.p2align 2\n.globl _main\n_main:\n sub sp, sp, #160\n stp x29, x30, [sp,#0]\n mov x29, sp\n")
	for i := 19; i <= 27; i += 2 {
		fmt.Fprintf(&code, " stp x%d, x%d, [sp,#%d]\n", i, i+1, 16+(i-19)*8)
	}
	for i := 8; i <= 14; i += 2 {
		fmt.Fprintf(&code, " stp d%d, d%d, [sp,#%d]\n", i, i+1, 96+(i-8)*8)
	}
	// Use patterns with nonzero high halves for each preserved register.
	sentinel := func(reg string, n int) {
		fmt.Fprintf(&code, " movz %s, #%d, lsl #48\n movk %s, #%d\n", reg, 0xbe00+n, reg, 0x1700+n)
	}
	for i := 19; i <= 28; i++ {
		sentinel(fmt.Sprintf("x%d", i), i)
	}
	for i := 8; i <= 15; i++ {
		sentinel("x9", i)
		fmt.Fprintf(&code, " fmov d%d, x9\n", i)
	}
	code.WriteString(" mov w0,#1\n mov w1,#2\n mov w2,#3\n mov w3,#4\n bl _oak_busy\n cmp w0,#887\n b.ne Lfail\n")
	for i := 0; i < 8; i++ {
		fmt.Fprintf(&code, " fmov d%d, #%d.0\n", i, i+1)
	}
	code.WriteString(" bl _oak_pressure_f\n fmov x10,d0\n movz x9,#0x4052,lsl #48\n cmp x10,x9\n b.ne Lfail\n mov x9,sp\n cmp x29,x9\n b.ne Lfail\n")
	code.WriteString("#ifdef OAK_ABI_CORRUPT\n mov w27,w27\n#endif\n")
	for i := 19; i <= 28; i++ {
		sentinel("x9", i)
		fmt.Fprintf(&code, " cmp x%d,x9\n b.ne Lfail\n", i)
	}
	for i := 8; i <= 15; i++ {
		sentinel("x9", i)
		fmt.Fprintf(&code, " fmov x10,d%d\n cmp x10,x9\n b.ne Lfail\n", i)
	}
	for i := 8; i <= 14; i += 2 {
		fmt.Fprintf(&code, " ldp d%d,d%d,[sp,#%d]\n", i, i+1, 96+(i-8)*8)
	}
	for i := 19; i <= 27; i += 2 {
		fmt.Fprintf(&code, " ldp x%d,x%d,[sp,#%d]\n", i, i+1, 16+(i-19)*8)
	}
	code.WriteString(" ldp x29,x30,[sp,#0]\n add sp,sp,#160\n mov w0,#0\n ret\nLfail:\n mov x0,#99\n mov x16,#1\n svc #0x80\n")
	assembly := filepath.Join(dir, "sentinels.S")
	if err := os.WriteFile(assembly, []byte(code.String()), 0600); err != nil {
		t.Fatal(err)
	}
	for _, corrupt := range []bool{false, true} {
		exe := filepath.Join(dir, fmt.Sprintf("probe-%t", corrupt))
		args := []string{assembly, obj, "-o", exe}
		if corrupt {
			args = append(args, "-DOAK_ABI_CORRUPT")
		}
		if out, err := exec.Command("clang", args...).CombinedOutput(); err != nil {
			t.Fatalf("linking probe: %v\n%s", err, out)
		}
		err := exec.Command(exe).Run()
		if !corrupt && err != nil {
			t.Fatalf("native result or saved registers: %v", err)
		}
		if corrupt {
			if e, ok := err.(*exec.ExitError); !ok || e.ExitCode() != 99 {
				t.Fatalf("corrupt x27 high half: %v", err)
			}
		}
	}
}
