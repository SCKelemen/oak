package compiler

import (
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/target"
)

// A constant table read inside a loop body (the CRC-32C byte loop's
// shape): the verifier reads the table's address (`adrl`) in a summarized
// loop body as it does on a straight path (asm/loops.go), so the fold is
// proven rather than trusted, and the value agrees with the C backend.
const nativeTableLoopProgram = `TABLE: [4]u32 = [4]u32{10, 20, 30, 40}

fold: (v: []u8): u32 {
  acc: u32 = 0
  i: u32 = 0
  while i < len(v) {
    acc = acc + TABLE[u32(v[i] & u8(3))]
    i = i + u32(1)
  }
  acc
}

main: (): i32 {
  bytes: [5]u8 = [5]u8{0, 1, 2, 3, 7}
  // 10 + 20 + 30 + 40 + 40 = 140.
  i32_bits_u32(fold(view(&bytes)))
}
`

func TestE2ENativeTableInLoop(t *testing.T) {
	requireArm64Host(t)
	var infos []string
	comp := New().WithSource("tloop.oak", nativeTableLoopProgram).WithNativeBodies().WithNativeAsm().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
		if d.Source == "native" {
			infos = append(infos, d.Message)
		}
	})
	if _, err := comp.Check().Get(); err != nil {
		t.Fatal(err)
	}
	joined := strings.Join(infos, "\n")
	if !strings.Contains(joined, "asm unit fold: proven equal to its Oak body") {
		t.Errorf("the table fold must be proven with its address read in the loop body; diagnostics:\n%s", joined)
	}
	_, code, abnormal := buildAndRunFrom(t, "native_table_loop", comp)
	if abnormal || code != 140 {
		t.Fatalf("native: exit = (%d, abnormal=%v), want 140\n%s", code, abnormal, joined)
	}
	if _, code, abnormal := buildAndRunFrom(t, "native_table_loop_c", New().WithSource("tloop.oak", nativeTableLoopProgram)); abnormal || code != 140 {
		t.Fatalf("C backend: exit = (%d, abnormal=%v), want 140", code, abnormal)
	}
}

// Use integer bitcasts to distinguish negative zero and to detect an f32
// literal rounded first as f64. The last element of each table is subnormal.
func TestE2ENativeFloatLiteralTables(t *testing.T) {
	const source = `SINGLE: [3]f32 = [3]f32{-0.0, 1.00000005960464477550, 0x1p-149}
DOUBLE: [3]f64 = [3]f64{-0.0, -1.5, 0x1p-1074}
single: (i: u32): u32 = u32_bits_f32(SINGLE[i])
double_bits: (i: u32): u64 = u64_bits_f64(DOUBLE[i])
main: (): i32 {
  single(u32(0)) == u32(0x80000000) && single(u32(1)) == u32(0x3f800001) && single(u32(2)) == u32(1) &&
    double_bits(u32(0)) == u64(0x8000000000000000) && double_bits(u32(1)) == u64(0xbff8000000000000) && double_bits(u32(2)) == u64(1) ? i32(0) | i32(1)
}
`
	for _, osName := range []string{target.OSDarwin, target.OSLinux} {
		tgt := target.Target{OS: osName, Arch: target.ArchArm64}
		t.Run(tgt.String(), func(t *testing.T) {
			image, err := New().WithSource("tables.oak", source).WithTarget(tgt).EmitExecutable().Get()
			if err != nil {
				t.Fatal(err)
			}
			if runtime.GOARCH == "arm64" && runtime.GOOS == osName {
				path := filepath.Join(t.TempDir(), "tables")
				if err := os.WriteFile(path, image, 0o755); err != nil {
					t.Fatal(err)
				}
				if output, err := exec.CommandContext(t.Context(), path).CombinedOutput(); err != nil {
					t.Fatalf("float table reads: %v\n%s", err, output)
				}
			}
		})
	}
}
