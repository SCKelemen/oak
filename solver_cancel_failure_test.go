package main

import (
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"testing"
	"time"

	"github.com/SCKelemen/oak/compiler"
)

func TestOakSolverCancellationAllocationFailure(t *testing.T) {
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Fatal(err)
	}
	driver, err := os.ReadFile(filepath.Join("prove", "solver", "driver.oak"))
	if err != nil {
		t.Fatal(err)
	}
	source := `package main
malloc: (n: c.Size): c.Ptr = c.extern("lrat_test_malloc")
free: (p: c.Ptr): () = c.extern("lrat_test_free")
c_pread: (fd: c.Int, p: c.Ptr, n: c.Size, off: c.Int64): c.Int64 = c.extern("cancel_test_pread")
reset: (result: c.Int64, flag: c.UInt8, offset: c.Int64): () = c.extern("cancel_test_reset")
reads: (): c.UInt32 = c.extern("cancel_test_reads")
allocations: (): c.UInt32 = c.extern("lrat_test_calls")
outstanding: (): c.UInt32 = c.extern("lrat_test_live")
bad: (): c.UInt32 = c.extern("lrat_test_bad")
` + lratSourceRegion(t, string(driver), "stream_cancel_enabled:", "// Output is buffered:") + `
main: (): i32 {
 stream_cancel_index = u32(42)
 reset(c.Int64(1), c.UInt8(1), c.Int64(42))
 assert(!cancel_poll())
 assert(!cancel_tick())
 assert(reads() == c.UInt32(0) && stream_cancel_ticks == u32(0))
 stream_cancel_enabled = true

 // Exhaust every possible payload for a one-byte pread: error, EOF,
 // one byte, and a defensive control with an unexpected return length.
 length: i64 = -1
 while length <= i64(2) {
   flag: u32 = 0
   while flag < u32(256) {
     stream_cancelled = false
     reset(c.Int64(length), c.UInt8(u8_trunc_u32(flag)), c.Int64(42))
     want: Bool = length == i64(1) && flag != u32(0)
     assert(cancel_poll() == want && reads() == c.UInt32(1))
     assert(cancel_poll() == want)
     assert(reads() == (want ? { c.UInt32(1) } | { c.UInt32(2) }))
     assert(allocations() == c.UInt32(0) && outstanding() == c.UInt32(0) && bad() == c.UInt32(0))
     flag = flag + u32(1)
   }
   length = length + i64(1)
 }
 stream_cancelled = false

 // Even with the next allocation set to fail, poll the real unsigned
 // theorem offset and latch its byte, with exactly one read per 4096 ticks.
 stream_cancel_index = u32(4294967295)
 reset(c.Int64(1), c.UInt8(0), c.Int64(4294967295))
 i: u32 = 0
 while i < u32(4095) {
   assert(!cancel_tick())
   i = i + u32(1)
 }
 assert(reads() == c.UInt32(0) && stream_cancel_ticks == u32(4095))
 assert(!cancel_tick() && reads() == c.UInt32(1) && stream_cancel_ticks == u32(0))
 reset(c.Int64(1), c.UInt8(128), c.Int64(4294967295))
 stream_cancel_ticks = u32(4095)
 assert(cancel_tick() && reads() == c.UInt32(1) && stream_cancel_ticks == u32(0))
 assert(cancel_poll() && reads() == c.UInt32(1))
 stream_cancel_enabled = false
 assert(cancel_tick() && cancel_poll() && reads() == c.UInt32(1))
 assert(allocations() == c.UInt32(0) && outstanding() == c.UInt32(0) && bad() == c.UInt32(0))
 i32(0)
}
`
	generated, err := compiler.New().WithSource("cancel_failure.oak", source).EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	shim := lratAllocationShim + `
static uint32_t read_calls;
static int64_t read_result, expected_offset;
static uint8_t read_byte;
void cancel_test_reset(int64_t result, uint8_t flag, int64_t offset) {
  lrat_test_reset(1);
  read_calls = 0;
  read_result = result;
  read_byte = flag;
  expected_offset = offset;
}
uint32_t cancel_test_reads(void) {return read_calls;}
int64_t cancel_test_pread(int fd,void *p,size_t n,int64_t off) {
 if (fd != 3 || !p || n != 1 || off != expected_offset) abort();
 ++read_calls;
 *(unsigned char*)p = read_byte;
 return read_result;
}
`
	dir := t.TempDir()
	cpath, spath, bin := filepath.Join(dir, "entry.c"), filepath.Join(dir, "shim.c"), filepath.Join(dir, "entry")
	for path, s := range map[string]string{cpath: generated, spath: shim} {
		if err := os.WriteFile(path, []byte(s), 0600); err != nil {
			t.Fatal(err)
		}
	}
	ctx, cancel := context.WithTimeout(t.Context(), time.Minute)
	defer cancel()
	if out, err := exec.CommandContext(ctx, cc, "-std=c99", "-O1", "-o", bin, cpath, spath, "-lm").CombinedOutput(); err != nil {
		t.Fatalf("compile: %v\n%s", err, out)
	}
	if out, err := exec.CommandContext(ctx, bin).CombinedOutput(); err != nil {
		t.Fatalf("cancellation: %v\n%s", err, out)
	}
}
