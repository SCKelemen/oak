package main

import "testing"

// The shell may hand a file to the parser only after reading through EOF.
// Exercise the same read and close calls that establish that boundary.
func TestOakSolverReadsCompleteSourceFile(t *testing.T) {
	source := `package main
NONE: u32 = 0xffffffff
c_open: (path: c.String, flags: c.Int): c.UInt64 = c.extern("file_test_open")
c_read: (fd: c.Int, p: c.Ptr, n: c.Size): c.UInt64 = c.extern("file_test_read")
c_close: (fd: c.Int): c.Int = c.extern("file_test_close")
reset_file: (size: c.UInt32, failure: c.UInt32): () = c.extern("file_test_reset")
closes: (): c.UInt32 = c.extern("file_test_closes")
` + lratSourceRegion(t, oakDriverHelpersSource, "read_at_eof:", "// Decode count") +
		lratSourceRegion(t, oakShellSource, "read_file:", "// A decided theorem") + `
check: (size: u32, failure: u32, want: u32): () {
  reset_file(c.UInt32(size), c.UInt32(failure))
  bytes: [6]u8 = [6]u8{91, 0, 0, 0, 0, 92}
  path: []u8 = str_bytes("law.oak\0")
  got: u32 = read_file(path, span(&bytes)[1:5])
  assert(got == want && bytes[0] == u8(91) && bytes[5] == u8(92))
  assert(closes() == (failure == u32(1) ? { c.UInt32(0) } | { c.UInt32(1) }))
  i: u32 = 0
  while i < got && got != NONE {
    assert(bytes[i + u32(1)] == u8_trunc_u32(10 + i))
    i = i + u32(1)
  }
}
main: (): i32 {
  check(0, 0, 0)
  check(3, 0, 3)
  check(4, 0, 4)
  check(5, 0, NONE)
  check(3, 1, NONE)
  check(3, 2, NONE)
  check(4, 2, NONE)
  check(3, 3, NONE)
  0
}
`
	shim := `
#include <stdint.h>
#include <stddef.h>
static uint32_t size, offset, failure, closes;
void file_test_reset(uint32_t n, uint32_t f) { size = n; failure = f; offset = closes = 0; }
uint64_t file_test_open(const char *path, int flags) { return failure == 1 ? UINT64_MAX : 17; }
uint64_t file_test_read(int fd, void *dest, size_t n) {
    if (fd != 17 || !n) return UINT64_MAX;
    if (offset == size) return failure == 2 ? UINT64_MAX : 0;
    ((uint8_t *)dest)[0] = (uint8_t)(10 + offset++);
    return 1;
}
int file_test_close(int fd) { ++closes; return fd == 17 && failure != 3 ? 0 : -1; }
uint32_t file_test_closes(void) { return closes; }
`
	lratEntryRun(t, solverTestBinary(t, source, shim), nil)
}
