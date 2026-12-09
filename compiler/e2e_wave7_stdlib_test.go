package compiler

import (
	"crypto/hkdf"
	"crypto/hmac"
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/stdlib"
)

func wave7NativeShim(t *testing.T, module string) string {
	t.Helper()
	inputs, err := New().WithPackageDir(module).LinkInputs()
	if err != nil {
		t.Fatal(err)
	}
	for _, input := range inputs {
		if input.Kind == "source" && input.Path == "oak_io_host.c" {
			shim := filepath.Join(t.TempDir(), input.Path)
			if err := os.WriteFile(shim, []byte(input.Source), 0o600); err != nil {
				t.Fatal(err)
			}
			return shim
		}
	}
	t.Fatalf("ionative declares no shim link input: %+v", inputs)
	return ""
}

// TestE2EWave7StdlibIoLongPathsAndReadOnly exercises the raised 4096-byte
// native path limit (nested paths > 120 bytes across mkdir, create, pwrite,
// fsync, pread, stat, rename, readdir, fsyncdir, open_read, unlink), rejection
// at 4097 bytes, and read-only file access semantics.
func TestE2EWave7StdlibIoLongPathsAndReadOnly(t *testing.T) {
	dir1 := strings.Repeat("a", 36)
	dir2 := dir1 + "/" + strings.Repeat("b", 36)
	dir3 := dir2 + "/" + strings.Repeat("c", 36)
	fileA := dir3 + "/payload_alpha_0123456789.bin"
	fileB := dir3 + "/payload_bravo_0123456789.bin"
	if len(fileA) <= 120 || len(fileB) <= 120 {
		t.Fatalf("expected nested paths > 120 bytes, got %d and %d", len(fileA), len(fileB))
	}

	var src strings.Builder
	src.WriteString(`package main
import(std)
import("io")

copy_path: (region: [*]u8, base: u32, data: []u8): u32 {
  i: u32 = u32(0)
  while i < len(data) {
    region[base + i] = data[i]
    i = i + u32(1)
  }
  region[base + len(data)] = u8(0)
  len(data) + u32(1)
}

run_one: (ring: [*]io.IoRing, reqs: [*]io.IoRequest, cqs: [*]io.IoCompletion, region: [*]u8, req: io.IoRequest): io.IoCompletion {
  assert(io.io_submit(ring, reqs, req))
  assert(io.io_wait(ring, reqs, cqs, region, u32(1)) == u32(1))
  cqs[0]
}

lists_name: (region: [*]u8, start: u32, n: u32, name: []u8): Bool {
  found: Bool = false
  at: u32 = start
  while at < start + n && !found {
    i: u32 = u32(0)
    same: Bool = true
    while same && i < len(name) && at + i < start + n {
      same = region[at + i] == name[i]
      i = i + u32(1)
    }
    same && i == len(name) && at + i < start + n && region[at + i] == u8(0) ? { found = true }
    while at < start + n && region[at] != u8(0) {
      at = at + u32(1)
    }
    at = at + u32(1)
  }
  found
}

main: (): i32 {
  ring_store: [1]io.IoRing
  req_store: [4]io.IoRequest
  cq_store: [4]io.IoCompletion
  region_store: [16384]u8
  tape: [4]u8
  ring: [*]io.IoRing = span(&ring_store)
  reqs: [*]io.IoRequest = span(&req_store)
  cqs: [*]io.IoCompletion = span(&cq_store)
  region: [*]u8 = span(&region_store)
  io.io_attach(view(&tape), u32(0))
  io.io_open_region(ring, region, u32(4))
`)
	writeBytes(&src, "d1", []byte(dir1))
	writeBytes(&src, "d2", []byte(dir2))
	writeBytes(&src, "d3", []byte(dir3))
	writeBytes(&src, "fa", []byte(fileA))
	writeBytes(&src, "fb", []byte(fileB))
	writeBytes(&src, "base_b", []byte("payload_bravo_0123456789.bin"))
	writeBytes(&src, "ro_name", []byte("readonly_fixture.txt"))
	src.WriteString(`
  l1: u32 = copy_path(region, u32(0), d1)
  l2: u32 = copy_path(region, u32(256), d2)
  l3: u32 = copy_path(region, u32(512), d3)
  la: u32 = copy_path(region, u32(1024), fa)
  lb: u32 = copy_path(region, u32(1536), fb)
  lro: u32 = copy_path(region, u32(2048), ro_name)

  // Nested mkdir across three levels > 100 bytes total.
  c: io.IoCompletion = run_one(ring, reqs, cqs, region, io.io_request(io.io_op_mkdir(), u32(0), u64(0), u32(0), l1, u64(1), false))
  assert(c.error == u32(0))
  c = run_one(ring, reqs, cqs, region, io.io_request(io.io_op_mkdir(), u32(0), u64(0), u32(256), l2, u64(2), false))
  assert(c.error == u32(0))
  c = run_one(ring, reqs, cqs, region, io.io_request(io.io_op_mkdir(), u32(0), u64(0), u32(512), l3, u64(3), false))
  assert(c.error == u32(0))

  // Create, write, fsync, pread, stat, close on >120-byte path.
  c = run_one(ring, reqs, cqs, region, io.io_request(io.io_op_create(), u32(0), u64(0), u32(1024), la, u64(4), false))
  assert(c.error == u32(0) && c.result == u32(0))
  region[3000] = u8(79)
  region[3001] = u8(65)
  region[3002] = u8(75)
  region[3003] = u8(33)
  c = io.io_pwrite_sync(ring, reqs, cqs, region, u32(0), u64(0), io.io_buffer(u32(3000), u32(4)), u64(5))
  assert(c.error == u32(0) && c.result == u32(4))
  c = io.io_fsync_sync(ring, reqs, cqs, region, u32(0), u64(6))
  assert(c.error == u32(0))
  c = run_one(ring, reqs, cqs, region, io.io_request(io.io_op_stat(), u32(0), u64(0), u32(3016), u32(8), u64(7), false))
  assert(c.error == u32(0) && c.result == u32(4) && region[3016] == u8(4) && region[3023] == u8(0))
  c = run_one(ring, reqs, cqs, region, io.io_request(io.io_op_close(), u32(0), u64(0), u32(0), u32(0), u64(8), false))
  assert(c.error == u32(0))

  // Rename >120-byte path to another >120-byte path in the same nested dir.
  ren_a: u32 = copy_path(region, u32(4096), fa)
  ren_b: u32 = copy_path(region, u32(4096) + ren_a, fb)
  c = run_one(ring, reqs, cqs, region, io.io_request(io.io_op_rename(), u32(0), u64(ren_a), u32(4096), ren_a + ren_b, u64(9), false))
  assert(c.error == u32(0))

  // fsyncdir and readdir on the >100-byte parent directory.
  c = run_one(ring, reqs, cqs, region, io.io_request(io.io_op_fsyncdir(), u32(0), u64(0), u32(512), l3, u64(10), false))
  assert(c.error == u32(0))
  rd_dir: u32 = copy_path(region, u32(5120), d3)
  c = run_one(ring, reqs, cqs, region, io.io_request(io.io_op_readdir(), u32(0), u64(rd_dir), u32(5120), rd_dir + u32(512), u64(11), false))
  assert(c.error == u32(0) && lists_name(region, u32(5120) + rd_dir, c.result, base_b))

  // open_read on renamed >120-byte path reads exact payload and blocks writes.
  c = run_one(ring, reqs, cqs, region, io.io_request(io.io_op_open_read(), u32(1), u64(0), u32(1536), lb, u64(12), false))
  assert(c.error == u32(0) && c.result == u32(1))
  c = io.io_pread_sync(ring, reqs, cqs, region, u32(1), u64(0), io.io_buffer(u32(3032), u32(4)), u64(13))
  assert(c.error == u32(0) && c.result == u32(4))
  assert(region[3032] == u8(79) && region[3033] == u8(65) && region[3034] == u8(75) && region[3035] == u8(33))
  c = io.io_pwrite_sync(ring, reqs, cqs, region, u32(1), u64(0), io.io_buffer(u32(3032), u32(4)), u64(14))
  assert(c.error == io.io_err_access())
  c = run_one(ring, reqs, cqs, region, io.io_request(io.io_op_close(), u32(1), u64(0), u32(0), u32(0), u64(15), false))
  assert(c.error == u32(0))
  c = run_one(ring, reqs, cqs, region, io.io_request(io.io_op_unlink(), u32(0), u64(0), u32(1536), lb, u64(16), false))
  assert(c.error == u32(0))

  // 4097-byte path (4096 chars + NUL) exceeds PATH_MAX and must be Invalid.
  k: u32 = u32(0)
  while k < u32(4096) {
    region[u32(8192) + k] = u8(120)
    k = k + u32(1)
  }
  region[u32(8192) + u32(4096)] = u8(0)
  c = run_one(ring, reqs, cqs, region, io.io_request(io.io_op_open(), u32(0), u64(0), u32(8192), u32(4097), u64(17), false))
  assert(c.error == io.io_err_invalid())

  // Read-only (0444) fixture: open(O_RDWR) fails Access; open_read succeeds.
  c = run_one(ring, reqs, cqs, region, io.io_request(io.io_op_open(), u32(0), u64(0), u32(2048), lro, u64(18), false))
  assert(c.error == io.io_err_access())
  c = run_one(ring, reqs, cqs, region, io.io_request(io.io_op_open_read(), u32(0), u64(0), u32(2048), lro, u64(19), false))
  assert(c.error == u32(0))
  c = io.io_pread_sync(ring, reqs, cqs, region, u32(0), u64(0), io.io_buffer(u32(3040), u32(8)), u64(20))
  assert(c.error == u32(0) && c.result == u32(5))
  assert(region[3040] == u8(104) && region[3041] == u8(101) && region[3042] == u8(108) && region[3043] == u8(108) && region[3044] == u8(111))
  c = run_one(ring, reqs, cqs, region, io.io_request(io.io_op_truncate(), u32(0), u64(0), u32(0), u32(0), u64(21), false))
  assert(c.error == io.io_err_access())
  c = run_one(ring, reqs, cqs, region, io.io_request(io.io_op_close(), u32(0), u64(0), u32(0), u32(0), u64(22), false))
  assert(c.error == u32(0))
  42
}
`)

	module := writeModule(t, map[string]string{
		"oak.mod":  "module example.com/wave7_io_long_paths\noak 0.1.0\nreplace io => ionative\n",
		"main.oak": src.String(),
	})
	shim := wave7NativeShim(t, module)
	workDir := t.TempDir()
	roFile := filepath.Join(workDir, "readonly_fixture.txt")
	if err := os.WriteFile(roFile, []byte("hello"), 0o444); err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { _ = os.Chmod(roFile, 0o644) })
	t.Chdir(workDir)
	_, code, abnormal := buildAndRunFrom(t, "wave7_io_long_paths", New().WithPackageDir(module), shim)
	if abnormal || code != 42 {
		t.Fatalf("exit = (%d, abnormal=%v), want 42", code, abnormal)
	}
}

// TestE2EWave7StdlibIoHostShimC compiles oak_io_host.c with -Wall -Wextra -Werror
// and directly tests EROFS -> OAK_IO_ERR_ACCESS, oak_io_path_ok boundary lengths
// (1..4096 vs 0/4097/interior-NUL), and readdir/rename path guards.
func TestE2EWave7StdlibIoHostShimC(t *testing.T) {
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler on PATH")
	}
	shimSpec, ok := stdlib.NativeShims["ionative"]
	if !ok {
		t.Fatal("missing ionative native shim")
	}
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "oak_io_host.c"), []byte(shimSpec.Source), 0o600); err != nil {
		t.Fatal(err)
	}
	harness := `#include "oak_io_host.c"
#include <assert.h>

int main(void) {
    assert(oak_io_fail(EROFS) == -OAK_IO_ERR_ACCESS);
    assert(oak_io_host_last_errno() == EROFS);
    assert(oak_io_fail(EACCES) == -OAK_IO_ERR_ACCESS);
    assert(oak_io_fail(EPERM) == -OAK_IO_ERR_ACCESS);

    uint8_t buf[4100];
    memset(buf, 'a', sizeof(buf));

    assert(!oak_io_path_ok(0, 1));
    assert(!oak_io_path_ok(buf, 0));
    assert(!oak_io_path_ok(buf, 4)); // missing NUL

    buf[0] = 0;
    assert(oak_io_path_ok(buf, 1));
    buf[0] = 'a';

    buf[64] = 0;
    assert(oak_io_path_ok(buf, 65));
    buf[64] = 'a';

    buf[4095] = 0;
    assert(oak_io_path_ok(buf, 4096));
    buf[100] = 0;
    assert(!oak_io_path_ok(buf, 4096)); // interior NUL
    buf[100] = 'a';
    buf[4095] = 'a';

    buf[4096] = 0;
    assert(!oak_io_path_ok(buf, 4097)); // exceeds OAK_IO_PATH_MAX

    // readdir rejects >4096-byte dir path and interior-NUL dir path
    assert(oak_io_host_readdir(buf, 4098, 4097) == -OAK_IO_ERR_INVALID);
    buf[5] = 0;
    buf[10] = 0;
    assert(oak_io_host_readdir(buf, 32, 11) == -OAK_IO_ERR_INVALID);

    // rename rejects >4096-byte path or interior NUL in either part
    buf[5] = 'a';
    buf[10] = 'a';
    buf[4096] = 0;
    buf[4097] = 'b';
    buf[4098] = 0;
    assert(oak_io_host_rename(buf, 4099, 4097) == -OAK_IO_ERR_INVALID);
    buf[2] = 0;
    buf[5] = 0;
    buf[7] = 0;
    assert(oak_io_host_rename(buf, 8, 6) == -OAK_IO_ERR_INVALID);
    buf[2] = 'a';
    buf[6] = 0;
    buf[8] = 0;
    assert(oak_io_host_rename(buf, 9, 6) == -OAK_IO_ERR_INVALID);
    return 42;
}
`
	harnessPath := filepath.Join(dir, "shim_test.c")
	binPath := filepath.Join(dir, "shim_test")
	if err := os.WriteFile(harnessPath, []byte(harness), 0o600); err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command(cc, "-std=c99", "-Wall", "-Wextra", "-Werror", "-I", dir, "-o", binPath, harnessPath)
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("cc failed: %v\n%s", err, out)
	}
	_, code, abnormal := runE2EBinary(t, binPath)
	if abnormal || code != 42 {
		t.Fatalf("shim_test exited (%d, abnormal=%v), want 42", code, abnormal)
	}
}

// TestE2EWave7StdlibIoStatLargeFile verifies stat behavior on both small files
// and >= 4 GiB sparse files (5 GiB + 10 = 5368709130 bytes):
//   - with an 8-byte window: error == 0, result == 0xffffffff, full 64-bit LE size in window, link chain continues;
//   - without an 8-byte window: error == TooLarge, result == 0, shorter window untouched;
//   - iosim's bounded 64-byte path limit remains unchanged (65-byte path rejected).
func TestE2EWave7StdlibIoStatLargeFile(t *testing.T) {
	program := `package main
import(std)
import("io")

read_u64_le: (region: [*]u8, base: u32): u64 {
  u64(region[base]) |
    (u64(region[base + u32(1)]) << u64(8)) |
    (u64(region[base + u32(2)]) << u64(16)) |
    (u64(region[base + u32(3)]) << u64(24)) |
    (u64(region[base + u32(4)]) << u64(32)) |
    (u64(region[base + u32(5)]) << u64(40)) |
    (u64(region[base + u32(6)]) << u64(48)) |
    (u64(region[base + u32(7)]) << u64(56))
}

run_one: (ring: [*]io.IoRing, reqs: [*]io.IoRequest, cqs: [*]io.IoCompletion, region: [*]u8, req: io.IoRequest): io.IoCompletion {
  assert(io.io_submit(ring, reqs, req))
  assert(io.io_wait(ring, reqs, cqs, region, u32(1)) == u32(1))
  cqs[0]
}

main: (): i32 {
  ring_store: [1]io.IoRing
  req_store: [4]io.IoRequest
  cq_store: [4]io.IoCompletion
  region_store: [256]u8
  tape: [4]u8
  ring: [*]io.IoRing = span(&ring_store)
  reqs: [*]io.IoRequest = span(&req_store)
  cqs: [*]io.IoCompletion = span(&cq_store)
  region: [*]u8 = span(&region_store)
  io.io_attach(view(&tape), u32(0))
  io.io_open_region(ring, region, u32(2))

  // Path "sparse.bin\0" at offset 0 (11 bytes).
  name: [11]u8 = [11]u8{ u8(115), u8(112), u8(97), u8(114), u8(115), u8(101), u8(46), u8(98), u8(105), u8(110), u8(0) }
  i: u32 = u32(0)
  while i < u32(11) { region[i] = name[i]; i = i + u32(1) }

  c: io.IoCompletion = run_one(ring, reqs, cqs, region, io.io_request(io.io_op_create(), u32(0), u64(0), u32(0), u32(11), u64(1), false))
  assert(c.error == u32(0))

  // Small file (123 bytes): result == 123 and window carries 123 LE.
  c = run_one(ring, reqs, cqs, region, io.io_request(io.io_op_truncate(), u32(0), u64(123), u32(0), u32(0), u64(2), false))
  assert(c.error == u32(0))
  c = run_one(ring, reqs, cqs, region, io.io_request(io.io_op_stat(), u32(0), u64(0), u32(32), u32(8), u64(3), false))
  assert(c.error == u32(0) && c.result == u32(123) && read_u64_le(region, u32(32)) == u64(123))
  c = run_one(ring, reqs, cqs, region, io.io_request(io.io_op_stat(), u32(0), u64(0), u32(0), u32(0), u64(4), false))
  assert(c.error == u32(0) && c.result == u32(123))

  // Sparse 5 GiB + 10 bytes (5368709130 = 0x14000000a).
  big_size: u64 = u64(5368709130)
  c = run_one(ring, reqs, cqs, region, io.io_request(io.io_op_truncate(), u32(0), big_size, u32(0), u32(0), u64(5), false))
  assert(c.error == u32(0))

  // With 8-byte window: succeeds with saturated result (0xffffffff) and exact u64 in window.
  c = run_one(ring, reqs, cqs, region, io.io_request(io.io_op_stat(), u32(0), u64(0), u32(32), u32(8), u64(6), false))
  assert(c.error == u32(0) && c.result == u32(4294967295))
  assert(read_u64_le(region, u32(32)) == big_size)

  // Linked stat (with 8-byte window) + pread: chain must succeed without canceling pread.
  region[64] = u8(77)
  assert(io.io_submit(ring, reqs, io.io_request(io.io_op_stat(), u32(0), u64(0), u32(48), u32(8), u64(7), true)))
  assert(io.io_submit(ring, reqs, io.io_request(io.io_op_pread(), u32(0), u64(0), u32(64), u32(4), u64(8), false)))
  assert(io.io_wait(ring, reqs, cqs, region, u32(2)) == u32(2))
  assert(cqs[0].error == u32(0) && cqs[0].result == u32(4294967295) && read_u64_le(region, u32(48)) == big_size)
  assert(cqs[1].error == u32(0) && cqs[1].result == u32(4) && region[64] == u8(0))

  // Without 8-byte window (4-byte window and 0-byte window): TooLarge, window untouched.
  region[80] = u8(90)
  region[81] = u8(90)
  region[82] = u8(90)
  region[83] = u8(90)
  c = run_one(ring, reqs, cqs, region, io.io_request(io.io_op_stat(), u32(0), u64(0), u32(80), u32(4), u64(9), false))
  assert(c.error == io.io_err_too_large() && c.result == u32(0))
  assert(region[80] == u8(90) && region[83] == u8(90))
  c = run_one(ring, reqs, cqs, region, io.io_request(io.io_op_stat(), u32(0), u64(0), u32(0), u32(0), u64(10), false))
  assert(c.error == io.io_err_too_large() && c.result == u32(0))

  // Shrink back to 0, close, unlink cleanly.
  c = run_one(ring, reqs, cqs, region, io.io_request(io.io_op_truncate(), u32(0), u64(0), u32(0), u32(0), u64(11), false))
  assert(c.error == u32(0))
  c = run_one(ring, reqs, cqs, region, io.io_request(io.io_op_close(), u32(0), u64(0), u32(0), u32(0), u64(12), false))
  assert(c.error == u32(0))
  c = run_one(ring, reqs, cqs, region, io.io_request(io.io_op_unlink(), u32(0), u64(0), u32(0), u32(11), u64(13), false))
  assert(c.error == u32(0))
  42
}
`
	module := writeModule(t, map[string]string{
		"oak.mod":  "module example.com/wave7_io_stat_large\noak 0.1.0\nreplace io => ionative\n",
		"main.oak": program,
	})
	shim := wave7NativeShim(t, module)
	t.Chdir(t.TempDir())
	_, code, abnormal := buildAndRunFrom(t, "wave7_io_stat_large", New().WithPackageDir(module), shim)
	if abnormal || code != 42 {
		t.Fatalf("exit = (%d, abnormal=%v), want 42", code, abnormal)
	}

	// Verify iosim keeps its bounded 64-byte simulated path limit (65 bytes -> Invalid).
	simModule := writeModule(t, map[string]string{
		"oak.mod": "module example.com/wave7_iosim_limit\noak 0.1.0\nreplace io => iosim\n",
		"main.oak": `package main
import(std)
import("io")
main: (): i32 {
  ring_store: [1]io.IoRing
  req_store: [2]io.IoRequest
  cq_store: [2]io.IoCompletion
  region_store: [128]u8
  tape: [4]u8
  ring: [*]io.IoRing = span(&ring_store)
  reqs: [*]io.IoRequest = span(&req_store)
  cqs: [*]io.IoCompletion = span(&cq_store)
  region: [*]u8 = span(&region_store)
  io.io_attach(view(&tape), u32(0))
  io.io_open_region(ring, region, u32(1))
  i: u32 = u32(0)
  while i < u32(64) { region[i] = u8(97); i = i + u32(1) }
  region[64] = u8(0)
  assert(io.io_submit(ring, reqs, io.io_request(io.io_op_open(), u32(0), u64(0), u32(0), u32(65), u64(1), false)))
  assert(io.io_wait(ring, reqs, cqs, region, u32(1)) == u32(1))
  cqs[0].error == io.io_err_invalid() ? 42 | 1
}
`,
	})
	if got := interpretModule(t, simModule); got != 42 {
		t.Fatalf("iosim 65-byte limit check returned %d, want 42", got)
	}
}

// TestE2EWave7StdlibBlake3OfficialVectors tests literal official BLAKE3 test
// vectors (specification byte pattern i % 251) across block and chunk
// boundaries (0, 1, 63, 64, 65, 1023, 1024, 1025, 2048, 2049 bytes), both
// one-shot and incremental, in interpreted and compiled Oak.
func TestE2EWave7StdlibBlake3OfficialVectors(t *testing.T) {
	vectors := []struct {
		length int
		digest string
	}{
		{0, "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"},
		{1, "2d3adedff11b61f14c886e35afa036736dcd87a74d27b5c1510225d0f592e213"},
		{63, "e9bc37a594daad83be9470df7f7b3798297c3d834ce80ba85d6e207627b7db7b"},
		{64, "4eed7141ea4a5cd4b788606bd23f46e212af9cacebacdc7d1f4c6dc7f2511b98"},
		{65, "de1e5fa0be70df6d2be8fffd0e99ceaa8eb6e8c93a63f2d8d1c30ecb6b263dee"},
		{1023, "10108970eeda3eb932baac1428c7a2163b0e924c9a9e25b35bba72b28f70bd11"},
		{1024, "42214739f095a406f3fc83deb889744ac00df831c10daa55189b5d121c855af7"},
		{1025, "d00278ae47eb27b34faecf67b4fe263f82d5412916c1ffd97c8cb7fb814b8444"},
		{2048, "e776b6028c7cd22a4d0ba182a8bf62205d2ef576467e838ed6f2529b85fba24a"},
		{2049, "5f4d72f40d7a5f82b15ca2b2e44b1de3c2ef86c426c95c1af0b6879522563030"},
	}

	var src strings.Builder
	src.WriteString(`import("hash")
import("crypto/subtle")

fill_pattern: (dst: [*]u8): () {
  i: u32 = u32(0)
  while i < len(dst) {
    dst[i] = u8_trunc_u32(i % u32(251))
    i = i + u32(1)
  }
}

check_vector: (buf: []u8, want: []u8, split1: u32, split2: u32): Bool {
  oneshot: [32]u8
  ok: Bool = hash.blake3(buf, span(&oneshot)) && subtle.equal(view(&oneshot), want)
  st: hash.Blake3State = hash.blake3_init()
  st = hash.blake3_update(st, subslice(buf, u32(0), split1))
  st = hash.blake3_update(st, subslice(buf, split1, split2 - split1))
  st = hash.blake3_update(st, subslice(buf, split2, len(buf) - split2))
  streamed: [32]u8
  ok = ok && hash.blake3_final(st, span(&streamed)) && subtle.equal(view(&streamed), want)
  ok
}

main: (): i32 {
  backing: [2049]u8
  fill_pattern(span(&backing))
  all: []u8 = view(&backing)
`)
	for i, v := range vectors {
		input := make([]byte, v.length)
		for j := range input {
			input[j] = byte(j % 251)
		}
		ref := blake3Reference(input)
		if got := hex.EncodeToString(ref[:]); got != v.digest {
			t.Fatalf("vector length %d mismatch vs reference: got %s want %s", v.length, got, v.digest)
		}
		wantBytes := cryptoHex(t, v.digest)
		s1 := v.length / 3
		s2 := (2 * v.length) / 3
		src.WriteString("  true ? {\n")
		writeBytes(&src, fmt.Sprintf("w%d", i), wantBytes)
		fmt.Fprintf(&src, "    assert(check_vector(subslice(all, u32(0), u32(%d)), w%d, u32(%d), u32(%d)))\n", v.length, i, s1, s2)
		src.WriteString("  }\n")
	}
	src.WriteString(`
  // Short destination (< 32 bytes) must fail without mutating destination.
  short_out: [31]u8
  k: u32 = u32(0)
  while k < u32(31) { short_out[k] = u8(90); k = k + u32(1) }
  assert(!hash.blake3(subslice(all, u32(0), u32(64)), span(&short_out)))
  k = u32(0)
  while k < u32(31) { assert(short_out[k] == u8(90)); k = k + u32(1) }
  42
}
`)
	runHashProgram(t, "wave7_blake3_vectors", src.String())
}

// TestE2EWave7StdlibHmacHkdfEdgeLengths tests HMAC-SHA-256 and HKDF-SHA-256
// across block-size and padding boundary lengths, multi-part splits, strict tag
// verification, invalid PRK rejection, and volatile_zero emission for HMAC's
// Sha256State locals.
func TestE2EWave7StdlibHmacHkdfEdgeLengths(t *testing.T) {
	var s strings.Builder
	s.WriteString("import(\"crypto/hmac\")\nimport(\"crypto/hkdf\")\nimport(\"crypto/subtle\")\nmain: (): i32 {\n")

	hmacPairs := []struct{ klen, mlen int }{
		{0, 0}, {0, 64}, {1, 55}, {32, 56}, {63, 63}, {64, 64}, {65, 65}, {128, 128}, {131, 0},
	}
	for idx, p := range hmacPairs {
		key := cryptoSequence(11+idx, p.klen)
		msg := cryptoSequence(31+idx, p.mlen)
		mac := hmac.New(sha256.New, key)
		mac.Write(msg)
		want := mac.Sum(nil)
		s.WriteString("  true ? {\n")
		writeBytes(&s, "k", key)
		writeBytes(&s, "m", msg)
		writeBytes(&s, "want", want)
		s.WriteString("    tag: [32]u8\n    assert(hmac.sum256(k, m, span(&tag)))\n    assert(subtle.equal(view(&tag), want))\n")
		s.WriteString("    assert(hmac.verify256(k, m, view(&tag)))\n")
		// Flip first and last bits; both must fail verification.
		s.WriteString("    tag[0] = tag[0] ^ u8(128)\n    assert(!hmac.verify256(k, m, view(&tag)))\n    tag[0] = tag[0] ^ u8(128)\n")
		s.WriteString("    tag[31] = tag[31] ^ u8(1)\n    assert(!hmac.verify256(k, m, view(&tag)))\n    tag[31] = tag[31] ^ u8(1)\n")
		// Empty and asymmetric part splits must match one-shot MAC.
		s.WriteString("    empty: []u8 = subslice(m, u32(0), u32(0))\n")
		s.WriteString("    assert(hmac.sum256_parts(k, empty, m, empty, span(&tag)) && subtle.equal(view(&tag), want))\n")
		s.WriteString("    assert(hmac.sum256_parts(k, empty, empty, m, span(&tag)) && subtle.equal(view(&tag), want))\n")
		s.WriteString("  }\n")
	}

	hkdfCases := []struct {
		salt, ikm, info []byte
		outLen          int
	}{
		{nil, nil, nil, 0},
		{nil, nil, nil, 1},
		{nil, cryptoSequence(1, 32), nil, 31},
		{cryptoSequence(5, 32), cryptoSequence(9, 64), cryptoSequence(13, 17), 32},
		{cryptoSequence(2, 65), cryptoSequence(4, 65), cryptoSequence(6, 65), 33},
		{cryptoSequence(7, 16), cryptoSequence(8, 22), []byte("wave7-hkdf-edge"), 64},
		{cryptoSequence(3, 13), cryptoSequence(1, 32), []byte("boundary-255"), 255},
	}
	for _, tc := range hkdfCases {
		prk, err := hkdf.Extract(sha256.New, tc.ikm, tc.salt)
		if err != nil {
			t.Fatal(err)
		}
		okm, err := hkdf.Expand(sha256.New, prk, string(tc.info), tc.outLen)
		if err != nil {
			t.Fatal(err)
		}
		s.WriteString("  true ? {\n")
		writeBytes(&s, "salt", tc.salt)
		writeBytes(&s, "ikm", tc.ikm)
		writeBytes(&s, "info", tc.info)
		writeBytes(&s, "want_prk", prk)
		writeBytes(&s, "want_okm", okm)
		s.WriteString("    prk: [32]u8\n    assert(hkdf.extract256(salt, ikm, span(&prk)))\n    assert(subtle.equal(view(&prk), want_prk))\n")
		fmt.Fprintf(&s, "    out_store: [%d]u8\n    out_store[%d] = u8(90)\n    assert(hkdf.expand256(view(&prk), info, span(&out_store)[u32(0):u32(%d)]))\n", tc.outLen+1, tc.outLen, tc.outLen)
		fmt.Fprintf(&s, "    true ? {\n      out_view: []u8 = view(&out_store)\n      assert(out_store[%d] == u8(90) && subtle.equal(subslice(out_view, u32(0), u32(%d)), want_okm))\n    }\n", tc.outLen, tc.outLen)
		fmt.Fprintf(&s, "    assert(hkdf.key256(salt, ikm, info, span(&out_store)[u32(0):u32(%d)]))\n", tc.outLen)
		fmt.Fprintf(&s, "    true ? {\n      out_view2: []u8 = view(&out_store)\n      assert(out_store[%d] == u8(90) && subtle.equal(subslice(out_view2, u32(0), u32(%d)), want_okm))\n    }\n", tc.outLen, tc.outLen)
		s.WriteString("  }\n")
	}
	s.WriteString("  42\n}\n")
	runHashProgram(t, "wave7_hmac_hkdf_edges", s.String())

	// Confirm emitted C for crypto/hmac zeroizes Sha256State locals too.
	root := writeModule(t, map[string]string{
		"oak.mod": "module example.com/wave7_hmac_wipe\noak 0.1.0\n",
		"main.oak": `package main
import("crypto/hmac")
main: (): i32 {
  k: [32]u8
  m: [4]u8
  out: [32]u8
  hmac.sum256(view(&k), view(&m), span(&out)) ? 42 | 1
}
`,
	})
	emitted, err := New().WithPackageDir(root).EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(emitted, "oak_volatile_zero_oak_hash_Sha256State") {
		t.Fatalf("emitted C for crypto/hmac does not emit volatile_zero for Sha256State locals")
	}
}

// TestE2EWave7StdlibUuidV4FromBytesAndEntropy checks uuid_v4_from_bytes exact
// RFC 9562 version=4 / variant=RFC4122 bit placement, invalid-length rejection
// without mutation, and OS-entropy-backed UUID v4 generation via entropynative.
func TestE2EWave7StdlibUuidV4FromBytesAndEntropy(t *testing.T) {
	pure := `import(std)
import("uuid")
import("bytes")
import("crypto/subtle")

main: (): i32 {
  // All-zero input -> 00000000-0000-4000-8000-000000000000
  zeros: [16]u8
  out: [16]u8
  text: [36]u8
  assert(uuid.uuid_written(uuid.uuid_v4_from_bytes(view(&zeros), span(&out))) == u32(16))
  assert(option_or[u32](uuid.uuid_version(view(&out)), u32(99)) == u32(4))
  assert(option_or[u32](uuid.uuid_variant(view(&out)), u32(99)) == u32(1))
  assert(out[6] == u8(64) && out[8] == u8(128))
  assert(uuid.uuid_written(uuid.uuid_format(span(&text), view(&out), false)) == u32(36))
  assert(bytes.equal(view(&text), str_bytes("00000000-0000-4000-8000-000000000000")))

  // All-0xff input -> ffffffff-ffff-4fff-bfff-ffffffffffff
  ones: [16]u8
  i: u32 = u32(0)
  while i < u32(16) { ones[i] = u8(255); i = i + u32(1) }
  assert(uuid.uuid_written(uuid.uuid_v4_from_bytes(view(&ones), span(&out))) == u32(16))
  assert(option_or[u32](uuid.uuid_version(view(&out)), u32(99)) == u32(4))
  assert(option_or[u32](uuid.uuid_variant(view(&out)), u32(99)) == u32(1))
  assert(out[6] == u8(79) && out[8] == u8(191))
  assert(uuid.uuid_written(uuid.uuid_format(span(&text), view(&out), false)) == u32(36))
  assert(bytes.equal(view(&text), str_bytes("ffffffff-ffff-4fff-bfff-ffffffffffff")))

  // Ramp 0x00..0x0f -> preserves all 122 non-version/non-variant bits.
  ramp: [16]u8
  i = u32(0)
  while i < u32(16) { ramp[i] = u8_trunc_u32(i); i = i + u32(1) }
  assert(uuid.uuid_written(uuid.uuid_v4_from_bytes(view(&ramp), span(&out))) == u32(16))
  assert(option_or[u32](uuid.uuid_version(view(&out)), u32(99)) == u32(4))
  assert(option_or[u32](uuid.uuid_variant(view(&out)), u32(99)) == u32(1))
  assert(out[6] == u8(70) && out[8] == u8(136))
  assert(uuid.uuid_written(uuid.uuid_format(span(&text), view(&out), false)) == u32(36))
  assert(bytes.equal(view(&text), str_bytes("00010203-0405-4607-8809-0a0b0c0d0e0f")))
  parsed: [16]u8
  assert(uuid.uuid_written(uuid.uuid_parse(span(&parsed), view(&text))) == u32(16))
  assert(uuid.uuid_equal(view(&parsed), view(&out)))

  // Reject wrong input lengths (0, 1, 15, 17, 32) and short destination (0, 15)
  // without mutating the destination buffer.
  long_in: [32]u8
  sentinel: [16]u8
  i = u32(0)
  while i < u32(16) { sentinel[i] = u8(90); i = i + u32(1) }
  true ? {
    lv: []u8 = view(&long_in)
    assert(uuid.uuid_failure(uuid.uuid_v4_from_bytes(subslice(lv, u32(0), u32(0)), span(&sentinel))) == u32(1))
    assert(uuid.uuid_failure(uuid.uuid_v4_from_bytes(subslice(lv, u32(0), u32(1)), span(&sentinel))) == u32(1))
    assert(uuid.uuid_failure(uuid.uuid_v4_from_bytes(subslice(lv, u32(0), u32(15)), span(&sentinel))) == u32(1))
    assert(uuid.uuid_failure(uuid.uuid_v4_from_bytes(subslice(lv, u32(0), u32(17)), span(&sentinel))) == u32(1))
    assert(uuid.uuid_failure(uuid.uuid_v4_from_bytes(lv, span(&sentinel))) == u32(1))
    assert(uuid.uuid_failure(uuid.uuid_v4_from_bytes(view(&ramp), span(&sentinel)[u32(0):u32(0)])) == u32(3))
    assert(uuid.uuid_failure(uuid.uuid_v4_from_bytes(view(&ramp), span(&sentinel)[u32(0):u32(15)])) == u32(3))
  }
  i = u32(0)
  while i < u32(16) { assert(sentinel[i] == u8(90)); i = i + u32(1) }
  subtle.zero(span(&ramp))
  42
}
`
	runHashProgram(t, "wave7_uuid_v4_from_bytes", pure)

	// OS-entropy-backed UUID v4 generation at the hosted edge.
	hosted := `package main
import(std)
import("uuid")
import("entropynative")
import("crypto/subtle")

main: (): i32 {
  raw1: [16]u8
  raw2: [16]u8
  id1: [16]u8
  id2: [16]u8
  assert(entropynative.entropynative_fill(span(&raw1)))
  assert(entropynative.entropynative_fill(span(&raw2)))
  assert(uuid.uuid_written(uuid.uuid_v4_from_bytes(view(&raw1), span(&id1))) == u32(16))
  assert(uuid.uuid_written(uuid.uuid_v4_from_bytes(view(&raw2), span(&id2))) == u32(16))
  subtle.zero(span(&raw1))
  subtle.zero(span(&raw2))
  assert(option_or[u32](uuid.uuid_version(view(&id1)), u32(99)) == u32(4))
  assert(option_or[u32](uuid.uuid_variant(view(&id1)), u32(99)) == u32(1))
  assert(option_or[u32](uuid.uuid_version(view(&id2)), u32(99)) == u32(4))
  assert(option_or[u32](uuid.uuid_variant(view(&id2)), u32(99)) == u32(1))
  assert(!uuid.uuid_is_nil(view(&id1)) && !uuid.uuid_is_nil(view(&id2)))
  assert(!uuid.uuid_equal(view(&id1), view(&id2)))
  42
}
`
	root := writeModule(t, map[string]string{
		"oak.mod":  "module example.com/wave7_uuid_entropy\noak 0.1.0\n",
		"main.oak": hosted,
	})
	code, abnormal := buildPackageAndRun(t, New().WithPackageDir(root))
	if abnormal || code != 42 {
		t.Fatalf("hosted uuid v4 entropy program exited (%d, abnormal=%v), want 42", code, abnormal)
	}
}

// TestE2EWave7StdlibStringsLinearPrefixAndSearch verifies O(N) prefix-stripping
// via str_from_utf8 + strings.match_at/bytes.has_prefix on a 200 KB buffer and
// O(N) text_replace / text_split on hostile periodic inputs while keeping full
// UTF-8 validation contracts intact.
func TestE2EWave7StdlibStringsLinearPrefixAndSearch(t *testing.T) {
	program := `package main
import("strings")
import("bytes")

main: (): i32 {
  // 200,000 leading '/' followed by "ok": strip every '/' in O(N) total work
  // using a single UTF-8 validation (str_from_utf8) + strings.match_at.
  buf: [200002]u8
  i: u32 = u32(0)
  while i < u32(200000) { buf[i] = u8(47); i = i + u32(1) }
  buf[200000] = u8(111)
  buf[200001] = u8(107)
  bv: []u8 = view(&buf)
  s: string = str_from_utf8(bv)
  at: u32 = u32(0)
  while strings.match_at(s, "/", at) {
    at = at + u32(1)
  }
  assert(at == u32(200000))
  assert(strings.match_at(s, "ok", at))
  assert(strings.has_prefix(s, "/"))
  assert(strings.has_suffix(s, "ok"))

  // Same linear loop using bytes.has_prefix on the already-validated slice.
  at2: u32 = u32(0)
  slash: [1]u8 = [1]u8{ u8(47) }
  while bytes.has_prefix(bv[at2:len(bv)], view(&slash)) {
    at2 = at2 + u32(1)
  }
  assert(at2 == u32(200000))

  // Hostile periodic text_replace and text_split (linear via Two-Way).
  hay: [20000]u8
  needle: [5001]u8
  i = u32(0)
  while i < u32(20000) { hay[i] = u8(97); i = i + u32(1) }
  hay[19999] = u8(98)
  i = u32(0)
  while i < u32(5000) { needle[i] = u8(97); i = i + u32(1) }
  needle[5000] = u8(98)
  repl: [2]u8 = [2]u8{ u8(88), u8(89) }
  out: [20000]u8
  written: u32 = strings.text_result_value(strings.text_replace(span(&out), view(&hay), view(&needle), view(&repl)))
  assert(written == u32(15001))
  assert(out[14998] == u8(97) && out[14999] == u8(88) && out[15000] == u8(89))

  parts: [4]strings.TextRange
  nparts: u32 = strings.text_result_value(strings.text_split(span(&parts), view(&hay), view(&needle)))
  assert(nparts == u32(2))
  assert(parts[0].start == u32(0) && parts[0].end == u32(14999))
  assert(parts[1].start == u32(20000) && parts[1].end == u32(20000))
  42
}
`
	root := writeModule(t, map[string]string{
		"oak.mod":  "module example.com/wave7_strings_linear\noak 0.1.0\n",
		"main.oak": program,
	})
	code, abnormal := buildPackageAndRun(t, New().WithPackageDir(root))
	if abnormal || code != 42 {
		t.Fatalf("linear strings program exited (%d, abnormal=%v), want 42", code, abnormal)
	}
}
