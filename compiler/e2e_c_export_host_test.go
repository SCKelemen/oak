package compiler

import (
	"strings"
	"testing"
)

// The programs that showed what an export under a host's symbol does
// (export_host.go; docs/spec/92-ffi.md section 2.9.3; library request
// D73). Each exports one function under a symbol the generated C names in
// one of the three ways, and tells by its exit status whether the host's
// function did its work: 42 when it did, 7 when it did not. `oak vet`
// accepted each, every command built each, and each gave 7:
//
//   - the label: the host boundary binds the host's write by an assembler
//     label, and the label was the export, which writes nothing;
//   - the call: the entropy shim calls getentropy, and the call reached
//     the export, which fills nothing and says it did;
//   - the C compiler's own call: no text of the unit names bzero or
//     memset; the C compiler calls one where the unit clears an array of
//     8,192 bytes, and the export clears nothing.
//
// Each is now refused where it is emitted, and under a symbol nobody
// names each gives 42: the twin is the program, built and run.

const hostExportWrite = `package main

import("host")

export("SYMBOL") pub zq_own: (zq_x: u32): u32 = zq_x + 40

zq_say: (zq_bytes: []u8): i64 = host.host_write(host.host_stdout(), zq_bytes)

main: (): i32 {
  zq_text: []u8 = str_bytes("OK\n")
  zq_say(zq_text) == i64(3) ? i32(42) | i32(7)
}
`

const hostExportEntropy = `package main

import("host")
import("entropynative")

export("SYMBOL") pub zq_own: (zq_p: c.Ptr, zq_n: c.Size): c.Int = c.Int(i32(0))

zq_fill: (zq_dst: [*]u8): Bool effects { Host.Entropy } = entropynative.entropynative_fill(zq_dst)

main: (): i32 {
  zq_text: []u8 = str_bytes("OK\n")
  _ = host.host_write(host.host_stdout(), zq_text)
  zq_buf: [32]u8
  zq_ok: Bool = zq_fill(span(&zq_buf))
  zq_sum: u32 = u32(0)
  zq_i: u32 = u32(0)
  while zq_i < u32(32) {
    zq_sum = zq_sum + u32(zq_buf[zq_i])
    zq_i = zq_i + u32(1)
  }
  zq_ok && zq_sum != u32(0) ? i32(42) | i32(7)
}
`

// hostExportFill declares an array, dirties the stack where the array
// stood, and declares another: the second reads zero only if it was
// cleared. The arrays are handed to the host's write on a descriptor it
// refuses, so that the C compiler keeps them in storage.
const hostExportFill = `package main

import("host")

export("SYMBOL") pub zq_own: DECLARATION

zq_dirty: (zq_seed: u8): u32 {
  zq_buf: [8192]u8
  zq_i: u32 = u32(0)
  while zq_i < u32(8192) {
    zq_buf[zq_i] = zq_seed
    zq_i = zq_i + u32(1)
  }
  _ = host.host_write(i64(0) - i64(1), view(&zq_buf))
  u32(zq_buf[u32(7)]) + u32(zq_buf[u32(8000)])
}

zq_clean: (zq_at: u32): u32 {
  zq_buf: [8192]u8
  _ = host.host_write(i64(0) - i64(1), view(&zq_buf))
  u32(zq_buf[zq_at]) + u32(zq_buf[u32(8191) - zq_at])
}

main: (): i32 {
  zq_text: []u8 = str_bytes("OK\n")
  zq_n: i64 = host.host_write(host.host_stdout(), zq_text)
  zq_d: u32 = zq_dirty(u8(255))
  zq_c: u32 = zq_clean(u32_trunc_u64(u64_bits_i64(zq_n)))
  zq_d == u32(510) && zq_c == u32(0) ? i32(42) | i32(7)
}
`

func TestE2EAnExportUnderAHostsSymbolIsRefusedAndItsTwinRuns(t *testing.T) {
	for _, c := range []struct {
		name, source, symbol, title string
	}{
		{"label", hostExportWrite, "write", `export symbol "write" is a function of the host that the generated C calls`},
		{"call", hostExportEntropy, "getentropy", `export symbol "getentropy" is a function of the host that the generated C calls`},
		{"clear", strings.Replace(hostExportFill, "DECLARATION", "(zq_p: c.Ptr, zq_n: c.Size): () { }", 1), "bzero",
			`export symbol "bzero" is a function the C compiler may call on its own`},
		{"fill", strings.Replace(hostExportFill, "DECLARATION", "(zq_a: c.Ptr, zq_c: c.Int, zq_l: c.Size): c.Ptr = zq_a", 1), "memset",
			`export symbol "memset" is a function the C compiler may call on its own`},
	} {
		_, err := emitModule(t, strings.Replace(c.source, "SYMBOL", c.symbol, 1), nil)
		diagnostics := hostExportRefusals(t, err)
		if len(diagnostics) != 1 || !strings.Contains(diagnostics[0].PlainText(), c.title) {
			t.Errorf("%s: the export of %s is refused as\n%v", c.name, c.symbol, err)
		}
		twin := moduleOf(t, strings.Replace(c.source, "SYMBOL", "zq_twin_symbol", 1))
		written, code, abnormal := buildAndRunFrom(t, "host_export_"+c.name, twin)
		if abnormal || code != 42 || written != "OK\n" {
			t.Errorf("%s: under a symbol nobody names the program exits (%d, abnormal=%v) and writes %q, want 42 and \"OK\\n\"", c.name, code, abnormal, written)
		}
	}
}
