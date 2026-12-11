package compiler

import (
	"bytes"
	"context"
	"math/rand"
	"os/exec"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/stdlib"
)

const lastByteDriver = `package main
import("bytes")
import("host")
import("stream")
import("streamnative")

input: (dst: [*]u8): stream.Transfer effects { Host.Read } =
  streamnative.streamnative_read(streamnative.streamnative_stdin(), dst)

main: (): i32 {
  buf: [272]u8
  header: [3]u8
  out: [1]u8
  while true {
    h: stream.Progress = stream.read_full(input, span(&header))
    !stream.complete(h) ? { return h.status ? | .End => { h.done == u32(0) ? i32(0) | i32(1) } | _ => i32(1) }
    start: u32 = u32(header[0]) + u32(1)
    end: u32 = start + u32(header[1])
    needle: u8 = header[2]
    buf[start - u32(1)] = needle
    buf[end] = needle
    !stream.complete(stream.read_full(input, span(&buf)[start:end])) ? { return i32(2) }
    out[0] = bytes.find_last(view(&buf)[start:end], needle) ? | .Some(i) => u8_trunc_u32(i + u32(1)) | .None => u8(0)
    !host.host_write_all(host.host_stdout(), view(&out)) ? { return i32(3) }
  }
  0
}`

func TestE2EStdlibBytesFindLast(t *testing.T) {
	var input, want bytes.Buffer
	add := func(offset int, src []byte, target byte) {
		input.Write([]byte{byte(offset), byte(len(src)), target})
		input.Write(src)
		want.WriteByte(byte(bytes.LastIndexByte(src, target) + 1))
	}
	// Put a match at each position, with an earlier duplicate, for all
	// alignments and on both sides of the SIMD loop's length thresholds.
	for offset := range 16 {
		for _, n := range []int{0, 1, 15, 16, 17, 31, 32, 33, 63, 64, 65, 129} {
			for pos := -1; pos < n; pos++ {
				src := bytes.Repeat([]byte{0x80}, n)
				if pos >= 0 {
					src[pos/2], src[pos] = 0xff, 0xff
				}
				add(offset, src, 0xff)
			}
		}
	}
	rng := rand.New(rand.NewSource(4727))
	for i := range 4096 {
		src := make([]byte, rng.Intn(256))
		rng.Read(src)
		add(rng.Intn(16), src, byte(i))
	}
	for _, tc := range []struct{ name, old, replacement string }{
		{name: "native"}, {name: "portable"},
		{"skip_candidate", "!simd.any_u8x16(simd.eq_u8x16(simd.load_u8x16(src, end - u32(16)), target))", "simd.any_u8x16(simd.eq_u8x16(simd.load_u8x16(src, end - u32(16)), target))"},
		{"miss_first_byte", "while end > u32(0) && src[end - u32(1)]", "while end > u32(1) && src[end - u32(1)]"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			files := map[string]string{"oak.mod": "module example.com/search\n", "main.oak": lastByteDriver}
			var flags []string
			if tc.name == "portable" {
				flags = append(flags, "-DOAK_PORTABLE_INTRINSICS")
			}
			if tc.old != "" {
				body := stdlib.Packages["bytes"]
				if strings.Count(body, tc.old) != 1 {
					t.Fatalf("expected one mutation site for %q", tc.old)
				}
				files["main.oak"] = strings.Replace(lastByteDriver, `import("bytes")`, `bytes := import("example.com/search/subject")`, 1)
				files["subject/bytes.oak"] = strings.Replace(strings.Replace(body, "package bytes", "package subject", 1), tc.old, tc.replacement, 1)
			}
			bin := buildE2EBinary(t, "last_byte", New().WithPackageDir(writeModule(t, files)), flags...)
			ctx, cancel := context.WithTimeout(t.Context(), runDeadline)
			defer cancel()
			cmd := exec.CommandContext(ctx, bin)
			cmd.Stdin = bytes.NewReader(input.Bytes())
			got, err := cmd.Output()
			if err != nil || len(got) != want.Len() {
				t.Fatalf("received %d of %d results: %v", len(got), want.Len(), err)
			}
			for i, b := range got {
				if b != want.Bytes()[i] {
					if tc.old != "" {
						return
					}
					t.Fatalf("case %d: got index %d, want %d", i, int(b)-1, int(want.Bytes()[i])-1)
				}
			}
			if tc.old != "" {
				t.Fatal("mutation survived")
			}
			t.Logf("matched Go on %d windows", len(got))
		})
	}
}
