package compiler

import (
	"bytes"
	"context"
	"encoding/binary"
	"math/rand"
	"os/exec"
	"runtime"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/stdlib"
	"github.com/SCKelemen/oak/target"
)

const byteMatchDriver = `package main
import("bytes")
import("endian")
import("host")
import("stream")
import("streamnative")

input: (dst: [*]u8): stream.Transfer effects { Host.Read } =
  streamnative.streamnative_read(streamnative.streamnative_stdin(), dst)

main: (): i32 {
  header: [7]u8
  backing: [271]u8
  candidate: [271]u8
  out: [1]u8
  while true {
    h: stream.Progress = stream.read_full(input, span(&header))
    !stream.complete(h) ? { return h.status ? | .End => { h.done == u32(0) ? i32(0) | i32(1) } | _ => i32(1) }
    start: u32 = u32(header[2] & u8(15))
    other: u32 = u32(15) - start
    end: u32 = start + u32(header[0])
    stop: u32 = other + u32(header[1])
    !stream.complete(stream.read_full(input, span(&backing)[start:end])) ? { return i32(2) }
    !stream.complete(stream.read_full(input, span(&candidate)[other:stop])) ? { return i32(2) }
    off: u32 = 0
    endian.read_u32_le(view(&header), u32(3)) ? | .Ok(n) => { off = n } | .Err(e) => { return i32(3) }
    src: []u8 = view(&backing)[start:end]
    pattern: []u8 = view(&candidate)[other:stop]
    out[0] = (bytes.has_prefix(src, pattern) ? u8(1) | u8(0)) + (bytes.has_suffix(src, pattern) ? u8(2) | u8(0)) + (bytes.match_at(src, pattern, off) ? u8(4) | u8(0))
    rank: u8 = bytes.order(src, pattern) ? | .Less => u8(0) | .Equal => u8(8) | .Greater => u8(16)
    out[0] = out[0] + rank
    !host.host_write_all(host.host_stdout(), view(&out)) ? { return i32(4) }
  }
  0
}`

func TestE2EStdlibBytesMatch(t *testing.T) {
	var input, want bytes.Buffer
	add := func(src, pattern []byte, off uint32) {
		input.Write([]byte{byte(len(src)), byte(len(pattern)), byte(want.Len() % 16)})
		input.Write(binary.LittleEndian.AppendUint32(nil, off))
		input.Write(src)
		input.Write(pattern)
		var mask byte
		if bytes.HasPrefix(src, pattern) {
			mask |= 1
		}
		if bytes.HasSuffix(src, pattern) {
			mask |= 2
		}
		if uint64(off) <= uint64(len(src)) && bytes.HasPrefix(src[off:], pattern) {
			mask |= 4
		}
		want.WriteByte(mask + byte(bytes.Compare(src, pattern)+1)*8)
	}
	rng := rand.New(rand.NewSource(6341))
	// Put a second difference of the opposite sign immediately after the
	// deciding byte. This distinguishes significance within and across words.
	for n := 7; n <= 17; n++ {
		left := bytes.Repeat([]byte{0x80}, n)
		for j := range left {
			right := bytes.Clone(left)
			right[j] = 0x7f
			if j+1 < n {
				right[j+1] = 0xff
			}
			add(left, right, 0)
			add(right, left, 0)
		}
	}
	for _, n := range []int{0, 1, 2, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 255} {
		src := make([]byte, n)
		rng.Read(src)
		for start := 0; start <= n; start++ {
			for _, width := range []int{0, 1, 16, 33, n - start} {
				part := bytes.Clone(src[start : start+min(width, n-start)])
				add(src, part, uint32(start))
				if len(part) > 0 {
					part[(start+width)%len(part)] ^= 0xff
					add(src, part, uint32(start))
				}
			}
		}
		add(src, nil, uint32(n+1))
		add(src, []byte{0, 255}, ^uint32(0))
		add(src, bytes.Repeat([]byte{0xff}, 255), uint32(n))
	}
	for _, tc := range []struct{ name, old, replacement string }{
		{name: "c"}, {name: "portable"}, {name: "arm64"},
		{"skip_differing_block", "!simd.any_u8x16(simd.xor_u8x16(", "simd.any_u8x16(simd.xor_u8x16("},
		{"order_reversed_bytes", "left[i] < right[i] ? .Less | .Greater", "left[i] < right[i] ? .Greater | .Less"},
		{"order_ignores_tail", "b = order_word(right, limit - u32(8))", "b = a"},
		{"order_ignores_head", "a == b ? {", "true ? {"},
		{"empty_at_end", "range_fits(len(src), offset, len(needle)) ?", "offset < len(src) && range_fits(len(src), offset, len(needle)) ?"},
		{"prefix_from_end", "match_at(src, prefix, u32(0))", "has_suffix(src, prefix)"},
		{"suffix_from_start", "subslice(src, len(src) - len(suffix), len(suffix))", "subslice(src, u32(0), len(suffix))"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			files := map[string]string{"oak.mod": "module example.com/match\n", "main.oak": byteMatchDriver}
			if tc.old != "" {
				body := stdlib.Packages["bytes"]
				if strings.Count(body, tc.old) != 1 {
					t.Fatalf("expected one mutation site for %q", tc.old)
				}
				files["main.oak"] = strings.Replace(byteMatchDriver, `import("bytes")`, `bytes := import("example.com/match/subject")`, 1)
				files["subject/bytes.oak"] = strings.Replace(strings.Replace(body, "package bytes", "package subject", 1), tc.old, tc.replacement, 1)
			}
			var flags []string
			if tc.name == "portable" {
				flags = append(flags, "-DOAK_PORTABLE_INTRINSICS")
			}
			comp := New().WithPackageDir(writeModule(t, files))
			if tc.name == "arm64" {
				// Verify and execute the byte functions. The stream driver supplies
				// the same input and output to every implementation.
				var symbols []string
				for _, name := range []string{"block_equal", "prefix_len", "order_word", "equal", "range_fits", "match_at", "has_prefix", "has_suffix"} {
					symbols = append(symbols, modules.Mangle("bytes", name))
				}
				t.Setenv("OAK_NATIVE_ONLY", strings.Join(symbols, ","))
				comp = comp.WithNativeBodies().WithNativeAsm().WithVerifyFresh()
				if runtime.GOARCH != "arm64" {
					comp = comp.WithTarget(target.Target{Arch: target.ArchArm64, OS: target.OSLinux})
				}
				model, err := comp.SemanticModel().Get()
				if err != nil {
					t.Fatal(err)
				}
				for _, name := range symbols {
					if verdict := model.NativeVerdicts[name]; verdict.Kind != asm.VerdictProven {
						t.Fatalf("%s: expected a translation proof, got %s: %s", name, verdict.Kind, verdict.Message)
					}
				}
				if runtime.GOARCH != "arm64" {
					return // The translation proofs also run on cross-build hosts.
				}
			}
			bin := buildE2EBinary(t, "byte_match", comp, flags...)
			ctx, cancel := context.WithTimeout(t.Context(), runDeadline)
			defer cancel()
			cmd := exec.CommandContext(ctx, bin)
			cmd.Stdin = bytes.NewReader(input.Bytes())
			got, err := cmd.Output()
			if err != nil || len(got) != want.Len() {
				t.Fatalf("received %d of %d results: %v", len(got), want.Len(), err)
			}
			for i, result := range got {
				if result != want.Bytes()[i] {
					if tc.old != "" {
						return
					}
					t.Fatalf("case %d: result bits %03b, want %03b", i, result, want.Bytes()[i])
				}
			}
			if tc.old != "" {
				t.Fatal("mutation survived")
			}
			t.Logf("matched Go on %d records", len(got))
		})
	}
}
