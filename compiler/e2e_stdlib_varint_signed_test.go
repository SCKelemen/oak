package compiler

import (
	"bytes"
	"context"
	"encoding/binary"
	"math"
	"math/rand"
	"os/exec"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/stdlib"
)

// Input records carry a length and up to eleven wire bytes. Decode starts at
// one so a byte count cannot accidentally pass as an absolute next cursor.
const signedVarintDriver = `package main
import("endian")
import("host")
import("stream")
import("streamnative")
import("varint")

read_input: (dst: [*]u8): stream.Transfer effects { Host.Read } =
  streamnative.streamnative_read(streamnative.streamnative_stdin(), dst)

main: (): i32 {
  frame: [12]u8
  while true {
    read: stream.Progress = stream.read_full(read_input, span(&frame))
    !stream.complete(read) ? { return read.status ? | .End => { read.done == u32(0) ? i32(0) | i32(1) } | _ => i32(1) }
    frame[0] > u8(11) ? { return i32(2) }
    out: [22]u8
    src: []u8 = view(&frame)[u32(0):u32(1) + u32(frame[0])]
    varint.varint_decode_signed(src, u32(1)) ?
      | .Err(reason) => { out[0] = reason ? | .Truncated => u8(1) | .Overlong => u8(2) | _ => u8(3) }
      | .Ok(item) => {
        endian.write_u64_le(span(&out), u32(1), u64_bits_i64(item.value))
        out[9] = u8_trunc_u32(item.next)
        out[10] = u8_trunc_u32(varint.varint_size_signed(item.value))
        out[11] = u8_trunc_u32(varint.varint_written(varint.varint_encode_signed(span(&out), u32(12), item.value)))
      }
    !host.host_write_all(host.host_stdout(), view(&out)) ? { return i32(3) }
  }
  0
}`

func TestE2EStdlibVarintSignedWire(t *testing.T) {
	cases := [][]byte{nil, {0x80}, {0x80, 0}, {0x81, 0}, {0x81, 0x80, 0}, {0, 0xff}}
	addValue := func(v int64) { cases = append(cases, binary.AppendVarint(nil, v)) }
	for _, v := range []int64{math.MinInt64, math.MinInt64 + 1, -1, 0, 1, math.MaxInt64 - 1, math.MaxInt64} {
		addValue(v)
	}
	for bit := 6; bit < 63; bit += 7 {
		edge := int64(1) << bit
		for delta := int64(-1); delta <= 1; delta++ {
			addValue(edge + delta)
			addValue(-edge + delta)
		}
	}
	// Every possible tenth byte, both at end of input and with trailing data.
	for b := range 256 {
		wire := append(bytes.Repeat([]byte{0xff}, 9), byte(b))
		cases = append(cases, wire, append(bytes.Clone(wire), 0))
	}
	rng := rand.New(rand.NewSource(7140))
	for range 4096 {
		addValue(int64(rng.Uint64()) >> rng.Intn(64))
		wire := make([]byte, rng.Intn(12))
		for i := range wire {
			wire[i] = byte(rng.Intn(256))
		}
		cases = append(cases, wire)
	}

	var input bytes.Buffer
	var want [][22]byte
	for _, wire := range cases {
		var frame [12]byte
		frame[0] = byte(len(wire))
		copy(frame[1:], wire)
		input.Write(frame[:])

		var result [22]byte
		v, n := binary.Varint(wire)
		canonical := binary.AppendVarint(nil, v)
		switch {
		case n == 0 && len(wire) < binary.MaxVarintLen64:
			result[0] = 1 // An extension can still complete this prefix.
		case n <= 0 || !bytes.Equal(wire[:n], canonical):
			result[0] = 2 // Oak requires the shortest spelling.
		default:
			binary.LittleEndian.PutUint64(result[1:], uint64(v))
			result[9], result[10], result[11] = byte(n+1), byte(n), byte(n)
			copy(result[12:], canonical)
		}
		want = append(want, result)
	}

	for _, tc := range []struct{ name, old, replacement string }{
		{name: "reference"},
		{"unsigned_size", "varint_size(zigzag_encode(value))", "varint_size(u64_bits_i64(value))"},
		{"drop_sign_bit", "u64(0) - (value & u64(1))", "u64(0)"},
		{"wait_for_extra_byte", "lead > u32(1) ? { failed = true; overlong = true }", "lead > u32(1) ? { failed = true; overlong = lead < u32(128) }"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			files := map[string]string{"oak.mod": "module example.com/wire\noak 0.1.0\n", "main.oak": signedVarintDriver}
			if tc.old != "" {
				body := stdlib.Packages["varint"]
				if strings.Count(body, tc.old) != 1 {
					t.Fatalf("expected one occurrence of %q", tc.old)
				}
				files["varint/varint.oak"] = strings.Replace(body, tc.old, tc.replacement, 1)
				files["main.oak"] = strings.Replace(signedVarintDriver, `import("varint")`, `import("example.com/wire/varint")`, 1)
			}
			bin := buildE2EBinary(t, "varint", New().WithPackageDir(writeModule(t, files)))
			ctx, cancel := context.WithTimeout(t.Context(), runDeadline)
			defer cancel()
			cmd := exec.CommandContext(ctx, bin)
			cmd.Stdin = bytes.NewReader(input.Bytes())
			got, err := cmd.Output()
			if err != nil || len(got) != len(want)*len(want[0]) {
				t.Fatalf("received %d result bytes for %d frames, err %v", len(got), len(want), err)
			}
			for i, expected := range want {
				actual := got[i*len(expected):][:len(expected)]
				if !bytes.Equal(actual, expected[:]) {
					if tc.old != "" {
						return
					}
					t.Fatalf("wire %x: got %x, want %x", cases[i], actual, expected)
				}
			}
			if tc.old != "" {
				t.Fatal("mutant survived")
			}
			t.Logf("matched %d wire cases", len(want))
		})
	}
}
