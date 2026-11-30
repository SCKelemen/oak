package compiler

import (
	"bytes"
	"context"
	"encoding/binary"
	"io"
	"math"
	"math/rand"
	"os/exec"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/stdlib"
)

// Each request supplies the operation, window lengths, offset and payload.
// Return the count, status, and every destination byte including both guards.
const positionedDriver = `package main
import("endian")
import("host")
import("stream")
import("streamnative")

input: (dst: [*]u8): stream.Transfer effects { Host.Read } =
  streamnative.streamnative_read(streamnative.streamnative_stdin(), dst)

main: (): i32 {
  record: [75]u8
  result: [68]u8
  while true {
    p: stream.Progress = stream.read_full(input, span(&record))
    !stream.complete(p) ? { return p.status ? | .End => { p.done == u32(0) ? i32(0) | i32(1) } | _ => i32(1) }
    source: []u8 = view(&record)[u32(11):u32(11) + u32(record[1])]
    offset: u64 = endian.read_u64_be(view(&record), u32(3)) ? | .Ok(n) => n | .Err(_) => u64(0)
    i: u32 = 0
    while i < len(result) { result[i] = u8(165); i = i + u32(1) }
    end: u32 = u32(3) + u32(record[2])
    t: stream.Transfer = record[0] == u8(0) ?
      stream.read_at(source, span(&result)[u32(3):end], offset) |
      stream.write_at(span(&result)[u32(3):end], source, offset)
    result[0] = u8_trunc_u32(t.count)
    result[1] = t.status ? | .Ready => u8(0) | .End => u8(1) | _ => u8(2)
    assert(t.cause == i32(0))
    !host.host_write_all(host.host_stdout(), view(&result)) ? { return i32(2) }
  }
  0
}`

func TestE2EStdlibStreamPositioned(t *testing.T) {
	var input, want bytes.Buffer
	rng := rand.New(rand.NewSource(1472))
	add := func(op, srcLen, dstLen int, offset uint64) {
		var rec [75]byte
		rec[0], rec[1], rec[2] = byte(op), byte(srcLen), byte(dstLen)
		binary.BigEndian.PutUint64(rec[3:11], offset)
		rng.Read(rec[11:])
		input.Write(rec[:])
		src := rec[11 : 11+srcLen]
		result := bytes.Repeat([]byte{0xa5}, 68)
		dst := result[3 : 3+dstLen]
		n, width := 0, srcLen
		if op == 0 {
			width = dstLen
			// Go's signed API cannot represent the largest Oak offsets.
			if offset <= math.MaxInt64 {
				var err error
				n, err = bytes.NewReader(src).ReadAt(dst, int64(offset))
				if err != nil && err != io.EOF {
					t.Fatal(err)
				}
			}
		} else if offset < uint64(len(dst)) {
			n = copy(dst[offset:], src)
		}
		result[0], result[1] = byte(n), 0
		if n < width {
			result[1] = 1
		}
		want.Write(result)
	}
	for _, offset := range []uint64{0, 1, 15, 16, 31, 32, 63, 64, 65, math.MaxUint32, 1 << 32, 1<<32 + 7, math.MaxUint64} {
		for _, n := range []int{0, 1, 16, 63, 64} {
			for _, m := range []int{0, 1, 16, 63, 64} {
				add(0, n, m, offset)
				add(1, n, m, offset)
			}
		}
	}
	for i := range 4096 {
		offset := uint64(rng.Intn(70))
		if i%4 == 0 {
			offset = rng.Uint64()
		}
		add(rng.Intn(2), rng.Intn(65), rng.Intn(65), offset)
	}
	for _, tc := range []struct{ name, old, replacement string }{
		{name: "reference"},
		{"read_wraps_at_4GiB", "bounded_request(offset, len(src))", "bounded_request(u64(u32_trunc_u64(offset)), len(src))"},
		{"write_wraps_at_4GiB", "bounded_request(offset, len(dst))", "bounded_request(u64(u32_trunc_u64(offset)), len(dst))"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			files := map[string]string{"oak.mod": "module example.com/positioned\n", "main.oak": positionedDriver}
			if tc.old != "" {
				s := stdlib.Packages["stream"]
				if strings.Count(s, tc.old) != 1 {
					t.Fatalf("expected one mutation site %q", tc.old)
				}
				// The input reader keeps its canonical Transfer type.
				files["subject/stream.oak"] = strings.Replace(strings.Replace(s, "package stream", "package subject", 1), tc.old, tc.replacement, 1)
				files["main.oak"] = strings.NewReplacer(
					`import("stream")`, "import(\"stream\")\nimport(\"example.com/positioned/subject\")",
					"t: stream.Transfer", "t: subject.Transfer",
					"stream.read_at(", "subject.read_at(", "stream.write_at(", "subject.write_at(",
				).Replace(positionedDriver)
			}
			bin := buildE2EBinary(t, "positioned", New().WithPackageDir(writeModule(t, files)))
			ctx, cancel := context.WithTimeout(t.Context(), runDeadline)
			defer cancel()
			cmd := exec.CommandContext(ctx, bin)
			cmd.Stdin = bytes.NewReader(input.Bytes())
			got, err := cmd.Output()
			if err != nil || len(got) != want.Len() {
				t.Fatalf("received %d of %d bytes: %v", len(got), want.Len(), err)
			}
			for i, b := range got {
				if b != want.Bytes()[i] {
					if tc.old != "" {
						return
					}
					n := i / 68
					t.Fatalf("case %d, header %x, result byte %d: got %d, want %d", n, input.Bytes()[n*75:n*75+11], i%68, b, want.Bytes()[i])
				}
			}
			if tc.old != "" {
				t.Fatal("offset mutation survived")
			}
			t.Logf("matched %d positioned transfers", want.Len()/68)
		})
	}
}
