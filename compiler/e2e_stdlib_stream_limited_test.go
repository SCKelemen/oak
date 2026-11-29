package compiler

import (
	"bytes"
	"context"
	"encoding/binary"
	"errors"
	"fmt"
	"hash/crc32"
	"io"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/stdlib"
)

// The reference streams every frame from a single shared source. A wrong
// read limit consumes the following header and changes subsequent checksums.
func TestE2EStdlibStreamLimitedFrames(t *testing.T) {
	bin := buildE2EBinary(t, "framecrc", New().WithPackageDir(filepath.Join("..", "examples", "io", "framecrc")))
	table := crc32.MakeTable(crc32.Castagnoli)
	var frames []byte
	for _, n := range []int{0, 1, 3, 8191, 8192, 8193, 3*8192 + 7, 0} {
		frames = binary.BigEndian.AppendUint32(frames, uint32(n))
		for i := range n {
			frames = append(frames, byte(i*19+i/251))
		}
	}
	for _, tc := range []struct {
		name string
		data []byte
	}{
		{"empty", nil},
		{"adjacent_frames", frames},
		{"incomplete_header", frames[:len(frames)-1]},
		{"incomplete_body", frames[:len(frames)-5]},
		{"max_length_short_source", []byte{255, 255, 255, 255, 'x'}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			r := bytes.NewReader(tc.data)
			var want strings.Builder
			wantExit := 0
			for r.Len() != 0 {
				var n uint32
				if err := binary.Read(r, binary.BigEndian, &n); err != nil {
					wantExit = 1
					break
				}
				body := &io.LimitedReader{R: r, N: int64(n)}
				h := crc32.New(table)
				if _, err := io.Copy(h, body); err != nil {
					t.Fatal(err)
				}
				if body.N != 0 {
					wantExit = 1
					break
				}
				fmt.Fprintf(&want, "%x\n", h.Sum32())
			}
			ctx, cancel := context.WithTimeout(t.Context(), runDeadline)
			defer cancel()
			cmd := exec.CommandContext(ctx, bin)
			cmd.Stdin = bytes.NewReader(tc.data)
			out, err := cmd.Output()
			var exit *exec.ExitError
			if err != nil && !errors.As(err, &exit) {
				t.Fatal(err)
			}
			if cmd.ProcessState.ExitCode() != wantExit || string(out) != want.String() {
				t.Fatalf("exit %d, output %q; want %d, %q", cmd.ProcessState.ExitCode(), out, wantExit, want.String())
			}
		})
	}
}

// A frame offers all its input to stdout, even when the budget is shorter.
// After the body the encoder emits its unused budget as a one-byte trailer.
func TestE2EStdlibStreamLimitedWrites(t *testing.T) {
	const program = `package main
import("stream")
import("streamnative")

read_stdin: (dst: [*]u8): stream.Transfer effects { Host.Read } =
  streamnative.streamnative_read(streamnative.streamnative_stdin(), dst)
write_stdout: (src: []u8): stream.Transfer effects { Host.Write } =
  streamnative.streamnative_write(streamnative.streamnative_stdout(), src)

main: (): i32 {
  header: [2]u8
  body: [255]u8
  while true {
    h: stream.Progress = stream.read_full(read_stdin, span(&header))
    h.status ? | .End => { h.done == u32(0) ? { return i32(0) } } | _ => {}
    !stream.complete(h) ? { return i32(1) }
    n: u32 = u32(header[1])
    payload: stream.Progress = stream.read_full(read_stdin, span(&body)[u32(0):n])
    !stream.complete(payload) ? { return i32(1) }
    left: [1]u64 = [u64(header[0])]
    pos: u32 = 0
    while pos < n {
      t: stream.Transfer = stream.write_limited(span(&left), write_stdout, view(&body)[pos:n])
      pos = pos + t.count
      t.status ? | .Ready => {} | .End => { left[0] == u64(0) ? { break }; return i32(1) }
        | _ => { return i32(1) }
    }
    header[0] = u8_trunc_u32(u32_trunc_u64(left[0]))
    trailer: stream.Progress = stream.write_all(write_stdout, view(&header)[u32(0):u32(1)])
    !stream.complete(trailer) ? { return i32(1) }
  }
  0
}`
	dir := writeModule(t, map[string]string{"oak.mod": "module example.com/limitedwrite\noak 0.1.0\n", "main.oak": program})
	bin := buildE2EBinary(t, "limitedwrite", New().WithPackageDir(dir))
	var input, want bytes.Buffer
	for quota := 0; quota < 256; quota++ {
		for _, size := range []int{0, max(0, quota-1), quota, min(255, quota+1), 255} {
			payload := make([]byte, size)
			for i := range payload {
				payload[i] = byte(quota + i*19)
			}
			input.Write([]byte{byte(quota), byte(size)})
			input.Write(payload)
			n, err := io.CopyN(&want, bytes.NewReader(payload), int64(quota))
			if err != nil && err != io.EOF {
				t.Fatal(err)
			}
			want.WriteByte(byte(quota) - byte(n))
		}
	}
	ctx, cancel := context.WithTimeout(t.Context(), runDeadline)
	defer cancel()
	cmd := exec.CommandContext(ctx, bin)
	cmd.Stdin = &input
	got, err := cmd.Output()
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(got, want.Bytes()) {
		t.Fatalf("encoded frames differ from Go io.CopyN (got %d bytes, want %d)", len(got), want.Len())
	}
}

func TestE2EStdlibStreamLimitedAccounting(t *testing.T) {
	const program = `package main
import("stream")

source: (part: [*]u8): stream.Transfer {
  part[0] = u8(8)
  stream.failed(u32(1), i32(-9))
}
sink: (part: []u8): stream.Transfer {
  len(part) == u32(2) && part[0] == u8(97) && part[1] == u8(98) ?
    stream.failed(u32(1), i32(-7)) | stream.ended(u32(0))
}
main: (): i32 {
  left: [1]u64 = [2]
  dst: [8]u8
  offered: u32 = 2
  t: stream.Transfer = stream.read_limited(span(&left), fn(part: [*]u8): stream.Transfer {
    len(part) == offered ? source(part) | stream.ended(u32(0))
  }, span(&dst))
  ok: Bool = t.status ? | .Failed => t.cause == i32(-9) | _ => false
  !(ok && left[0] == u64(1) && t.count == u32(1) && dst[0] == u8(8)) ? { return i32(1) }
  left[0] = u64(2)
  t = stream.write_limited(span(&left), sink, str_bytes("abc"))
  ok = t.status ? | .Failed => t.cause == i32(-7) | _ => false
  ok && t.count == u32(1) && left[0] == u64(1) ? i32(0) | i32(1)
}`
	for _, tc := range []struct{ name, old, replacement string }{
		{name: "reference"},
		{"bypass_limit", "bounded_request(remaining[0], len(dst))", "len(dst)"},
		{"bypass_write_limit", "bounded_request(remaining[0], len(src))", "len(src)"},
		{"offer_suffix", "into(src[u32(0):offered])", "into(src[len(src) - offered:len(src)])"},
		{"charge_request", "remaining[0] - u64(t.count)", "remaining[0] - u64(offered)"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			files := map[string]string{"oak.mod": "module example.com/limited\noak 0.1.0\n", "main.oak": program}
			want := 0
			if tc.old != "" {
				body := stdlib.Packages["stream"]
				if strings.Count(body, tc.old) != 1 {
					t.Fatalf("expected one mutation site for %q", tc.old)
				}
				files["main.oak"] = strings.Replace(program, `import("stream")`, `import("example.com/limited/stream")`, 1)
				files["stream/stream.oak"] = strings.Replace(body, tc.old, tc.replacement, 1)
				want = 1
			}
			dir := writeModule(t, files)
			comp := New().WithPackageDir(dir)
			if tc.old == "" {
				c, err := comp.EmitC().Get()
				if err != nil {
					t.Fatal(err)
				}
				for _, alloc := range []string{"malloc(", "realloc(", "calloc("} {
					if strings.Contains(c, alloc) {
						t.Fatalf("limited transfer emitted %s", alloc)
					}
				}
			}
			if got := interpretModule(t, dir); got != int64(want) {
				t.Fatalf("interpreter exited %d, want %d", got, want)
			}
			if got, abnormal := buildPackageAndRun(t, comp); abnormal || got != want {
				t.Fatalf("compiled program exited %d, abnormal %v, want %d", got, abnormal, want)
			}
		})
	}
}
