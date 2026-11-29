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

func TestE2EStdlibStreamLimitedAccounting(t *testing.T) {
	const program = `package main
import("stream")

source: (part: [*]u8): stream.Transfer {
  part[0] = u8(8)
  stream.failed(u32(1), i32(-9))
}
main: (): i32 {
  left: [1]u64 = [2]
  dst: [8]u8
  offered: u32 = 2
  t: stream.Transfer = stream.read_limited(span(&left), fn(part: [*]u8): stream.Transfer {
    len(part) == offered ? source(part) | stream.ended(u32(0))
  }, span(&dst))
  ok: Bool = t.status ? | .Failed => t.cause == i32(-9) | _ => false
  ok && left[0] == u64(1) && t.count == u32(1) && dst[0] == u8(8) ? i32(0) | i32(1)
}`
	for _, tc := range []struct{ name, old, replacement string }{
		{name: "reference"},
		{"bypass_limit", "bounded_request(remaining[0], len(dst))", "len(dst)"},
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
						t.Fatalf("limited reader emitted %s", alloc)
					}
				}
			}
			if got := interpretModule(t, dir); got != int64(want) {
				t.Fatalf("interpreter exited %d, want %d", got, want)
			}
			if got, abnormal := buildPackageAndRun(t, comp); abnormal || got != want {
				t.Fatalf("compiled reader exited %d, abnormal %v, want %d", got, abnormal, want)
			}
		})
	}
}
