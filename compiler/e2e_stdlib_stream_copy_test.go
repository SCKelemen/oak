package compiler

import (
	"bytes"
	"context"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/stdlib"
)

func TestE2EStdlibStreamCopyNative(t *testing.T) {
	binary := buildE2EBinary(t, "streamcopy", New().WithPackageDir(filepath.Join("..", "examples", "io", "streamcopy")))
	input := make([]byte, 3*32768+17)
	for i := range input {
		input[i] = byte(i*73 + i/251)
	}
	for _, tc := range []struct {
		name string
		size int
	}{
		{"empty", 0}, {"short", 13}, {"exact", 32768},
		{"over_buffer", 32769}, {"several_buffers", len(input)},
	} {
		t.Run(tc.name, func(t *testing.T) {
			data := input[:tc.size]
			path := filepath.Join(t.TempDir(), "input.bin")
			if err := os.WriteFile(path, data, 0600); err != nil {
				t.Fatal(err)
			}
			f, err := os.Open(path)
			if err != nil {
				t.Fatal(err)
			}
			defer f.Close()
			var want bytes.Buffer
			if n, err := io.Copy(&want, f); err != nil || n != int64(len(data)) {
				t.Fatalf("Go copy returned %d, %v", n, err)
			}
			if _, err := f.Seek(0, io.SeekStart); err != nil {
				t.Fatal(err)
			}
			ctx, cancel := context.WithTimeout(t.Context(), runDeadline)
			defer cancel()
			cmd := exec.CommandContext(ctx, binary)
			cmd.Stdin = f
			got, err := cmd.Output()
			if err != nil || !bytes.Equal(got, want.Bytes()) {
				t.Fatalf("streamcopy returned %v and %d bytes, want %d matching bytes", err, len(got), want.Len())
			}
		})
	}
	// Descriptor errors exercise the ordinary command's two failure exits.
	path := filepath.Join(t.TempDir(), "descriptors")
	writeOnly, err := os.OpenFile(path, os.O_CREATE|os.O_WRONLY, 0600)
	if err != nil {
		t.Fatal(err)
	}
	defer writeOnly.Close()
	readOnly, err := os.Open(path)
	if err != nil {
		t.Fatal(err)
	}
	defer readOnly.Close()
	for _, tc := range []struct {
		name string
		in   io.Reader
		out  io.Writer
	}{
		{"read_error", writeOnly, io.Discard},
		{"write_error", bytes.NewReader(input), readOnly},
	} {
		t.Run(tc.name, func(t *testing.T) {
			ctx, cancel := context.WithTimeout(t.Context(), runDeadline)
			defer cancel()
			cmd := exec.CommandContext(ctx, binary)
			cmd.Stdin, cmd.Stdout = tc.in, tc.out
			if err := cmd.Run(); cmd.ProcessState == nil || cmd.ProcessState.ExitCode() != 1 {
				t.Fatalf("streamcopy: %v, want exit 1", err)
			}
		})
	}
}

// A native or interpreted one-byte sink distinguishes a slice with the
// wrong start offset, even when the transfer counts and final totals agree.
func TestE2EStdlibStreamCopyTransitions(t *testing.T) {
	const program = `package main
import("stream")

next_byte: u8 = 51
order_ok: Bool = true
last: (dst: [*]u8): stream.Transfer {
  i: u32 = 0
  while i < len(dst) { dst[i] = u8(51) + u8_trunc_u32(i); i = i + u32(1) }
  stream.ended(len(dst))
}
one: (p: []u8): stream.Transfer {
  order_ok = order_ok && p[0] == next_byte
  next_byte = next_byte + u8(1)
  stream.ready(u32(1))
}
over: (dst: [*]u8): stream.Transfer = stream.ready(len(dst) + u32(1))
main: (): i32 {
  b: [1]stream.CopyBuffer[8]
  c: stream.Copy = stream.copy(last, one, span(&b))
  correct: Bool = order_ok && next_byte == u8(59) && c.given == u64(8)
  c = stream.copy(over, one, span(&b))
  correct && c.given == u64(0) && next_byte == u8(59) ? i32(0) | i32(1)
}`
	for _, tc := range []struct{ name, old, replacement string }{
		{name: "reference"},
		{"repeat_prefix", "into(data[lo:hi])", "into(data[u32(0):hi - lo])"},
		{"trust_overcount", "t.count > offered ? failed", "false ? failed"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			files := map[string]string{"oak.mod": "module example.com/transfer\noak 0.1.0\n", "main.oak": program}
			want := 0
			if tc.old != "" {
				body := stdlib.Packages["stream"]
				if strings.Count(body, tc.old) != 1 {
					t.Fatalf("expected one mutation site for %q", tc.old)
				}
				files["main.oak"] = strings.Replace(program, `import("stream")`, `import("example.com/transfer/stream")`, 1)
				files["stream/stream.oak"] = strings.Replace(body, tc.old, tc.replacement, 1)
				want = 1
			}
			dir := writeModule(t, files)
			comp := New().WithPackageDir(dir)
			if tc.old == "" {
				code, err := comp.EmitC().Get()
				if err != nil {
					t.Fatal(err)
				}
				for _, alloc := range []string{"malloc(", "calloc(", "realloc("} {
					if strings.Contains(code, alloc) {
						t.Fatalf("freestanding copy emitted %s", alloc)
					}
				}
				if got := interpretModule(t, dir); got != 0 {
					t.Fatalf("interpreted copy exited %d", got)
				}
			}
			code, abnormal := buildPackageAndRun(t, comp)
			if abnormal || code != want {
				t.Fatalf("compiled copy exited %d (abnormal=%v), want %d", code, abnormal, want)
			}
		})
	}
}
