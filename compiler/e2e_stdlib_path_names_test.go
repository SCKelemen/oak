package compiler

import (
	"bytes"
	"context"
	"encoding/binary"
	"io/fs"
	"math/rand"
	"os/exec"
	"path"
	"path/filepath"
	"runtime"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/stdlib"
)

// Framing lets the oracle send arbitrary bytes, including invalid UTF-8 and NUL.
const pathNameDriver = `package main
import("endian")
import("host")
import("path")
import("stream")
import("streamnative")

read_input: (dst: [*]u8): stream.Transfer effects { Host.Read } =
  streamnative.streamnative_read(streamnative.streamnative_stdin(), dst)

put_offset: (dst: [*]u8, at: u32, value: u32): () {
  assert(endian.write_u16_be(dst, at, u16_trunc_u32(value)) ? | .Ok(n) => n == u32(2) | .Err(_) => false)
}

main: (): i32 {
  header: [2]u8
  storage: [65535]u8
  result: [7]u8
  while true {
    h: stream.Progress = stream.read_full(read_input, span(&header))
    !stream.complete(h) ? { return h.status ? | .End => { h.done == u32(0) ? i32(0) | i32(1) } | _ => i32(1) }
    n: u32 = u32(header[0]) * u32(256) + u32(header[1])
    !stream.complete(stream.read_full(read_input, span(&storage)[u32(0):n])) ? { return i32(2) }
    src: []u8 = view(&storage)[u32(0):n]
    result[0] = (path.path_is_local(src) ? u8(1) | u8(0)) + (path.path_valid_fs_name(src) ? u8(2) | u8(0))
    split: path.PathSplit = path.path_split(src)
    base: path.PathRange = path.path_base(src)
    assert(split.dir.start == u32(0) && split.dir.end == split.file.start && split.file.end == n)
    put_offset(span(&result), u32(1), split.file.start)
    put_offset(span(&result), u32(3), base.start)
    put_offset(span(&result), u32(5), base.end)
    !host.host_write_all(host.host_stdout(), view(&result)) ? { return i32(3) }
  }
  0
}`

func TestE2EStdlibPathNames(t *testing.T) {
	names := []string{"", ".", "..", "a/../b", "/root", "\xff", "a\x00b", "nested/目录", strings.Repeat("a/", 16380) + strings.Repeat("../", 10920), strings.Repeat("a", 65535)}
	var walk func(string, int)
	walk = func(prefix string, left int) {
		names = append(names, prefix)
		if left > 0 {
			for _, b := range []byte{'/', '.', 'a', 0xff} {
				walk(prefix+string([]byte{b}), left-1)
			}
		}
	}
	walk("", 5)
	rng := rand.New(rand.NewSource(5751))
	elements := []string{"", ".", "..", "...", "x", "资料", "🦫", "a:b", `a\b`, "\x00", "\xff", "\xc0\xaf"}
	for range 4096 {
		parts := make([]string, 1+rng.Intn(16))
		for i := range parts {
			parts[i] = elements[rng.Intn(len(elements))]
		}
		names = append(names, strings.Join(parts, "/"))
	}
	// Vary the final separator on either side of a SIMD block boundary,
	// including several separators and trailing runs.
	for _, n := range []int{15, 16, 17, 31, 32, 33, 64, 65, 257, 1025} {
		for tail := 0; tail < n; tail++ {
			name := strings.Repeat("a", n-tail-1) + "/" + strings.Repeat("b", tail)
			names = append(names, name, "/"+name+"//")
		}
	}
	var input bytes.Buffer
	const recordSize = 7 // flags, split offset, base start, base end
	want := make([][recordSize]byte, len(names))
	for i, name := range names {
		input.Write(binary.BigEndian.AppendUint16(nil, uint16(len(name))))
		input.WriteString(name)
		// On hosts with a different native path grammar, keep the slash oracle.
		local := filepath.IsLocal(name)
		if runtime.GOOS == "windows" || runtime.GOOS == "plan9" {
			clean := path.Clean(name)
			local = name != "" && !path.IsAbs(name) && clean != ".." && !strings.HasPrefix(clean, "../")
		}
		if local {
			want[i][0] |= 1
		}
		if fs.ValidPath(name) {
			want[i][0] |= 2
		}
		dir, _ := path.Split(name)
		base := path.Base(name)
		end := len(strings.TrimRight(name, "/"))
		switch {
		case name == "":
			base = "" // Oak returns a range into the original bytes.
		case end == 0:
			end = 1 // Select the first slash for the root.
		}
		binary.BigEndian.PutUint16(want[i][1:3], uint16(len(dir)))
		binary.BigEndian.PutUint16(want[i][3:5], uint16(end-len(base)))
		binary.BigEndian.PutUint16(want[i][5:7], uint16(end))
	}
	for _, tc := range []struct{ name, old, replacement string }{
		{name: "reference"}, {name: "portable"},
		{"rooted_is_local", "len(src) == u32(0) || path_is_abs(src)", "len(src) == u32(0)"},
		{"ignore_parent", "| .Parent => depth - i64(1)", "| .Parent => depth"},
		{"short_misses_first", "while end > u32(0) && src[end - u32(1)] !=", "while end > u32(1) && src[end - u32(1)] !="},
		{"first_slash", "bytes.find_last(src, u8(47))", "bytes.find(src, u8(47))"},
		{"keep_trailing_slash", "path_file_start(src[u32(0):end])", "path_file_start(src)"},
		{"skip_utf8", "ordinary && is_valid_utf8(src)", "ordinary"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			files := map[string]string{"oak.mod": "module example.com/names\noak 0.1.0\n", "main.oak": pathNameDriver}
			if tc.old != "" {
				body := stdlib.Packages["path"]
				if strings.Count(body, tc.old) != 1 {
					t.Fatalf("expected one occurrence of %q", tc.old)
				}
				files["main.oak"] = strings.Replace(pathNameDriver, `import("path")`, `import("example.com/names/path")`, 1)
				files["path/path.oak"] = strings.Replace(body, tc.old, tc.replacement, 1)
			}
			var flags []string
			if tc.name == "portable" {
				flags = append(flags, "-DOAK_PORTABLE_INTRINSICS")
			}
			bin := buildE2EBinary(t, "names", New().WithPackageDir(writeModule(t, files)), flags...)
			ctx, cancel := context.WithTimeout(t.Context(), runDeadline)
			defer cancel()
			cmd := exec.CommandContext(ctx, bin)
			cmd.Stdin = bytes.NewReader(input.Bytes())
			got, err := cmd.Output()
			if err != nil || len(got) != len(want)*recordSize {
				t.Fatalf("classify %d paths: received %d bytes, err %v", len(want), len(got), err)
			}
			for i, expected := range want {
				record := got[i*recordSize : (i+1)*recordSize]
				if !bytes.Equal(record, expected[:]) {
					if tc.old != "" {
						return
					}
					t.Fatalf("path %q: record %x, want %x", names[i], record, expected)
				}
			}
			if tc.old != "" {
				t.Fatal("mutation survived the Go comparison")
			}
			t.Logf("matched Go on %d paths", len(want))
		})
	}
}
