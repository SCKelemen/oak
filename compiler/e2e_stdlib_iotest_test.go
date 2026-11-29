package compiler

import (
	"bytes"
	"errors"
	"fmt"
	"io"
	"strings"
	"testing"
	"testing/iotest"

	"github.com/SCKelemen/oak/stdlib"
)

func TestE2EStdlibScriptedStreams(t *testing.T) {
	const prefix = `package main
import("stream")
import("testing/iotest")

fill: (s: [*]iotest.Script, plan: []stream.Transfer, input: []u8, dst: [*]u8): stream.Progress =
  stream.read_full(fn(part: [*]u8): stream.Transfer = iotest.read(s, plan, input, part), dst)

main: (): i32 {
  input: []u8 = str_bytes("A\x00\xffB")
  dst: [8]u8
  source: [1]iotest.Script
  singles: [5]stream.Transfer
  i: u32 = 0
  while i < len(singles) { singles[i] = stream.ready(u32(1)); i = i + u32(1) }
  t: stream.Transfer = stream.ready(u32(0))
`
	var source strings.Builder
	source.WriteString(prefix)
	// Compare every callback to Go, including the byte value and sticky EOF.
	r := iotest.OneByteReader(bytes.NewReader([]byte{'A', 0, 255, 'B'}))
	var dst [8]byte
	for range 6 {
		n, err := r.Read(dst[:])
		if err != nil && !errors.Is(err, io.EOF) {
			t.Fatal(err)
		}
		fmt.Fprintln(&source, "  t = iotest.read(span(&source), view(&singles), input, span(&dst))")
		fmt.Fprintf(&source, "  t.count != u32(%d) || stream.is_ready(t.status) != %t || dst[0] != u8(%d) ? { return i32(1) }\n", n, err == nil, dst[0])
	}
	source.WriteString(`  local: [1]iotest.Script
  batch: stream.Progress = fill(span(&local), view(&singles), input, span(&dst))
  batch.done != u32(4) || local[0].step != u32(5) || dst[2] != u8(255) ? { return i32(1) }
  sink: [1]iotest.Script
  stops: [2]stream.Transfer = [stream.blocked(u32(1)), stream.ended(u32(2))]
  t = iotest.write(span(&sink), view(&stops), span(&dst), input)
  blocked: Bool = t.status ? | .Blocked => true | _ => false
  !blocked || t.count != u32(1) || dst[0] != u8(65) ? { return i32(1) }
  t = iotest.write(span(&sink), view(&stops), span(&dst), input[u32(1):len(input)])
  ended: Bool = t.status ? | .End => true | _ => false
  !ended || t.count != u32(2) || dst[1] != u8(0) || dst[2] != u8(255) ? { return i32(1) }
  t = iotest.write(span(&sink), view(&stops), span(&dst), input)
  sink[0].position == u32(3) && t.count == u32(0) ? i32(0) | i32(1)
}`)
	for _, tc := range []struct{ name, old, replacement string }{
		{name: "go_reference"},
		{"repeat_step", "state[0].step + u32(1)", "state[0].step"},
		{"lose_eof", "state[0].ended ? { return", "false ? { return"},
		{"overwrite_prefix", "capture[start:state[0].position]", "capture[u32(0):t.count]"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			files := map[string]string{"oak.mod": "module example.com/scripted\noak 0.1.0\n", "main.oak": source.String()}
			want := 0
			if tc.old != "" {
				body := stdlib.Packages["testing/iotest"]
				if strings.Count(body, tc.old) != 1 {
					t.Fatalf("expected a single mutation site for %q", tc.old)
				}
				files["iotest/iotest.oak"] = strings.Replace(body, tc.old, tc.replacement, 1)
				files["main.oak"] = strings.Replace(source.String(), `import("testing/iotest")`, `import("example.com/scripted/iotest")`, 1)
				want = 1
			}
			dir := writeModule(t, files)
			comp := New().WithPackageDir(dir)
			if tc.old == "" {
				c, err := comp.EmitC().Get()
				if err != nil {
					t.Fatal(err)
				}
				for _, alloc := range []string{"malloc(", "calloc(", "realloc("} {
					if strings.Contains(c, alloc) {
						t.Fatalf("scripted streams emitted %s", alloc)
					}
				}
			}
			if got := interpretModule(t, dir); got != int64(want) {
				t.Fatalf("interpreter exited %d, want %d", got, want)
			}
			if got, abnormal := buildPackageAndRun(t, comp); abnormal || got != want {
				t.Fatalf("compiled fixture exited %d, abnormal %v, want %d", got, abnormal, want)
			}
		})
	}
}

func TestE2ERecordSpanCaptureGuards(t *testing.T) {
	tests := []struct{ name, code, diagnostic string }{
		{"writable_alias", `Record: type = struct { value: u32 }
both: (fn_: (u32) -> u32, other: [*]Record): u32 = fn_(other[0].value)
main: (): i32 {
  store: [1]Record
  held: [*]Record = span(&store)
  _ = both(fn(n: u32): u32 { held[0].value = n; n }, span(&store))
  0
}`, "OAK-B"},
		{"owned_field", `Record: type = struct { value: u32, owned: Buffer[u8] }
call: (f: (u32) -> u32): u32 = f(u32(1))
access: (held: []Record): u32 = call(fn(n: u32): u32 = held[0].value + n)
main: (): i32 = 0`, "Buffer[T] is an owner"},
		{"packed_element", `Record: type = struct(packed) { value: u32 }
call: (f: (u32) -> u32): u32 = f(u32(1))
access: (held: []Record): u32 = call(fn(n: u32): u32 = held[0].value + n)
main: (): i32 = 0`, "OAK-T0401"},
		{"escape", `Record: type = struct { value: u32 }
keep: (f: (u32) -> u32): (u32) -> u32 = f
access: (held: [*]Record): (u32) -> u32 = keep(fn(n: u32): u32 = held[0].value + n)
main: (): i32 = 0`, "OAK-T0401"},
	}
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			_, err := New().WithPackageDir(closureModule(t, "package main\n"+tc.code)).Check().Get()
			if err == nil || !strings.Contains(err.Error(), tc.diagnostic) {
				t.Fatalf("wanted %s, got %v", tc.diagnostic, err)
			}
		})
	}
}
