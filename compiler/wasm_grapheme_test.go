package compiler

import (
	"encoding/base64"
	"path/filepath"
	"testing"
)

func TestWasmGraphemeConformance(t *testing.T) {
	root := writeModule(t, map[string]string{
		"oak.mod": helloManifest,
		"main.oak": `package main
import("grapheme")
clusters: (src: []u8): u32 = grapheme.grapheme_count(src)
next_break: (src: []u8, at: u32): u32 = grapheme.grapheme_next(src, at)
boundary: (src: []u8, at: u32): Bool = grapheme.grapheme_is_boundary(src, at)
`,
	})
	rows, _ := readGraphemeConformance(t, filepath.Join("..", "stdlib", "testdata", "GraphemeBreakTest-17.0.0.txt"))
	runStorageCompilation(t, New().WithPackageDir(root).WithWasmExports("clusters", "next_break", "boundary"), `
const mem = new Uint8Array(e.memory.buffer);
function check(text, ends, label) {
  const n = text.length, p = mem.length - n;
  mem.set(text, p);
  if (e.clusters(p, n) !== ends.length) throw Error("count: " + label);
  let prev = 0;
  for (const end of ends) {
    if (e.next_break(p, n, prev) !== end) throw Error("next: " + [label, prev]);
    prev = end;
  }
  for (let i = 0; i <= n; i++) {
    if (Boolean(e.boundary(p, n, i)) !== (i === 0 || ends.includes(i))) throw Error("boundary: " + [label, i]);
  }
  if (e.next_break(p, n, n) !== n || e.boundary(p, n, n + 1)) throw Error("end: " + label);
}
const rows = Uint8Array.from(atob("`+base64.StdEncoding.EncodeToString(rows)+`"), c => c.charCodeAt(0));
let i = 0, row = 0;
while (i < rows.length) {
  const n = rows[i++], count = rows[i++];
  check(rows.subarray(i, i + n), rows.subarray(i + n, i + n + count), ++row);
  i += n + count;
}
check([], [], "empty");
check([0xff, 97, 0xcc, 0x81, 0xc0, 0xaf, 98], [1, 4, 5, 6, 7], "invalid UTF-8");
check([0xf0, 0x9f, 0x87], [1, 2, 3], "truncated scalar");
trap(() => e.clusters(base - 1, 1));
trap(() => e.clusters(mem.length - 1, 2));
`)
}
