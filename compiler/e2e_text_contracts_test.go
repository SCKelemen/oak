package compiler

import (
	"fmt"
	"math/rand"
	"net/url"
	"path"
	"strconv"
	"strings"
	"testing"
)

// Match a sequence of path components by dynamic programming. Keeping all
// reachable prefixes gives an oracle independent of Oak's greedy backtracking.
func referenceGlob(pattern, name string) uint32 {
	parts := strings.Split(name, "/")
	reachable := make([]bool, len(parts)+1)
	reachable[0] = true
	for _, token := range strings.Split(pattern, "/") {
		if token == "**" {
			for j := range parts {
				reachable[j+1] = reachable[j+1] || reachable[j]
			}
			continue
		}
		if _, err := path.Match(token, ""); err != nil {
			return 2
		}
		for j := len(parts) - 1; j >= 0; j-- {
			match, err := path.Match(token, parts[j])
			if err != nil {
				return 2
			}
			reachable[j+1] = reachable[j] && match
		}
		reachable[0] = false
	}
	if reachable[len(parts)] {
		return 1
	}
	return 0
}

func TestE2EOakLibrariesTextContracts(t *testing.T) {
	const seed = 98173
	rng := rand.New(rand.NewSource(seed))
	pick := func(items []string) string { return items[rng.Intn(len(items))] }
	sequence := func(items []string) string {
		parts := make([]string, 1+rng.Intn(6))
		for j := range parts {
			parts[j] = pick(items)
		}
		return strings.Join(parts, "/")
	}
	var code strings.Builder
	code.WriteString(`package main
import("path")
import("url")
import("glob")
import("bytes")
check_path: (raw: []u8, clean: []u8, cut: u32): () {
  dst: [128]u8
  n: u32 = path.path_written(path.path_clean(span(&dst), raw))
  out: []u8 = view(&dst)
  assert(bytes.equal(out[u32(0):n], clean))
  split: path.PathSplit = path.path_split(raw)
  assert(split.dir.start == u32(0) && split.dir.end == cut && split.file.start == cut && split.file.end == len(raw))
}
check_port: (raw: []u8, expected: u32): () {
  url.url_parse(raw) ? | .Err(e) => { assert(false) } | .Ok(parsed) => {
    observed: u32 = url.url_port_number(raw, parsed) ? | .Some(v) => v | .None => u32(65536)
    assert(observed == expected)
  }
}
check_resolve: (base: []u8, ref: []u8, expected: []u8): () {
  dst: [192]u8
  n: u32 = url.url_written(url.url_resolve(span(&dst), base, ref))
  out: []u8 = view(&dst)
  assert(bytes.equal(out[u32(0):n], expected))
}
check_glob: (pat: []u8, name: []u8, want: u32): () {
  p: string = str_from_utf8(pat)
  n: string = str_from_utf8(name)
  result: u32 = glob.matches(p, n) ? | .Ok(b) => { b ? u32(1) | u32(0) } | .Err(.BadPattern) => u32(2) | _ => u32(3)
  assert(result == want)
}
main: (): i32 {
`)
	names := []string{"", "a", "ab", "b", ".", "..", "é", "x.oak", "*"}
	tokens := []string{"", "a", "*", "**", "?", "[ab]", "[^a]", "*.oak", `\*`, "é"}
	ports := []string{"", "0", "00000", "00065535", "65536", strings.Repeat("9", 40)}
	for i := 0; i < 160; i++ {
		name := sequence(names)
		dir, _ := path.Split(name)
		fmt.Fprintf(&code, "  check_path(%s, %s, u32(%d))\n", oakBytes(name), oakBytes(path.Clean(name)), len(dir))
		pattern := sequence(tokens)
		switch i % 4 {
		case 1:
			pattern = "**/" + pattern + "/**"
		case 2:
			pattern = strings.ReplaceAll(name, "*", `\*`) + "/**"
		case 3:
			pattern += "/["
		}
		fmt.Fprintf(&code, "  check_glob(%s, %s, u32(%d))\n", oakBytes(pattern), oakBytes(name), referenceGlob(pattern, name))
		port := strings.Repeat("0", rng.Intn(12)) + strconv.Itoa(rng.Intn(90000))
		if i < len(ports) {
			port = ports[i]
		}
		n, err := strconv.ParseUint(port, 10, 16)
		if err != nil {
			n = 65536
		}
		fmt.Fprintf(&code, "  check_port(%s, u32(%d))\n", oakBytes("https://example.org:"+port+"/"), n)

		base := "https://example.org/" + sequence([]string{"a", "b", "c"}) + "?base"
		ref := pick([]string{"", "./", "../", "/", "//other.org/"}) + sequence([]string{"a", "b", ".", "..", "%20"}) + pick([]string{"", "?q", "#f", "?q#f"})
		b, err := url.Parse(base)
		if err != nil {
			t.Fatal(err)
		}
		r, err := url.Parse(ref)
		if err != nil {
			t.Fatal(err)
		}
		fmt.Fprintf(&code, "  check_resolve(%s, %s, %s)\n", oakBytes(base), oakBytes(ref), oakBytes(b.ResolveReference(r).String()))
	}
	code.WriteString("  i32(42)\n}\n")
	root := writeModule(t, map[string]string{"oak.mod": helloManifest, "main.oak": code.String()})
	if exit, abnormal := buildPackageAndRun(t, New().WithPackageDir(root)); abnormal || exit != 42 {
		t.Fatalf("text contracts with seed %d: exit=%d abnormal=%t", seed, exit, abnormal)
	}
}
