package compiler

import (
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/stdlib"
)

func TestE2EStdlibTextMatchTyped(t *testing.T) {
	var calls strings.Builder
	corpus := []string{"", "a", "ét", "été", "e\u0301", "東京", "東", "\x00", "a\x00é", "🦫", strings.Repeat("é", 17)}
	for _, src := range corpus {
		for _, pat := range corpus {
			var matches uint64
			for off := 0; off <= len(src); off++ {
				if strings.HasPrefix(src[off:], pat) {
					matches |= 1 << off
				}
			}
			fmt.Fprintf(&calls, "  check(\"%s\", \"%s\", %t, %t, u64(%d), %d)\n",
				literalHolding(src).spelling, literalHolding(pat).spelling,
				strings.HasPrefix(src, pat), strings.HasSuffix(src, pat), matches, strings.Compare(src, pat))
		}
	}
	runeCorpus := append(corpus, "héllo", "🦫🦬🦫", "東東\x00京",
		"\u007f\u0080\u07ff\u0800\ud7ff\ue000\ufffd\uffff\U00010000\U0010ffff")
	for _, offset := range []int{14, 15, 16, 17, 31, 32, 33} {
		runeCorpus = append(runeCorpus, strings.Repeat("x", offset)+"éêΩ©"+strings.Repeat("x", 17))
	}
	for _, src := range runeCorpus {
		targets := []rune{-1, 0, 'l', 'é', '京', '🦫', 0xd800, 0xdfff, 0xfffd, 0x110000}
		seen := map[rune]bool{}
		for _, r := range append(targets, []rune(src)...) {
			if seen[r] {
				continue
			}
			seen[r] = true
			fmt.Fprintf(&calls, "  check_rune(\"%s\", u32(%d), %d)\n",
				literalHolding(src).spelling, uint32(r), strings.IndexRune(src, r))
		}
	}
	const driver = `
check_rune: (src: string, value: u32, want: i32): () {
  strings.index_rune(src, value) ?
    | .Some(at) => assert(want >= 0 && at == u32_bits_i32(want))
    | .None => assert(want == -1)
}
check: (src: Str[Utf8], pat: string, prefix: Bool, suffix: Bool, hits: u64, sign: i32): () {
  assert(strings.has_prefix(src, pat) == prefix && strings.has_suffix(src, pat) == suffix)
  got: i32 = strings.order(src, pat) ? | .Less => -1 | .Equal => 0 | .Greater => 1
  assert(got == sign)
  i: u32 = 0
  while i <= len(str_bytes(src)) + u32(1) {
    assert(strings.match_at(src, pat, i) == (((hits >> u64(i)) & u64(1)) != u64(0)))
    i = i + u32(1)
  }
  assert(!strings.match_at(src, pat, u32(4294967295)))
}
main: (): i32 {
`
	for _, flat := range []bool{false, true} {
		name, imports, body := "package", "import(\"strings\")", driver
		if flat {
			name, imports, body = "flat", "import(std)", strings.ReplaceAll(driver, "strings.", "strings_")
		}
		t.Run(name, func(t *testing.T) {
			root := writeModule(t, map[string]string{"oak.mod": "module example.com/string-match\n",
				"main.oak": "package main\n" + imports + "\n" + body + calls.String() + "  42\n}\n"})
			comp := New().WithPackageDir(root)
			if code, abnormal := buildPackageAndRun(t, comp); code != 42 || abnormal {
				t.Fatalf("compiled string predicates returned %d, abnormal %t", code, abnormal)
			}
			if !flat {
				portable := buildE2EBinary(t, "string_match_portable", comp, "-DOAK_PORTABLE_INTRINSICS")
				if _, code, abnormal := runE2EBinary(t, portable); code != 42 || abnormal {
					t.Fatalf("portable string search returned %d, abnormal %t", code, abnormal)
				}
				if code := interpretModule(t, root); code != 42 {
					t.Fatalf("interpreted string predicates returned %d", code)
				}
				out, err := comp.EmitC().Get()
				if err != nil {
					t.Fatal(err)
				}
				for _, op := range []string{"has_uprefix", "has_usuffix", "match_uat", "order"} {
					body := cFunctionBody(t, out, "oak_strings__"+op)
					if !strings.Contains(body, "oak_bytes__"+op+"(") || strings.Count(body, "oak_str_bytes(") != 2 ||
						strings.Contains(body, "utf8") || strings.Contains(body, "text_urequire") {
						t.Fatalf("typed predicate no longer delegates directly through two byte projections:\n%s", body)
					}
				}
			}
		})
	}
	for _, mutation := range []struct{ name, from, to string }{
		{"prefix_at_end", "bytes.has_prefix(str_bytes(src),", "bytes.has_suffix(str_bytes(src),"},
		{"suffix_at_start", "bytes.has_suffix(str_bytes(src),", "bytes.has_prefix(str_bytes(src),"},
		{"offset_ignored", "str_bytes(needle), offset)", "str_bytes(needle), u32(0))"},
		{"order_swapped", "bytes.order(str_bytes(left), str_bytes(right))", "bytes.order(str_bytes(right), str_bytes(left))"},
		{"rune_ascii_last", "text_find_short_rune(raw, b, b, u32(0))", "bytes.find_last(raw, b)"},
		{"rune_shifted_lane", "simd.load_u8x16(src, i + gap), tails", "simd.load_u8x16(src, i), tails"},
		{"rune_offset_past_match", "!found ? { at = item.next }", "at = item.next"},
	} {
		t.Run(mutation.name, func(t *testing.T) {
			subject := stdlib.Packages["strings"]
			if strings.Count(subject, mutation.from) != 1 {
				t.Fatal("expected one mutation site")
			}
			subject = strings.Replace(subject, "package strings", "package subject", 1)
			root := writeModule(t, map[string]string{
				"oak.mod":             "module example.com/string-match\n",
				"subject/strings.oak": strings.Replace(subject, mutation.from, mutation.to, 1),
				"main.oak":            "package main\nstrings := import(\"example.com/string-match/subject\")\n" + driver + calls.String() + "  42\n}\n",
			})
			if _, abnormal := buildPackageAndRun(t, New().WithPackageDir(root)); !abnormal {
				t.Fatal("Go oracle accepted mutated predicate")
			}
		})
	}
}

func TestE2EStdlibTextMatchArgumentTypes(t *testing.T) {
	for _, call := range []string{
		`strings.has_prefix(%s, "a")`,
		`strings.order(%s, "a") == Ordering.Equal`,
		`strings.order("a", %s) == Ordering.Equal`,
		`strings.index_rune(%s, u32(97)) ? | .Some(_) => true | .None => false`,
	} {
		for _, arg := range []string{"view(&data)", "span(&data)", "wrong"} {
			expr := fmt.Sprintf(call, arg)
			t.Run(expr, func(t *testing.T) {
				source := `package main
import("strings")
f: (wrong: Str[Utf16]): Bool {
  data: [1]u8 = [97]
  ` + expr + `
}
main: (): i32 = 0
`
				root := writeModule(t, map[string]string{"oak.mod": "module example.com/string-match\n", "main.oak": source})
				if _, err := New().WithPackageDir(root).Check().Get(); err == nil || !strings.Contains(err.Error(), "expected string") {
					t.Fatalf("expected string argument type error, got %v", err)
				}
			})
		}
	}
}
