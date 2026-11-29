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
	const driver = `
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
	for _, call := range []string{`strings.has_prefix(%s, "a")`, `strings.order(%s, "a") == Ordering.Equal`, `strings.order("a", %s) == Ordering.Equal`} {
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
