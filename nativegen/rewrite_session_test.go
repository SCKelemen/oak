package nativegen

import (
	"bytes"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
)

// A stage expanded from helper's first definition must not serve a new
// callee environment. Here the source function, checker and lane all match.
func TestRewriteSessionTracksReplacedCallee(t *testing.T) {
	const program = `
Pair: type = struct { a: u32, b: u32 }
helper: (p: Pair): u32 { n: u32 = p.a + 1; n = n ^ 0; n }
outer: (p: Pair): u32 = helper(p)
`
	fn, funcs, records, tc := checkedFillFunction(t, program, "outer")
	replacement, _, _, _ := checkedFillFunction(t, strings.Replace(program, "p.a + 1", "p.a + 5", 1), "helper")
	lane := Lane{Arch: asm.ArchArm64}
	var session CompileSession
	compile := func(run *CompileSession, functions map[string]*ast.FunctionStatement) []byte {
		t.Helper()
		out, err := run.CompileFor(lane, fn, functions, records, nil, nil, tc)
		if err != nil {
			t.Fatal(err)
		}
		if len(RewriteSites(out)) == 0 {
			t.Fatal("fixture must expand helper")
		}
		text, _, err := asm.EncodeFunction(out)
		if err != nil {
			t.Fatal(err)
		}
		return text
	}
	first := compile(&session, funcs)
	funcs["helper"] = replacement
	second := compile(&session, funcs)
	if bytes.Equal(first, second) {
		t.Fatal("new helper body reused the old machine code")
	}
	if fresh := compile(nil, funcs); !bytes.Equal(fresh, second) {
		t.Fatalf("session %x, fresh %x", second, fresh)
	}
}
