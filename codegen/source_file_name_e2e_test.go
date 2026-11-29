package codegen_test

import (
	"bytes"
	"context"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/SCKelemen/oak/compiler"
)

// A source file's name reaches C as a string literal: the argument a trap
// helper prints and the file of a #line directive. Both name the file
// exactly (docs/spec/90-backend.md section 8b), where Go's %q left a
// trigraph for the C compiler to replace and wrote a control byte as an
// escape that took the next hexadecimal digit with it. The name here has
// both, a quote, a backslash and a letter outside ASCII.
func TestSourceFileNameReachesC(t *testing.T) {
	name := "q??/a\"b\\c??!é1\x01b.oak"
	spelling := "\"q\\?\\?/a\\\"b\\\\c\\?\\?!\u00e91\x01b.oak\""

	// Every construct that hands the name to C, each on its own line. The
	// program is only emitted: `take` is no function of any library.
	sites := `puts: (s: c.String): c.Int = c.extern("puts")
take: (argv: c.Ptr): c.Int = c.extern("take")

main: (): i32 {
  x: i32 = 1
  assert(x == 1)
  assert_eq(x, i32(1))
  one: u8 = 1
  sum: u8 = u8_trapping_add(one, one)
  raw: [3]u8 = [3]u8{ 104, 105, 0 }
  text: []u8 = view(&raw)
  _ = puts(c.cstr(text))
  slot_storage: [2]c.Ptr
  slots: [*]c.Ptr = span(&slot_storage)
  _ = take(c.argv_of(text, slots))
  p: c.Ptr = c.null()
  unsafe {
    f: c.Fn[(c.Int) -> c.Int] = c.fn_at(p)
    _ = f(c.Int(i32(1)))
  }
  i32(sum)
}
`
	generated, err := compiler.New().WithSource(name, sites).WithLineDirectives().EmitC().Get()
	if err != nil {
		t.Fatalf("Oak compilation: %v", err)
	}
	for _, call := range []string{"assert(", "assert_eq(", "u8_trapping_add(", "c.cstr(", "c.argv_of(", "c.fn_at("} {
		line := 1 + strings.Count(sites[:strings.Index(sites, call)], "\n")
		for _, required := range []string{fmt.Sprintf("#line %d %s\n", line, spelling), fmt.Sprintf(", %s, %d )", spelling, line)} {
			if !strings.Contains(generated, required) {
				var named []string
				for _, emitted := range strings.Split(generated, "\n") {
					if strings.Contains(emitted, `b.oak"`) {
						named = append(named, emitted)
					}
				}
				t.Errorf("%s on line %d: emitted C lacks %q; it names the file in:\n%s", call, line, required, strings.Join(named, "\n"))
			}
		}
	}

	// The name as a failed assertion prints it, in an ISO dialect, which
	// replaces trigraphs, and in a GNU one, which does not.
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Fatal("C compiler required for source file name regressions")
	}
	source := "main: (): i32 {\n  x: i32 = 1\n  assert(x == 2)\n  0\n}\n"
	generated, err = compiler.New().WithSource(name, source).WithLineDirectives().EmitC().Get()
	if err != nil {
		t.Fatalf("Oak compilation: %v", err)
	}
	dir := t.TempDir()
	input, binary := filepath.Join(dir, "named.c"), filepath.Join(dir, "named")
	if err := os.WriteFile(input, []byte(generated), 0o600); err != nil {
		t.Fatal(err)
	}
	want := "oak: assertion failed at " + name + ":3\n"
	ctx, cancel := context.WithTimeout(context.Background(), 3*time.Minute)
	defer cancel()
	for _, dialect := range []string{"-std=c99", "-std=gnu11"} {
		if output, err := exec.CommandContext(ctx, cc, dialect, "-O2", input, "-o", binary).CombinedOutput(); err != nil {
			t.Fatalf("C compilation (%s): %v\n%s", dialect, err, output[:min(len(output), 4096)])
		}
		var stderr bytes.Buffer
		run := exec.CommandContext(ctx, binary)
		run.Stderr = &stderr
		if err := run.Run(); err == nil || ctx.Err() != nil || stderr.String() != want {
			t.Errorf("%s: %v, stderr %q, want a trap after %q", dialect, err, stderr.String(), want)
		}
	}
}
