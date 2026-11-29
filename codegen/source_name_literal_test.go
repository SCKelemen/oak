package codegen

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
)

func TestSourceNameLiteralSpelling(t *testing.T) {
	for _, test := range []struct{ name, want string }{
		{"prog.oak", `"prog.oak"`},
		{`C:\src\"prog".oak`, `"C:\\src\\\"prog\".oak"`},
		{"what??!.oak", `"what\?\?!.oak"`},
		{"\a\b\f\n\r\t\v", `"\a\b\f\n\r\t\v"`},
		{"\u00e91.oak", "\"\u00e91.oak\""},
		{"ctl\x01b\x7f\xff.oak", "\"ctl\x01b\x7f\xff.oak\""},
	} {
		if got := sourceNameLiteral(test.name); got != test.want {
			t.Errorf("sourceNameLiteral(%q) = %s, want %s", test.name, got, test.want)
		}
	}
}

// The C compiler is asked what sourceNameLiteral's spelling means, in an
// ISO dialect, which replaces trigraphs, and in a GNU one, which does not
// (docs/spec/90-backend.md section 8b): as an ordinary string literal, the
// way a trap helper takes it, and as the file of a #line directive, which
// __FILE__ shows. Every ordered pair of byte values a file name can hold,
// which is every byte but NUL, puts each byte before every other.
func TestSourceNameLiteralIsExactInC(t *testing.T) {
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("cc is required to read the spelling back")
	}
	var names []string
	for first := 1; first < 256; first++ {
		var name strings.Builder
		for second := 1; second < 256; second++ {
			name.WriteByte(byte(first))
			name.WriteByte(byte(second))
		}
		names = append(names, name.String())
	}
	for _, last := range "=/'()!<>-" {
		names = append(names, "??"+string(last), "x??"+string(last)+"y???"+string(last)+"??")
	}
	// __FILE__ is no witness for a line break in a name: clang folds a
	// carriage return and a line feed into one, and GCC fails on either.
	files := []string{"q??/a\"b\\c??!\u00e91\x01b.oak", "what??!.oak", "??/", "\x7f7f\x1b[0m\ttab.oak"}

	var source, want strings.Builder
	source.WriteString("#include <stdio.h>\n")
	for i, name := range names {
		fmt.Fprintf(&source, "static const char name_%d[] = %s;\n", i, sourceNameLiteral(name))
	}
	for i, file := range files {
		fmt.Fprintf(&source, "#line 1 %s\nstatic const char file_%d[] = __FILE__;\n", sourceNameLiteral(file), i)
	}
	source.WriteString("#line 1 \"main.c\"\nint main(void) {\n")
	for i, name := range names {
		fmt.Fprintf(&source, "  fwrite(name_%d, 1, sizeof name_%d - 1, stdout);\n", i, i)
		want.WriteString(name)
	}
	for i, file := range files {
		fmt.Fprintf(&source, "  fwrite(file_%d, 1, sizeof file_%d - 1, stdout);\n", i, i)
		want.WriteString(file)
	}
	source.WriteString("  return 0;\n}\n")

	dir := t.TempDir()
	input, binary := filepath.Join(dir, "spelling.c"), filepath.Join(dir, "spelling")
	if err := os.WriteFile(input, []byte(source.String()), 0o600); err != nil {
		t.Fatal(err)
	}
	ctx, cancel := context.WithTimeout(context.Background(), 3*time.Minute)
	defer cancel()
	for _, dialect := range []string{"-std=c99", "-std=gnu11"} {
		// The names hold bytes that are not UTF-8, which clang remarks on.
		if output, err := exec.CommandContext(ctx, cc, dialect, "-w", input, "-o", binary).CombinedOutput(); err != nil {
			t.Fatalf("C compilation (%s): %v\n%s", dialect, err, output[:min(len(output), 4096)])
		}
		got, err := exec.CommandContext(ctx, binary).Output()
		if err != nil {
			t.Fatalf("native execution (%s): %v", dialect, err)
		}
		if !bytes.Equal(got, []byte(want.String())) {
			at := 0
			for at < len(got) && at < want.Len() && got[at] == want.String()[at] {
				at++
			}
			t.Errorf("%s: %d bytes, want %d; first difference at byte %d", dialect, len(got), want.Len(), at)
		}
	}
}
