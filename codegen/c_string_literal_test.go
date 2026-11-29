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

func TestCStringLiteralSpelling(t *testing.T) {
	for _, test := range []struct{ text, want string }{
		{"prog.oak", `"prog.oak"`},
		{`C:\src\"prog".oak`, `"C:\\src\\\"prog\".oak"`},
		{"ctl\x01b.oak", `"ctl\001b.oak"`},
		{"\u00e91.oak", `"\303\2511.oak"`},
		{"what??!.oak", `"what\?\?!.oak"`},
		{"\x00\t\n\x1f \x7e\x7f\xff", `"\000\011\012\037 ~\177\377"`},
	} {
		if got := cStringLiteral(test.text); got != test.want {
			t.Errorf("cStringLiteral(%q) = %s, want %s", test.text, got, test.want)
		}
	}
}

// The C compiler is asked what cStringLiteral's spelling means, in an ISO
// dialect, which replaces trigraphs, and in a GNU one, which does not
// (docs/spec/90-backend.md section 8b). Every ordered pair of byte values
// puts each byte before every other, the digits an open-ended escape would
// take in among them. A #line directive reads its file name by the same
// rules, and __FILE__ shows what it read.
func TestCStringLiteralIsExactInC(t *testing.T) {
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("cc is required to read the spelling back")
	}
	var texts []string
	for first := 0; first < 256; first++ {
		var text strings.Builder
		for second := 0; second < 256; second++ {
			text.WriteByte(byte(first))
			text.WriteByte(byte(second))
		}
		texts = append(texts, text.String())
	}
	for _, last := range "=()'<!>-/" {
		texts = append(texts, "??"+string(last), "x??"+string(last)+"y???"+string(last)+"??")
	}
	files := []string{"q??/a\"b\\c??!\u00e91\x01b.oak", "what??!.oak", "??/", "\x7f7f\x1b[0m.oak"}

	var source, want strings.Builder
	source.WriteString("#include <stdio.h>\n")
	for i, text := range texts {
		fmt.Fprintf(&source, "static const char text_%d[] = %s;\n", i, cStringLiteral(text))
	}
	for i, file := range files {
		fmt.Fprintf(&source, "#line 1 %s\nstatic const char file_%d[] = __FILE__;\n", cStringLiteral(file), i)
	}
	source.WriteString("#line 1 \"main.c\"\nint main(void) {\n")
	for i, text := range texts {
		fmt.Fprintf(&source, "  fwrite(text_%d, 1, sizeof text_%d - 1, stdout);\n", i, i)
		want.WriteString(text)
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
		if output, err := exec.CommandContext(ctx, cc, dialect, input, "-o", binary).CombinedOutput(); err != nil {
			t.Fatalf("C compilation (%s): %v\n%s", dialect, err, output)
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
