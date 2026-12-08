package stdlib

import (
	"strings"
	"testing"
)

// A program splices the bootstrap library in as one text, and a diagnostic
// inside it named a line of that text: `stdlib.oak:4449:60`, a file nobody
// has, or no file at all. A Splice says which library file each line came
// from, so the diagnostic names a place a reader can open
// (docs/spec/15-diagnostics.md section 10).

// The text of a splice is the text the compiler has always parsed.
func TestSplicedTextIsThePreludeAndTheTestingModule(t *testing.T) {
	for _, tt := range []struct {
		name    string
		prelude string
		testing bool
		want    string
	}{
		{"import(std)", SpliceFull, false, FlatSource()},
		{"import(std) and import(testing)", SpliceFull, true, FlatSource() + "\n" + TestingSource},
		{"library packages", SpliceCore, false, Prelude},
		{"library packages and import(testing)", SpliceCore, true, Prelude + "\n" + TestingSource},
		{"import(testing)", SpliceNone, true, "\n" + TestingSource},
	} {
		if got := Spliced(tt.prelude, tt.testing).Text(); got != tt.want {
			t.Errorf("%s: the spliced text is not the prelude followed by the testing module (%d bytes, want %d)", tt.name, len(got), len(tt.want))
		}
	}
}

// Every line of a splice that holds anything came from a line of a library
// file, the lines of a file keep their order, and the line of the file is
// the line of the splice as the file writes it or as the part's flattener
// derives it. A flattener that joined, split or reordered lines would fail
// here, and so would a part listed under another file's name.
func TestEveryLineOfASpliceHasItsLineOfAFile(t *testing.T) {
	for _, splice := range []*Splice{Spliced(SpliceFull, true), Spliced(SpliceCore, false), Spliced(SpliceNone, true)} {
		lines := strings.Split(splice.Text(), "\n")
		placed, derived := 0, 0
		previous := map[string]int{}
		for i, text := range lines {
			file, line, _, ok := splice.Origin(i+1, 1)
			if !ok {
				if strings.TrimSpace(text) != "" {
					t.Errorf("line %d of the splice has no line of a file: %q", i+1, text)
				}
				continue
			}
			written, found := libraryFile(file)
			if !found {
				t.Fatalf("line %d of the splice is placed in %s, which the library does not have", i+1, file)
			}
			fileLines := strings.Split(written, "\n")
			if line < 1 || line > len(fileLines)+1 {
				t.Fatalf("line %d of the splice is placed at %s:%d, and the file has %d lines", i+1, file, line, len(fileLines))
			}
			if line <= previous[file] {
				t.Errorf("line %d of the splice is placed at %s:%d, after line %d of that file", i+1, file, line, previous[file])
			}
			previous[file] = line
			placed++
			if line <= len(fileLines) && fileLines[line-1] != text {
				derived++
				// The names of a derived line differ, and nothing else:
				// what stands between the names is what the file has.
				if between(fileLines[line-1]) != between(text) {
					t.Errorf("line %d of the splice is placed at %s:%d, which reads differently:\n  splice: %s\n  file:   %s", i+1, file, line, text, fileLines[line-1])
				}
			}
		}
		if placed == 0 {
			t.Fatal("no line of the splice was placed")
		}
		t.Logf("%d lines placed, %d of them derived", placed, derived)
	}
}

// between is a line without its names: what a flattener leaves as it is.
func between(line string) string {
	var out strings.Builder
	for _, r := range line {
		if r == '_' || r == '.' || r >= '0' && r <= '9' || r >= 'a' && r <= 'z' || r >= 'A' && r <= 'Z' {
			continue
		}
		out.WriteRune(r)
	}
	return out.String()
}

// libraryFile is the text of a file of the library by its name under
// stdlib/, for the files a splice is made of.
func libraryFile(name string) (string, bool) {
	if name == "core.oak" {
		return coreSource, true
	}
	for _, splice := range []*Splice{Spliced(SpliceFull, true)} {
		for _, part := range splice.parts {
			if part.file == name {
				return part.original, true
			}
		}
	}
	return "", false
}

// A declaration of the flat prelude is placed where its library file
// declares it: the first line of the splice is line 1 of std.oak, the sort
// package's entry point is in sort.oak, and a line of the testing module
// is in testing.oak, after everything else.
func TestSpliceOriginIsTheDeclarationInItsFile(t *testing.T) {
	splice := Spliced(SpliceFull, true)
	lines := strings.Split(splice.Text(), "\n")
	find := func(prefix string) int {
		t.Helper()
		for i, line := range lines {
			if strings.HasPrefix(line, prefix) {
				return i + 1
			}
		}
		t.Fatalf("the splice has no line that begins %q", prefix)
		return 0
	}
	fileLine := func(file, prefix string) int {
		t.Helper()
		written, _ := libraryFile(file)
		for i, line := range strings.Split(written, "\n") {
			if strings.HasPrefix(line, prefix) {
				return i + 1
			}
		}
		t.Fatalf("%s has no line that begins %q", file, prefix)
		return 0
	}
	for _, tt := range []struct{ splice, file, written string }{
		// As written.
		{"pub sort_span[T]: ", "sort.oak", "pub sort_span[T]: "},
		// The flat prelude names bytes.find `bytes_find`.
		{"pub bytes_find: ", "bytes.oak", "pub find: "},
		// The utf8 leaf's members take `utf8_pkg_` there.
		{"pub utf8_pkg_count: ", "utf8_scalar.oak", "pub count: "},
		{"pub test_geometric: ", "testing.oak", "pub test_geometric: "},
	} {
		file, line, column, ok := splice.Origin(find(tt.splice), 5)
		if want := fileLine(tt.file, tt.written); !ok || file != tt.file || line != want || column != 5 {
			t.Errorf("the line that begins %q is placed at %s:%d:%d (%v), want %s:%d:5", tt.splice, file, line, column, ok, tt.file, want)
		}
	}
	if file, line, column, ok := splice.Origin(1, 1); !ok || file != "std.oak" || line != 1 || column != 1 {
		t.Errorf("the first line of the splice is placed at %s:%d:%d (%v), want std.oak:1:1", file, line, column, ok)
	}
	if _, _, _, ok := splice.Origin(len(lines)+1, 1); ok {
		t.Error("a line after the splice was placed")
	}
	if _, _, _, ok := splice.Origin(0, 1); ok {
		t.Error("line 0 was placed")
	}
}

// A column of a derived line is the column of the same token in the file.
// The names of the two lines differ: a dropped qualifier, another spelling.
func TestSpliceOriginColumnIsTheTokenInTheFile(t *testing.T) {
	for _, tt := range []struct {
		name          string
		derived, file string
		column, want  int
	}{
		{name: "an unchanged line", derived: "  while i < n {", file: "  while i < n {", column: 3, want: 3},
		{name: "after a dropped qualifier", derived: "  n := bytes_find(haystack, needle) + count", file: "  n := bytes.find(haystack, needle) + count", column: 37, want: 37},
		{name: "after a longer name", derived: "  x := strings_match_at(text, at) + off", file: "  x := match_at(text, at) + off", column: 35, want: 27},
		{name: "the member behind a dropped qualifier", derived: "  ok := sort_is_sorted(items)", file: "  ok := sort.sort_is_sorted(items)", column: 9, want: 14},
		{name: "the start of a renamed name", derived: "pub bytes_find: (h: []u8): u32 {", file: "pub find: (h: []u8): u32 {", column: 5, want: 5},
		{name: "inside the shared end of a renamed name", derived: "pub bytes_find: (h: []u8): u32 {", file: "pub find: (h: []u8): u32 {", column: 11, want: 5},
		{name: "after a renamed name", derived: "pub bytes_find: (h: []u8): u32 {", file: "pub find: (h: []u8): u32 {", column: 28, want: 22},
		{name: "after text outside ASCII", derived: "  // é — utf8_pkg_count(v) + 1", file: "  // é — count(v) + 1", column: 28, want: 19},
	} {
		got := originColumn16(tt.derived, tt.file, tt.column)
		if got != tt.want {
			t.Errorf("%s: column %d of %q is column %d of %q, want %d", tt.name, tt.column, tt.derived, got, tt.file, tt.want)
			continue
		}
		// The two columns are at the same character, or at the start of
		// the name that was renamed.
		from, to := []rune(tt.derived), []rune(tt.file)
		if tt.column-1 < len(from) && got-1 < len(to) && from[tt.column-1] != to[got-1] && !strings.Contains(tt.name, "renamed name") && !strings.Contains(tt.name, "member behind") {
			t.Errorf("%s: column %d of the derived line is %q and column %d of the file is %q", tt.name, tt.column, from[tt.column-1], got, to[got-1])
		}
	}
}
