package main

import (
	"bufio"
	"io/fs"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strconv"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/compiler"
)

var (
	// mdLinkRe matches Markdown links `[label](target)` (image syntax `![...]`
	// is filtered out by inspecting the byte preceding the match).
	mdLinkRe = regexp.MustCompile(`\[([^\]]+)\]\(([^)]+)\)`)

	// specHeadingRe matches numbered section headings (H2..H6) such as
	// `## 5. ...`, `### 5.1 ...`, `### 9.ya ...`, `#### 11.3.1a ...`, `## 2c. ...`.
	specHeadingRe = regexp.MustCompile(`^(#{2,6})\s+(?:§\s*)?(\d+(?:\.[0-9a-z]+|[a-z]+)*(?:\.[0-9a-z]+)*)(?:[\s.:]|$)`)

	// dateHeadingRe matches dated changelog-style headings like `### 2026-11-30: ...`
	// so calendar years are not mistaken for section numbers.
	dateHeadingRe = regexp.MustCompile(`^#{2,6}\s+\d{4}-\d{2}-\d{2}\b`)

	// goSpecCiteRe matches `docs/spec/<file>.md` with an optional section reference.
	goSpecCiteRe = regexp.MustCompile(`(?i)docs/spec/([A-Za-z0-9._-]+\.md)(?:(?:,?\s+(?:sections?|§)\s*|#§?|\s*§\s*)([0-9]+(?:\.[0-9a-z]+|[a-z]+)*))?`)

	// oakFenceRe extracts fenced `oak` code blocks from Markdown files.
	oakFenceRe = regexp.MustCompile("(?ms)^[ \\t]*```oak\\r?\\n(.*?)^[ \\t]*```[ \\t]*$")

	// retiredGenericFnRe catches the invalid `fn name[T](...)` spelling.
	retiredGenericFnRe = regexp.MustCompile(`\bfn\s+[A-Za-z_][A-Za-z0-9_]*\[`)
)

// stripFencesAndInlineCode removes fenced code blocks and inline backtick spans
// (including spans that wrap across lines) while preserving line count structure
// outside fences enough for clean link extraction.
func stripFencesAndInlineCode(src string) string {
	var b strings.Builder
	b.Grow(len(src))
	inFence := false
	for _, line := range strings.Split(src, "\n") {
		trimmed := strings.TrimSpace(line)
		if strings.HasPrefix(trimmed, "```") {
			inFence = !inFence
			b.WriteByte('\n')
			continue
		}
		if inFence {
			b.WriteByte('\n')
			continue
		}
		b.WriteString(line)
		b.WriteByte('\n')
	}
	noFences := b.String()

	// Strip inline code spans (`...` or ``...``), keeping newlines intact so
	// line numbers in error messages remain accurate.
	var out strings.Builder
	out.Grow(len(noFences))
	for i := 0; i < len(noFences); {
		if noFences[i] == '`' {
			ticks := 0
			for i+ticks < len(noFences) && noFences[i+ticks] == '`' {
				ticks++
			}
			delim := strings.Repeat("`", ticks)
			end := strings.Index(noFences[i+ticks:], delim)
			if end >= 0 {
				span := noFences[i : i+ticks+end+ticks]
				for j := 0; j < len(span); j++ {
					if span[j] == '\n' {
						out.WriteByte('\n')
					}
				}
				i += ticks + end + ticks
				continue
			}
		}
		out.WriteByte(noFences[i])
		i++
	}
	return out.String()
}

type mdLink struct {
	line   int
	label  string
	target string
}

func extractRelativeMarkdownLinks(src string) []mdLink {
	cleaned := stripFencesAndInlineCode(src)
	var links []mdLink
	for _, idx := range mdLinkRe.FindAllStringSubmatchIndex(cleaned, -1) {
		if idx[0] > 0 && cleaned[idx[0]-1] == '!' {
			continue
		}
		label := cleaned[idx[2]:idx[3]]
		target := strings.TrimSpace(cleaned[idx[4]:idx[5]])
		if target == "" ||
			strings.HasPrefix(target, "http://") ||
			strings.HasPrefix(target, "https://") ||
			strings.HasPrefix(target, "mailto:") ||
			strings.HasPrefix(target, "#") {
			continue
		}
		line := strings.Count(cleaned[:idx[0]], "\n") + 1
		links = append(links, mdLink{line: line, label: label, target: target})
	}
	return links
}

func parseSpecSectionHeadings(t *testing.T, path string) (map[string]int, []string) {
	t.Helper()
	f, err := os.Open(path)
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()

	seen := make(map[string]int)
	var dups []string
	inFence := false
	lineNo := 0
	scanner := bufio.NewScanner(f)
	scanner.Buffer(make([]byte, 0, 1<<20), 1<<24)
	for scanner.Scan() {
		lineNo++
		s := strings.TrimSpace(scanner.Text())
		if strings.HasPrefix(s, "```") {
			inFence = !inFence
			continue
		}
		if inFence || dateHeadingRe.MatchString(s) {
			continue
		}
		m := specHeadingRe.FindStringSubmatch(s)
		if m == nil {
			continue
		}
		num := m[2]
		if prev, exists := seen[num]; exists {
			dups = append(dups, path+":"+strconv.Itoa(lineNo)+": duplicate section number "+num+" (first seen at line "+strconv.Itoa(prev)+"): "+s)
		} else {
			seen[num] = lineNo
		}
	}
	if err := scanner.Err(); err != nil {
		t.Fatal(err)
	}
	return seen, dups
}

// TestSpecIndexCoversAllSpecFiles ensures docs/spec/README.md links every
// chapter under docs/spec/ (except README.md itself), every link in README.md
// resolves to an existing file, and the spec/ verification layout lists every
// directory under spec/.
func TestSpecIndexCoversAllSpecFiles(t *testing.T) {
	readmePath := filepath.Join("docs", "spec", "README.md")
	data, err := os.ReadFile(readmePath)
	if err != nil {
		t.Fatal(err)
	}
	content := string(data)

	linked := make(map[string]bool)
	for _, l := range extractRelativeMarkdownLinks(content) {
		pathPart := strings.SplitN(l.target, "#", 2)[0]
		if pathPart == "" {
			continue
		}
		resolved := filepath.Clean(filepath.Join("docs", "spec", pathPart))
		if _, err := os.Stat(resolved); err != nil {
			t.Errorf("%s:%d: broken link [%s](%s) -> %s", readmePath, l.line, l.label, l.target, resolved)
			continue
		}
		if filepath.Dir(resolved) == filepath.Join("docs", "spec") {
			linked[filepath.Base(resolved)] = true
		}
	}

	files, err := filepath.Glob(filepath.Join("docs", "spec", "*.md"))
	if err != nil {
		t.Fatal(err)
	}
	if len(files) == 0 {
		t.Fatal("no spec files found under docs/spec")
	}
	for _, f := range files {
		base := filepath.Base(f)
		if base == "README.md" {
			continue
		}
		if !linked[base] {
			t.Errorf("docs/spec/%s is not linked in docs/spec/README.md", base)
		}
	}

	// Verify the Formal verification layout diagram matches every real directory under spec/.
	entries, err := os.ReadDir("spec")
	if err != nil {
		t.Fatal(err)
	}
	for _, entry := range entries {
		if !entry.IsDir() || strings.HasPrefix(entry.Name(), ".") {
			continue
		}
		needle := entry.Name() + "/"
		if !strings.Contains(content, needle) {
			t.Errorf("docs/spec/README.md formal verification layout is missing directory spec/%s", needle)
		}
	}
}

// TestSpecSectionHeadingsAreUnique checks that no chapter in docs/spec/*.md
// defines two headings with the same section number.
func TestSpecSectionHeadingsAreUnique(t *testing.T) {
	files, err := filepath.Glob(filepath.Join("docs", "spec", "*.md"))
	if err != nil {
		t.Fatal(err)
	}
	if len(files) == 0 {
		t.Fatal("no spec chapters found under docs/spec")
	}
	for _, file := range files {
		_, dups := parseSpecSectionHeadings(t, file)
		for _, dup := range dups {
			t.Error(dup)
		}
	}
}

// TestGoSpecCitationsResolve verifies that every docs/spec/<file>.md (and
// section number, when cited) referenced in non-test Go source resolves to an
// existing chapter and section heading.
func TestGoSpecCitationsResolve(t *testing.T) {
	specFiles, err := filepath.Glob(filepath.Join("docs", "spec", "*.md"))
	if err != nil {
		t.Fatal(err)
	}
	sectionsByFile := make(map[string]map[string]int, len(specFiles))
	for _, f := range specFiles {
		secs, _ := parseSpecSectionHeadings(t, f)
		sectionsByFile[filepath.Base(f)] = secs
	}

	skipDirs := map[string]bool{
		".git":         true,
		"vendor":       true,
		"build":        true,
		"node_modules": true,
		".lake":        true,
	}

	var goFiles []string
	err = filepath.WalkDir(".", func(path string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if d.IsDir() {
			if skipDirs[d.Name()] {
				return filepath.SkipDir
			}
			return nil
		}
		if strings.HasSuffix(d.Name(), ".go") && !strings.HasSuffix(d.Name(), "_test.go") {
			goFiles = append(goFiles, path)
		}
		return nil
	})
	if err != nil {
		t.Fatal(err)
	}
	sort.Strings(goFiles)

	citations := 0
	for _, gf := range goFiles {
		data, err := os.ReadFile(gf)
		if err != nil {
			t.Fatal(err)
		}
		if !strings.Contains(string(data), "docs/spec/") {
			continue
		}
		for i, line := range strings.Split(string(data), "\n") {
			if !strings.Contains(line, "docs/spec/") {
				continue
			}
			for _, m := range goSpecCiteRe.FindAllStringSubmatch(line, -1) {
				citations++
				doc, sec := m[1], m[2]
				secs, ok := sectionsByFile[doc]
				if !ok {
					t.Errorf("%s:%d: cites missing spec chapter docs/spec/%s", gf, i+1, doc)
					continue
				}
				if sec != "" {
					if _, exists := secs[sec]; !exists {
						t.Errorf("%s:%d: cites missing section %s in docs/spec/%s", gf, i+1, sec, doc)
					}
				}
			}
		}
	}
	if citations == 0 {
		t.Fatal("expected Go source files to contain docs/spec/ citations")
	}
}

// TestDocsSpecRelativeLinksResolve checks that every relative Markdown link
// across docs/spec/*.md resolves to an existing path.
func TestDocsSpecRelativeLinksResolve(t *testing.T) {
	files, err := filepath.Glob(filepath.Join("docs", "spec", "*.md"))
	if err != nil {
		t.Fatal(err)
	}
	if len(files) == 0 {
		t.Fatal("no spec chapters found under docs/spec")
	}
	for _, file := range files {
		data, err := os.ReadFile(file)
		if err != nil {
			t.Fatal(err)
		}
		dir := filepath.Dir(file)
		for _, l := range extractRelativeMarkdownLinks(string(data)) {
			pathPart := strings.SplitN(l.target, "#", 2)[0]
			if pathPart == "" {
				continue
			}
			resolved := filepath.Clean(filepath.Join(dir, pathPart))
			if _, err := os.Stat(resolved); err != nil {
				t.Errorf("%s:%d: broken relative link [%s](%s) -> %s", file, l.line, l.label, l.target, resolved)
			}
		}
	}
}

func extractUniqueOakBlock(t *testing.T, path, needle string) string {
	t.Helper()
	data, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	var matches []string
	for _, m := range oakFenceRe.FindAllStringSubmatch(string(data), -1) {
		if strings.Contains(m[1], needle) {
			matches = append(matches, m[1])
		}
	}
	if len(matches) != 1 {
		t.Fatalf("%s: want 1 ```oak block containing %q, found %d", path, needle, len(matches))
	}
	return matches[0]
}

func assertEmitsC(t *testing.T, name, src string) {
	t.Helper()
	out, err := compiler.New().WithSource(name, src).EmitC().Get()
	if err != nil {
		t.Fatalf("%s: EmitC failed: %v\n--- source ---\n%s", name, err, src)
	}
	if strings.Contains(out, "OAK_UNSUPPORTED") {
		t.Fatalf("%s: emitted C contains OAK_UNSUPPORTED\n--- source ---\n%s", name, src)
	}
}

// TestFixedSpecExamplesCompile extracts and compiles (through EmitC) every
// DOC-02 fixed example directly from docs/spec/*.md and stdlib/README.md so
// regressions cannot reappear.
func TestFixedSpecExamplesCompile(t *testing.T) {
	// Guard against retired `fn name[T](...)` syntax re-entering docs/spec/*.md.
	specFiles, err := filepath.Glob(filepath.Join("docs", "spec", "*.md"))
	if err != nil {
		t.Fatal(err)
	}
	for _, f := range specFiles {
		data, err := os.ReadFile(f)
		if err != nil {
			t.Fatal(err)
		}
		for _, m := range oakFenceRe.FindAllStringSubmatch(string(data), -1) {
			if retiredGenericFnRe.MatchString(m[1]) {
				t.Errorf("%s: oak code block uses retired `fn name[...]` syntax:\n%s", f, m[1])
			}
		}
	}

	// Ensure unimplemented `p.* = value` pointer deref is not in an oak code block.
	syntaxData, err := os.ReadFile(filepath.Join("docs", "spec", "10-syntax.md"))
	if err != nil {
		t.Fatal(err)
	}
	for _, m := range oakFenceRe.FindAllStringSubmatch(string(syntaxData), -1) {
		if strings.Contains(m[1], "p.* = value") {
			t.Errorf("docs/spec/10-syntax.md: unimplemented `p.* = value` sketch must not be tagged ```oak")
		}
	}

	t.Run("10-syntax/list-literals", func(t *testing.T) {
		src := extractUniqueOakBlock(t, filepath.Join("docs", "spec", "10-syntax.md"), "sum3: (xs: [3]u32)")
		assertEmitsC(t, "10_syntax_2c.oak", src)
	})

	t.Run("10-syntax/function-literals", func(t *testing.T) {
		block := extractUniqueOakBlock(t, filepath.Join("docs", "spec", "10-syntax.md"), "total = apply(fn(x: u32)")
		src := "apply: (f: (u32) -> u32, x: u32): u32 = f(x)\n\ndemo: (): u32 {\n" + block + "\n  say()\n  add(inc(total), u32(1))\n}\n"
		assertEmitsC(t, "10_syntax_3c.oak", src)
	})

	t.Run("10-syntax/point-f32-construction", func(t *testing.T) {
		block := extractUniqueOakBlock(t, filepath.Join("docs", "spec", "10-syntax.md"), "p := Point { x: 1.0, y: 2.0 }")
		src := "Point: type = struct { x: f32, y: f32 }\n\ndemo: (): f32 {\n" + block + "\n  p.x + p.y\n}\n"
		assertEmitsC(t, "10_syntax_8.oak", src)
	})

	t.Run("20-types/length2-shape-constraint", func(t *testing.T) {
		block := extractUniqueOakBlock(t, filepath.Join("docs", "spec", "20-types.md"), "length2[T: XY]:")
		src := block + "\nPoint: type = struct { x: f32, y: f32 }\ndemo: (p: Point): f32 = length2(p)\n"
		assertEmitsC(t, "20_types_5_2.oak", src)
	})

	t.Run("20-types/copy-interface-conjunction", func(t *testing.T) {
		block := extractUniqueOakBlock(t, filepath.Join("docs", "spec", "20-types.md"), "copy[T: Reader & Writer]:")
		src := "Reader: interface = fn (self) read() -> u32\nWriter: interface = fn (self) write(b: u8) -> ()\n" + block + "\n"
		assertEmitsC(t, "20_types_8.oak", src)
	})

	t.Run("20-types/generic-refinement-route", func(t *testing.T) {
		src := extractUniqueOakBlock(t, filepath.Join("docs", "spec", "20-types.md"), "IrqId[N: u32]:")
		assertEmitsC(t, "20_types_12_1.oak", src)
	})

	t.Run("25-type-inference/transform-lambdas", func(t *testing.T) {
		block := extractUniqueOakBlock(t, filepath.Join("docs", "spec", "25-type-inference.md"), "transform: (xs: [4]i32): i32")
		src := `map: (xs: [4]i32, f: (i32) -> i32): [4]i32 = [f(xs[0]), f(xs[1]), f(xs[2]), f(xs[3])]
fold: (xs: [4]i32, init: i32, f: (i32, i32) -> i32): i32 = f(f(f(f(init, xs[0]), xs[1]), xs[2]), xs[3])

` + block
		assertEmitsC(t, "25_type_inference_3.oak", src)
	})

	t.Run("25-type-inference/public-api-lambda", func(t *testing.T) {
		block := extractUniqueOakBlock(t, filepath.Join("docs", "spec", "25-type-inference.md"), "public_api: (x: Request): Response")
		src := `Request: type = struct { bytes: [4]u8 }
Parsed: type = struct { code: u32 }
Response: type = struct { status: u32 }

decode: (b: [4]u8): Parsed = Parsed { code: u32(b[0]) }
validate: (p: Parsed): Parsed = p
build_response: (p: Parsed): Response = Response { status: p.code }

` + block
		assertEmitsC(t, "25_type_inference_5.oak", src)
	})

	t.Run("40-records/length2-shape-constraint", func(t *testing.T) {
		block := extractUniqueOakBlock(t, filepath.Join("docs", "spec", "40-records.md"), "length2[T: XY]:")
		src := block + "\nPoint: type = struct { x: f32, y: f32 }\ndemo: (p: Point): f32 = length2(p)\n"
		assertEmitsC(t, "40_records_3.oak", src)
	})

	t.Run("50-borrowing/stage2-live-instances", func(t *testing.T) {
		src := extractUniqueOakBlock(t, filepath.Join("docs", "spec", "50-borrowing.md"), "i32_bits_u32(doms[2].count)")
		assertEmitsC(t, "50_borrowing_8e.oak", src)
	})

	t.Run("92-ffi/inbound-device-buffer", func(t *testing.T) {
		src := extractUniqueOakBlock(t, filepath.Join("docs", "spec", "92-ffi.md"), "device_buffer: (id: c.UInt32)")
		assertEmitsC(t, "92_ffi_2_7_1.oak", src)
	})

	t.Run("stdlib-readme/ring-cursor", func(t *testing.T) {
		src := extractUniqueOakBlock(t, filepath.Join("stdlib", "README.md"), "inserted: RingPush = ring_push[u8]")
		assertEmitsC(t, "stdlib_readme_ring.oak", src)
	})

	t.Run("stdlib-readme/concurrent-rings", func(t *testing.T) {
		src := extractUniqueOakBlock(t, filepath.Join("stdlib", "README.md"), "rings.spsc_push[u32]")
		dir := t.TempDir()
		if err := os.WriteFile(filepath.Join(dir, "oak.mod"), []byte("module example.com/rings_doc\noak 0.1.0\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(dir, "main.oak"), []byte(src), 0o644); err != nil {
			t.Fatal(err)
		}
		out, err := compiler.New().WithPackageDir(dir).EmitC().Get()
		if err != nil {
			t.Fatalf("stdlib_readme_rings.oak: EmitC failed: %v\n--- source ---\n%s", err, src)
		}
		if strings.Contains(out, "OAK_UNSUPPORTED") {
			t.Fatalf("stdlib_readme_rings.oak: emitted C contains OAK_UNSUPPORTED\n--- source ---\n%s", src)
		}
	})

	t.Run("stdlib-readme/intrusive-task", func(t *testing.T) {
		src := extractUniqueOakBlock(t, filepath.Join("stdlib", "README.md"), "slist: SListHook")
		assertEmitsC(t, "stdlib_readme_task.oak", src)
	})
}
