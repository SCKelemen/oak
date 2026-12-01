package main

import (
	"bufio"
	"bytes"
	"context"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"sync/atomic"
	"testing"
	"time"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/prove"
	"github.com/SCKelemen/oak/testrunner"
)

type tourCodeBlock struct {
	file      string
	startLine int // 1-based line number of opening fence
	info      string
	code      string
}

var (
	tourRejectInfoPattern = regexp.MustCompile(`^oak reject=(OAK-[A-Z][0-9]{4})$`)
	tourLinkPattern       = regexp.MustCompile(`!?\[[^\]]*\]\(([^)\s]+)(?:\s+"[^"]*")?\)`)
	tourHeadingPattern    = regexp.MustCompile(`^(#{1,6})\s+(.+?)\s*#*\s*$`)
	tourSlugStripPattern  = regexp.MustCompile(`[^a-z0-9\- ]+`)
	tourRetiredPatterns   = []struct {
		name string
		re   *regexp.Regexp
	}{
		{"fn name[T] legacy generic syntax", regexp.MustCompile(`\bfn\s+[A-Za-z_][A-Za-z0-9_]*\s*\[`)},
		{"Type::Variant legacy constructor syntax", regexp.MustCompile(`\b[A-Z][A-Za-z0-9_]*::[A-Z][A-Za-z0-9_]*\b`)},
		{"Optional[T] legacy option spelling", regexp.MustCompile(`\bOptional\[`)},
		{"lowercase bool type spelling", regexp.MustCompile(`:\s*bool\b`)},
	}
)

// tourExpectedChapters lists every chapter expected under docs/tour/.
var tourExpectedChapters = []string{
	"README.md",
	"01-first-program.md",
	"02-values-and-integers.md",
	"03-functions-and-control.md",
	"04-records-and-structs.md",
	"05-adts-and-matching.md",
	"06-arrays-views-spans-and-borrowing.md",
	"07-generics-and-refinements.md",
	"08-effects-and-discipline.md",
	"09-modules-and-packages.md",
	"10-testing.md",
	"11-proving-and-protocols.md",
	"12-ffi-and-targets.md",
}

// tourStrictWarningCodes are diagnostics emitted as warnings under the default
// profile that become rejections under --profile strict.
var tourStrictWarningCodes = map[string]bool{
	"OAK-B0110": true,
	"OAK-B0122": true,
	"OAK-B0123": true,
	"OAK-D0102": true,
	"OAK-D0103": true,
	"OAK-T0501": true,
}

func tourFiles(t *testing.T) []string {
	t.Helper()
	files, err := filepath.Glob(filepath.Join("docs", "tour", "*.md"))
	if err != nil {
		t.Fatal(err)
	}
	sort.Strings(files)
	if len(files) == 0 {
		t.Fatal("no chapters found under docs/tour")
	}
	return files
}

func parseTourCodeBlocks(t *testing.T, file string) []tourCodeBlock {
	t.Helper()
	f, err := os.Open(file)
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()

	var blocks []tourCodeBlock
	scanner := bufio.NewScanner(f)
	scanner.Buffer(make([]byte, 0, 1<<20), 1<<24)

	inFence := false
	fencePrefix := ""
	var current tourCodeBlock
	var body strings.Builder
	lineNo := 0

	for scanner.Scan() {
		lineNo++
		line := scanner.Text()
		trimmed := strings.TrimSpace(line)
		if !inFence {
			if strings.HasPrefix(trimmed, "```") {
				ticks := 0
				for ticks < len(trimmed) && trimmed[ticks] == '`' {
					ticks++
				}
				fencePrefix = strings.Repeat("`", ticks)
				inFence = true
				current = tourCodeBlock{
					file:      file,
					startLine: lineNo,
					info:      strings.TrimSpace(trimmed[ticks:]),
				}
				body.Reset()
			}
			continue
		}
		if strings.HasPrefix(trimmed, fencePrefix) && strings.Trim(trimmed, "`") == "" {
			current.code = body.String()
			blocks = append(blocks, current)
			inFence = false
			fencePrefix = ""
			continue
		}
		body.WriteString(line)
		body.WriteByte('\n')
	}
	if err := scanner.Err(); err != nil {
		t.Fatal(err)
	}
	if inFence {
		t.Fatalf("%s:%d: unclosed fenced code block", file, current.startLine)
	}
	return blocks
}

func validTourInfoString(info string) bool {
	switch info {
	case "oak", "oak test", "oak prove", "oak prove=refuted", "sh", "text", "oak-mod":
		return true
	default:
		return tourRejectInfoPattern.MatchString(info)
	}
}

func markdownHeadingSlugs(t *testing.T, file string) map[string]bool {
	t.Helper()
	data, err := os.ReadFile(file)
	if err != nil {
		t.Fatal(err)
	}
	slugs := map[string]bool{}
	counts := map[string]int{}
	inFence := false
	for _, line := range strings.Split(string(data), "\n") {
		trimmed := strings.TrimSpace(line)
		if strings.HasPrefix(trimmed, "```") {
			inFence = !inFence
			continue
		}
		if inFence {
			continue
		}
		m := tourHeadingPattern.FindStringSubmatch(line)
		if m == nil {
			continue
		}
		heading := strings.ToLower(strings.TrimSpace(m[2]))
		heading = strings.ReplaceAll(heading, "`", "")
		heading = tourSlugStripPattern.ReplaceAllString(heading, "")
		slug := strings.ReplaceAll(heading, " ", "-")
		if n := counts[slug]; n > 0 {
			slugs[fmt.Sprintf("%s-%d", slug, n)] = true
		} else {
			slugs[slug] = true
		}
		counts[slug]++
	}
	return slugs
}

func stripInlineCodeSpans(line string) string {
	var out strings.Builder
	inCode := false
	for i := 0; i < len(line); i++ {
		if line[i] == '`' {
			inCode = !inCode
			continue
		}
		if !inCode {
			out.WriteByte(line[i])
		}
	}
	return out.String()
}

func TestDocsTourStructureAndLinks(t *testing.T) {
	files := tourFiles(t)

	gotNames := make([]string, len(files))
	for i, f := range files {
		gotNames[i] = filepath.Base(f)
	}
	wantNames := append([]string(nil), tourExpectedChapters...)
	sort.Strings(wantNames)
	if strings.Join(gotNames, ",") != strings.Join(wantNames, ",") {
		t.Fatalf("docs/tour chapters mismatch:\n got: %v\nwant: %v", gotNames, wantNames)
	}

	readmePath := filepath.Join("docs", "tour", "README.md")
	readmeBytes, err := os.ReadFile(readmePath)
	if err != nil {
		t.Fatal(err)
	}
	readmeText := string(readmeBytes)
	for _, chapter := range tourExpectedChapters {
		if chapter == "README.md" {
			continue
		}
		if !strings.Contains(readmeText, "("+chapter+")") {
			t.Errorf("%s does not link to chapter %s", readmePath, chapter)
		}
	}

	slugCache := map[string]map[string]bool{}
	headingsFor := func(path string) map[string]bool {
		if s, ok := slugCache[path]; ok {
			return s
		}
		s := markdownHeadingSlugs(t, path)
		slugCache[path] = s
		return s
	}

	for _, file := range files {
		for _, problem := range tableProblems(t, file) {
			t.Error(problem)
		}

		for _, blk := range parseTourCodeBlocks(t, file) {
			if !validTourInfoString(blk.info) {
				t.Errorf("%s:%d: disallowed fenced code block info string %q", blk.file, blk.startLine, blk.info)
			}
			if blk.info == "oak" || blk.info == "oak test" || blk.info == "oak prove" || blk.info == "oak prove=refuted" {
				for _, retired := range tourRetiredPatterns {
					if retired.re.MatchString(blk.code) {
						t.Errorf("%s:%d: retired syntax (%s) in %q block", blk.file, blk.startLine, retired.name, blk.info)
					}
				}
			}
		}

		data, err := os.ReadFile(file)
		if err != nil {
			t.Fatal(err)
		}
		inFence := false
		for i, line := range strings.Split(string(data), "\n") {
			trimmed := strings.TrimSpace(line)
			if strings.HasPrefix(trimmed, "```") {
				inFence = !inFence
				continue
			}
			if inFence {
				continue
			}
			cleaned := stripInlineCodeSpans(line)
			for _, match := range tourLinkPattern.FindAllStringSubmatch(cleaned, -1) {
				rawTarget := match[1]
				if strings.HasPrefix(rawTarget, "http://") || strings.HasPrefix(rawTarget, "https://") || strings.HasPrefix(rawTarget, "mailto:") {
					continue
				}
				relPath, anchor, hasAnchor := strings.Cut(rawTarget, "#")
				var targetPath string
				if relPath == "" {
					targetPath = file
				} else {
					targetPath = filepath.Clean(filepath.Join(filepath.Dir(file), relPath))
					if _, err := os.Stat(targetPath); err != nil {
						t.Errorf("%s:%d: broken relative link %q (resolved to %s)", file, i+1, rawTarget, targetPath)
						continue
					}
				}
				if hasAnchor && anchor != "" {
					info, err := os.Stat(targetPath)
					if err == nil && !info.IsDir() {
						if !headingsFor(targetPath)[anchor] {
							t.Errorf("%s:%d: broken anchor %q in link %q", file, i+1, anchor, rawTarget)
						}
					}
				}
			}
		}
	}
}

func tourNeedsPackageLoader(tree *compiler.SyntaxTree) bool {
	if tree == nil || tree.Root == nil {
		return false
	}
	for _, stmt := range tree.Root.Statements {
		switch s := stmt.(type) {
		case *ast.ModuleDeclaration:
			return true
		case *ast.PackageStatement:
			return true
		case *ast.ImportStatement:
			if s.Alias != nil || s.Path == nil || (s.Path.Value != "std" && s.Path.Value != "testing") {
				return true
			}
		}
	}
	return false
}

func tourHasMain(tree *compiler.SyntaxTree) bool {
	if tree == nil || tree.Root == nil {
		return false
	}
	for _, stmt := range tree.Root.Statements {
		fn, ok := stmt.(*ast.FunctionStatement)
		if !ok || fn.Name == nil || fn.Receiver != nil {
			continue
		}
		if fn.Name.Value == "main" && len(fn.Parameters) == 0 && !fn.Theorem {
			return true
		}
	}
	return false
}

func tourCompilation(dir, name, code string) (compiler.Compilation, bool) {
	filePath := filepath.Join(dir, name)
	single := compiler.New().WithSource(filePath, code)
	tree, err := single.Parse().Get()
	if err != nil {
		return single, false
	}
	hasMain := tourHasMain(tree)
	if tourNeedsPackageLoader(tree) {
		return compiler.New().WithSessionSources(dir, map[string]string{
			filePath: code,
		}), hasMain
	}
	return single, hasMain
}

func tourCCPath() string {
	if cc := strings.TrimSpace(os.Getenv("OAK_CC")); cc != "" {
		return cc
	}
	return "cc"
}

func TestDocsTourCodeBlocks(t *testing.T) {
	files := tourFiles(t)
	cc := tourCCPath()
	if _, err := exec.LookPath(cc); err != nil {
		t.Fatalf("C compiler %q not found on PATH: %v", cc, err)
	}

	var (
		totalOak      atomic.Int64
		totalExecuted atomic.Int64
		totalReject   atomic.Int64
		totalTest     atomic.Int64
		totalProve    atomic.Int64
		totalRefuted  atomic.Int64
		totalMod      atomic.Int64
	)

	t.Run("blocks", func(t *testing.T) {
		for _, file := range files {
			chapter := filepath.Base(file)
			blocks := parseTourCodeBlocks(t, file)
			for idx, blk := range blocks {
				blk := blk
				name := fmt.Sprintf("%s/L%d_%d_%s", chapter, blk.startLine, idx+1, strings.ReplaceAll(blk.info, " ", "_"))
				switch {
				case blk.info == "oak":
					totalOak.Add(1)
					t.Run(name, func(t *testing.T) {
						t.Parallel()
						dir := t.TempDir()
						srcName := fmt.Sprintf("block_%d.oak", blk.startLine)
						if err := os.WriteFile(filepath.Join(dir, srcName), []byte(blk.code), 0o644); err != nil {
							t.Fatal(err)
						}
						comp, hasMain := tourCompilation(dir, srcName, blk.code)
						cCode, err := comp.EmitC().Get()
						if err != nil {
							t.Fatalf("%s:%d: EmitC failed:\n%v\n--- source ---\n%s", blk.file, blk.startLine, err, blk.code)
						}
						cPath := filepath.Join(dir, "program.c")
						if err := os.WriteFile(cPath, []byte(cCode), 0o644); err != nil {
							t.Fatal(err)
						}
						syntaxCmd := exec.Command(cc, "-std=c99", "-ffp-contract=off", "-Wno-parentheses-equality", "-fsyntax-only", cPath)
						if out, err := syntaxCmd.CombinedOutput(); err != nil {
							t.Fatalf("%s:%d: C syntax check failed: %v\n%s", blk.file, blk.startLine, err, string(out))
						}
						if hasMain {
							totalExecuted.Add(1)
							binPath := filepath.Join(dir, "program")
							buildCmd := exec.Command(cc, "-std=c99", "-ffp-contract=off", "-Wno-parentheses-equality", "-O0", cPath, "-o", binPath, "-lm")
							if out, err := buildCmd.CombinedOutput(); err != nil {
								t.Fatalf("%s:%d: C build failed: %v\n%s", blk.file, blk.startLine, err, string(out))
							}
							ctx, cancel := context.WithTimeout(context.Background(), 15*time.Second)
							defer cancel()
							runCmd := exec.CommandContext(ctx, binPath)
							if out, err := runCmd.CombinedOutput(); err != nil {
								t.Fatalf("%s:%d: compiled program did not exit 0: %v\noutput:\n%s", blk.file, blk.startLine, err, string(out))
							}
						}
					})

				case tourRejectInfoPattern.MatchString(blk.info):
					totalReject.Add(1)
					wantCode := tourRejectInfoPattern.FindStringSubmatch(blk.info)[1]
					t.Run(name, func(t *testing.T) {
						t.Parallel()
						dir := t.TempDir()
						srcName := fmt.Sprintf("reject_%d.oak", blk.startLine)
						if err := os.WriteFile(filepath.Join(dir, srcName), []byte(blk.code), 0o644); err != nil {
							t.Fatal(err)
						}
						comp, _ := tourCompilation(dir, srcName, blk.code)
						if tourStrictWarningCodes[wantCode] {
							comp = comp.WithProfile("strict")
						}
						_, err := comp.Check().Get()
						if err == nil {
							t.Fatalf("%s:%d: expected diagnostic %s, but Check() succeeded\n--- source ---\n%s", blk.file, blk.startLine, wantCode, blk.code)
						}
						if !strings.Contains(err.Error(), wantCode) {
							t.Fatalf("%s:%d: expected diagnostic %s, got:\n%v\n--- source ---\n%s", blk.file, blk.startLine, wantCode, err, blk.code)
						}
					})

				case blk.info == "oak prove" || blk.info == "oak prove=refuted":
					if blk.info == "oak prove" {
						totalProve.Add(1)
					} else {
						totalRefuted.Add(1)
					}
					expectRefuted := blk.info == "oak prove=refuted"
					t.Run(name, func(t *testing.T) {
						t.Parallel()
						dir := t.TempDir()
						srcName := fmt.Sprintf("prove_%d.oak", blk.startLine)
						if err := os.WriteFile(filepath.Join(dir, srcName), []byte(blk.code), 0o644); err != nil {
							t.Fatal(err)
						}
						comp, _ := tourCompilation(dir, srcName, blk.code)
						model, err := comp.WithSyntaxRewrite(prove.Obligations).Check().Get()
						if err != nil {
							t.Fatalf("%s:%d: Check() failed before prove:\n%v\n--- source ---\n%s", blk.file, blk.startLine, err, blk.code)
						}
						results, err := prove.Theorems(model, 0)
						if err != nil {
							t.Fatalf("%s:%d: prove.Theorems failed: %v", blk.file, blk.startLine, err)
						}
						if len(results) == 0 {
							t.Fatalf("%s:%d: prove block produced zero theorem results", blk.file, blk.startLine)
						}
						refutedCount := 0
						for _, r := range results {
							if r.Advisory {
								continue
							}
							if expectRefuted {
								if r.Status == prove.Refuted {
									refutedCount++
								}
								continue
							}
							if r.Status != prove.Decided {
								t.Errorf("%s:%d: theorem %s has status %q (%s), want %q", blk.file, blk.startLine, r.Name, r.Status, r.Detail, prove.Decided)
							}
						}
						if expectRefuted && refutedCount == 0 {
							t.Fatalf("%s:%d: expected at least one refuted theorem, got:\n%s", blk.file, blk.startLine, prove.Summary(results))
						}
					})

				case blk.info == "oak test":
					totalTest.Add(1)
					t.Run(name, func(t *testing.T) {
						t.Parallel()
						dir := t.TempDir()
						testFile := filepath.Join(dir, "tour_test.oak")
						if err := os.WriteFile(testFile, []byte(blk.code), 0o644); err != nil {
							t.Fatal(err)
						}
						cfg := testrunner.Defaults()
						cfg.CC = cc
						cfg.Runs = 20
						cfg.Timeout = 15 * time.Second
						var stdout, stderr bytes.Buffer
						exitCode := testrunner.Run(cfg, []string{testFile}, &stdout, &stderr)
						if exitCode != 0 {
							t.Fatalf("%s:%d: oak test failed (exit %d)\nstdout:\n%s\nstderr:\n%s\n--- source ---\n%s",
								blk.file, blk.startLine, exitCode, stdout.String(), stderr.String(), blk.code)
						}
					})

				case blk.info == "oak-mod":
					totalMod.Add(1)
					t.Run(name, func(t *testing.T) {
						t.Parallel()
						if _, err := modules.ParseManifest(blk.code); err != nil {
							t.Fatalf("%s:%d: invalid oak.mod snippet: %v\n--- manifest ---\n%s", blk.file, blk.startLine, err, blk.code)
						}
					})

				case blk.info == "sh", blk.info == "text":
					if strings.TrimSpace(blk.code) == "" {
						t.Errorf("%s:%d: empty %s code block", blk.file, blk.startLine, blk.info)
					}

				default:
					t.Errorf("%s:%d: unsupported fenced code block info %q", blk.file, blk.startLine, blk.info)
				}
			}
		}
	})

	if totalOak.Load() == 0 || totalReject.Load() == 0 || totalProve.Load() == 0 || totalTest.Load() == 0 {
		t.Fatalf("unexpectedly low tour coverage: oak=%d executed=%d reject=%d test=%d prove=%d refuted=%d mod=%d",
			totalOak.Load(), totalExecuted.Load(), totalReject.Load(), totalTest.Load(), totalProve.Load(), totalRefuted.Load(), totalMod.Load())
	}
	t.Logf("verified tour blocks: oak=%d (executed=%d), reject=%d, test=%d, prove=%d, prove=refuted=%d, oak-mod=%d",
		totalOak.Load(), totalExecuted.Load(), totalReject.Load(), totalTest.Load(), totalProve.Load(), totalRefuted.Load(), totalMod.Load())
}

// TestDocsTourShellCommandsValid holds the `oak` command lines in the
// tour's shell blocks to the commands the binary registers: each names a
// command that exists and gives it only flags that command has.
// TestDocsTourCodeBlocks compiles and runs the tour's Oak blocks and asks
// of a shell block only that it is not empty, and
// TestDocsREADMECommandsValid checks the command lines of the README, the
// install guide and the command manual, not the tour's: chapter 9 showed
// `oak mod api -o api.json .`, and `oak mod api` has no `-o`.
//
// A line is checked as it is written, without being run: the command and
// its flags, not what the command then does with its operands. A line with
// a placeholder (`<digest>`) is not a command line and is skipped.
func TestDocsTourShellCommandsValid(t *testing.T) {
	app := newApp()
	checked := 0
	for _, file := range tourFiles(t) {
		for _, blk := range parseTourCodeBlocks(t, file) {
			if blk.info != "sh" {
				continue
			}
			for offset, line := range strings.Split(blk.code, "\n") {
				args := parseOakInvocation(line)
				if len(args) == 0 || hasUsagePlaceholder(args) {
					continue
				}
				checked++
				if err := validateOakCommandArgs(app.Root, args); err != nil {
					t.Errorf("%s:%d: `oak %s`: %v", blk.file, blk.startLine+1+offset, strings.Join(args, " "), err)
				}
			}
		}
	}
	if checked == 0 {
		t.Fatal("no oak command line found in the shell blocks of the tour")
	}
	t.Logf("checked %d oak command lines in the tour's shell blocks", checked)
}

// TestDocsShellCommandCheckAgreesWithTheBinary holds the check itself. A
// line it refuses is one the binary refuses as a usage error before it
// does anything (exit status 2), the tour's old line among them, and the
// lines it accepts are spelled as the corrected tour and the manual spell
// them.
func TestDocsShellCommandCheckAgreesWithTheBinary(t *testing.T) {
	root := newApp().Root
	for _, line := range []string{
		"oak mod api -o api.json .",
		"oak mod api --output api.json .",
		"oak mod get example.com/dep@1.0.0",
		"oak frobnicate hello.oak",
		"oak build --no-such-flag hello.oak",
		"oak build -target core/wasm32 hello.oak",
	} {
		args := parseOakInvocation(line)
		if validateOakCommandArgs(root, args) == nil {
			t.Errorf("`%s` is accepted by the check", line)
		}
		if code, out := oak(t, args...); code != 2 {
			t.Errorf("`%s`: the binary exits %d, want the usage error 2:\n%s", line, code, out)
		}
	}
	for _, line := range []string{
		"oak mod api . > api.json",
		"oak mod api --package example.com/hello/geometry --package-version 1.0.0 geometry",
		"oak mod pack -o hello-0.1.0.tar.gz .",
		"oak mod tidy -w",
		"oak mod",
		"oak run hello.oak -- --verbose",
		"oak test --run '^Property' --runs 500 --seed 42 ./examples/testing",
		"./build/oak version",
	} {
		args := parseOakInvocation(line)
		if len(args) == 0 {
			t.Errorf("`%s` is not read as an oak command line", line)
			continue
		}
		if err := validateOakCommandArgs(root, args); err != nil {
			t.Errorf("`%s` is refused by the check: %v", line, err)
		}
	}
}
