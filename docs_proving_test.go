package main

import (
	"bufio"
	"bytes"
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/prove"
	oaktarget "github.com/SCKelemen/oak/target"
)

var expectedProvingChapters = []string{
	"README.md",
	"01-theorems-and-verdicts.md",
	"02-discharge-ladder-and-budgets.md",
	"03-quantifiers-laws-and-refinements.md",
	"04-protocols-and-liveness.md",
	"05-verified-builds-and-tcb.md",
	"06-from-lean-tla-sail-stateright.md",
}

type fencedBlock struct {
	file string
	line int
	info string
	code string
}

func provingDocFiles(t *testing.T) []string {
	t.Helper()
	files, err := filepath.Glob(filepath.Join("docs", "proving", "*.md"))
	if err != nil {
		t.Fatal(err)
	}
	sort.Strings(files)
	if len(files) == 0 {
		t.Fatal("no Markdown files found under docs/proving")
	}
	return files
}

func parseFencedBlocks(t *testing.T, file string) []fencedBlock {
	t.Helper()
	f, err := os.Open(file)
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()

	var blocks []fencedBlock
	var cur *fencedBlock
	var buf strings.Builder

	sc := bufio.NewScanner(f)
	sc.Buffer(make([]byte, 0, 1<<20), 1<<24)
	lineNo := 0
	for sc.Scan() {
		lineNo++
		line := sc.Text()
		trimmed := strings.TrimSpace(line)
		if cur == nil {
			if strings.HasPrefix(trimmed, "```") {
				cur = &fencedBlock{
					file: file,
					line: lineNo,
					info: strings.TrimSpace(strings.TrimPrefix(trimmed, "```")),
				}
				buf.Reset()
			}
			continue
		}
		if trimmed == "```" {
			cur.code = buf.String()
			blocks = append(blocks, *cur)
			cur = nil
			continue
		}
		buf.WriteString(line)
		buf.WriteByte('\n')
	}
	if err := sc.Err(); err != nil {
		t.Fatal(err)
	}
	if cur != nil {
		t.Fatalf("%s:%d: unclosed fenced code block", file, cur.line)
	}
	return blocks
}

func parseProveExpect(spec string) (map[string]prove.Status, error) {
	spec = strings.TrimSpace(spec)
	if spec == "" {
		return nil, fmt.Errorf("empty expect= list")
	}
	want := make(map[string]prove.Status)
	for _, entry := range strings.Split(spec, ",") {
		entry = strings.TrimSpace(entry)
		if entry == "" {
			return nil, fmt.Errorf("empty entry in expect=%q", spec)
		}
		sep := strings.LastIndexByte(entry, ':')
		if sep <= 0 || sep == len(entry)-1 {
			return nil, fmt.Errorf("malformed expect entry %q (want name:status)", entry)
		}
		name := strings.TrimSpace(entry[:sep])
		status := prove.Status(strings.TrimSpace(entry[sep+1:]))
		switch status {
		case prove.Decided, prove.Refuted, prove.Proved, prove.Open:
		default:
			return nil, fmt.Errorf("unknown expected status %q for %q", status, name)
		}
		if _, dup := want[name]; dup {
			return nil, fmt.Errorf("duplicate expected verdict for %q", name)
		}
		want[name] = status
	}
	return want, nil
}

func hasMainFunction(model *compiler.SemanticModel) bool {
	if model == nil || model.Tree == nil || model.Tree.Root == nil {
		return false
	}
	for _, stmt := range model.Tree.Root.Statements {
		fn, ok := stmt.(*ast.FunctionStatement)
		if ok && fn.Name != nil && fn.Name.Value == "main" && fn.Receiver == nil {
			return true
		}
	}
	return false
}

func TestDocsProvingChaptersExist(t *testing.T) {
	files := provingDocFiles(t)
	have := make(map[string]bool, len(files))
	for _, f := range files {
		have[filepath.Base(f)] = true
	}
	for _, want := range expectedProvingChapters {
		if !have[want] {
			t.Errorf("missing expected proving guide chapter docs/proving/%s", want)
		}
	}
}

func TestDocsProvingExamples(t *testing.T) {
	files := provingDocFiles(t)
	host := oaktarget.Host()

	var (
		totalProvedBlocks  int
		totalVerdicts      int
		decidedCount       int
		refutedCECount     int
		refutedTrapCount   int
		openCount          int
		runnableOakCount   int
		jsonBlocksVerified int
	)

	for _, file := range files {
		blocks := parseFencedBlocks(t, file)
		for _, blk := range blocks {
			label := fmt.Sprintf("%s:%d", blk.file, blk.line)
			info := blk.info
			if info == "" {
				t.Fatalf("%s: unannotated fenced code block", label)
			}
			switch {
			case info == "oak prove":
				totalProvedBlocks++
				t.Run(label, func(t *testing.T) {
					model, err := compiler.New().
						WithSyntaxRewrite(prove.Obligations).
						WithSource(label, blk.code).
						Check().
						Get()
					if err != nil {
						t.Fatalf("%s: check failed: %v", label, err)
					}
					results, err := prove.Theorems(model, 0)
					if err != nil {
						t.Fatalf("%s: prove.Theorems failed: %v", label, err)
					}
					if len(results) == 0 {
						t.Fatalf("%s: oak prove block declared zero theorems or obligations", label)
					}
					for _, r := range results {
						totalVerdicts++
						if r.Status != prove.Decided {
							t.Errorf("%s: %s got %s (%s), want decided", label, r.Name, r.Status, r.Detail)
						} else {
							decidedCount++
						}
					}
				})

			case strings.HasPrefix(info, "oak prove expect="):
				totalProvedBlocks++
				want, err := parseProveExpect(strings.TrimPrefix(info, "oak prove expect="))
				if err != nil {
					t.Fatalf("%s: %v", label, err)
				}
				t.Run(label, func(t *testing.T) {
					model, err := compiler.New().
						WithSyntaxRewrite(prove.Obligations).
						WithSource(label, blk.code).
						Check().
						Get()
					if err != nil {
						t.Fatalf("%s: check failed: %v", label, err)
					}
					results, err := prove.Theorems(model, 0)
					if err != nil {
						t.Fatalf("%s: prove.Theorems failed: %v", label, err)
					}
					got := make(map[string]prove.Result, len(results))
					for _, r := range results {
						if _, dup := got[r.Name]; dup {
							t.Fatalf("%s: duplicate verdict row %q", label, r.Name)
						}
						got[r.Name] = r
					}
					for name, wantStatus := range want {
						r, ok := got[name]
						if !ok {
							t.Errorf("%s: missing expected verdict %q (got rows: %v)", label, name, resultNames(results))
							continue
						}
						totalVerdicts++
						if r.Status != wantStatus {
							t.Errorf("%s: %s got %s (%s), want %s", label, name, r.Status, r.Detail, wantStatus)
							continue
						}
						switch r.Status {
						case prove.Decided:
							decidedCount++
						case prove.Refuted:
							if strings.TrimSpace(r.Detail) == "" {
								t.Errorf("%s: refuted %s has empty detail", label, name)
							}
							if r.Invariant && r.Trace == nil {
								t.Errorf("%s: refuted invariant %s missing replayable trace (%s)", label, name, r.Detail)
							}
							if strings.Contains(r.Detail, "traps") {
								refutedTrapCount++
							} else {
								refutedCECount++
							}
						case prove.Open:
							openCount++
						}
					}
					for _, r := range results {
						if _, listed := want[r.Name]; !listed {
							t.Errorf("%s: unexpected extra verdict row %q (%s: %s) not listed in expect=", label, r.Name, r.Status, r.Detail)
						}
					}
				})

			case info == "oak":
				t.Run(label, func(t *testing.T) {
					comp := compiler.New().WithSource(label, blk.code)
					cSrc, err := comp.EmitC().Get()
					if err != nil {
						t.Fatalf("%s: EmitC failed: %v", label, err)
					}
					if strings.TrimSpace(cSrc) == "" {
						t.Fatalf("%s: EmitC produced empty C", label)
					}
					model, err := comp.Check().Get()
					if err != nil {
						t.Fatalf("%s: Check failed: %v", label, err)
					}
					if hasMainFunction(model) {
						runnableOakCount++
						bin := filepath.Join(t.TempDir(), "docprog")
						var buildOut bytes.Buffer
						if err := compileBinaryTo(&buildOut, &buildOut, comp, bin, defaultAsmMode(host), host, ""); err != nil {
							t.Fatalf("%s: compileBinary failed: %v\n%s", label, err, buildOut.String())
						}
						cmd := exec.Command(bin)
						if out, err := cmd.CombinedOutput(); err != nil {
							t.Fatalf("%s: compiled program exited non-zero: %v\n%s", label, err, out)
						}
					}
				})

			case info == "json":
				jsonBlocksVerified++
				if !json.Valid([]byte(blk.code)) {
					t.Errorf("%s: invalid JSON block", label)
				} else {
					var report prove.JSONReport
					if err := json.Unmarshal([]byte(blk.code), &report); err != nil {
						t.Errorf("%s: failed to unmarshal JSONReport: %v", label, err)
					} else if report.SchemaVersion != prove.JSONSchemaVersion {
						t.Errorf("%s: schema_version = %d, want %d", label, report.SchemaVersion, prove.JSONSchemaVersion)
					}
				}

			case info == "sh", info == "text", info == "lean", info == "tla", info == "rust", info == "sail":
				if strings.TrimSpace(blk.code) == "" {
					t.Errorf("%s: empty %s block", label, info)
				}

			default:
				t.Fatalf("%s: unsupported fenced code block info string %q", label, info)
			}
		}
	}

	if totalVerdicts < 15 {
		t.Errorf("expected at least 15 live-proved verdicts across docs/proving, got %d", totalVerdicts)
	}
	if decidedCount == 0 || refutedCECount == 0 || refutedTrapCount == 0 || openCount == 0 {
		t.Errorf("expected live coverage of decided (%d), refuted-counterexample (%d), refuted-trap (%d), and open (%d)",
			decidedCount, refutedCECount, refutedTrapCount, openCount)
	}
	if runnableOakCount == 0 {
		t.Errorf("expected at least one compiled and executed oak block with main")
	}
	t.Logf("docs/proving gate: %d proof blocks, %d live verdicts (%d decided, %d refuted-ce, %d refuted-trap, %d open), %d runnable oak programs, %d JSON blocks",
		totalProvedBlocks, totalVerdicts, decidedCount, refutedCECount, refutedTrapCount, openCount, runnableOakCount, jsonBlocksVerified)
}

func resultNames(results []prove.Result) []string {
	names := make([]string, len(results))
	for i, r := range results {
		names[i] = fmt.Sprintf("%s:%s", r.Name, r.Status)
	}
	return names
}

func TestDocsProvingTablesAreRectangular(t *testing.T) {
	for _, file := range provingDocFiles(t) {
		for _, problem := range tableProblems(t, file) {
			t.Error(problem)
		}
	}
}

func TestDocsProvingWordLevelAndVerifiedProfile(t *testing.T) {
	// Verify every theorem in Chapter 2's word-level block closes in 0 BDD nodes.
	ch2 := filepath.Join("docs", "proving", "02-discharge-ladder-and-budgets.md")
	wordLevelChecked := 0
	for _, blk := range parseFencedBlocks(t, ch2) {
		if blk.info != "oak prove" || !strings.Contains(blk.code, "u64_divmod") {
			continue
		}
		model, err := compiler.New().
			WithSyntaxRewrite(prove.Obligations).
			WithSource(ch2, blk.code).
			Check().
			Get()
		if err != nil {
			t.Fatalf("word-level block check failed: %v", err)
		}
		results, err := prove.Theorems(model, 0)
		if err != nil {
			t.Fatalf("word-level prove.Theorems failed: %v", err)
		}
		for _, r := range results {
			wordLevelChecked++
			if r.Status != prove.Decided || r.Nodes != 0 || !strings.Contains(r.Detail, "word-level") {
				t.Errorf("%s: got status=%s nodes=%d detail=%q, want word-level decided in 0 BDD nodes",
					r.Name, r.Status, r.Nodes, r.Detail)
			}
		}
	}
	if wordLevelChecked < 9 {
		t.Fatalf("expected at least 9 word-level theorems checked in %s, got %d", ch2, wordLevelChecked)
	}

	// Verify Chapter 5's verified-profile example actually links under --verified.
	ch5 := filepath.Join("docs", "proving", "05-verified-builds-and-tcb.md")
	verifiedChecked := 0
	linuxArm64 := oaktarget.Target{OS: oaktarget.OSLinux, Arch: oaktarget.ArchArm64}
	for _, blk := range parseFencedBlocks(t, ch5) {
		if blk.info != "oak" {
			continue
		}
		verifiedChecked++
		image, err := compiler.New().
			WithSource(ch5, blk.code).
			WithTarget(linuxArm64).
			WithVerifiedProfile().
			EmitExecutable().
			Get()
		if err != nil {
			t.Fatalf("%s:%d: verified profile build failed: %v", blk.file, blk.line, err)
		}
		if len(image) == 0 {
			t.Fatalf("%s:%d: verified profile emitted empty executable", blk.file, blk.line)
		}
	}
	if verifiedChecked == 0 {
		t.Fatalf("expected at least one oak verified-profile example in %s", ch5)
	}
}

var (
	inlineCodeSpanRe = regexp.MustCompile("`[^`]*`")
	markdownLinkRe   = regexp.MustCompile(`!?\[[^\]]+\]\(([^)\s]+)(?:\s+"[^"]*")?\)`)
)

func TestDocsProvingLinksResolve(t *testing.T) {
	for _, file := range provingDocFiles(t) {
		data, err := os.ReadFile(file)
		if err != nil {
			t.Fatal(err)
		}
		dir := filepath.Dir(file)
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
			stripped := inlineCodeSpanRe.ReplaceAllString(line, "")
			for _, m := range markdownLinkRe.FindAllStringSubmatch(stripped, -1) {
				target := m[1]
				if strings.HasPrefix(target, "http://") || strings.HasPrefix(target, "https://") || strings.HasPrefix(target, "mailto:") {
					continue
				}
				pathPart, _, _ := strings.Cut(target, "#")
				if pathPart == "" {
					continue
				}
				resolved := filepath.Clean(filepath.Join(dir, pathPart))
				if _, err := os.Stat(resolved); err != nil {
					t.Errorf("%s:%d: broken relative link %q -> %s (%v)", file, i+1, target, resolved, err)
				}
			}
		}
	}
}
