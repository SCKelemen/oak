// Command retirement counts what version 1 of Oak is to retire, and what
// retires it, at one commit of the repository.
//
// Version 1 replaces Lean, TLC, Apalache, Stateright and Sail with Oak's own
// proofs (docs/notes/v1-roadmap-2026-11.md, gates G15 to G17). The command
// reads the sources of those tools and of their replacement and counts them:
//
//	Lean       files, lines and theorems under spec/lean, the generated
//	           checks apart from the rest, and the Lean files elsewhere
//	Oak        theorem declarations in Oak source, by directory
//	checkers   the workflow jobs that name TLC, Apalache, Stateright, Sail
//	           or Lean; the TLA+ modules and the Sail sources
//	semantics  the instruction semantics kept in Go under asm
//
// It builds and runs none of those tools. It is a count and not a rule:
// nothing here fails because a number grew. The definitions are those of
// the inventories of 2026-12-01 (docs/notes/v1-roadmap-2026-12), so that
// their series continues; each is stated below where it is implemented.
// docs/notes/retirement-counts.md keeps the record.
//
// Usage:
//
//	go run ./tools/retirement                the counts of HEAD, as a table
//	go run ./tools/retirement --json         the same, as JSON
//	go run ./tools/retirement --row          HEAD's row of the record
//	go run ./tools/retirement --diff COMMIT  what changed from COMMIT to HEAD,
//	                                         as Markdown for a pull request
//	go run ./tools/retirement --rev COMMIT   count COMMIT in place of HEAD
//	go run ./tools/retirement --dir DIR      count a directory, not a commit
//
// A commit is read from the repository's objects and not from the working
// tree, so the counts are those of the commit that is named beside them:
// build outputs and changes that are not committed are never counted. For
// what a branch changes, give --diff the commit it started from:
//
//	go run ./tools/retirement --diff "$(git merge-base origin/specification HEAD)"
package main

import (
	"bufio"
	"bytes"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"io/fs"
	"os"
	"os/exec"
	"path"
	"path/filepath"
	"regexp"
	"sort"
	"strconv"
	"strings"
	"time"
	"unicode"
	"unicode/utf8"
)

// proofs counts proof sources: files, their lines, and the theorems they
// declare.
type proofs struct {
	Files    int `json:"files"`
	Lines    int `json:"lines"`
	Theorems int `json:"theorems"`
}

func (p *proofs) add(q proofs) {
	p.Files += q.Files
	p.Lines += q.Lines
	p.Theorems += q.Theorems
}

// sources counts files and their lines.
type sources struct {
	Files int `json:"files"`
	Lines int `json:"lines"`
}

func (s *sources) add(data []byte) {
	s.Files++
	s.Lines += lineCount(data)
}

// stated counts the Oak theorems of a directory and the files that state
// them.
type stated struct {
	Files    int `json:"files"`
	Theorems int `json:"theorems"`
}

// checkedJob is a workflow job that names at least one external checker.
type checkedJob struct {
	Workflow string   `json:"workflow"`
	Job      string   `json:"job"`
	Tools    []string `json:"tools"`
}

// usage counts the jobs that name a tool and the workflow files they are in.
type usage struct {
	Jobs      int `json:"jobs"`
	Workflows int `json:"workflows"`
}

// counts is everything the command reports for one tree.
type counts struct {
	Commit string `json:"commit,omitempty"`
	Date   string `json:"date,omitempty"` // the commit's committer date in UTC, RFC 3339

	Lean struct {
		SpecLean    proofs            `json:"spec/lean"`
		Generated   proofs            `json:"generated"`
		HandWritten proofs            `json:"hand_written"`
		Extracted   proofs            `json:"extracted"`
		Elsewhere   proofs            `json:"elsewhere"`
		ByDirectory map[string]proofs `json:"elsewhere_by_directory"`
	} `json:"lean"`

	Oak struct {
		SpecOak   stated `json:"spec/oak"`
		Stdlib    stated `json:"stdlib"`
		Prove     stated `json:"prove"`
		Elsewhere stated `json:"elsewhere"`
	} `json:"oak"`

	Workflows struct {
		Files         int              `json:"files"`
		Jobs          int              `json:"jobs"`
		ModelCheckers usage            `json:"model_checkers"`
		ByTool        map[string]usage `json:"by_tool"`
		Checked       []checkedJob     `json:"jobs_with_a_checker"`
	} `json:"workflows"`

	TLA struct {
		SpecTLA   sources `json:"spec/tla"`
		Elsewhere sources `json:"elsewhere"`
	} `json:"tla"`

	Sail sources `json:"sail"`

	Semantics struct {
		Verify sources `json:"asm/verify.go"`
		Beside sources `json:"beside"`
		Asm    sources `json:"asm"`
	} `json:"instruction_semantics"`
}

func newCounts() *counts {
	c := &counts{}
	c.Lean.ByDirectory = map[string]proofs{}
	c.Workflows.ByTool = map[string]usage{}
	c.Workflows.Checked = []checkedJob{}
	for _, k := range checkers {
		c.Workflows.ByTool[k.tool] = usage{}
	}
	return c
}

// counted reports whether a file of the tree, named by its slash-separated
// path from the root, is one the command reads.
func counted(name string) bool {
	switch path.Ext(name) {
	case ".lean", ".oak", ".tla", ".sail":
		return true
	case ".yml", ".yaml":
		return path.Dir(name) == ".github/workflows"
	case ".go":
		return path.Dir(name) == "asm" && !strings.HasSuffix(name, "_test.go")
	}
	return false
}

// add counts one file. The order in which files arrive does not matter.
func (c *counts) add(name string, data []byte) {
	switch path.Ext(name) {
	case ".lean":
		c.addLean(name, data)
	case ".oak":
		c.addOak(name, data)
	case ".tla":
		// The inventory's "modules that exist only in TLA+" are the .tla
		// files under spec/tla (model-checking.md, section 2): the modules
		// with no Oak protocol beside them. The modules that the protocol
		// tests generate from Oak source are not files of the tree.
		if strings.HasPrefix(name, "spec/tla/") {
			c.TLA.SpecTLA.add(data)
		} else {
			c.TLA.Elsewhere.add(data)
		}
	case ".sail":
		c.Sail.add(data)
	case ".yml", ".yaml":
		c.addWorkflow(path.Base(name), data)
	case ".go":
		c.addSemantics(name, data)
	}
}

// lineCount is the number of lines of text in a file: its newlines, and one
// more for a last line that does not end in one. (The census counted an
// empty file as one line. No counted file is empty.)
func lineCount(data []byte) int {
	n := bytes.Count(data, []byte{'\n'})
	if len(data) > 0 && data[len(data)-1] != '\n' {
		n++
	}
	return n
}

// Lean.
//
// The definition is the static census of the replace-lean inventory
// (docs/notes/v1-roadmap-2026-12/replace-lean.md, section 2), which this
// file reimplements so that its numbers continue: at 98c4b0fb3 it gives the
// inventory's 1,220 files, 284,652 lines, 17,030 theorems and 10,855
// hand-written theorems. A theorem is a declaration the census splits off
// with the keyword `theorem` or `lemma`. The census is a line-oriented
// reading of the source and not a Lean parser. Its rules are kept as they
// are, because a second definition would start a second series.

// addLean counts one Lean file. Under spec/lean the generated checks are the
// census's: the decoder batches (Oak/ArmDecoderClassification and
// Oak/ArmDecoderPartition) and the fixture files beside Oak/. Everything
// else is what the census calls hand-written, and of that the modules
// extracted from Oak source (a path that contains "Extracted") are counted
// again on their own. Lean files outside spec/lean were not classified by
// the census and are not classified here: they are counted by the first two
// directories of their path.
func (c *counts) addLean(name string, data []byte) {
	file := proofs{Files: 1, Lines: lineCount(data), Theorems: leanTheorems(data)}
	rel, ok := strings.CutPrefix(name, "spec/lean/")
	if !ok {
		c.Lean.Elsewhere.add(file)
		dir := directory(name)
		sum := c.Lean.ByDirectory[dir]
		sum.add(file)
		c.Lean.ByDirectory[dir] = sum
		return
	}
	c.Lean.SpecLean.add(file)
	switch {
	case strings.HasPrefix(rel, "Oak/ArmDecoderClassification/"),
		strings.HasPrefix(rel, "Oak/ArmDecoderPartition/"),
		!strings.HasPrefix(rel, "Oak/") && strings.Contains(rel, "Fixtures"):
		c.Lean.Generated.add(file)
	default:
		c.Lean.HandWritten.add(file)
		if strings.Contains(rel, "Extracted") {
			c.Lean.Extracted.add(file)
		}
	}
}

// directory is the first two directories of a path, or as many as it has.
func directory(name string) string {
	parts := strings.Split(path.Dir(name), "/")
	if len(parts) > 2 {
		parts = parts[:2]
	}
	return strings.Join(parts, "/")
}

var (
	leanModifiers    = []string{"private", "protected", "noncomputable", "unsafe", "partial", "nonrec", "public", "meta", "scoped", "local"}
	leanDeclarations = []string{"theorem", "lemma", "def", "abbrev", "instance", "inductive", "structure", "class", "axiom", "opaque", "example"}
	// leanClosers end the declaration before them.
	leanClosers = []string{"import", "namespace", "end", "open", "set_option"}
	// leanCommands end the declaration before them, and the census then
	// reads the command as a declaration of its own, brackets included. A
	// `#` command, as `#print`, is one of them.
	leanCommands = []string{
		"mutual", "section", "variable", "universe", "attribute", "macro", "syntax", "elab",
		"notation", "infix", "infixl", "infixr", "prefix", "postfix", "macro_rules",
		"declare_syntax_cat", "initialize", "deriving", "export",
	}
)

// leanTheorems counts the `theorem` and `lemma` declarations of a Lean file
// as the census does. Comments and string contents are removed. Then a line
// opens a declaration when it starts, after indentation, attributes and
// modifiers, with a declaration keyword. A line of attributes only, or one
// that starts in the first column with a command, ends the declaration
// being read. None of that applies while the declaration being read has a
// bracket open.
func leanTheorems(src []byte) int {
	theorems := 0
	reading := false // a declaration is being read
	depth := 0       // its brackets, opened less closed
	for line := range strings.SplitSeq(string(leanStrip(src)), "\n") {
		if reading && depth > 0 {
			depth += brackets(line)
			continue
		}
		if word, rest := leanWord(leanHead(strings.TrimLeft(line, " \t")), leanDeclarations); word != "" {
			if word == "theorem" || word == "lemma" {
				theorems++
			}
			reading, depth = true, brackets(rest)
			continue
		}
		head := leanHead(line)
		switch {
		case leanAttributesOnly(line):
			reading = false
		case leanStarts(head, leanClosers):
			reading = false
		case leanStarts(head, leanCommands), leanHashCommand(head):
			reading, depth = true, brackets(line)
		case reading:
			depth += brackets(line)
		}
	}
	return theorems
}

// leanStrip removes comments from Lean source and empties its string
// literals, keeping every newline outside an escape. Block comments nest.
func leanStrip(src []byte) []byte {
	out := make([]byte, 0, len(src))
	comment := 0 // depth of block comments
	for i := 0; i < len(src); {
		switch {
		case comment > 0 && bytes.HasPrefix(src[i:], []byte("/-")):
			comment++
			i += 2
		case comment > 0 && bytes.HasPrefix(src[i:], []byte("-/")):
			comment--
			i += 2
		case comment > 0:
			if src[i] == '\n' {
				out = append(out, '\n')
			}
			i++
		case bytes.HasPrefix(src[i:], []byte("/-")):
			comment = 1
			i += 2
		case bytes.HasPrefix(src[i:], []byte("--")):
			end := bytes.IndexByte(src[i:], '\n')
			if end < 0 {
				end = len(src) - i
			}
			i += end
		case src[i] == '"':
			i++
			for i < len(src) && src[i] != '"' {
				switch src[i] {
				case '\\':
					i++
				case '\n':
					out = append(out, '\n')
				}
				i++
			}
			out = append(out, '"', '"')
			i++
		default:
			out = append(out, src[i])
			i++
		}
	}
	return out
}

const spaces = " \t\r\f\v"

// leanAttributes skips the `@[...]` groups a line starts with.
func leanAttributes(line string) string {
	for strings.HasPrefix(line, "@[") {
		end := strings.IndexByte(line, ']')
		if end < 0 {
			break
		}
		line = strings.TrimLeft(line[end+1:], spaces)
	}
	return line
}

// leanAttributesOnly reports whether a line holds attributes and nothing
// else. They belong to the declaration after them.
func leanAttributesOnly(line string) bool {
	line = strings.TrimLeft(line, " \t")
	return strings.HasPrefix(line, "@[") && leanAttributes(line) == ""
}

// leanHead skips the attributes and the modifiers a line starts with.
func leanHead(line string) string {
	line = leanAttributes(line)
	for again := true; again; {
		again = false
		for _, m := range leanModifiers {
			if rest, ok := strings.CutPrefix(line, m); ok && strings.TrimLeft(rest, spaces) != rest {
				line, again = strings.TrimLeft(rest, spaces), true
			}
		}
	}
	return line
}

// leanWord reports which of the words the text starts with, as a whole
// word, and the text after it.
func leanWord(text string, words []string) (word, rest string) {
	for _, w := range words {
		if rest, ok := strings.CutPrefix(text, w); ok && !continuesWord(rest) {
			return w, rest
		}
	}
	return "", ""
}

func leanStarts(text string, words []string) bool {
	word, _ := leanWord(text, words)
	return word != ""
}

// leanHashCommand reports whether the text starts with a command such as
// `#print` or `#guard_msgs`.
func leanHashCommand(text string) bool {
	rest, ok := strings.CutPrefix(text, "#")
	name := strings.TrimLeft(rest, "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz_")
	return ok && name != rest && !continuesWord(name)
}

// continuesWord reports whether text starts with a letter, a digit or an
// underscore, so that the word before it has not ended.
func continuesWord(text string) bool {
	r, _ := utf8.DecodeRuneInString(text)
	return text != "" && wordRune(r)
}

func wordRune(r rune) bool {
	return r == '_' || unicode.IsLetter(r) || unicode.IsNumber(r)
}

// brackets is the number of brackets a line opens less the number it closes.
func brackets(line string) int {
	depth := 0
	for _, r := range line {
		switch r {
		case '(', '[', '{', '⟨', '⦃':
			depth++
		case ')', ']', '}', '⟩', '⦄':
			depth--
		}
	}
	return depth
}

// Oak.

// addOak counts the theorems of one Oak source file under its directory:
// spec/oak (the native law suite, which is the inventory's count of native
// theorems), stdlib, prove, or elsewhere. A declaration is counted wherever
// it is, so the last two also hold the inputs of tests and the examples.
func (c *counts) addOak(name string, data []byte) {
	n := oakTheorems(data)
	if n == 0 {
		return
	}
	sum := &c.Oak.Elsewhere
	switch {
	case strings.HasPrefix(name, "spec/oak/"):
		sum = &c.Oak.SpecOak
	case strings.HasPrefix(name, "stdlib/"):
		sum = &c.Oak.Stdlib
	case strings.HasPrefix(name, "prove/"):
		sum = &c.Oak.Prove
	}
	sum.Files++
	sum.Theorems += n
}

// oakTheorems counts the theorem declarations of an Oak source file. The
// word is contextual: only `IDENT ':' theorem '('` declares a theorem
// (docs/spec/125-verification.md section 2), so that is what is counted,
// outside comments and string literals.
func oakTheorems(src []byte) int {
	theorems := 0
	// seen is how much of the declaration's head has been read: a name,
	// its colon, the word.
	const (
		nothing = iota
		name
		colon
		word
	)
	seen := nothing
	for i := 0; i < len(src); {
		b := src[i]
		switch {
		case b == ' ' || b == '\t' || b == '\n' || b == '\r':
			i++
		case bytes.HasPrefix(src[i:], []byte("//")):
			end := bytes.IndexByte(src[i:], '\n')
			if end < 0 {
				end = len(src) - i
			}
			i += end
		case bytes.HasPrefix(src[i:], []byte("/*")):
			end := bytes.Index(src[i+2:], []byte("*/"))
			if end < 0 {
				end = len(src) - i - 4
			}
			i += end + 4
		case b == '"':
			i++
			for i < len(src) && src[i] != '"' {
				if src[i] == '\\' {
					i++
				}
				i++
			}
			i++
			seen = nothing
		case b == ':':
			if seen == name {
				seen = colon
			} else {
				seen = nothing
			}
			i++
		case b == '(':
			if seen == word {
				theorems++
			}
			seen = nothing
			i++
		default:
			start := i
			r, size := utf8.DecodeRune(src[i:])
			for i < len(src) && wordRune(r) {
				i += size
				r, size = utf8.DecodeRune(src[i:])
			}
			switch {
			case i == start: // punctuation
				i += size
				seen = nothing
			case '0' <= b && b <= '9': // a number
				seen = nothing
			case seen == colon && string(src[start:i]) == "theorem":
				seen = word
			default:
				seen = name
			}
		}
	}
	return theorems
}

// Workflows.

// checkers are the external tools, and how a job that runs one is
// recognized: its text in the workflow file names the tool. That is how the
// inventories counted (a search of .github/workflows), and it gives their
// numbers: three jobs that run a model checker at 6152059b and five at
// 98c4b0fb3 (model-checking.md, section 2), one workflow whose three jobs
// run Sail (instruction-models.md, section 2), and 10 of 31 workflow files
// that use Lean (replace-lean.md, row K6).
//
// Lean is named by the word `lean` or `lake` standing alone, as a command
// or in the name of a step, or by a download from the leanprover
// organization. A path, a file name, a variable or the name of a test that
// contains the word does not name it.
//
// Naming is not running, either way: a job that reaches a tool only through
// a script, with nothing in its own text to say so, is not counted, and a
// job that names a tool and does not start it is.
var checkers = []struct {
	tool  string
	model bool // a model checker, which gate G16 retires
	named *regexp.Regexp
}{
	{"TLC", true, regexp.MustCompile(`(?i:tla2tools|tlc2\.tlc)|\bTLC\b`)},
	{"Apalache", true, regexp.MustCompile(`(?i)apalache`)},
	{"Stateright", true, regexp.MustCompile(`(?i)stateright`)},
	{"Sail", false, regexp.MustCompile(`(?i)sail`)},
	{"Lean", false, regexp.MustCompile(`(?i)(^|[\s;&|("'])(lake|lean)([\s;&|)"',.:]|$)|leanprover`)},
}

// addWorkflow counts the jobs of one workflow file and, for each tool, those
// that name it.
func (c *counts) addWorkflow(file string, data []byte) {
	c.Workflows.Files++
	// once counts a workflow file the first time one of its jobs is counted.
	seen := map[string]bool{}
	once := func(u usage, key string) usage {
		u.Jobs++
		if !seen[key] {
			u.Workflows++
		}
		seen[key] = true
		return u
	}
	for _, j := range workflowJobs(data) {
		c.Workflows.Jobs++
		var tools []string
		model := false
		for _, k := range checkers {
			if k.named.MatchString(j.text) {
				tools = append(tools, k.tool)
				c.Workflows.ByTool[k.tool] = once(c.Workflows.ByTool[k.tool], k.tool)
				model = model || k.model
			}
		}
		if model {
			c.Workflows.ModelCheckers = once(c.Workflows.ModelCheckers, "")
		}
		if tools != nil {
			c.Workflows.Checked = append(c.Workflows.Checked, checkedJob{file, j.name, tools})
		}
	}
}

type workflowJob struct {
	name string
	text string // its lines, from its key on, without those that are only a comment
}

// workflowJobs splits a workflow file into its jobs: the keys one level
// below the top-level `jobs:` key, each with the lines down to the next. A
// job with a matrix is one job. Lines that hold only a comment are dropped,
// because a comment names tools that a job does not run, and a comment
// above a job would be read as part of the job before it. This reads the
// layout GitHub's workflows have and is not a YAML parser.
func workflowJobs(data []byte) []workflowJob {
	var jobs []workflowJob
	inJobs := false
	level := -1 // the indentation of a job's key
	for line := range strings.SplitSeq(string(data), "\n") {
		text := strings.TrimSpace(line)
		if text == "" || strings.HasPrefix(text, "#") {
			continue
		}
		indent := len(line) - len(strings.TrimLeft(line, " "))
		if indent == 0 {
			inJobs, level = strings.HasPrefix(line, "jobs:"), -1
			continue
		}
		if !inJobs {
			continue
		}
		if level < 0 {
			level = indent
		}
		if key, _, ok := strings.Cut(text, ":"); ok && indent == level {
			jobs = append(jobs, workflowJob{name: strings.Trim(key, `"'`)})
		}
		if len(jobs) > 0 {
			jobs[len(jobs)-1].text += line + "\n"
		}
	}
	return jobs
}

// Instruction semantics.

// beside are the files the instruction-models inventory names beside
// asm/verify.go as hand-written semantics the model is to replace
// (instruction-models.md, section 2, "Go, symbolic semantics", and row E5).
var beside = map[string]bool{
	"asm/system_effects.go": true,
	"asm/rules.go":          true,
	"asm/high_product.go":   true,
	"asm/wordlevel.go":      true,
	"asm/tail_step.go":      true,
	"asm/loop_word.go":      true,
}

// addSemantics counts one Go file of asm that is not a test. The
// inventory's measure is the length of asm/verify.go ("12,512 to 14,006
// lines") and the number of files of the package ("twelve new files"). The
// files it names beside verify.go are counted together. The package also
// holds the assembler and the deciders, so its total is a bound on the
// semantics and not their size.
func (c *counts) addSemantics(name string, data []byte) {
	c.Semantics.Asm.add(data)
	switch {
	case name == "asm/verify.go":
		c.Semantics.Verify.add(data)
	case beside[name]:
		c.Semantics.Beside.add(data)
	}
}

// Reading a tree.

// countDir counts the files under a directory. It does not enter .git or
// .lake (the Lean build directory, as in the census).
func countDir(root string) (*counts, error) {
	root, err := filepath.EvalSymlinks(root)
	if err != nil {
		return nil, err
	}
	c := newCounts()
	err = filepath.WalkDir(root, func(file string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if d.IsDir() {
			if file != root && (d.Name() == ".git" || d.Name() == ".lake") {
				return filepath.SkipDir
			}
			return nil
		}
		rel, err := filepath.Rel(root, file)
		if err != nil {
			return err
		}
		name := filepath.ToSlash(rel)
		if !d.Type().IsRegular() || !counted(name) {
			return nil
		}
		data, err := os.ReadFile(file)
		if err != nil {
			return err
		}
		c.add(name, data)
		return nil
	})
	if err != nil {
		return nil, err
	}
	c.finish()
	return c, nil
}

// countCommit counts the files of a commit of the repository that holds the
// current directory, read from its objects.
func countCommit(rev string) (*counts, error) {
	if rev == "" || strings.HasPrefix(rev, "-") {
		return nil, fmt.Errorf("%q does not name a commit", rev)
	}
	out, err := git(nil, "rev-parse", "--verify", rev+"^{commit}")
	if err != nil {
		return nil, fmt.Errorf("%q does not name a commit: %w", rev, err)
	}
	c := newCounts()
	c.Commit = strings.TrimSpace(string(out))
	if c.Date, err = commitDate(c.Commit); err != nil {
		return nil, err
	}

	// Each entry of the listing is "<mode> <type> <object>\t<path>\0".
	out, err = git(nil, "ls-tree", "-r", "-z", "--full-tree", c.Commit)
	if err != nil {
		return nil, err
	}
	var names []string
	var objects bytes.Buffer
	for entry := range strings.SplitSeq(string(out), "\x00") {
		meta, name, ok := strings.Cut(entry, "\t")
		fields := strings.Fields(meta)
		if !ok || len(fields) != 3 || fields[1] != "blob" || fields[0] == "120000" || !counted(name) {
			continue
		}
		names = append(names, name)
		objects.WriteString(fields[2] + "\n")
	}
	// Each answer is "<object> blob <size>\n", the contents, and a newline.
	out, err = git(&objects, "cat-file", "--batch")
	if err != nil {
		return nil, err
	}
	blobs := bufio.NewReader(bytes.NewReader(out))
	for _, name := range names {
		answer, err := blobs.ReadString('\n')
		fields := strings.Fields(answer)
		if err != nil || len(fields) != 3 || fields[1] != "blob" {
			return nil, fmt.Errorf("%s: cannot read %s: %q", rev, name, strings.TrimSpace(answer))
		}
		size, err := strconv.Atoi(fields[2])
		if err != nil {
			return nil, fmt.Errorf("%s: cannot read %s: %w", rev, name, err)
		}
		data := make([]byte, size+1)
		if _, err := io.ReadFull(blobs, data); err != nil {
			return nil, fmt.Errorf("%s: cannot read %s: %w", rev, name, err)
		}
		c.add(name, data[:size])
	}
	c.finish()
	return c, nil
}

// commitDate is a commit's committer date in UTC, from the line
// "committer NAME <EMAIL> SECONDS ZONE" of its header.
func commitDate(commit string) (string, error) {
	header, err := git(nil, "cat-file", "commit", commit)
	if err != nil {
		return "", err
	}
	_, line, _ := strings.Cut("\n"+string(header), "\ncommitter ")
	line, _, _ = strings.Cut(line, "\n")
	fields := strings.Fields(line)
	if len(fields) < 2 {
		return "", fmt.Errorf("%s: no committer date", commit)
	}
	seconds, err := strconv.ParseInt(fields[len(fields)-2], 10, 64)
	if err != nil {
		return "", fmt.Errorf("%s: committer date: %w", commit, err)
	}
	return time.Unix(seconds, 0).UTC().Format(time.RFC3339), nil
}

func git(stdin io.Reader, args ...string) ([]byte, error) {
	cmd := exec.Command("git", args...)
	cmd.Stdin = stdin
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	out, err := cmd.Output()
	if err != nil {
		return nil, fmt.Errorf("git %s: %w: %s", args[0], err, strings.TrimSpace(stderr.String()))
	}
	return out, nil
}

func (c *counts) finish() {
	jobs := c.Workflows.Checked
	sort.Slice(jobs, func(i, j int) bool {
		if jobs[i].Workflow != jobs[j].Workflow {
			return jobs[i].Workflow < jobs[j].Workflow
		}
		return jobs[i].Job < jobs[j].Job
	})
}

// Output.

// measures are the columns of the record, in order: a heading for the
// record's table, a name for the difference between two commits, and the
// count.
var measures = []struct {
	heading, name string
	of            func(*counts) int
}{
	{"Lean files", "Lean files under `spec/lean`", func(c *counts) int { return c.Lean.SpecLean.Files }},
	{"Lean lines", "Lean lines under `spec/lean`", func(c *counts) int { return c.Lean.SpecLean.Lines }},
	{"Lean theorems", "Lean theorems under `spec/lean`", func(c *counts) int { return c.Lean.SpecLean.Theorems }},
	{"Hand-written", "Lean theorems under `spec/lean` that are hand-written", func(c *counts) int { return c.Lean.HandWritten.Theorems }},
	{"Lean files elsewhere", "Lean files elsewhere", func(c *counts) int { return c.Lean.Elsewhere.Files }},
	{"Theorems elsewhere", "Lean theorems elsewhere", func(c *counts) int { return c.Lean.Elsewhere.Theorems }},
	{"`spec/oak` theorems", "Oak theorems under `spec/oak`", func(c *counts) int { return c.Oak.SpecOak.Theorems }},
	{"`stdlib` theorems", "Oak theorems under `stdlib`", func(c *counts) int { return c.Oak.Stdlib.Theorems }},
	{"`prove` theorems", "Oak theorems under `prove`", func(c *counts) int { return c.Oak.Prove.Theorems }},
	{"Oak theorems elsewhere", "Oak theorems elsewhere", func(c *counts) int { return c.Oak.Elsewhere.Theorems }},
	{"Model-checker jobs", "Workflow jobs that name TLC, Apalache or Stateright", func(c *counts) int { return c.Workflows.ModelCheckers.Jobs }},
	{"Sail jobs", "Workflow jobs that name Sail", func(c *counts) int { return c.Workflows.ByTool["Sail"].Jobs }},
	{"Lean jobs", "Workflow jobs that name Lean", func(c *counts) int { return c.Workflows.ByTool["Lean"].Jobs }},
	{"TLA+ modules", "TLA+ modules under `spec/tla`", func(c *counts) int { return c.TLA.SpecTLA.Files }},
	{"TLA+ lines", "TLA+ lines under `spec/tla`", func(c *counts) int { return c.TLA.SpecTLA.Lines }},
	{"Sail files", "Sail files", func(c *counts) int { return c.Sail.Files }},
	{"Sail lines", "Sail lines", func(c *counts) int { return c.Sail.Lines }},
	{"`asm/verify.go` lines", "Lines of `asm/verify.go`", func(c *counts) int { return c.Semantics.Verify.Lines }},
	{"Lines beside it", "Lines of the files named beside `asm/verify.go`", func(c *counts) int { return c.Semantics.Beside.Lines }},
	{"`asm` files", "Go files of `asm` that are not tests", func(c *counts) int { return c.Semantics.Asm.Files }},
}

// recordHeader is the heading of the record's table. A row from --row has
// one cell for each of its columns.
func recordHeader() string {
	cells := []string{"Commit date (UTC)", "Commit"}
	for _, m := range measures {
		cells = append(cells, m.heading)
	}
	return "| " + strings.Join(cells, " | ") + " |"
}

// recordRow is one row of the record's table.
func recordRow(c *counts) string {
	cells := []string{c.when(), c.short()}
	for _, m := range measures {
		cells = append(cells, group(m.of(c)))
	}
	return "| " + strings.Join(cells, " | ") + " |"
}

// when is the commit's date to the minute, in UTC.
func (c *counts) when() string {
	t, err := time.Parse(time.RFC3339, c.Date)
	if err != nil {
		return "-"
	}
	return t.Format("2006-01-02 15:04")
}

// short is the commit as the record names it.
func (c *counts) short() string {
	if len(c.Commit) < 10 {
		return "-"
	}
	return "`" + c.Commit[:10] + "`"
}

// group writes a count with a comma between its thousands.
func group(n int) string {
	s := strconv.Itoa(n)
	for i := len(s) - 3; i > 0; i -= 3 {
		s = s[:i] + "," + s[i:]
	}
	return s
}

// change writes the difference between two counts with its sign.
func change(before, after int) string {
	if after < before {
		return "-" + group(before-after)
	}
	return "+" + group(after-before)
}

// printDifference prints the measures that differ between two trees as a
// Markdown table, for the description of a pull request.
func printDifference(w io.Writer, before, after *counts) {
	fmt.Fprintf(w, "Retirement counts from %s to %s (`go run ./tools/retirement --diff`):\n\n", before.short(), after.short())
	same := 0
	var rows []string
	for _, m := range measures {
		a, b := m.of(before), m.of(after)
		if a == b {
			same++
			continue
		}
		rows = append(rows, fmt.Sprintf("| %s | %s | %s | %s |", m.name, group(a), group(b), change(a, b)))
	}
	if rows == nil {
		fmt.Fprintf(w, "None of the %d counts changed.\n", same)
		return
	}
	fmt.Fprintf(w, "| Count | Before | After | Change |\n| --- | ---: | ---: | ---: |\n%s\n", strings.Join(rows, "\n"))
	if same > 0 {
		fmt.Fprintf(w, "\nThe other %d counts did not change.\n", same)
	}
}

// printTable prints every count for a reader at a terminal.
func printTable(w io.Writer, c *counts) {
	if c.Commit != "" {
		fmt.Fprintf(w, "Retirement counts at %s (%s UTC)\n\n", c.Commit[:10], c.when())
	}
	line := func(label string, numbers ...int) {
		fmt.Fprintf(w, "%-46s", label)
		for _, n := range numbers {
			fmt.Fprintf(w, "%11s", group(n))
		}
		fmt.Fprintln(w)
	}
	head := func(label string, columns ...string) {
		fmt.Fprintf(w, "%-46s", label)
		for _, col := range columns {
			fmt.Fprintf(w, "%11s", col)
		}
		fmt.Fprintln(w)
	}
	three := func(label string, p proofs) { line(label, p.Files, p.Lines, p.Theorems) }

	head("Lean under spec/lean", "files", "lines", "theorems")
	three("  all", c.Lean.SpecLean)
	three("  generated: decoder batches, fixtures", c.Lean.Generated)
	three("  hand-written: the rest", c.Lean.HandWritten)
	three("    of it, modules extracted from Oak", c.Lean.Extracted)
	three("Lean elsewhere", c.Lean.Elsewhere)
	dirs := make([]string, 0, len(c.Lean.ByDirectory))
	for dir := range c.Lean.ByDirectory {
		dirs = append(dirs, dir)
	}
	sort.Strings(dirs)
	for _, dir := range dirs {
		three("  "+dir, c.Lean.ByDirectory[dir])
	}

	fmt.Fprintln(w)
	head("Oak theorems", "files", "theorems")
	line("  spec/oak", c.Oak.SpecOak.Files, c.Oak.SpecOak.Theorems)
	line("  stdlib", c.Oak.Stdlib.Files, c.Oak.Stdlib.Theorems)
	line("  prove", c.Oak.Prove.Files, c.Oak.Prove.Theorems)
	line("  elsewhere", c.Oak.Elsewhere.Files, c.Oak.Elsewhere.Theorems)

	fmt.Fprintln(w)
	head("Workflow jobs that name an external checker", "jobs", "workflows")
	for _, k := range checkers {
		line("  "+k.tool, c.Workflows.ByTool[k.tool].Jobs, c.Workflows.ByTool[k.tool].Workflows)
		if k.tool == "Stateright" {
			line("  one of those three: a model checker", c.Workflows.ModelCheckers.Jobs, c.Workflows.ModelCheckers.Workflows)
		}
	}
	line("  of all jobs", c.Workflows.Jobs, c.Workflows.Files)
	for _, j := range c.Workflows.Checked {
		fmt.Fprintf(w, "    %s: %s (%s)\n", j.Workflow, j.Job, strings.Join(j.Tools, ", "))
	}

	fmt.Fprintln(w)
	head("Sources of the external checkers", "files", "lines")
	line("  TLA+ modules under spec/tla", c.TLA.SpecTLA.Files, c.TLA.SpecTLA.Lines)
	line("  TLA+ modules elsewhere", c.TLA.Elsewhere.Files, c.TLA.Elsewhere.Lines)
	line("  Sail", c.Sail.Files, c.Sail.Lines)

	fmt.Fprintln(w)
	head("Instruction semantics in Go", "files", "lines")
	line("  asm/verify.go", c.Semantics.Verify.Files, c.Semantics.Verify.Lines)
	line("  the files named beside it", c.Semantics.Beside.Files, c.Semantics.Beside.Lines)
	line("  all of asm but its tests", c.Semantics.Asm.Files, c.Semantics.Asm.Lines)
}

func run(args []string, stdout io.Writer) error {
	flags := flag.NewFlagSet("retirement", flag.ContinueOnError)
	rev := flags.String("rev", "HEAD", "the commit to count")
	dir := flags.String("dir", "", "count the files under this directory instead of a commit")
	asJSON := flags.Bool("json", false, "print the counts as JSON")
	row := flags.Bool("row", false, "print the commit's row of docs/notes/retirement-counts.md")
	diff := flags.String("diff", "", "print what changed from this commit to the one counted, as Markdown")
	if err := flags.Parse(args); err != nil {
		return err
	}
	if flags.NArg() > 0 {
		return fmt.Errorf("unexpected argument %q", flags.Arg(0))
	}
	if (*asJSON && *row) || (*diff != "" && (*asJSON || *row || *dir != "")) {
		return errors.New("--json, --row and --diff are separate modes, and --diff compares two commits")
	}

	var c *counts
	var err error
	if *dir != "" {
		c, err = countDir(*dir)
	} else {
		c, err = countCommit(*rev)
	}
	if err != nil {
		return err
	}
	switch {
	case *diff != "":
		before, err := countCommit(*diff)
		if err != nil {
			return err
		}
		printDifference(stdout, before, c)
	case *row:
		fmt.Fprintln(stdout, recordRow(c))
	case *asJSON:
		out, err := json.MarshalIndent(c, "", "  ")
		if err != nil {
			return err
		}
		fmt.Fprintf(stdout, "%s\n", out)
	default:
		printTable(stdout, c)
	}
	return nil
}

func main() {
	if err := run(os.Args[1:], os.Stdout); err != nil && !errors.Is(err, flag.ErrHelp) {
		fmt.Fprintln(os.Stderr, "retirement:", err)
		os.Exit(2)
	}
}
