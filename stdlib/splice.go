package stdlib

import (
	"sort"
	"strings"
	"sync"
	"unicode/utf16"
)

// A Splice is the text of the bootstrap library as a program splices it in
// (compiler/stdlib.go): the flat prelude for `import(std)`, the core alone
// when the program imports library packages, and the testing module after
// either. The compiler parses that text as one file, so a position in it is
// a line of the combined text, which nobody can open. Origin gives the
// place a reader can: the library file the line came from, and the line
// and column of that file (docs/spec/15-diagnostics.md section 10).
type Splice struct {
	text  string
	parts []*splicePart
}

// splicePart is one library file's share of a spliced text.
type splicePart struct {
	// file is the library file, as it is named under stdlib/.
	file string
	// pkg is the import path of the standard library package the file
	// belongs to, for a part derived from a qualified package. It is empty
	// for the core, the legacy prelude, and the testing module. A flat
	// import(std) omits the parts of the packages the program also loads
	// qualified: their declarations are the canonical ones, and the flat
	// spellings alias them instead of duplicating them.
	pkg string
	// original is the file as written; flat is the text it contributes.
	original, flat string
	// derive produced flat from original (a flattener of source.go). It is
	// nil where the file is spliced as written.
	derive func(string) string

	// first is the line of the splice the part begins on, and count the
	// number of lines it holds, both set by newSplice.
	first, count int

	align         sync.Once
	originalLines []string
	flatLines     []string
	// origin is, for each line of flat, the line of the file it was
	// derived from (1-based), or 0 for a line with none.
	origin []int
}

func writtenPart(file, text string) *splicePart {
	return &splicePart{file: file, original: text, flat: text}
}

func derivedPart(file, text string, derive func(string) string) *splicePart {
	return &splicePart{file: file, original: text, flat: derive(text), derive: derive}
}

// The preludes a program splices, as compiler.SyntaxTree.Prelude names
// them.
const (
	SpliceFull = "full" // import(std): the flat prelude
	SpliceCore = "core" // library packages imported: the core alone
	SpliceNone = ""     // import(testing) alone
)

var (
	splicesMu sync.Mutex
	splices   = map[[2]string]*Splice{}
)

// Spliced returns the text a program splices in for the prelude it asked
// for, followed by the testing module when the program imports it. The
// text is the one the compiler has always parsed: FlatSource or Prelude,
// then a newline and TestingSource.
func Spliced(prelude string, testing bool) *Splice {
	return SplicedPackages(prelude, testing, nil)
}

// SplicedPackages is Spliced for a program that also loads the standard
// library packages in loaded. For import(std), a loaded package's flat
// declarations are left out of the splice: the package's own qualified
// declarations are canonical, and the compiler aliases the flat spellings
// to them instead of declaring a second nominal identity.
func SplicedPackages(prelude string, testing bool, loaded map[string]bool) *Splice {
	key := [2]string{prelude, ""}
	if testing {
		key[1] = "testing"
	}
	if len(loaded) != 0 {
		names := make([]string, 0, len(loaded))
		for name := range loaded {
			names = append(names, name)
		}
		sort.Strings(names)
		key[1] += "\x00" + strings.Join(names, "\x00")
	}
	splicesMu.Lock()
	defer splicesMu.Unlock()
	if splice := splices[key]; splice != nil {
		return splice
	}
	var parts []*splicePart
	switch prelude {
	case SpliceFull:
		FlatSource()
		for _, part := range flatSourceParts {
			if part.pkg != "" && loaded[part.pkg] && FlatAliasCompatible(part.pkg) && len(FlatAliases(part.pkg)) != 0 {
				continue
			}
			// Each splice keeps its own line numbers.
			parts = append(parts, &splicePart{file: part.file, pkg: part.pkg, original: part.original, flat: part.flat, derive: part.derive})
		}
	case SpliceCore:
		parts = append(parts, writtenPart("core.oak", coreSource))
	default:
		// The text of the testing module alone begins with the newline
		// that otherwise ends the prelude: an empty first line.
		parts = append(parts, writtenPart("", ""))
	}
	if testing {
		parts = append(parts,
			writtenPart("testing.oak", testingSource),
			writtenPart("sim_storage.oak", simStorageSource),
			writtenPart("sim_sched.oak", simSchedSource))
	}
	splice := newSplice(parts)
	splices[key] = splice
	return splice
}

// newSplice joins the parts with a newline, as FlatSource and
// TestingSource join their files, and numbers their lines.
func newSplice(parts []*splicePart) *Splice {
	texts := make([]string, len(parts))
	line := 1
	for i, part := range parts {
		texts[i] = part.flat
		part.first = line
		// The lines the part's newlines end, and the one the joining
		// newline ends.
		part.count = strings.Count(part.flat, "\n") + 1
		line += part.count
	}
	return &Splice{text: strings.Join(texts, "\n"), parts: parts}
}

// Text is the spliced text.
func (s *Splice) Text() string {
	if s == nil {
		return ""
	}
	return s.text
}

// Origin returns the library file that a line of the spliced text came
// from, as the file is named under stdlib/, with the line and the column of
// that file. Lines and columns are 1-based, columns in UTF-16 code units,
// as a token's are. ok is false for a position outside the text, and for a
// line that no line of a file became.
func (s *Splice) Origin(line, column int) (file string, originLine, originColumn int, ok bool) {
	if s == nil || line < 1 || column < 1 {
		return "", 0, 0, false
	}
	for _, part := range s.parts {
		if line < part.first || line >= part.first+part.count || part.file == "" {
			continue
		}
		index := line - part.first
		if part.derive == nil {
			return part.file, index + 1, column, true
		}
		part.align.Do(part.alignLines)
		if index >= len(part.origin) || part.origin[index] == 0 {
			return "", 0, 0, false
		}
		originLine = part.origin[index]
		return part.file, originLine, originColumn16(part.flatLines[index], part.originalLines[originLine-1], column), true
	}
	return "", 0, 0, false
}

// alignWindow bounds how many lines of a file one line of its flat text may
// have dropped before it. The flatteners drop a package clause, the imports
// under it, and one declaration.
const alignWindow = 64

// alignLines finds the line of the file that each line of the part's text
// was derived from. A flattener rewrites names inside a line and drops
// whole lines; it never joins, splits or reorders them. So the lines of
// the text are, in order, the derivations of the lines of the file that
// were kept, and a line of the file is the origin of the next line of the
// text when it is that line as written or deriving it alone yields that
// line. A line whose derivation is empty was dropped.
func (p *splicePart) alignLines() {
	p.originalLines = strings.Split(p.original, "\n")
	p.flatLines = strings.Split(p.flat, "\n")
	p.origin = make([]int, len(p.flatLines))
	next := 0
	for i, flat := range p.flatLines {
		for k := next; k < len(p.originalLines) && k < next+alignWindow; k++ {
			written := p.originalLines[k]
			if written != flat {
				derived := p.derive(written + "\n")
				if derived == "" || strings.TrimSuffix(derived, "\n") != flat {
					continue
				}
			}
			p.origin[i] = k + 1
			next = k + 1
			break
		}
	}
}

// originColumn16 maps a column of a derived line to the column of the line
// it was derived from. The two differ in their names only: a flattener
// drops a package qualifier (`bytes.find` is `bytes_find` in the prelude)
// or gives a name another spelling. Every name therefore has a counterpart
// at the same place in the sequence of names, and what stands between the
// names is unchanged. A column inside a name is kept at the same distance
// from the end of the name where the two spellings agree there, which
// covers a member behind a dropped qualifier, and is the start of the name
// otherwise.
func originColumn16(derived, written string, column int) int {
	if derived == written {
		return column
	}
	from, to := utf16.Encode([]rune(derived)), utf16.Encode([]rune(written))
	fromRuns, toRuns := nameRuns(from), nameRuns(to)
	offset := column - 1
	if len(fromRuns) != len(toRuns) || offset >= len(from) {
		// Not a line a flattener derived as the rule above says: keep the
		// column, inside the written line.
		return min(column, len(to)+1)
	}
	for i, run := range fromRuns {
		if offset < run.start || offset >= run.end {
			continue
		}
		target := toRuns[i]
		if !run.name {
			return target.start + 1
		}
		fromEnd, toEnd := run.end-offset, target.end-target.start
		// The distance from the end of the name, where the name's two
		// spellings share everything from there on.
		if fromEnd <= toEnd && equal16(from[offset:run.end], to[target.end-fromEnd:target.end]) {
			return target.end - fromEnd + 1
		}
		return target.start + 1
	}
	return min(column, len(to)+1)
}

// nameRun is a stretch of a line: a name with its qualifiers (letters,
// digits, underscores and the dots between them), or one code unit of
// anything else.
type nameRun struct {
	start, end int
	name       bool
}

func nameRuns(line []uint16) []nameRun {
	isName := func(unit uint16) bool {
		return unit == '_' || unit == '.' || unit >= '0' && unit <= '9' || unit >= 'a' && unit <= 'z' || unit >= 'A' && unit <= 'Z'
	}
	var runs []nameRun
	for i := 0; i < len(line); {
		if !isName(line[i]) {
			runs = append(runs, nameRun{start: i, end: i + 1})
			i++
			continue
		}
		start := i
		for i < len(line) && isName(line[i]) {
			i++
		}
		runs = append(runs, nameRun{start: start, end: i, name: true})
	}
	return runs
}

func equal16(a, b []uint16) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i] != b[i] {
			return false
		}
	}
	return true
}
