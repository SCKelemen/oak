package rootnames_test

import (
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"runtime"
	"sort"
	"strconv"
	"strings"
	"sync"
	"testing"

	oakast "github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/internal/ice"
	"github.com/SCKelemen/oak/typechecker"
)

// The table of this package holds the root's own text to a twin in the
// uses its author wrote. What the language has besides them, a method, a
// derivation, a layout query, a type parameter, a protocol, an asm unit,
// the corpus writes: every case of regressions/cases is a root's own
// text. This test renames each type a case declares, one at a time, to
// the name of a builtin that is called by its name, wherever the case
// writes it, and holds the renamed case to the case. Under such a name
// every use of the name is the declaration (docs/spec/83-modules.md
// section 3.4), so the two are one program but for the name: one verdict,
// the same words, the same warnings and the same emitted C. Each
// top-level value of a case is renamed to a builtin type's name the same
// way; a value's name stands where no type is written.
//
// It renamed the first type and the first value of a case and no other,
// and a composed record that was a case's third type was written into the
// C under the internal spelling (`oak_len_tag_0own_len`).
//
// A type under a builtin TYPE's name is not held so: written where a type
// stands, the name is the builtin type (docs/spec/20-types.md section
// 11.0c), and the renamed case is another program.
//
// The faults it found on the day it was written, each accepted and of
// another value or verdict, or printing the compiler's spelling, where the
// table was whole: `size_of[len]()` beside a type `len` of the root
// refused as an unknown type; a type parameter spelled like the root's
// type; a derived formatter that wrote the internal spelling into the
// text; a message that named an instance by it; and a layout assertion of
// the emitted C under it.

const (
	// envMutation set to "cases" runs the cases of regressions/cases
	// under the first name of mutationNames and no other, which takes a
	// tenth of the whole: every case, every fixture of the differential
	// and every example, each of its types under each name and each of
	// its values under each of mutationValueNames.
	envMutation = "OAK_ROOTNAMES_MUTATION"
)

// mutationNames are the names a type of a case is renamed to: a builtin
// with a fixed name, a statement, the three layout queries and a
// conversion.
var mutationNames = []string{"len", "assert", "size_of", "align_of", "offset_of", "u8_trunc_u32"}

// mutationValueNames are the names a top-level value of a case is renamed
// to: two builtin types.
var mutationValueNames = []string{"i16", "u8"}

var (
	declaredType  = regexp.MustCompile(`(?m)^(?:pub )?([A-Za-z_][A-Za-z0-9_]*)(?:\[[^\]\n]*\])?: type =`)
	declaredValue = regexp.MustCompile(`(?m)^(?:pub )?([A-Za-z_][A-Za-z0-9_]*)(?: :=|: [^=\n(]*= )`)
	// notAValue are the words that follow a name's colon in a declaration
	// that is no binding.
	notAValue = regexp.MustCompile(`^(?:pub )?[A-Za-z_][A-Za-z0-9_]*: (?:type|theorem|protocol|literals|interface|extern|fn)\b`)
)

// renamed is text with every whole word from written as to. A word ends
// at a character that is no letter and no digit, and, where underscore is
// a letter, at none of those and no underscore: a source's identifier is
// one word, and a C symbol is made of several.
func renamed(text, from, to string, underscore bool) string {
	inWord := func(c byte) bool {
		return (c >= '0' && c <= '9') || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (underscore && c == '_') || c >= 0x80
	}
	var out strings.Builder
	for at := 0; at < len(text); {
		next := strings.Index(text[at:], from)
		if next < 0 {
			out.WriteString(text[at:])
			break
		}
		start, end := at+next, at+next+len(from)
		out.WriteString(text[at:start])
		if (start > 0 && inWord(text[start-1])) || (end < len(text) && inWord(text[end])) {
			out.WriteString(from)
		} else {
			out.WriteString(to)
		}
		at = end
	}
	return out.String()
}

// beginsAName reports whether text holds an identifier that begins with
// prefix.
func beginsAName(text, prefix string) bool {
	for at := 0; ; {
		next := strings.Index(text[at:], prefix)
		if next < 0 {
			return false
		}
		start := at + next
		if start == 0 || !(text[start-1] == '_' || (text[start-1] >= '0' && text[start-1] <= '9') || (text[start-1] >= 'a' && text[start-1] <= 'z') || (text[start-1] >= 'A' && text[start-1] <= 'Z')) {
			return true
		}
		at = start + len(prefix)
	}
}

// writes reports whether text holds name as a whole identifier.
func writes(text, name string) bool {
	return renamed(text, name, "", true) != text
}

// compiledSource is what the front end and the C emitter make of one
// source.
type compiledSource struct {
	verdict, code, c string
	// told is every diagnostic of an accepted source as it is printed,
	// a warning with its notes: the renamed case is warned of what the
	// case is warned of.
	told string
	// said is the first line the source is told that holds the spelling
	// a declaration of the root takes for a name it gives up, "" where
	// none does (spellingSaid).
	said string
}

func compileSource(path, text string) (out compiledSource) {
	outer := ice.Current()
	defer func() {
		if value := recover(); value != nil {
			out = compiledSource{verdict: "internal: " + strings.Join(strings.Fields(fmt.Sprint(value)), " ")}
			ice.Resume(outer)
		}
	}()
	dir := filepath.Dir(path)
	model, err := compiler.New().WithSource(path, text).WithCodegenChecks().SemanticModel().Get()
	if err != nil {
		return compiledSource{verdict: "refused: " + firstLines(err, dir), code: codeOf.FindString(err.Error()), said: spellingSaid(nil, err)}
	}
	var told []string
	if model != nil {
		for _, d := range model.Diagnostics {
			if d != nil {
				told = append(told, strings.ReplaceAll(d.PlainText(), dir+string(filepath.Separator), ""))
			}
		}
	}
	c, err := compiler.New().WithSource(path, text).WithCodegenChecks().EmitC().Get()
	if err != nil {
		return compiledSource{verdict: "emit: " + firstLines(err, dir), code: codeOf.FindString(err.Error()), said: spellingSaid(model, err)}
	}
	return compiledSource{verdict: "ok", c: c, told: strings.Join(told, "\n"), said: spellingSaid(model, nil)}
}

// toldLines are the lines a source is told, in the order of their text:
// two checks of one program need not tell them in one order.
func toldLines(told string) []string {
	if told == "" {
		return nil
	}
	lines := strings.Split(told, "\n")
	sort.Strings(lines)
	return lines
}

// lengthBefore is the length a method's symbol holds before its type's
// name (docs/spec/90-backend.md section 13): the two names of a pair are
// not of one length.
var lengthBefore = regexp.MustCompile(`oak_[0-9]+([A-Za-z_@])`)

// placeInWords is the line and the column a diagnostic is said at, which
// the length of a name moves.
var placeInWords = regexp.MustCompile(`[0-9]+:[0-9]+(-[0-9]+:[0-9]+)?`)

// notOneProgram are the cases whose renamed form is another program by
// the language's own rule, each with the rule.
var notOneProgram = map[string]string{
	"post-review/d42-function-of-a-body-under-a-refinement.oak": "a function declared in a body under the name of a builtin that is called is held under an internal name of its own (docs/spec/83-modules.md section 3.4) and is no second declaration of the refinement; under any other name it is refused (OAK-T1003)",
	"post-review/d34-a-name-that-reads-like-an-escape.oak":      "the case is about the C spelling of its value's own name",
	"post-review/d41-derived-helper-beside-a-binding.oak":       "a derived helper renames its parameter out of the way of a declaration of the parameter's name, which the renamed case does not have",
	"verify-backends/cp/u3.oak":                                 "the type's name is the customary spelling of an instance, which the case is about",
	// Cases about two instances whose customary spellings are one
	// (`Wrap[A, B_C]` beside `Wrap[A_B, C]`): which spelling an instance
	// takes is decided by the names of the case's types, and with one of
	// them under another name the two are no longer one.
	"compiler-pipeline/f01-generic-type-instances-distinct.oak":                           "the case is about instances whose customary spellings are one, which the names of its types decide",
	"redteam-memory-safety/ms13-generic-instances-distinct.oak":                           "the case is about instances whose customary spellings are one, which the names of its types decide",
	"verify-backends/cp/m2v.oak":                                                          "the case is about instances whose customary spellings are one, which the names of its types decide",
	"verify-backends/cp/m3.oak":                                                           "the case is about instances whose customary spellings are one, which the names of its types decide",
	"verify-redteam/p/x02.oak":                                                            "the case is about instances whose customary spellings are one, which the names of its types decide",
	"verify-redteam/p/x08.oak":                                                            "the case is about instances whose customary spellings are one, which the names of its types decide",
	"post-review/d94-instance-named-from-the-roots-type-under-a-called-builtins-name.oak": "the case declares a type under the customary spelling of an instance at its other type, which the names decide",
	"post-review/d104-instance-beside-the-library-as-the-only-rewrite.oak":                "a generic refinement beside the spliced library: under `len` the library's own text keeps twelve bounds checks that it drops beside a type of any other name (the C backend asks whether the program declares the name by its spelling); the same bytes as before the root gave the name up, and the value is the case's",
	"verify-language/adt/p/m9.oak":                                                        "the case calls a type that is no refinement by its name: an undefined name under a name of its own, and the builtin's call under a called builtin's (docs/spec/83-modules.md section 3.4)",

	"post-review/d93-name-of-the-literals-kernel-declared-by-the-program.oak": "the type's name is one the kernel of a literals declaration declares (docs/spec/113-literals.md section 1), and the case is refused for it (OAK-M0304); under any other name the program declares nothing the kernel does",

	// Cases about a word the compiler binds for one declaration, beside a
	// declaration of the program under that word (library request D103):
	// the renaming, which is made by the word, renames the declaration's
	// own word with it.
	"post-review/d103-protocol-of-a-module-beside-a-declaration-named-data.oak":   "the value's name is the word a protocol writes its data under and its lines read the data by (docs/spec/112-protocols.md section 1), which the case is about: under another name the protocol has no `data` clause",
	"post-review/d103-predicate-of-a-module-beside-a-declaration-named-value.oak": "the value's name is the word a refinement's predicate reads its subject by (docs/spec/20-types.md section 12), which the case is about: under another name the predicate reads the declaration",
}

// languageKnows are the names of types the language itself asks for by
// their spelling (docs/spec/10-syntax.md section 2e, docs/spec/20-types.md
// section 11.1a, docs/spec/83-modules.md section 6.6): a case that
// declares one is another program under another name.
var languageKnows = map[string]bool{"Result": true, "Option": true, "Overflow": true, "Ordering": true}

// otherLines are the lines of the emitted C of a pair that the two do not
// share, each side's with its own name written as one mark: without the
// comments, which hold the places of the source; without the marks the C
// backend puts on a name a program may not spell in C; without the length
// a method's symbol holds; without the text literals, which hold a
// formatted type's name byte by byte; and in the order of the lines,
// since declarations are emitted in the order of their names. The lines
// the two share, the prelude among them, hold the names as they are.
func otherLines(was, is string, declared, name string) (wasOnly, isOnly []string) {
	count := map[string]int{}
	plain := func(c string) []string {
		var kept []string
		for _, line := range strings.Split(c, "\n") {
			line = strings.TrimSpace(line)
			if line == "" || strings.HasPrefix(line, "//") || strings.Contains(line, "__oak_text_literal_") || strings.Contains(line, "oak_arr_u8_") {
				continue
			}
			kept = append(kept, line)
		}
		return kept
	}
	wasLines, isLines := plain(was), plain(is)
	for _, line := range isLines {
		count[line]++
	}
	// Both names are written as the mark on both sides: a line of either
	// may hold the other's name as a word of its own (a field `len` of
	// the prelude, a word of a comment).
	marked := func(line string) string {
		for _, own := range []string{declared, name} {
			// A method's symbol holds the type's name after its length.
			line = strings.ReplaceAll(line, "oak_"+strconv.Itoa(len(own))+own+"_", "oak_@_")
			line = renamed(line, own, "@", false)
		}
		// A value is written into C under its own name, and under a mark
		// where C has the name for something else.
		line = strings.ReplaceAll(line, "oak_id_@", "@")
		line = strings.ReplaceAll(line, "oak_0_@", "oak_@")
		return lengthBefore.ReplaceAllString(line, "oak_$1")
	}
	for _, line := range wasLines {
		if count[line] > 0 {
			count[line]--
			continue
		}
		wasOnly = append(wasOnly, marked(line))
	}
	shared := map[string]int{}
	for _, line := range wasLines {
		shared[line]++
	}
	for _, line := range isLines {
		if shared[line] > 0 {
			shared[line]--
			continue
		}
		isOnly = append(isOnly, marked(line))
	}
	sort.Strings(wasOnly)
	sort.Strings(isOnly)
	return wasOnly, isOnly
}

type mutation struct {
	file, declared, name string
	value                bool
}

func (m mutation) label() string {
	kind := "type"
	if m.value {
		kind = "value"
	}
	return fmt.Sprintf("%s (the %s %s as %s)", m.file, kind, m.declared, m.name)
}

// TestACorpusCaseMeansWhatItMeansUnderAGivenUpName holds each case of the
// corpus, with each of its types in turn under the name of a builtin that
// is called and each of its top-level values under a builtin type's
// name, to the case itself.
func TestACorpusCaseMeansWhatItMeansUnderAGivenUpName(t *testing.T) {
	whole := os.Getenv(envMutation) != "cases"
	roots := []string{"../../regressions/cases"}
	names := mutationNames[:1]
	if whole {
		roots = append(roots, "../../regressions/differential", "../../examples")
		names = mutationNames
	}
	var files []string
	for _, root := range roots {
		err := filepath.WalkDir(root, func(path string, entry os.DirEntry, err error) error {
			if err != nil {
				return err
			}
			if entry.IsDir() {
				// A directory with a manifest is a module, and a case is
				// one file.
				if _, missing := os.Stat(filepath.Join(path, "oak.mod")); missing == nil {
					return filepath.SkipDir
				}
				return nil
			}
			if strings.HasSuffix(path, ".oak") {
				files = append(files, path)
			}
			return nil
		})
		if err != nil {
			t.Fatal(err)
		}
	}
	sort.Strings(files)
	texts := map[string]string{}
	var mutations []mutation
	meansTheLanguage := func(name string) bool {
		return typechecker.BuiltinType(name) || typechecker.CallBuiltinName(name) || typechecker.LayoutQueryName(name)
	}
	for _, file := range files {
		data, err := os.ReadFile(file)
		if err != nil {
			t.Fatal(err)
		}
		text := string(data)
		texts[file] = text
		excused := false
		for suffix := range notOneProgram {
			excused = excused || strings.HasSuffix(filepath.ToSlash(file), suffix)
		}
		if excused {
			continue
		}
		// Every type the case declares, one at a time. A case that
		// declares another name made of the type's name and an underscore
		// is about the spellings of instances, which the name decides
		// (`Wrap[A, B_C]` beside `Wrap[A_B, C]`).
		renamedOnce := map[string]bool{}
		for _, found := range declaredType.FindAllStringSubmatch(text, -1) {
			declared := found[1]
			if renamedOnce[declared] || meansTheLanguage(declared) || languageKnows[declared] || beginsAName(text, declared+"_") {
				continue
			}
			renamedOnce[declared] = true
			for _, name := range names {
				if !writes(text, name) {
					mutations = append(mutations, mutation{file: file, declared: declared, name: name})
				}
			}
		}
		if !whole {
			continue
		}
		// And every top-level value.
		for _, found := range declaredValue.FindAllStringSubmatch(text, -1) {
			declared := found[1]
			if notAValue.MatchString(found[0]) || renamedOnce[declared] || meansTheLanguage(declared) {
				continue
			}
			renamedOnce[declared] = true
			for _, name := range mutationValueNames {
				if !writes(text, name) {
					mutations = append(mutations, mutation{file: file, declared: declared, name: name, value: true})
				}
			}
		}
	}
	if floor := map[bool]int{true: 6000, false: 250}[whole]; len(mutations) < floor {
		t.Fatalf("%d renamed cases: the corpus lost some", len(mutations))
	}

	type made struct {
		once sync.Once
		out  compiledSource
	}
	cases := map[string]*made{}
	for _, file := range files {
		cases[file] = &made{}
	}
	internal := oakast.GivenUpName("")
	problems := make([]string, len(mutations))
	jobs := make(chan int)
	var wait sync.WaitGroup
	workers := runtime.GOMAXPROCS(0)
	if workers > 4 {
		workers = 4
	}
	for w := 0; w < workers; w++ {
		wait.Add(1)
		go func() {
			defer wait.Done()
			for i := range jobs {
				m := mutations[i]
				entry := cases[m.file]
				entry.once.Do(func() { entry.out = compileSource(m.file, texts[m.file]) })
				was := entry.out
				is := compileSource(m.file, renamed(texts[m.file], m.declared, m.name, true))
				// What the case is told, with the name the renamed case
				// has and without the columns, which the name's length
				// moves.
				both := func(words string) string {
					return placeInWords.ReplaceAllString(renamed(renamed(words, m.declared, "@", false), m.name, "@", false), "")
				}
				wasWords, isWords := both(was.verdict), both(is.verdict)
				switch {
				case is.said != "":
					// Any line the renamed case is told, of a refusal
					// or of a diagnostic of the accepted case.
					problems[i] = fmt.Sprintf("the renamed case is told the internal spelling %s: %s", internal, is.said)
				case strings.Contains(is.verdict, internal) || strings.Contains(is.c, internal):
					problems[i] = fmt.Sprintf("the renamed case holds the internal spelling %s: %s", internal, lineWith(is.verdict+"\n"+is.c, internal))
				case was.code != is.code || wasWords != isWords:
					problems[i] = fmt.Sprintf("the case: %s\n  renamed:  %s", was.verdict, is.verdict)
				case was.verdict == "ok":
					wasTold, isTold := toldLines(both(was.told)), toldLines(both(is.told))
					if strings.Join(wasTold, "\n") != strings.Join(isTold, "\n") {
						problems[i] = "the renamed case is warned of another thing: " + firstOtherLine(wasTold, isTold)
						break
					}
					wasOnly, isOnly := otherLines(was.c, is.c, m.declared, m.name)
					if strings.Join(wasOnly, "\n") != strings.Join(isOnly, "\n") {
						problems[i] = "the emitted C is another: " + firstOtherLine(wasOnly, isOnly)
					}
				}
			}
		}()
	}
	for i := range mutations {
		jobs <- i
	}
	close(jobs)
	wait.Wait()
	failed := 0
	for i, problem := range problems {
		if problem == "" {
			continue
		}
		failed++
		// The first forty fail the test; the rest are lines of its log,
		// so that a run with -v lists every one.
		if failed <= 40 {
			t.Errorf("%s: %s", mutations[i].label(), problem)
		} else {
			t.Logf("%s: %s", mutations[i].label(), problem)
		}
	}
	t.Logf("%d renamed cases of %d files; %d are not their case's", len(mutations), len(files), failed)
}

// firstOtherLine is the first line two sorted texts do not share.
func firstOtherLine(a, b []string) string {
	for i := 0; i < len(a) && i < len(b); i++ {
		if a[i] != b[i] {
			return fmt.Sprintf("the case %q, renamed %q", strings.TrimSpace(a[i]), strings.TrimSpace(b[i]))
		}
	}
	return fmt.Sprintf("%d lines against %d", len(a), len(b))
}
