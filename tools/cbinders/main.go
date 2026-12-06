// Command cbinders holds two emitted C texts to being one text but for the
// binders the compiler declares (docs/spec/83-modules.md section 7).
//
// A parameter, a local or an arm's binder of the text the compiler
// generates, and a name the host form of a kernel adds to the kernel's
// body, has a spelling no program can write (ast.CompilerBinder), and the
// C emitter writes it after `oak_`. A change of that spelling, or the
// change that gave the binders one, moves the C of every program that has
// such a binder, and it should move nothing else: the same program, with
// the same variables under other names. This command reads the C a
// program had before and the C it has after, and says whether that is
// so.
//
//	go run ./tools/cbinders before.c after.c
//	go run ./tools/cbinders before-dir after-dir
//
// With two directories it pairs the `.c` files of the same relative path;
// a file with no partner is a fault. To hold a change of the compiler to
// its C, emit the C of the same programs with the compiler before the
// change and with the compiler after it (`oak build -o <dir>/<name>.c
// <target>` writes it) into two directories, and give them here.
//
// A pair is one text but for the binders when:
//
//  1. Both split into the same sequence of pieces: words (letters, digits
//     and underscores, so identifiers, numbers and the words of a comment
//     or a string) and what stands between them, and every piece that is
//     no word is the same.
//  2. Where a word differs, the one after has the compiler's form and the
//     one before is a spelling that form may stand for: `oak_0gen_src`
//     for `src`, or for `oak_id_src` where the emitter had escaped the
//     name; `oak_0host_lane` for `oak_id_oak_lane`. One spelling before
//     is of a repair the binders' own spelling replaced: the helper of a
//     derive had a parameter or a local renamed `__drv_<name>` where the
//     program declared `<name>` beside it. `oak_0gen_<name>` may stand
//     for it, and in a comment, which now names the binder as its
//     generator does, `<name>` may.
//  3. A spelling after stands for one spelling before, everywhere in the
//     file, and within one function a spelling before is written one way
//     after: two variables of a function are never made one, and one is
//     never made two.
//  4. In a function where a binder was respelled, no word of the code is
//     left under the binder's old spelling (a member after a dot or an
//     arrow apart, and the words of a string or a comment): a use that
//     did not follow its binder reads another variable, or none.
//
// It prints one line for each pair and the faults of a pair it does not
// hold, and exits with status 1 if there is one. A pair in which no word
// differs is the same file byte for byte, and the summary counts those
// apart.
package main

import (
	"fmt"
	"io"
	"io/fs"
	"os"
	"path/filepath"
	"sort"
	"strings"

	"github.com/SCKelemen/oak/ast"
)

// form is one spelling the compiler gives a binder, as a word of the C
// after, with the spellings the word may stand for before.
type form struct {
	prefix string
	before func(name string) []string
}

// forms are the compiler's spellings. The first of each pair is the
// variable in C; the second is the binder's own spelling, which a comment
// may hold.
func forms() []form {
	generated := ast.CompilerBinder(ast.BinderOfGeneratedText, "")
	host := ast.CompilerBinder(ast.BinderOfTheHostForm, "")
	return []form{
		// A binder of generated text had the name its generator gives it,
		// which the emitter wrote as it stands, or under its escape for a
		// name that begins like one of its own or is a word of C; or the
		// spelling of the deriver's repair.
		{"oak_" + generated, func(name string) []string { return []string{name, "oak_id_" + name, formerRepair + name} }},
		{generated, func(name string) []string { return []string{name} }},
		// A name of the host form was `oak_<name>`, which the emitter
		// wrote under its escape.
		{"oak_" + host, func(name string) []string { return []string{"oak_id_oak_" + name} }},
		{host, func(name string) []string { return []string{"oak_" + name} }},
	}
}

// formerRepair is the prefix the deriver gave a parameter or a local of a
// helper that a declaration of the program met, before every binder of
// generated text had a spelling of the compiler's.
const formerRepair = "__drv_"

// standsFor reports whether the word after is a compiler's spelling that
// may stand for the word before, and the binder's own spelling: the word
// without the `oak_` the emitter writes before it.
func standsFor(after, before string) (bare string, ok bool) {
	for _, f := range forms() {
		name, has := strings.CutPrefix(after, f.prefix)
		if !has || name == "" {
			continue
		}
		for _, spelling := range f.before(name) {
			if spelling == before {
				return strings.TrimPrefix(after, "oak_"), true
			}
		}
		return "", false
	}
	return "", false
}

// piece is a word of a text or what stands between two words.
type piece struct {
	word  bool
	text  string
	start int
}

func isWordByte(c byte) bool {
	return c == '_' || c >= '0' && c <= '9' || c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z'
}

// pieces splits a text into its words and what stands between them.
func pieces(text string) []piece {
	var out []piece
	for at := 0; at < len(text); {
		end := at
		word := isWordByte(text[at])
		for end < len(text) && isWordByte(text[end]) == word {
			end++
		}
		out = append(out, piece{word: word, text: text[at:end], start: at})
		at = end
	}
	return out
}

// functionsOf gives, for each piece, the number of the function it stands
// in, or -1 outside one. A function is a top-level brace group with what
// stands before it since the last top-level `;` or `}`: the body of a
// definition and its head, so a parameter is of the function whose body
// reads it. (A record's or a table's braces make a group too; the rules
// hold there as well.)
func functionsOf(parts []piece) []int {
	where := make([]int, len(parts))
	depth, current, n := 0, -1, 0
	// head are the pieces at the top level since the last terminator.
	var head []int
	for i, part := range parts {
		if depth > 0 {
			where[i] = current
		} else {
			where[i] = -1
			head = append(head, i)
		}
		if part.word {
			continue
		}
		for j := 0; j < len(part.text); j++ {
			switch part.text[j] {
			case '{':
				if depth == 0 {
					n++
					current = n
					for _, at := range head {
						where[at] = current
					}
					head = nil
				}
				depth++
			case '}':
				if depth > 0 {
					depth--
				}
				if depth == 0 {
					head = nil
				}
			case ';':
				if depth == 0 {
					head = nil
				}
			}
		}
	}
	return where
}

// inCode gives, for each piece, whether it begins in code: outside a
// string, a character literal and a comment.
func inCode(text string, parts []piece) []bool {
	code := make([]bool, len(text))
	const (
		plain = iota
		line
		block
		str
		char
	)
	state := plain
	for i := 0; i < len(text); i++ {
		c := text[i]
		two := ""
		if i+1 < len(text) {
			two = text[i : i+2]
		}
		switch state {
		case plain:
			switch {
			case two == "//":
				state = line
			case two == "/*":
				state = block
			case c == '"':
				state = str
			case c == '\'':
				state = char
			default:
				code[i] = true
			}
		case line:
			if c == '\n' {
				state = plain
			}
		case block:
			if two == "*/" {
				i++
				state = plain
			}
		case str, char:
			switch {
			case c == '\\':
				i++
			case state == str && c == '"', state == char && c == '\'':
				state = plain
			}
		}
	}
	flags := make([]bool, len(parts))
	for i, part := range parts {
		flags[i] = part.start < len(code) && code[part.start]
	}
	return flags
}

// compare returns the faults of a pair and the number of words that
// differ between its two texts.
func compare(before, after string) (faults []string, changed int) {
	b, a := pieces(before), pieces(after)
	if len(b) != len(a) {
		return []string{fmt.Sprintf("the two texts are not the same sequence of pieces: %d before, %d after", len(b), len(a))}, 0
	}
	where := functionsOf(a)
	code := inCode(after, a)
	type inFunction struct {
		function int
		spelling string
	}
	standsForBefore := map[string]string{}
	writtenAfter := map[inFunction]string{}
	respelled := map[int]map[string]bool{}
	kept := map[int]map[string]bool{}
	add := func(set map[int]map[string]bool, function int, word string) {
		if set[function] == nil {
			set[function] = map[string]bool{}
		}
		set[function][word] = true
	}
	for i := range a {
		if b[i].word != a[i].word {
			return []string{fmt.Sprintf("piece %d is a word in one text and not in the other: %q, %q", i, clip(b[i].text, 40), clip(a[i].text, 40))}, changed
		}
		if !a[i].word {
			if b[i].text != a[i].text {
				faults = append(faults, fmt.Sprintf("piece %d differs and is no word: %q before, %q after", i, clip(b[i].text, 60), clip(a[i].text, 60)))
			}
			continue
		}
		if b[i].text == a[i].text {
			// A member after a dot or an arrow is a field's name,
			// whatever a variable is called.
			member := false
			if i > 0 && !a[i-1].word {
				between := strings.TrimRight(a[i-1].text, " \t\r\n")
				member = strings.HasSuffix(between, ".") || strings.HasSuffix(between, "->")
			}
			if !member && code[i] {
				add(kept, where[i], a[i].text)
			}
			continue
		}
		changed++
		if !code[i] && b[i].text == formerRepair+a[i].text {
			// A comment names a binder as its generator does.
			continue
		}
		bare, ok := standsFor(a[i].text, b[i].text)
		if !ok {
			faults = append(faults, fmt.Sprintf("piece %d: %s before and %s after, which is not the compiler's spelling of it", i, b[i].text, a[i].text))
			continue
		}
		if was, seen := standsForBefore[a[i].text]; seen && was != b[i].text {
			faults = append(faults, fmt.Sprintf("%s after stands for %s and for %s", a[i].text, was, b[i].text))
		} else if !seen {
			standsForBefore[a[i].text] = b[i].text
		}
		// The spelling in C and the bare one of a comment are one
		// binder's.
		key := inFunction{where[i], b[i].text}
		if to, seen := writtenAfter[key]; seen && to != bare {
			faults = append(faults, fmt.Sprintf("%s before is written %s and %s in one function", b[i].text, to, bare))
		} else if !seen {
			writtenAfter[key] = bare
		}
		add(respelled, where[i], b[i].text)
	}
	var functions []int
	for function := range respelled {
		functions = append(functions, function)
	}
	sort.Ints(functions)
	for _, function := range functions {
		if function == -1 {
			continue
		}
		var left []string
		for word := range respelled[function] {
			if kept[function][word] {
				left = append(left, word)
			}
		}
		if len(left) != 0 {
			sort.Strings(left)
			faults = append(faults, "in one function a binder was respelled and a word of its old spelling was left: "+strings.Join(left, ", "))
		}
	}
	return faults, changed
}

func clip(text string, n int) string {
	if len(text) <= n {
		return text
	}
	return text[:n]
}

// pair is two files to compare, named as the report names them.
type pair struct {
	name, before, after string
}

// pairsOf lists the pairs of two paths: the two files, or the `.c` files
// of two directories by their relative paths. missing names a file of one
// directory that the other does not have.
func pairsOf(before, after string) (pairs []pair, missing []string, err error) {
	info, err := os.Stat(before)
	if err != nil {
		return nil, nil, err
	}
	if !info.IsDir() {
		return []pair{{after, before, after}}, nil, nil
	}
	list := func(root string) (map[string]bool, error) {
		found := map[string]bool{}
		err := filepath.WalkDir(root, func(path string, entry fs.DirEntry, err error) error {
			if err != nil {
				return err
			}
			if !entry.IsDir() && strings.HasSuffix(path, ".c") {
				rel, err := filepath.Rel(root, path)
				if err != nil {
					return err
				}
				found[rel] = true
			}
			return nil
		})
		return found, err
	}
	had, err := list(before)
	if err != nil {
		return nil, nil, err
	}
	has, err := list(after)
	if err != nil {
		return nil, nil, err
	}
	for rel := range had {
		if has[rel] {
			pairs = append(pairs, pair{rel, filepath.Join(before, rel), filepath.Join(after, rel)})
		} else {
			missing = append(missing, rel+" (before only)")
		}
	}
	for rel := range has {
		if !had[rel] {
			missing = append(missing, rel+" (after only)")
		}
	}
	sort.Slice(pairs, func(i, j int) bool { return pairs[i].name < pairs[j].name })
	sort.Strings(missing)
	return pairs, missing, nil
}

// maxFaults bounds the faults printed for one pair.
const maxFaults = 20

func run(args []string, out io.Writer) int {
	if len(args) != 2 {
		fmt.Fprintln(os.Stderr, "usage: cbinders <before.c> <after.c> | cbinders <before-dir> <after-dir>")
		return 2
	}
	pairs, missing, err := pairsOf(args[0], args[1])
	if err != nil {
		fmt.Fprintln(os.Stderr, "cbinders:", err)
		return 2
	}
	held, same, words, failed := 0, 0, 0, 0
	for _, p := range pairs {
		before, err := os.ReadFile(p.before)
		if err != nil {
			fmt.Fprintln(os.Stderr, "cbinders:", err)
			return 2
		}
		after, err := os.ReadFile(p.after)
		if err != nil {
			fmt.Fprintln(os.Stderr, "cbinders:", err)
			return 2
		}
		faults, changed := compare(string(before), string(after))
		if len(faults) != 0 {
			failed++
			fmt.Fprintf(out, "NOT ONE TEXT: %s\n", p.name)
			for i, fault := range faults {
				if i == maxFaults {
					fmt.Fprintf(out, "  ... %d more\n", len(faults)-maxFaults)
					break
				}
				fmt.Fprintf(out, "  %s\n", fault)
			}
			continue
		}
		held++
		words += changed
		if changed == 0 {
			same++
			fmt.Fprintf(out, "the same bytes: %s\n", p.name)
		} else {
			fmt.Fprintf(out, "one text but for %d words of the compiler's binders: %s\n", changed, p.name)
		}
	}
	for _, name := range missing {
		fmt.Fprintf(out, "NO PARTNER: %s\n", name)
	}
	fmt.Fprintf(out, "%d pairs: %d held (%d of them the same bytes, %d words of the compiler's binders in the others), %d not, %d files without a partner\n",
		len(pairs), held, same, words, failed, len(missing))
	if failed != 0 || len(missing) != 0 {
		return 1
	}
	return 0
}

func main() {
	os.Exit(run(os.Args[1:], os.Stdout))
}
