// Package outpath holds the one rule every oak command asks before it
// writes, replaces or removes a path it was given, or a path it made from
// what it was given (docs/spec/115-tooling.md section 1b): a command does
// not write over what it read.
//
// A command enters the files it reads in an Inputs and asks Inputs.Check
// about each path before it writes it. The rule is about the file and not
// about its name: a path is refused when it names one of those files by
// any spelling (a relative path, a path through `..`, another case on a
// volume that ignores it, a symbolic link, a hard link), and when it is a
// directory that holds one. The refusal is a diagnostic with a code of its
// own, OAK-C0501.
package outpath

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"sync"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/lsp"
)

// CodeOutputOverInput reports a path that a command would write, replace
// or remove and that is one of the files the command reads, or a directory
// that holds one (docs/spec/115-tooling.md section 1b).
const CodeOutputOverInput = "OAK-C0501"

// Kind says what an input is to the command that read it. A refusal names
// the input by it.
type Kind int

const (
	// Source is a source file or an assembler unit of a package.
	Source Kind = iota
	// Manifest is an oak.mod.
	Manifest
	// Linked is an object or an archive that a `link` line of a manifest
	// names.
	Linked
	// Named is a file that another flag of the command names
	// (Input.Flag), such as the snapshot of `oak mod pack --previous`.
	Named
)

// Input is one file a command read.
type Input struct {
	Kind Kind
	// Path is the file as the command read it.
	Path string
	// Flag is the flag that names a Named input.
	Flag string
}

// Inputs is the set of files a command read. The zero value is empty and
// ready; a nil *Inputs is empty and refuses nothing.
type Inputs struct {
	mu    sync.Mutex
	files []Input
	seen  map[Input]bool
}

// Add enters a file the command read. An empty path is nothing.
func (in *Inputs) Add(kind Kind, path string) {
	in.add(Input{Kind: kind, Path: path})
}

// AddNamed enters a file that the flag names and the command read. An
// empty path, a flag that was not given, is nothing.
func (in *Inputs) AddNamed(flag, path string) {
	in.add(Input{Kind: Named, Path: path, Flag: flag})
}

func (in *Inputs) add(input Input) {
	if in == nil || input.Path == "" {
		return
	}
	in.mu.Lock()
	defer in.mu.Unlock()
	if in.seen == nil {
		in.seen = map[Input]bool{}
	}
	if !in.seen[input] {
		in.seen[input] = true
		in.files = append(in.files, input)
	}
}

// Len is the number of files entered.
func (in *Inputs) Len() int {
	if in == nil {
		return 0
	}
	in.mu.Lock()
	defer in.mu.Unlock()
	return len(in.files)
}

// Output is a path a command is about to write, replace or remove, with
// the words a refusal names it by.
type Output struct {
	// Path is the path as the command would write it.
	Path string
	name string
}

// Flag is the path a flag names, written as it was given: `-o p.oak`.
func Flag(flag, path string) Output {
	return Output{Path: path, name: flag + " " + path}
}

// Variable is the path an environment variable names: `OAK_SOLVER_DUMP=p.oak`.
// A variable that is not set names nothing, and nothing is asked.
func Variable(name, path string) Output {
	return Output{Path: path, name: name + "=" + path}
}

// Default is a path that no flag names: the name a command gives its
// output when none is asked for.
func Default(path string) Output {
	return Output{Path: path, name: "the default output " + path}
}

// Derived is a path a command makes from what it was given: the debug map
// beside an executable, the executable of `-o name.o` under `--link oak`,
// a file in a directory a flag names. what says what the path is and from
// what it was made of: "the debug map ../prog.dSYM of -o ../prog".
func Derived(what, path, from string) Output {
	return Output{Path: path, name: what + " " + path + " of " + from}
}

// String is how a refusal names the output.
func (out Output) String() string { return out.name }

// Check is the one decision (docs/spec/115-tooling.md section 1b). It
// returns nil when the command may write, replace or remove out.Path, and
// a *Refusal when that path is one of the files entered in in, or is a
// directory that holds one.
//
// What is compared is the file, not the name. os.Stat follows a symbolic
// link, as a write through the path does, and os.SameFile compares what
// the two names resolve to, so every spelling of an input is the input:
// `./p.oak`, `d/../p.oak`, an absolute path, `P.OAK` where the volume
// ignores case, a symbolic link to it and a hard link to it. A path at
// which nothing is, or that cannot be looked at, replaces nothing and is
// not refused here; a write that cannot be made fails on its own.
//
// A link to an input is refused whether the write would follow it (a file
// opened for writing, which destroys the input) or replace it (a rename
// over the path, which leaves the input): the answer does not depend on
// how a command happens to write.
func (in *Inputs) Check(out Output) error {
	if in == nil || out.Path == "" {
		return nil
	}
	target, err := os.Stat(out.Path)
	if err != nil {
		return nil
	}
	in.mu.Lock()
	files := append([]Input(nil), in.files...)
	in.mu.Unlock()
	for _, input := range files {
		if info, err := os.Stat(input.Path); err == nil && os.SameFile(target, info) {
			return &Refusal{Output: out, Input: input}
		}
	}
	if target.IsDir() {
		for _, input := range files {
			if holds(target, input.Path) {
				return &Refusal{Output: out, Input: input, Holds: true}
			}
		}
	}
	return nil
}

// Same reports whether two paths name one file, as Check compares an
// output with an input. A command that copies a file it read into a
// directory it was given asks it to tell the copy that is the file
// itself.
func Same(a, b string) bool {
	first, err := os.Stat(a)
	if err != nil {
		return false
	}
	second, err := os.Stat(b)
	return err == nil && os.SameFile(first, second)
}

// holds reports whether path lies under the directory dir, whatever the
// spelling of either: each directory above the file that path resolves to
// is compared with dir as files are.
func holds(dir os.FileInfo, path string) bool {
	real, err := filepath.EvalSymlinks(path)
	if err != nil {
		return false
	}
	if real, err = filepath.Abs(real); err != nil {
		return false
	}
	for at := filepath.Dir(real); ; at = filepath.Dir(at) {
		if info, err := os.Stat(at); err == nil && os.SameFile(dir, info) {
			return true
		}
		if at == filepath.Dir(at) {
			return false
		}
	}
}

// Refusal is the answer of Check for a path that is not written: the
// output, and the input it is or holds.
type Refusal struct {
	Output Output
	Input  Input
	// Holds says that the output is a directory and the input lies under
	// it; otherwise the output is the input.
	Holds bool
}

// Error is the diagnostic on one line, as a command prints it.
func (r *Refusal) Error() string { return r.Diagnostic().PlainText() }

// Diagnostic is the refusal as a diagnostic: an error of the compiler
// family with CodeOutputOverInput and no source position, since the cause
// is on the command line.
func (r *Refusal) Diagnostic() *diagnostic.Diagnostic {
	title := r.title()
	d := diagnostic.NewDiagnosticWithCode(lsp.Range{}, "compiler", CodeOutputOverInput, title)
	// The line names files: each is spelled as it is on the disk, and no
	// name in it is the compiler's to decode.
	d.Title, d.Message, d.AsWritten = title, title, true
	return d
}

// title names the output as the user gave it and the input it is. The
// input is spelled too where the two differ: `-o alias` says which source
// alias is.
func (r *Refusal) title() string {
	what, article := "source file", "a"
	switch r.Input.Kind {
	case Manifest:
		what = "manifest"
	case Linked:
		what = "link input"
	}
	input := display(r.Input.Path)
	const tail = ", which this command reads; nothing is written"
	switch {
	case r.Input.Kind == Named && r.Holds:
		return fmt.Sprintf("%s is a directory that holds %s, the file %s names%s", r.Output, input, r.Input.Flag, tail)
	case r.Input.Kind == Named && sameSpelling(r.Output.Path, r.Input.Path):
		return fmt.Sprintf("%s is the file %s names%s", r.Output, r.Input.Flag, tail)
	case r.Input.Kind == Named:
		return fmt.Sprintf("%s is %s, the file %s names%s", r.Output, input, r.Input.Flag, tail)
	case r.Holds:
		return fmt.Sprintf("%s is a directory that holds the %s %s%s", r.Output, what, input, tail)
	case sameSpelling(r.Output.Path, r.Input.Path):
		return fmt.Sprintf("%s is %s %s this command reads; nothing is written", r.Output, article, what)
	}
	return fmt.Sprintf("%s is the %s %s%s", r.Output, what, input, tail)
}

// display spells an input for a message: relative to the working
// directory where it lies under it, as a command line would name it, and
// in full otherwise.
func display(path string) string {
	abs, err := filepath.Abs(path)
	if err != nil {
		return path
	}
	wd, err := os.Getwd()
	if err != nil {
		return abs
	}
	rel, err := filepath.Rel(wd, abs)
	if err != nil || rel == ".." || strings.HasPrefix(rel, ".."+string(filepath.Separator)) {
		return abs
	}
	return rel
}

// sameSpelling reports whether two paths are one name once each is made
// absolute and clean: `./p.oak` and `p.oak`, not `alias` and `p.oak`.
func sameSpelling(a, b string) bool {
	absA, errA := filepath.Abs(a)
	absB, errB := filepath.Abs(b)
	return errA == nil && errB == nil && absA == absB
}
