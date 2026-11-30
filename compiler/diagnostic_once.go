package compiler

// One text, one diagnostic (docs/spec/15-diagnostics.md §9).
//
// A generic function is never checked as it is written: every phase after
// the parser walks its specializations, each with the template's positions
// (docs/spec/20-types.md §11.2). So a phase finds what is wrong with one
// line of the template once in every specialization, and the author, who
// wrote the line once, was told as many times as the function is
// instantiated. Where the report was made once before, it was by accident:
// two specializations shared a node of the template, and a list of
// reported sites keyed by that node's token saw one site.
//
// distinctDiagnostics is the one place that decides this. The gate of
// every phase (Compilation.gate) applies it to what it tells the sink and
// to what it rejects for, and the semantic model to the list it keeps, so
// a command that stops and a command that lists (`oak vet`) say a thing
// once. No phase needs a list of its own. The gate compares diagnostics
// as they are printed, after it has placed them and spelled the instances
// they name (compiler/diagnostic_names.go).
//
// Two diagnostics are one when they are the same in everything a reader or
// a tool is given: the severity, the code, the file, the range from its
// first to its last column, the title and message, every label, note and
// help line, and the data. That cannot hide a second defect:
//
//   - Two defects in one text say different things or stand in different
//     places, so they differ in the code, the message or the range.
//   - A defect that depends on the specialization says which one it is
//     about (`static_assert in claim[u8] failed`, `function drop[u8]:
//     expected return type (), got u32`), so the reports for two
//     specializations differ in the message and stay two.
//   - The file and the range together are a place in the source, so equal
//     ones are the same text. A diagnostic without a position names no
//     text, and is never taken for another.
//
// What is dropped is a line the reader has already been shown, character
// for character; what the reader no longer has is how often it was found.

import (
	"reflect"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/lsp"
)

// distinctDiagnostics returns diagnostics in order, without the ones that
// say again what an earlier one said about the same text. The slice it is
// given is not changed.
func distinctDiagnostics(diagnostics []*diagnostic.Diagnostic) []*diagnostic.Diagnostic {
	type place struct {
		owner, file, code string
		at                lsp.Range
	}
	var said map[place][]*diagnostic.Diagnostic
	var distinct []*diagnostic.Diagnostic
	for i, d := range diagnostics {
		repeated := false
		if d.HasPosition() {
			at := place{owner: textOwner(d), file: d.File, code: d.Code, at: d.Range}
			for _, earlier := range said[at] {
				if sameDiagnostic(earlier, d) {
					repeated = true
					break
				}
			}
			if !repeated {
				if said == nil {
					said = map[place][]*diagnostic.Diagnostic{}
				}
				said[at] = append(said[at], d)
			}
		}
		switch {
		case repeated && distinct == nil:
			// The first repetition: everything before it is kept.
			distinct = append(make([]*diagnostic.Diagnostic, 0, len(diagnostics)-1), diagnostics[:i]...)
		case !repeated && distinct != nil:
			distinct = append(distinct, d)
		}
	}
	if distinct == nil {
		return diagnostics
	}
	return distinct
}

// textOwner is the package whose source a diagnostic's file and range are
// read in. A token's context is `package#file`, and the context of a
// specialization's token is the template's with the specialization's name
// after it (token.Token.Origin). A single source has no package and no file,
// so there the context of a specialization is its name alone, which Origin
// reads as a package: the one field in which two specializations report
// one line differently. The spliced library is the other text without a
// file: a cause there that was not placed in a library file
// (compiler/diagnostic_names.go) keeps the library's package, and its
// line is not the program's line.
func textOwner(d *diagnostic.Diagnostic) string {
	if d.File != "" || d.Package == splicedLibraryPackage || d.Package == "testing-host" {
		return d.Package
	}
	return ""
}

// sameDiagnostic reports whether two diagnostics of one place and code are
// the same in everything else they carry.
func sameDiagnostic(a, b *diagnostic.Diagnostic) bool {
	if a == b {
		return true
	}
	if a == nil || b == nil {
		return false
	}
	left, right := *a, *b
	// The owner was compared with the place.
	left.Package, right.Package = "", ""
	return reflect.DeepEqual(left, right)
}
