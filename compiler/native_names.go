package compiler

import (
	"sort"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/lsp"
	"github.com/SCKelemen/oak/opt"
)

// How the native lane names a function to a person.
//
// A unit has two names. The one its function is compiled under is the
// unit's own (asm.Function.Name) and the key of the lane's tables; for an
// instance of a generic function and for a function declared under a
// builtin's or a layout query's name it is one no program can write. The
// other is the spelling the program gave the function (ast.SourceSpelling),
// which is what a diagnostic prints, a line of the native log among them.
//
// Two functions of a build may have one spelling. The instances of generic
// functions that two bodies declare under one name are functions of their
// bodies' own, `0in0_pick_u32` and `0in1_pick_u32`, and both are spelled
// `pick_u32`; so is the package's instance of that spelling beside one of
// them. A text that names such a function says the name it is compiled
// under beside the spelling, `pick_u32 (0in0_pick_u32)`, so that a reader
// can tell which of the two a line is for, and a function whose spelling
// no other has is named as it was (printedNames): the lines of the log
// about a unit (tellUnitApart), the lines of the call graph that list
// functions (listLine), and the texts that are no diagnostics. The
// debugging switch that selects functions takes either name, and says both
// for a function it leaves out (nativeBodySelection, nameBesideSpelling).

// nameBesideSpelling puts the name a function is compiled under beside its
// spelling at the end of the line that says OAK_NATIVE_ONLY left the
// function out: "this one is pick_u32" becomes "this one is pick_u32,
// internal name 0spec_pick_u32". A diagnostic spells every internal name
// the way the program wrote it where it is made (ast.SourceSpelling), and
// this line shows the other name on purpose: it is what a person gives the
// switch to narrow to one of the units that are printed alike. So the name
// is put into the text after the diagnostic is made. A function with one
// name keeps its line.
func nameBesideSpelling(line *diagnostic.Diagnostic, internal string) {
	spelling := ast.SourceSpelling(internal)
	if spelling == internal {
		return
	}
	was := "this one is " + spelling + ")"
	now := "this one is " + spelling + ", internal name " + internal + ")"
	line.MapText(func(text string) string {
		if rest, ends := strings.CutSuffix(text, was); ends {
			return rest + now
		}
		return text
	})
}

// printedNames says how a text for the person who wrote the source names
// each function of one build: a line of the native log (tellUnitApart,
// listLine), and the texts that are no diagnostics and spell their names
// themselves, the refusal of the verified profile, the refusals of the
// native link and the optimization report the lane prints. A function is
// named by the spelling the program gave it (ast.SourceSpelling), as a
// diagnostic names it, and one that shares its spelling with another
// function of the build with the name it is compiled under beside the
// spelling, `pick_u32 (0in0_pick_u32)`. A function under the spelling
// itself, which has no other name, is named by it alone beside such a one.
// names are the functions of the build; what the result returns is not to
// be spelled again.
func printedNames(names []string) func(name string) string {
	sharing := make(map[string]int, len(names))
	counted := make(map[string]bool, len(names))
	for _, name := range names {
		if !counted[name] {
			counted[name] = true
			sharing[ast.SourceSpelling(name)]++
		}
	}
	return func(name string) string {
		spelling := ast.SourceSpelling(name)
		if spelling != name && sharing[spelling] > 1 {
			return spelling + " (" + name + ")"
		}
		return spelling
	}
}

// printedReport is the text of the lane's optimization report as
// --opt-report prints it: each function under the name printed gives it
// among the functions of the build (printedNames), in the order of those
// names, and each remark spelled as the report of the model has it
// (optimizationReport).
func printedReport(report *opt.Report, printed func(string) string) string {
	if report == nil {
		return ""
	}
	shown := &opt.Report{Remarks: make([]opt.Remark, len(report.Remarks))}
	for i, remark := range report.Remarks {
		remark.Function = printed(remark.Function)
		remark.Message = ast.SourceSpelling(remark.Message)
		facts := make([]string, len(remark.Facts))
		for j, fact := range remark.Facts {
			facts[j] = ast.SourceSpelling(fact)
		}
		remark.Facts = facts
		shown.Remarks[i] = remark
	}
	return shown.String()
}

// sortedFunctionNames are the names of the functions of a build, in order.
func sortedFunctionNames(functions map[string]*ast.FunctionStatement) []string {
	names := make([]string, 0, len(functions))
	for name := range functions {
		names = append(names, name)
	}
	sort.Strings(names)
	return names
}

// functionsOf are the names of the functions a program declares, in the
// order of their declarations.
func functionsOf(root *ast.Program) []string {
	if root == nil {
		return nil
	}
	var names []string
	for _, stmt := range root.Statements {
		if fn, isFunction := stmt.(*ast.FunctionStatement); isFunction && fn.Name != nil {
			names = append(names, fn.Name.Value)
		}
	}
	return names
}

// tellUnitApart puts the name a function is compiled under beside its
// spelling in the lines of the native log that are about the function,
// where another function of the build has the same spelling: `asm unit
// pick_u32: proven` becomes `asm unit pick_u32 (0in0_pick_u32): proven`,
// and a line that begins with the function's name is headed the same way.
// Without it no reader can tell which unit a line is for. A function whose
// spelling no other has keeps its lines as they are, and so does a line
// that says the internal name already (nameBesideSpelling).
//
// The text of a verdict is made by the assembler under the unit's own
// name, and a diagnostic spells that name as the program wrote it where it
// is made (ast.SourceSpelling). So the internal name is put back here,
// after the diagnostic is made, at the places a line names its unit: after
// `asm unit `, after `the lowering of ` in the checker's refusal, and at
// the head of a line of the backend's own. A function a line names for
// another reason, a callee of its unit, stays as the line spelled it.
func tellUnitApart(lines []*diagnostic.Diagnostic, internal string, printed func(string) string) {
	spelling := ast.SourceSpelling(internal)
	named := printed(internal)
	if named == spelling {
		return
	}
	const head, unit, lowering = "native backend: ", "asm unit ", "the lowering of "
	for _, line := range lines {
		line.MapText(func(text string) string {
			if text == "" || strings.Contains(text, internal) {
				return text
			}
			text = nameAfter(text, unit, spelling, named)
			text = nameAfter(text, lowering, spelling, named)
			if rest, heads := strings.CutPrefix(text, head+spelling); heads && !strings.HasPrefix(text, head+unit) && (strings.HasPrefix(rest, ":") || strings.HasPrefix(rest, " ")) {
				text = head + named + rest
			}
			return text
		})
	}
}

// listLine is a line of the native log that lists functions of the build,
// as the call graph's lines do: each name in it is printed as printed
// gives it, with the internal name beside the spelling for a function that
// shares its spelling, so that the line does not list two functions under
// one text. text names the functions by the names they are compiled under.
// A diagnostic spells every such name where it is made
// (ast.SourceSpelling), so the names are put into the line after.
func listLine(text string, printed func(string) string) *diagnostic.Diagnostic {
	line := diagnostic.NewInformation(lsp.Range{}, "native", text)
	spelled, named := ast.SourceSpelling(text), printedText(text, printed)
	if named != spelled {
		line.MapText(func(was string) string {
			if was == spelled {
				return named
			}
			return was
		})
	}
	return line
}

// printedText is text with each name in it as printed gives it: every
// internal name spelled as the program wrote it, as a diagnostic spells
// it, and beside the spelling where printed says so.
func printedText(text string, printed func(string) string) string {
	var out strings.Builder
	for at := 0; at < len(text); {
		end := at
		for end < len(text) && nameByte(text[end]) {
			end++
		}
		if end == at {
			out.WriteByte(text[at])
			at++
			continue
		}
		out.WriteString(printed(text[at:end]))
		at = end
	}
	return out.String()
}

// nameAfter writes with in place of name wherever text has name after
// before, as a whole name and not as the start of a longer one (nameByte).
func nameAfter(text, before, name, with string) string {
	var out strings.Builder
	for {
		at := strings.Index(text, before+name)
		if at < 0 {
			break
		}
		end := at + len(before) + len(name)
		out.WriteString(text[:at+len(before)])
		if end < len(text) && nameByte(text[end]) {
			out.WriteString(name)
		} else {
			out.WriteString(with)
		}
		text = text[end:]
	}
	out.WriteString(text)
	return out.String()
}
