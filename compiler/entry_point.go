package compiler

// The entry point of an executable (docs/spec/90-backend.md §3a).
//
// By default a build that links an executable starts at the root package's
// main, and one of two pieces of code calls it. The C entry wrapper, which
// the C backend emits for a parameterless main (codegen.emitEntryPoint), is
// `int main(...) { return (int)oak_main(); }`. An executable the Oak
// assembler links has no wrapper: its start stub, or dyld on darwin/arm64,
// calls main and hands the integer result register to the exit call
// (asm.WriteExecutable). Neither passes main an argument, and neither can
// make an exit status of a record.
//
// A program the entry code cannot serve used to reach the backend. The C
// lane ended in the linker ("Undefined symbols ... _main") or in the C
// compiler, a WASI build linked a module that traps when it starts, and the
// Oak linker ran main with whatever the argument and result registers held.
// checkEntryPoint reports each case at the source instead, after type
// checking and before any backend runs.

import (
	"errors"
	"fmt"
	"path/filepath"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/lsp"
	"github.com/SCKelemen/oak/typechecker"
)

const (
	// CodeEntryPointMissing reports a build that links an executable from a
	// root package without a function named main: an empty file, a library,
	// or a main that is a variable, a type or a method.
	CodeEntryPointMissing = "OAK-C0201"
	// CodeEntryPointSignature reports a main the entry code cannot call:
	// one that takes parameters or type parameters, or that binds a C
	// symbol instead of having an Oak body.
	CodeEntryPointSignature = "OAK-C0202"
	// CodeEntryPointResult reports a main whose result the entry code
	// cannot return as the program's exit status.
	CodeEntryPointResult = "OAK-C0203"
)

// entryCode is the code a build compiles around the root package's main.
type entryCode int

const (
	// entryNone: the build compiles no entry code. A check, emitted C text,
	// a Wasm core module and an object of the Oak assembler's code alone
	// treat main as any other function.
	entryNone entryCode = iota
	// entryWrapperCompiled: the C entry wrapper is compiled, but something else
	// starts the program: the startup code a user links an object with, or
	// the harness of a test binary. main is optional.
	entryWrapperCompiled
	// entryWrapperLinked: the C entry wrapper starts an executable that the
	// target's C toolchain links.
	entryWrapperLinked
	// entryOakStart: the start code of an executable the Oak assembler links
	// calls main.
	entryOakStart
)

// WithEntryWrapper returns a compilation whose C is compiled, but not into
// the program's own executable: an object file, or a test binary that links
// the harness's C main. main is optional in such a build. When it is
// declared without parameters the C backend emits the entry wrapper all the
// same, so its result must be one the wrapper returns
// (docs/spec/90-backend.md §3a).
func (comp Compilation) WithEntryWrapper() Compilation {
	if comp.entry == entryNone {
		comp.entry = entryWrapperCompiled
	}
	return comp
}

// entryPoint is the entry code this compilation's output carries. An
// executable build is one marked WithEntryReachable, which every driver
// that links an executable sets, or the EmitExecutable stage. For a
// freestanding target the C toolchain writes a relocatable object the user
// links with their own startup code (docs/spec/90-backend.md §2a), so the
// same marker means a compiled wrapper there and not an executable.
func (comp Compilation) entryPoint() entryCode {
	switch {
	case comp.entry == entryOakStart:
		return entryOakStart
	case comp.options.EntryReachable && !comp.options.Target.Freestanding():
		return entryWrapperLinked
	case comp.options.EntryReachable || comp.entry == entryWrapperCompiled:
		return entryWrapperCompiled
	}
	return entryNone
}

// checkEntryPoint checks the function the build actually starts. A driver
// selected explicitly or appended by a syntax rewrite always has the
// portable (): i32 contract. With the default main, the contract depends
// on the entry code. source is the root package before stdlib loading.
func (comp Compilation) checkEntryPoint(tree *SyntaxTree, source *ast.Program, tc *typechecker.TypeChecker) error {
	if tree == nil || tree.Root == nil {
		return nil
	}
	if name := tree.EntryFunction; name != "" {
		entry := entryFunction(tree.Root, name)
		if entry != nil && entry.ExternSymbol == "" && len(entry.TypeParams) == 0 && len(entry.Parameters) == 0 {
			if result := entryResult(entry, tc); result != nil && (&typechecker.PrimitiveType{Name: "i32"}).Equals(result) {
				return nil
			}
		}
		return fmt.Errorf("entry: %q must name a top-level function of type (): i32", name)
	}
	code := comp.entryPoint()
	if code == entryNone {
		return nil
	}
	check := entryCheck{comp: comp, tree: tree, code: code}
	switch entry := entryFunction(tree.Root, "main"); {
	case entry != nil:
		check.signature(entry, tc)
	case code != entryWrapperCompiled:
		check.missing(source)
	}
	return comp.gate("entry", check.diagnostics, tree.Modules)
}

// entryPointFirst gives the entry-point check the first word on the one
// declaration that it and a restriction of the compiled lanes both refuse:
// a variable of type `()` that takes the name main, which is how
// `main: () { ... }` begins. The check says what the author meant
// (OAK-C0201, "main is a variable here", with the spelling of the
// function); the restriction on a binding of `()` (OAK-C0302,
// docs/spec/90-backend.md §5b) says only that the variable has no storage.
// The type check runs first and its rejection would hide the entry point's,
// so the rejection passes through here.
//
// A rejection by the values phase that consists of that one refusal becomes
// the entry point's. One that holds other restrictions as well keeps them
// and loses that refusal: the entry-point check reports the declaration
// when they are gone. Every other rejection is returned as it is, and so is
// this one where no entry-point check reports the variable: a compilation
// that links no executable of its own (`oak vet`, emitted C, an object), a
// named entry function, the declaration of another package. The binding is
// therefore refused by one check or the other in every compilation held to
// the code generator. A diagnostic sink has seen the refusal by then, as it
// sees what every gate sees.
func (comp Compilation) entryPointFirst(rejection error, tree *SyntaxTree, source *ast.Program) error {
	var values *DiagnosticError
	if !errors.As(rejection, &values) || values.Phase != valueTypesPhase {
		return rejection
	}
	variable := comp.entryVariable(tree)
	if variable == nil {
		return rejection
	}
	// The checker reports the binding at its name, as this does.
	at := diagnostic.NewDiagnosticFromNodeWithCode(variable.Name, "compiler", CodeEntryPointMissing, "")
	var others []*diagnostic.Diagnostic
	for _, d := range values.Diagnostics {
		if d != nil && d.Code == typechecker.CodeUnitBinding && d.Range == at.Range && d.File == at.File && d.Package == at.Package {
			continue
		}
		others = append(others, d)
	}
	switch {
	case len(others) == len(values.Diagnostics):
		return rejection
	case len(others) != 0:
		return &DiagnosticError{Phase: values.Phase, Diagnostics: others}
	}
	check := entryCheck{comp: comp, tree: tree, code: comp.entryPoint()}
	check.missing(source)
	if err := comp.gate("entry", check.diagnostics, tree.Modules); err != nil {
		return err
	}
	return rejection
}

// entryVariable finds the root package's top-level variable named main
// when the entry-point check of this compilation reports it: the build
// links an executable that starts at main, and no function has the name.
// The root package is the one whose declarations keep their source names
// (entryFunction).
func (comp Compilation) entryVariable(tree *SyntaxTree) *ast.VariableDeclaration {
	if tree == nil || tree.Root == nil || tree.EntryFunction != "" {
		return nil
	}
	if code := comp.entryPoint(); code == entryNone || code == entryWrapperCompiled {
		return nil
	}
	if entryFunction(tree.Root, "main") != nil {
		return nil
	}
	var variable *ast.VariableDeclaration
	for _, statement := range tree.Root.Statements {
		if decl, ok := statement.(*ast.VariableDeclaration); ok && decl.Name != nil && decl.Name.Value == "main" {
			variable = decl
		}
	}
	return variable
}

// entryFunction finds a top-level function without a receiver, as the
// C backend looks it up. A dependency cannot
// supply it, because the declarations of every package but the root carry
// package-qualified internal names (docs/spec/83-modules.md section 7).
func entryFunction(root *ast.Program, name string) *ast.FunctionStatement {
	var entry *ast.FunctionStatement
	for _, statement := range root.Statements {
		if fn, ok := statement.(*ast.FunctionStatement); ok && fn.Name != nil && fn.Name.Value == name && fn.Receiver == nil {
			entry = fn
		}
	}
	return entry
}

type entryCheck struct {
	comp        Compilation
	tree        *SyntaxTree
	code        entryCode
	diagnostics []*diagnostic.Diagnostic
}

// report records one diagnostic at node. A single-source compilation stamps
// no file on its tokens, so the file is the compilation's source.
func (c *entryCheck) report(code string, node ast.Node, title string) *diagnostic.Diagnostic {
	d := diagnostic.NewDiagnosticFromNodeWithCode(node, "compiler", code, title)
	if d.File == "" {
		d.File = c.file()
	}
	c.diagnostics = append(c.diagnostics, d)
	return d
}

// file is the file a diagnostic about the whole root package names: the
// source of a single-file build, the first file of a package directory.
func (c *entryCheck) file() string {
	if c.tree.File != nil && c.tree.File.Path != "" {
		return c.tree.File.Path
	}
	return c.tree.Source.Path
}

// oneFile reports a build of one source text: a bare source, or the root
// package of one file given alone (Compilation.WithFile).
func (c *entryCheck) oneFile() bool {
	return c.tree.Modules == nil || c.tree.Modules.RootFile != ""
}

// built names what was to become an executable: the file of a one-file
// build, else the root package by its import path. A directory outside
// every module has no import path (the loader calls it main whatever its
// clause says), and the diagnostic's position names its first file.
func (c *entryCheck) built() string {
	switch {
	case c.tree.Modules == nil || c.comp.sessionFiles != nil:
		return filepath.Base(c.file())
	case c.tree.Modules.RootModule == "":
		return "this package"
	}
	return "package " + c.tree.Modules.RootPackage
}

// missing reports a root package without a function named main, at the
// declaration that took the name when there is one and at the file
// otherwise.
func (c *entryCheck) missing(source *ast.Program) {
	const rule = "an executable starts at a function named main, and "
	var named ast.Node
	kind := ""
	unitVariable := false
	var misspelled, generic *ast.Identifier
	declarations := 0
	if source != nil {
		for _, statement := range source.Statements {
			var name *ast.Identifier
			what := "another declaration"
			switch s := statement.(type) {
			case *ast.ImportStatement, *ast.PackageStatement:
				continue
			case *ast.FunctionStatement:
				switch {
				case s.Name == nil:
				case s.Receiver != nil:
					name, what = s.Name, "a method"
				case s.Name.Value == "main" && len(s.TypeParams) != 0:
					generic = s.Name
				case s.Name.Value != "main" && strings.EqualFold(s.Name.Value, "main"):
					misspelled = s.Name
				}
			case *ast.VariableDeclaration:
				name, what = s.Name, "a variable"
				if name != nil && name.Value == "main" && s.Type != nil && s.Type.String() == "()" {
					unitVariable = true
				}
			case *ast.ADTType:
				name, what = s.Name, "a type"
			case *ast.InterfaceType:
				name, what = s.Name, "an interface"
			case *ast.LiteralsDeclaration:
				name = s.Name
			}
			declarations++
			if name != nil && name.Value == "main" {
				named, kind = name, what
			}
		}
	}
	if generic != nil {
		// The checker keeps no function of a template nothing instantiates.
		c.typeParameters(generic)
		return
	}
	var d *diagnostic.Diagnostic
	switch {
	case named != nil:
		d = c.report(CodeEntryPointMissing, named, rule+"main is "+kind+" here")
	case declarations == 0 && c.oneFile() && strings.TrimSpace(c.tree.Source.Text) == "":
		d = c.reportFile(rule + c.built() + " is empty")
	case declarations == 0:
		d = c.reportFile(rule + c.built() + " declares nothing")
	default:
		d = c.reportFile(rule + c.built() + " declares none")
	}
	switch {
	case unitVariable:
		d.AddHelp("`main: () { ... }` declares a variable of type `()`; a function names its result after the parameter list: `main: (): () { ... }`")
	case misspelled != nil:
		d.AddHelp(fmt.Sprintf("names are case-sensitive: rename %s (line %d) to main", misspelled.Value, misspelled.Token.Line))
	default:
		d.AddHelp("declare the entry point, for example `main: (): i32 = 0`; its result is the exit status")
	}
	if named == nil {
		d.AddNote("a package without main builds as an object (`oak build -o name.o`) or as C (`oak build --emit-c`), which need no entry point")
	}
}

// reportFile records a diagnostic about the root package as a whole, at its
// file.
func (c *entryCheck) reportFile(title string) *diagnostic.Diagnostic {
	d := diagnostic.NewDiagnosticWithCode(lsp.Range{}, "compiler", CodeEntryPointMissing, title)
	d.File = c.file()
	c.diagnostics = append(c.diagnostics, d)
	return d
}

// typeParameters reports a generic main at its name.
func (c *entryCheck) typeParameters(name *ast.Identifier) {
	c.report(CodeEntryPointSignature, name, "main cannot take type parameters: nothing instantiates the entry point").
		AddHelp("declare main without them, for example `main: (): i32 = 0`")
}

// signature holds a declared main to the entry code. Where the wrapper is
// compiled without being the entry (entryWrapperCompiled) only a main the C
// backend wraps is checked: one without parameters or type parameters.
func (c *entryCheck) signature(entry *ast.FunctionStatement, tc *typechecker.TypeChecker) {
	required := c.code != entryWrapperCompiled
	if len(entry.TypeParams) != 0 {
		if required {
			c.typeParameters(entry.Name)
		}
		return
	}
	if len(entry.Parameters) != 0 {
		if !required {
			return
		}
		var at ast.Node = entry.Name
		if first := entry.Parameters[0]; first != nil && first.Name != nil {
			at = first.Name
		}
		c.report(CodeEntryPointSignature, at, "main cannot take parameters: the code that starts the program passes none").
			AddHelp("declare `main: (): i32`; a hosted program reads its arguments through import(\"processnative\") (docs/spec/90-backend.md section 2a)")
	}
	if entry.ExternSymbol != "" {
		c.report(CodeEntryPointSignature, entry.Name, fmt.Sprintf("main is an extern binding to %q: the entry point is an Oak function with a body", entry.ExternSymbol)).
			AddHelp("declare `main: (): i32` with a body that calls the binding")
		return
	}
	result := entryResult(entry, tc)
	if result == nil || entryServes(c.code, result) {
		return
	}
	var at ast.Node = entry.Name
	if entry.ReturnType != nil && diagnostic.NodeToRange(entry.ReturnType) != (lsp.Range{}) {
		at = entry.ReturnType
	}
	// The result as written when the annotation is a name, else as the
	// checker spells the type.
	spelled := result.String()
	if name, isName := entry.ReturnType.(*ast.Identifier); isName && name.Value != "" {
		spelled = name.Value
	}
	if c.code == entryOakStart {
		c.report(CodeEntryPointResult, at, fmt.Sprintf("main returns %s, which the start code of an executable linked by the Oak assembler cannot return as the exit status", spelled)).
			AddHelp("in such an executable main returns `Bool` or a fixed-width integer of at most 64 bits (`i8` to `i64`, `u8` to `u64`): the start code hands the integer result register to the exit call (docs/spec/90-backend.md section 3a)")
		return
	}
	c.report(CodeEntryPointResult, at, fmt.Sprintf("main returns %s, which the C entry wrapper cannot return as the exit status", spelled)).
		AddHelp("main returns `()` (the exit status is 0), `Bool`, or a fixed-width integer: `i8` to `i64`, `u8` to `u64`, `u128`, or an integer type of the `c` library (docs/spec/90-backend.md section 3a)")
}

// entryResult is the checked result type of the entry, or nil when the checker
// recorded no function type for it, in which case the result is not judged.
func entryResult(entry *ast.FunctionStatement, tc *typechecker.TypeChecker) typechecker.Type {
	if tc == nil || entry.Name == nil {
		return nil
	}
	declared, ok := tc.Env().GetType(entry.Name.Value)
	if !ok {
		return nil
	}
	signature, ok := declared.(*typechecker.FunctionType)
	if !ok {
		return nil
	}
	return signature.ReturnType
}

// entryServes reports whether the entry code returns a result of this type
// as the exit status.
//
// The C wrapper converts the result to C `int` with a cast and returns 0
// for a main without a result. It serves `Bool` and the types whose C
// lowering is an integer type: the fixed-width integers (the checker has
// already folded the aliases `byte` and `rune` into `u8` and `u32`, and a
// refinement is its base type here) and the integer members of `c`. A main
// that returns `never` reaches no conversion. A floating-point result is
// not served: C's conversion is undefined outside `int`'s range, which
// docs/spec/90-backend.md §7a rules out. A pointer is not an exit status,
// and the machine-sized `int`, `uint`, `ptr` and `uptr` are not lowered in
// a C signature today (docs/spec/20-types.md §11).
//
// The Oak linker's start code hands the integer result register to the exit
// call, so it serves `Bool` and the integers of at most 64 bits and has
// nothing to return for `()`.
func entryServes(code entryCode, result typechecker.Type) bool {
	switch t := result.(type) {
	case *typechecker.NeverType, *typechecker.BoolType:
		return true
	case *typechecker.UnitType:
		return code != entryOakStart
	case *typechecker.PrimitiveType:
		switch t.Name {
		case "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64":
			return true
		case "u128":
			return code != entryOakStart
		}
	case *typechecker.CType:
		switch t.Name {
		case "Char", "Int8", "Int16", "Int32", "Int64", "UInt8", "UInt16", "UInt32", "UInt64", "Int", "UInt", "Long", "ULong", "Size", "Bool":
			return code != entryOakStart
		}
	}
	return false
}
