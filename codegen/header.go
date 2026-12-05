package codegen

import (
	"crypto/sha256"
	"fmt"
	"sort"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/typechecker"
)

// GenerateHeader emits the C header of a program's exported surface
// (docs/spec/92-ffi.md section 2.6, "Exported functions"): the primitive
// typedefs the generated C uses, every declared type in dependency order with
// its cc-ratified layout assertions (records, tagged unions, array wrappers,
// views and spans), and a prototype for each `pub` function. A C consumer
// includes the header and links against the generated C; it never has to
// mirror a struct by hand.
//
// Types are emitted by the same emitters as the C file, so the header and
// the definitions the code was compiled against cannot disagree. Private
// functions, helpers, globals, and bodies are not part of the surface.
func (cg *CodeGenerator) GenerateHeader(program *ast.Program, tc *typechecker.TypeChecker) (string, error) {
	cg.typeChecker = tc
	cg.prepareNames(program, tc)
	cg.headerItems = true
	cg.writtenNames = nil

	cg.emitHeader(program)
	cg.emitBoolADT()
	cg.emitComparisonADT()
	// The headers of this header are included, and nothing of the program
	// is written yet: the place of the lines that hold the names of its
	// fields and payload members to the macros of whoever includes it
	// (codegen/name_stops.go).
	cg.namesOffset = cg.output.Len()

	for _, stmt := range program.Statements {
		if adt, ok := stmt.(*ast.ADTType); ok {
			cg.adtTypes[adt.Name.Value] = adt
		}
	}
	cg.emitTypesInDependencyOrder(program, tc)
	cg.preEmitContainerTypes(program)
	definitions := cg.output.String()
	cg.output.Reset()

	// The root package's pub functions are exported implicitly under
	// `oak_<name>`, in declaration order. A dependency's pub functions carry
	// the elaborator's internal names and are not part of the C surface;
	// they reach the header only through an explicit `export("symbol")`
	// marker (docs/spec/92-ffi.md section 2.9), listed after the implicit
	// exports sorted by symbol, each with its package in a comment. The
	// prelude's pub functions are spliced into the root's statements and
	// are not the root's either (rootExport).
	// A prototype is read under the macros of the file that includes the
	// header, which are not the emitter's to know. Its parameters stand
	// under the emitter's form, oak_id_<name>, whatever they are named:
	// nothing refers to them, and no macro of a C library is spelled so.
	// Its symbol stands in parentheses, the form C gives for naming a
	// function and not a function-like macro of its name (C99 7.1.4), so
	// a consumer whose headers define `putchar_unlocked(c)` declares the
	// export `putchar_unlocked` all the same.
	cg.headerPrototypes = true
	defer func() { cg.headerPrototypes = false }()
	cg.write("/* exported functions */\n")
	var explicit []*ast.FunctionStatement
	for _, stmt := range program.Statements {
		fn, ok := stmt.(*ast.FunctionStatement)
		if !ok || fn.Name == nil || !fn.Exported || fn.Receiver != nil || fn.ExternSymbol != "" || len(fn.TypeParams) != 0 {
			continue
		}
		if fn.ExportSymbol != "" {
			explicit = append(explicit, fn)
			continue
		}
		if !rootExport(fn) {
			continue
		}
		cg.write(fmt.Sprintf("%s (%s)( %s );\n", cg.resultCType(fn.ReturnType), cg.cFunctionName(fn.Name.Value), cg.cParameterList(fn)))
	}
	sort.SliceStable(explicit, func(i, j int) bool { return explicit[i].ExportSymbol < explicit[j].ExportSymbol })
	if len(explicit) > 0 {
		cg.write("/* explicit C ABI exports (export(\"symbol\") markers) */\n")
		cg.write(headerSymbolPrelude)
	}
	for _, fn := range explicit {
		path, name, mangled := modules.Demangle(fn.Name.Value)
		if !mangled {
			path, name = "the root package", ast.SourceSpelling(fn.Name.Value)
		}
		cg.write(fmt.Sprintf("/* %s: %s */\n", path, name))
		label := ""
		if typechecker.ValidCSymbol(fn.ExportSymbol) {
			label = fmt.Sprintf(" OAK_HEADER_SYMBOL(%q)", fn.ExportSymbol)
		}
		cg.write(fmt.Sprintf("%s (%s)( %s )%s;\n", cg.resultCType(fn.ReturnType), fn.ExportSymbol, cg.cParameterList(fn), label))
	}
	declarations := cg.output.String()
	cg.output.Reset()
	if stops := cg.headerNameStops(); stops != "" {
		definitions = definitions[:cg.namesOffset] + stops + definitions[cg.namesOffset:]
	}

	guard := headerGuard(cg.packageName, definitions+declarations)
	cg.write(fmt.Sprintf("/* Generated C header from Oak: package %s. Include it from C; link the generated C. */\n", cg.packageName))
	cg.write(fmt.Sprintf("#ifndef %s\n#define %s\n\n", guard, guard))
	cg.writeRaw(definitions)
	cg.writeRaw(declarations)
	cg.write(fmt.Sprintf("\n#endif /* %s */\n", guard))
	output := cg.output.String()
	if strings.Contains(output, "OAK_UNSUPPORTED") {
		return output, fmt.Errorf("codegen: the exported surface names a type without a C representation")
	}
	return output, nil
}

// headerSymbolPrelude precedes the prototypes of the explicit exports. An
// export's symbol is a C name the program chose, and the file that
// includes the header may define that name as an object-like macro: the
// <stdlib.h> of macOS has `#define sv_onstack sv_flags`. The macro then
// renames the function in the prototype and in every call the consumer
// writes, alike. The label binds the declaration, under whatever name the
// consumer's macros leave it, to the symbol the object defines, which is
// the one the program asked for (emitExportWrappers). A compiler without
// assembler labels declares the function under the name as it reads it.
const headerSymbolPrelude = `#ifndef OAK_HEADER_SYMBOL
#ifdef __USER_LABEL_PREFIX__
#define OAK_HEADER_LABEL__(x) #x
#define OAK_HEADER_LABEL_(x) OAK_HEADER_LABEL__(x)
#define OAK_HEADER_SYMBOL(symbol) __asm__(OAK_HEADER_LABEL_(__USER_LABEL_PREFIX__) symbol)
#else
#define OAK_HEADER_SYMBOL(symbol)
#endif
#endif
`

// headerGuard is the include guard of a header: OAK_<PACKAGE>_<digest>_H,
// with every character of the package name outside the identifier alphabet
// spelled as an underscore and the digest taken over everything the header
// declares, its types and its exported functions. The package name alone
// is `main` for most libraries, so two headers shared one guard and the
// second was skipped; two headers now share a guard only when they declare
// one surface in the same words.
func headerGuard(packageName, declarations string) string {
	var guard strings.Builder
	guard.WriteString("OAK_")
	for _, r := range strings.ToUpper(packageName) {
		if (r >= 'A' && r <= 'Z') || (r >= '0' && r <= '9') {
			guard.WriteRune(r)
		} else {
			guard.WriteByte('_')
		}
	}
	sum := sha256.Sum256([]byte(declarations))
	fmt.Fprintf(&guard, "_%X_H", sum[:4])
	return guard.String()
}

// headerItem opens one definition of a header (a typedef, a record, a sum
// type with its constructors, a container with its helpers) and returns
// the function that closes it. In a header each definition is wrapped in
// an include guard named after its own text, so a second header that
// defines the same thing in the same words, the prelude's types and the
// containers two libraries have in common, is included beside the first;
// two definitions that differ are both compiled, and the C compiler
// reports the name they share. Outside a header nothing is wrapped.
func (cg *CodeGenerator) headerItem() func() {
	if !cg.headerItems {
		return func() {}
	}
	// The text before the item is set aside as a string: a strings.Builder
	// may not be copied once written.
	before := cg.output.String()
	cg.output.Reset()
	return func() {
		text := strings.TrimRight(cg.output.String(), "\n")
		cg.output.Reset()
		cg.output.WriteString(before)
		if strings.TrimSpace(text) == "" {
			return
		}
		// The guard names the definition and not its commentary: a type of
		// the prelude carries its source position in a comment, and two
		// builds may place the prelude on different lines.
		var definition strings.Builder
		for _, line := range strings.Split(text, "\n") {
			if !strings.HasPrefix(strings.TrimSpace(line), "//") {
				definition.WriteString(line)
				definition.WriteByte('\n')
			}
		}
		sum := sha256.Sum256([]byte(definition.String()))
		guard := fmt.Sprintf("OAK_H_%X", sum[:8])
		cg.output.WriteString("#ifndef " + guard + "\n#define " + guard + "\n" + text + "\n#endif\n\n")
	}
}
