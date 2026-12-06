package compiler

import (
	"fmt"
	"reflect"
	"strconv"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/lsp"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/stdlib"
	"github.com/SCKelemen/oak/token"
)

// CodeLiteralsShape reports a literals declaration that does not describe a
// scannable set (docs/spec/113-literals.md section 1): no literal, a
// literal shorter than the three bytes the prefilter classifies, a
// duplicate, or a projected name the program already declares.
const CodeLiteralsShape = "OAK-M0304"

// literalsKernelPrefix prefixes the standard library kernel's functions when
// the projection clones them into a program, so a program with a literals
// declaration is self-contained and the names cannot meet a user's.
const literalsKernelPrefix = "literals_teddy_"

// literalsKernelTypePrefix prefixes the kernel's types the same way:
// `Carry` is `LiteralsCarry` in the program, the state of a stream.
const literalsKernelTypePrefix = "Literals"

// lowerLiterals replaces every literals declaration with its projection
// (docs/spec/113-literals.md section 2): the literal bytes, their starts,
// and the six nibble tables of the Teddy prefilter computed here from the
// declaration, plus `name_count`, `name_find`, and `name_which` over the
// standard library's kernel (stdlib/literals.oak), whose functions are
// cloned once into the program under literalsKernelPrefix. Oak.Teddy
// proves the tables sound for the kernel's verification.
func lowerLiterals(tree *SyntaxTree) error {
	program := tree.Root
	var diags []*diagnostic.Diagnostic
	report := func(code string, node ast.Node, format string, args ...interface{}) {
		diags = append(diags, diagnostic.NewDiagnosticFromNodeWithCode(node, "compiler", code, modules.DemangleText(fmt.Sprintf(format, args...))))
	}
	declared := map[string]bool{}
	// declaredBy is the program's first declaration of each name, for the
	// note of a diagnostic about a name the kernel declares too.
	declaredBy := map[string]ast.Statement{}
	found := false
	for _, stmt := range program.Statements {
		if name := declarationName(stmt); name != "" {
			declared[name] = true
			if _, again := declaredBy[name]; !again {
				declaredBy[name] = stmt
			}
		}
		if _, isLiterals := stmt.(*ast.LiteralsDeclaration); isLiterals {
			found = true
		}
	}
	if !found {
		return nil
	}
	var out []ast.Statement
	var kernelContext string
	var kernelOwner *ast.Identifier
	// first is the first literals declaration of the program: the place of
	// a diagnostic about the kernel, which every one of them brings in.
	var first *ast.Identifier
	for _, stmt := range program.Statements {
		decl, isLiterals := stmt.(*ast.LiteralsDeclaration)
		if !isLiterals {
			out = append(out, stmt)
			continue
		}
		if first == nil {
			first = decl.Name
		}
		if kernelContext == "" && decl.Name != nil {
			kernelContext = decl.Name.Token.SemanticContext
			kernelOwner = decl.Name
		}
		// What the declaration projects are members of its package
		// (projections.go): a name the package already declares is what
		// it may not project, and in a package that is not the root the
		// projection takes the package's names.
		path := projectionPackage(tree, decl.Name)
		taken := declared
		if path != "" {
			taken = map[string]bool{}
			for name := range declared {
				if owner, member, internal := modules.Demangle(name); internal && owner == path {
					taken[member] = true
				}
			}
		}
		projected, ok := projectLiterals(decl, taken, report)
		if ok {
			if path != "" {
				inPackage(path, tree.Modules.Exports[path], projected, nil, nil)
			}
			out = append(out, projected...)
		}
	}
	if len(diags) == 0 {
		kernel, err := literalsKernel(kernelContext, kernelOwner)
		if err != nil {
			return err
		}
		// The kernel is text the compiler generates, with no place of its
		// own in the program, so a diagnostic about it stands at the
		// declaration that asked for it (docs/spec/15-diagnostics.md
		// section 10): the first literals declaration, which brings the
		// kernel in for every one of the program. It was reported at the
		// program, which has no place, and so named no file, line or
		// column.
		var owner ast.Node = program
		if first != nil {
			owner = first
		}
		for _, stmt := range kernel {
			if name := declarationName(stmt); declared[name] {
				report(CodeLiteralsShape, owner, "the literals kernel declares %s, which the program already declares", name)
				if at := declarationPlace(declaredBy[name]); at != "" {
					diags[len(diags)-1].AddNote(fmt.Sprintf("the program declares %s at %s", name, at))
				}
			}
		}
		out = append(out, kernel...)
	}
	if len(diags) != 0 {
		return &DiagnosticError{Phase: "literals", Diagnostics: diags}
	}
	program.Statements = out
	return nil
}

// declarationPlace spells where a declaration of the program stands, as a
// diagnostic's note names a second place: the file when the declaration has
// one, the line and the column. It is empty for a declaration without a
// place.
func declarationPlace(stmt ast.Statement) string {
	if stmt == nil {
		return ""
	}
	at := diagnostic.NodeToRange(stmt)
	if at == (lsp.Range{}) {
		return ""
	}
	place := fmt.Sprintf("%d:%d", at.Start.Line+1, at.Start.Character+1)
	if _, file := diagnostic.NodeOrigin(stmt); file != "" {
		place = file + ":" + place
	}
	return place
}

// literalsTables computes the nibble tables (stdlib/literals.oak `build`)
// for the literal set: per group of sixteen literals, low and high nibble
// of bytes 0, 1, 2 of each, bucket j % 8; 96 bytes per group. Every
// literal has at least three bytes.
func literalsTables(lits []string) []byte {
	groups := (len(lits) + 15) / 16
	tables := make([]byte, 96*groups)
	for j, lit := range lits {
		bit := byte(1) << uint(j%8)
		base := 96 * (j / 16)
		for k := 0; k < 3; k++ {
			c := lit[k]
			tables[base+32*k+int(c&15)] |= bit
			tables[base+32*k+16+int(c>>4)] |= bit
		}
	}
	return tables
}

// projectLiterals checks one declaration and generates its projection as
// Oak source, parsed and stamped with the declaration's context.
func projectLiterals(decl *ast.LiteralsDeclaration, declared map[string]bool, report func(code string, node ast.Node, format string, args ...interface{})) ([]ast.Statement, bool) {
	if decl.Name == nil {
		return nil, false
	}
	name := decl.Name.Value
	if len(decl.Literals) == 0 {
		report(CodeLiteralsShape, decl.Name, "literals %s declares no literal", name)
		return nil, false
	}
	if len(decl.Literals) > 256 {
		report(CodeLiteralsShape, decl.Name, "literals %s declares %d literals; the scanner takes at most 256 (sixteen groups of sixteen)", name, len(decl.Literals))
		return nil, false
	}
	ok := true
	seen := map[string]bool{}
	var lits []string
	for _, lit := range decl.Literals {
		if len(lit.Value) < 3 {
			report(CodeLiteralsShape, lit, "literals %s: %q is shorter than three bytes, the prefix the scanner classifies", name, lit.Value)
			ok = false
		}
		if len(lit.Value) > 64 {
			report(CodeLiteralsShape, lit, "literals %s: a literal of %d bytes is longer than the sixty-four a stream carries", name, len(lit.Value))
			ok = false
		}
		if seen[lit.Value] {
			report(CodeLiteralsShape, lit, "literals %s: %q is declared twice", name, lit.Value)
			ok = false
		}
		seen[lit.Value] = true
		lits = append(lits, lit.Value)
	}
	if !ok {
		return nil, false
	}
	prefix := snakeCase(name)
	for _, generated := range []string{prefix + "_literal_bytes", prefix + "_literal_starts", prefix + "_literal_tables", prefix + "_count", prefix + "_find", prefix + "_which", prefix + "_match", name + "Match", prefix + "_carry", prefix + "_feed"} {
		if declared[generated] {
			report(CodeLiteralsShape, decl.Name, "literals %s projects %s, which the program already declares", name, generated)
			ok = false
		}
	}
	if !ok {
		return nil, false
	}
	var patterns []byte
	starts := []int{0}
	var pairs [256]byte
	longest := 0
	for _, lit := range lits {
		patterns = append(patterns, lit...)
		starts = append(starts, len(patterns))
		longest = max(longest, len(lit))
		for i := 1; i < len(lit); i++ {
			pairs[lit[i]] |= 1 << (lit[i-1] & 7)
		}
	}
	// This table is private to the projection. Leave user declarations
	// with the same spelling available to the program.
	pairsName := prefix + "_literal_pairs"
	for declared[pairsName] {
		pairsName += "_"
	}
	tables := literalsTables(lits)
	var src strings.Builder
	pub := ""
	if decl.Exported {
		pub = "pub "
	}
	write := func(format string, args ...interface{}) { src.WriteString(fmt.Sprintf(format, args...)) }
	writeBytes := func(name string, data []byte) {
		write("%s: [%d]u8 = [", name, len(data))
		for i, b := range data {
			if i > 0 {
				src.WriteString(", ")
			}
			src.WriteString(strconv.Itoa(int(b)))
		}
		write("]\n")
	}
	writeBytes(prefix+"_literal_bytes", patterns)
	write("%s_literal_starts: [%d]u32 = [", prefix, len(starts))
	for i, s := range starts {
		if i > 0 {
			src.WriteString(", ")
		}
		src.WriteString(strconv.Itoa(s))
	}
	write("]\n")
	writeBytes(prefix+"_literal_tables", tables)
	writeBytes(pairsName, pairs[:])
	set := fmt.Sprintf("view(&%s_literal_bytes), view(&%s_literal_starts), u32(%d)", prefix, prefix, len(lits))
	write("%s%s_count: (bytes: []u8): u32 = %scount(bytes, %s, view(&%s_literal_tables))\n", pub, prefix, literalsKernelPrefix, set, prefix)
	write("%s%s_find: (bytes: []u8, start: u32): u32 = %sfind_from(bytes, start, %s, view(&%s_literal_tables))\n", pub, prefix, literalsKernelPrefix, set, prefix)
	write("%s%s_which: (bytes: []u8, pos: u32): u32 = %swhich_at(bytes, pos, %s)\n", pub, prefix, literalsKernelPrefix, set)
	// name_match: the first occurrence at or after start as one record —
	// its position (len(bytes) when none) and the literal's index (the
	// number of literals when none).
	write("%s%sMatch: type = struct {\n  at: u32\n  which: u32\n}\n", pub, name)
	write("%s%s_match: (bytes: []u8, start: u32): %sMatch {\n  at: u32 = %s_find(bytes, start)\n  %sMatch { at: at, which: at < len(bytes) ? %s_which(bytes, at) | u32(%d) }\n}\n", pub, prefix, name, prefix, name, prefix, len(lits))
	// Streaming: name_carry() is the empty state, name_feed counts the
	// occurrences ending in one more chunk (stdlib/literals.oak feed).
	write("%s%s_carry: (): %sCarry = %scarry()\n", pub, prefix, literalsKernelTypePrefix, literalsKernelPrefix)
	possible := fmt.Sprintf("%sboundary_possible(c, bytes, view(&%s))", literalsKernelPrefix, pairsName)
	write("%s%s_feed: (c: [*]%sCarry, bytes: []u8): u32 = %sfeed_prepared(c, bytes, %s, view(&%s_literal_tables), u32(%d), %s)\n", pub, prefix, literalsKernelTypePrefix, literalsKernelPrefix, set, prefix, longest-1, possible)
	statements, err := parseGeneratedOak(src.String(), helperContext(decl.Name.Token.SemanticContext, name+"Literals"), generatedFor(decl.Name, "literals %s", name))
	if err != nil {
		report(CodeLiteralsShape, decl.Name, "literals %s: %v", name, err)
		return nil, false
	}
	// The lines above are the compiler's own text: the builtins they call
	// (`view`, `len`, `u32`) are the builtins, whatever the program
	// declares under those names. So are those of the kernel they call
	// (literalsKernel).
	markWrittenBuiltins(statements...)
	ownBindersOfText(statements)
	return statements, true
}

// literalsKernel parses the standard library's literals package and returns
// its functions renamed under literalsKernelPrefix, unexported, stamped with
// the given context. The kernel is the text of stdlib/literals.oak, spliced
// into the package of the first literal set (owner): a diagnostic inside
// it names that file and the line of that file
// (docs/spec/15-diagnostics.md section 10).
func literalsKernel(context string, owner *ast.Identifier) ([]ast.Statement, error) {
	source, ok := stdlib.Packages["literals"]
	if !ok {
		return nil, fmt.Errorf("compiler: standard library package literals is missing")
	}
	statements, err := parseGeneratedOak(source, helperContext(context, "LiteralsKernel"), generatedFromFile(owner, libraryFilePrefix+"literals.oak"))
	if err != nil {
		return nil, fmt.Errorf("compiler: literals kernel: %w", err)
	}
	// The kernel is the library's text, and it is the compiler that puts
	// it into the program: a program with a literal set imports nothing
	// for it. So the builtins it calls are the builtins, like those of
	// the lines above it (markWrittenBuiltins): beside
	// `u32: type = u8 where value > 5` a program that declared a literal
	// set and nothing else was refused at a line of stdlib/literals.oak.
	// A package the program imports is another matter, and its text is
	// not marked anywhere.
	markWrittenBuiltins(statements...)
	ownBindersOfText(statements)
	var functions []ast.Statement
	renames := map[string]string{}
	for _, stmt := range statements {
		switch d := stmt.(type) {
		case *ast.FunctionStatement:
			if d.Name == nil {
				continue
			}
			d.Exported = false
			renames[d.Name.Value] = literalsKernelPrefix + d.Name.Value
			functions = append(functions, d)
		case *ast.ADTType:
			if d.Name == nil {
				continue
			}
			d.Exported = false
			renames[d.Name.Value] = literalsKernelTypePrefix + d.Name.Value
			functions = append(functions, d)
		}
	}
	for _, stmt := range functions {
		for from, to := range renames {
			renameIdentifier(stmt, from, to)
		}
	}
	return functions, nil
}

// parseGeneratedOak parses compiler-generated Oak source and stamps every
// token with the context, so scoping attributes it to the declaration it
// was generated for, and with the record of what it is, so a diagnostic
// about it is placed at that declaration and not at a line of the generated
// text (compiler/generated.go).
func parseGeneratedOak(src, context string, generated *token.Generated) ([]ast.Statement, error) {
	p := parser.New(layout.New(scanner.New(src)))
	program := p.ParseProgram()
	if errs := p.Errors(); len(errs) != 0 {
		return nil, fmt.Errorf("generated source does not parse: %v", errs[0])
	}
	stampSemanticContext(reflect.ValueOf(program), context)
	stampGenerated(reflect.ValueOf(program), generated)
	return program.Statements, nil
}
