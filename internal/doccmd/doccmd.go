// Package doccmd implements `oak doc` (docs/spec/115-tooling.md): the
// public declarations of a module's packages, of one package, or of an
// embedded standard-library package (`oak doc bytes`, `oak doc --package host`).
package doccmd

import (
	"fmt"
	"io"
	"os"
	"path/filepath"
	"sort"
	"strings"

	"github.com/SCKelemen/clix/v2"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/internal/cliapp"
	"github.com/SCKelemen/oak/internal/pkgargs"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/packageapi"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/stdlib"
	"github.com/SCKelemen/oak/token"
)

// NewCommand returns `oak doc`.
func NewCommand() *clix.Command {
	cmd := clix.NewCommand("doc")
	cmd.Short = "print the public declarations of a module, package, or standard library package"
	cmd.Usage = "oak doc [--package P] [dir|package] [name]"
	cmd.Long = "A standard library package is documented from any directory: oak doc bytes, oak doc bytes equal, oak doc bytes.equal, and oak doc std for the prelude. In a module a qualified name takes a package's import path or its own name: oak doc geometry.make."
	var packageName string
	var args []string
	cmd.Flags.StringVar(clix.StringVarOptions{
		FlagOptions: clix.FlagOptions{Name: "package", Usage: "<path> document one package under this import path (including standard library packages)"},
		Value:       &packageName,
	})
	cmd.Flags.ArgsVar(clix.ArgsVarOptions{Name: "args", Usage: "a module or package directory, a standard library package, or a qualified name such as bytes.equal (default .), and an optional declaration name", Value: &args})
	cmd.Run = func(ctx *clix.Context) error {
		return cliapp.Status(document(ctx.App.Out, ctx.App.Err, packageName, args))
	}
	return cmd
}

func isStdlibPackage(name string) bool {
	if name == "std" {
		return true
	}
	_, ok := stdlib.Packages[name]
	return ok
}

// document prints the public declarations; an argument that names a
// directory selects it, a standard library package name documents the
// embedded library, a qualified name (`bytes.equal`) is a declaration of a
// package, and any remaining name filters the listing. Where one name
// could be several of these, a directory comes before a declaration of the
// module, and that before a standard library package
// (docs/spec/115-tooling.md section 1, the row of `oak doc`).
func document(stdout, stderr io.Writer, packageName string, args []string) int {
	dir := "."
	dirExplicit := false
	var nonDir []string
	for _, arg := range args {
		info, err := os.Stat(arg)
		if err == nil {
			if info.IsDir() {
				dir = arg
				dirExplicit = true
				continue
			}
			fmt.Fprintf(stderr, "oak doc: %s is a file; pass a module/package directory or standard library package name\n", arg)
			return 1
		}
		nonDir = append(nonDir, arg)
	}

	// A qualified name, as the source spells a use of it: `bytes.equal` is
	// `equal` of the package `bytes`. The package is a standard library
	// package or a package of the module the directory is in, by its
	// import path or by its own name when one package has it.
	if packageName == "" && len(nonDir) == 1 {
		if qualifier, member, ok := splitQualified(nonDir[0]); ok {
			if isStdlibPackage(qualifier) {
				packageName, nonDir = qualifier, []string{member}
			} else if path, found := modulePackage(dir, qualifier); found {
				packageName, nonDir = path, []string{member}
			}
		}
	}

	// Explicit `--package <stdlib-pkg>` always documents the embedded stdlib.
	if packageName != "" && isStdlibPackage(packageName) {
		filter := ""
		if len(nonDir) > 0 {
			filter = nonDir[len(nonDir)-1]
		}
		return documentStdlib(stdout, stderr, packageName, filter)
	}

	// Positional `oak doc <stdlib-pkg> [name]` when no directory was passed
	// and either two non-dir args were given or `.` is not inside a module.
	if packageName == "" && !dirExplicit && len(nonDir) > 0 && isStdlibPackage(nonDir[0]) {
		absWD, _ := filepath.Abs(".")
		inModule := pkgargs.EnclosingModule(absWD) != ""
		if len(nonDir) >= 2 || !inModule {
			filter := ""
			if len(nonDir) >= 2 {
				filter = nonDir[1]
			}
			return documentStdlib(stdout, stderr, nonDir[0], filter)
		}
	}

	name := ""
	if len(nonDir) > 0 {
		name = nonDir[len(nonDir)-1]
	}

	packages, err := loadModuleSnapshots(stderr, dir, packageName)
	if err != nil {
		// If the user ran `oak doc <stdlib-pkg>` inside a directory without
		// a matching module (or broken module), fall back to stdlib if named.
		if packageName == "" && !dirExplicit && name != "" && isStdlibPackage(name) {
			return documentStdlib(stdout, stderr, name, "")
		}
		fmt.Fprintf(stderr, "oak doc: %v\n", err)
		return 1
	}

	shown := printSnapshots(stdout, packages, name)
	if shown == 0 {
		// Inside a module that doesn't export `name`, `oak doc bytes` still
		// documents the standard library package `bytes`.
		if packageName == "" && !dirExplicit && name != "" && isStdlibPackage(name) {
			return documentStdlib(stdout, stderr, name, "")
		}
		if name != "" {
			fmt.Fprintf(stderr, "oak doc: no public declaration named %q\n", name)
		} else {
			fmt.Fprintln(stdout, "(no public declarations)")
		}
		return 1
	}
	return 0
}

// splitQualified splits `package.name` at its last dot. An import path
// has dots of its own (`example.com/hello/geometry.make`); a declaration's
// name has none.
func splitQualified(arg string) (qualifier, member string, ok bool) {
	dot := strings.LastIndexByte(arg, '.')
	if dot <= 0 || dot == len(arg)-1 || strings.ContainsAny(arg[dot+1:], `/\`) {
		return "", "", false
	}
	return arg[:dot], arg[dot+1:], true
}

// modulePackage resolves a qualifier to the import path of a package of
// the module that dir is in: the import path itself, or the last element
// of exactly one package's path, which is the name a file that imports
// the package uses it under.
func modulePackage(dir, qualifier string) (string, bool) {
	abs, err := filepath.Abs(dir)
	if err != nil {
		return "", false
	}
	moduleDir := pkgargs.EnclosingModule(abs)
	if moduleDir == "" {
		return "", false
	}
	_, packages, err := compiler.ModulePackages(moduleDir)
	if err != nil {
		return "", false
	}
	if _, ok := packages[qualifier]; ok {
		return qualifier, true
	}
	match, matches := "", 0
	for path := range packages {
		if path[strings.LastIndexByte(path, '/')+1:] == qualifier {
			match, matches = path, matches+1
		}
	}
	return match, matches == 1
}

type documentedPackage struct {
	snapshot packageapi.Snapshot
	docs     map[string][]string
}

// sayGenericLeftOut names, on standard error, the generic packages of the
// module at moduleDir that `oak doc` leaves out of what it documents: all
// of them, or those among only. A generic package is a template and no
// root of a build (docs/spec/83-modules.md section 6.7, OAK-M0305), and
// the snapshot the declarations are printed from says nothing of one
// (docs/spec/82-package-semver.md section 6).
func sayGenericLeftOut(stderr io.Writer, moduleDir string, only map[string]bool) {
	generic, err := compiler.GenericPackages(moduleDir)
	if err != nil {
		return
	}
	for path := range generic {
		if only != nil && !only[path] {
			delete(generic, path)
		}
	}
	pkgargs.SayGenericLeftOut(stderr, "oak doc", generic)
}

// loadModuleSnapshots builds what `oak doc` prints: one package under an
// import path, the packages under a directory of a module, or the packages
// of a module. Only the packages asked for are built, so a package of the
// module that does not check stops the documentation of itself and of
// nothing else: `oak doc geo` used to snapshot the whole module for the
// one package, and failed with the error of another.
func loadModuleSnapshots(stderr io.Writer, dir, packageName string) ([]documentedPackage, error) {
	absDir, err := filepath.Abs(dir)
	if err != nil {
		return nil, err
	}
	moduleDir := pkgargs.EnclosingModule(absDir)

	if packageName != "" {
		targetDir := absDir
		if moduleDir != "" {
			if _, packages, err := compiler.ModulePackages(moduleDir); err == nil {
				if pkgDir, ok := packages[packageName]; ok {
					targetDir = pkgDir
				}
			}
		}
		one, err := compiler.New().WithPackageName(packageName).WithPackageDir(targetDir).APISnapshot("0.0.0").Get()
		if err != nil {
			return nil, err
		}
		docsByPkg := map[string]map[string][]string{}
		collectDirDocs(packageName, targetDir, docsByPkg)
		return []documentedPackage{{snapshot: one, docs: docsByPkg[packageName]}}, nil
	}

	// If dir is a subdirectory inside a module (no oak.mod directly in dir),
	// document the package(s) under dir rather than failing with missing oak.mod.
	if _, statErr := os.Stat(filepath.Join(absDir, modules.ManifestFile)); statErr != nil && moduleDir != "" {
		_, packages, err := compiler.ModulePackages(moduleDir)
		if err != nil {
			return nil, err
		}
		var matched []string
		for path, pkgDir := range packages {
			if pkgDir == absDir || strings.HasPrefix(pkgDir, absDir+string(filepath.Separator)) {
				matched = append(matched, path)
			}
		}
		sort.Strings(matched)
		if len(matched) == 0 {
			return nil, fmt.Errorf("no Oak packages under %s", dir)
		}
		only := map[string]bool{}
		for _, path := range matched {
			only[path] = true
		}
		sayGenericLeftOut(stderr, moduleDir, only)
		module, err := compiler.ModuleAPISnapshotOf(moduleDir, "0.0.0", only)
		if err != nil {
			return nil, err
		}
		docsByPkg := map[string]map[string][]string{}
		for _, path := range matched {
			collectDirDocs(path, packages[path], docsByPkg)
		}
		out := make([]documentedPackage, 0, len(matched))
		for _, path := range matched {
			if snap, ok := module.Packages[path]; ok {
				out = append(out, documentedPackage{snapshot: snap, docs: docsByPkg[path]})
			}
		}
		return out, nil
	}

	sayGenericLeftOut(stderr, dir, nil)
	module, err := compiler.ModuleAPISnapshot(dir, "0.0.0")
	if err != nil {
		return nil, err
	}
	docsByPkg := map[string]map[string][]string{}
	if _, packages, pkgErr := compiler.ModulePackages(dir); pkgErr == nil {
		for pkgPath, pkgDir := range packages {
			collectDirDocs(pkgPath, pkgDir, docsByPkg)
		}
	}
	paths := make([]string, 0, len(module.Packages))
	for path := range module.Packages {
		paths = append(paths, path)
	}
	sort.Strings(paths)
	out := make([]documentedPackage, 0, len(paths))
	for _, path := range paths {
		out = append(out, documentedPackage{snapshot: module.Packages[path], docs: docsByPkg[path]})
	}
	return out, nil
}

func printSnapshots(stdout io.Writer, packages []documentedPackage, name string) int {
	shown := 0
	for _, pkg := range packages {
		snapshot := pkg.snapshot
		lawsByOwner, attachedLaws := collectSnapshotLaws(snapshot.Exports)

		type entry struct {
			key       string
			demangled string
		}
		var entries []entry
		for exported := range snapshot.Exports {
			if attachedLaws[exported] && name != exported {
				continue
			}
			demangled := modules.DemangleText(exported)
			if name == "" || exported == name || demangled == name || strings.HasSuffix(exported, "::"+name) || strings.HasSuffix(demangled, "::"+name) {
				entries = append(entries, entry{key: exported, demangled: demangled})
			}
		}
		if len(entries) == 0 {
			continue
		}
		sort.Slice(entries, func(i, j int) bool {
			if entries[i].demangled != entries[j].demangled {
				return entries[i].demangled < entries[j].demangled
			}
			return entries[i].key < entries[j].key
		})
		fmt.Fprintf(stdout, "package %s\n", snapshot.Package)
		for _, e := range entries {
			for _, comment := range lookupDoc(pkg.docs, e.key, e.demangled) {
				fmt.Fprintf(stdout, "    %s\n", comment)
			}
			export := snapshot.Exports[e.key]
			fmt.Fprintf(stdout, "    %s\n", formatSnapshotExport(e.key, export, lawsByOwner[e.key]))
			shown++
		}
		fmt.Fprintln(stdout)
	}
	return shown
}

func collectSnapshotLaws(exports map[string]packageapi.Export) (map[string][]string, map[string]bool) {
	lawsByOwner := map[string][]string{}
	attached := map[string]bool{}
	for exported, export := range exports {
		if export.Kind != "law" {
			continue
		}
		idx := strings.LastIndex(exported, "::law::")
		if idx <= 0 {
			continue
		}
		owner := exported[:idx]
		if _, hasOwner := exports[owner]; !hasOwner {
			continue
		}
		clause := extractLawClause(export.Type)
		if clause == "" {
			clause = exported[idx+len("::law::"):]
		}
		lawsByOwner[owner] = append(lawsByOwner[owner], modules.DemangleText(clause))
		attached[exported] = true
	}
	for owner := range lawsByOwner {
		sort.Strings(lawsByOwner[owner])
	}
	return lawsByOwner, attached
}

func extractLawClause(exportType string) string {
	rest, ok := strings.CutPrefix(exportType, "law(")
	if !ok {
		return ""
	}
	depth := 1
	for i := 0; i < len(rest); i++ {
		switch rest[i] {
		case '(':
			depth++
		case ')':
			depth--
			if depth == 0 {
				return rest[:i]
			}
		}
	}
	return ""
}

func formatSnapshotExport(exported string, export packageapi.Export, laws []string) string {
	name := modules.DemangleText(exported)
	typ := modules.DemangleText(export.Type)
	switch export.Kind {
	case "function", "method":
		var b strings.Builder
		fmt.Fprintf(&b, "pub %s: %s", name, typ)
		if export.Effects != "" {
			b.WriteByte(' ')
			b.WriteString(formatEffectClause(modules.DemangleText(export.Effects)))
		}
		if export.Forbids != "" {
			b.WriteByte(' ')
			b.WriteString(formatEffectClause(modules.DemangleText(export.Forbids)))
		}
		if len(laws) > 0 {
			b.WriteString(" laws { ")
			b.WriteString(strings.Join(laws, ", "))
			b.WriteString(" }")
		}
		return b.String()
	case "value", "theorem", "protocol", "interface", "law":
		return fmt.Sprintf("pub %s: %s", name, typ)
	case "tag":
		if typ == "opaque" {
			return fmt.Sprintf("pub(opaque) %s: tag", name)
		}
		return fmt.Sprintf("pub %s: %s", name, typ)
	case "opaque type":
		return fmt.Sprintf("pub(opaque) %s: type", name)
	case "alias":
		return formatAliasExport(name, typ)
	default:
		return fmt.Sprintf("pub %s: type = %s", name, typ)
	}
}

func formatEffectClause(raw string) string {
	open := strings.IndexByte(raw, '{')
	close := strings.LastIndexByte(raw, '}')
	if open < 0 || close <= open {
		return raw
	}
	keyword := strings.TrimSpace(raw[:open])
	body := strings.TrimSpace(raw[open+1 : close])
	if body == "" {
		return keyword + " { }"
	}
	parts := strings.Split(body, ",")
	for i := range parts {
		parts[i] = strings.TrimSpace(parts[i])
	}
	return keyword + " { " + strings.Join(parts, ", ") + " }"
}

func formatAliasExport(name, rawType string) string {
	rest, ok := strings.CutPrefix(rawType, "alias")
	if !ok {
		return fmt.Sprintf("pub %s: type = %s", name, rawType)
	}
	params := ""
	if strings.HasPrefix(rest, "[") {
		depth := 0
		end := -1
		for i := 0; i < len(rest); i++ {
			switch rest[i] {
			case '[':
				depth++
			case ']':
				depth--
				if depth == 0 {
					end = i
				}
			}
			if end >= 0 {
				break
			}
		}
		if end > 0 {
			params = rest[:end+1]
			rest = rest[end+1:]
		}
	}
	if strings.HasPrefix(rest, "(") && strings.HasSuffix(rest, ")") {
		body := rest[1 : len(rest)-1]
		return fmt.Sprintf("pub %s%s: type = %s", name, params, body)
	}
	return fmt.Sprintf("pub %s: type = %s", name, rawType)
}

func collectDirDocs(pkgPath, pkgDir string, out map[string]map[string][]string) {
	if pkgDir == "" {
		return
	}
	entries, err := os.ReadDir(pkgDir)
	if err != nil {
		return
	}
	for _, entry := range entries {
		if entry.IsDir() {
			continue
		}
		name := entry.Name()
		if strings.HasPrefix(name, ".") || !strings.HasSuffix(name, ".oak") || strings.HasSuffix(name, "_test.oak") {
			continue
		}
		data, err := os.ReadFile(filepath.Join(pkgDir, name))
		if err != nil {
			continue
		}
		src := string(data)
		p := parser.New(scanner.New(src))
		prog := p.ParseProgram()
		if prog == nil {
			continue
		}
		lines := strings.Split(src, "\n")
		aliases := collectImportAliases(prog.Statements)
		collectStatementDocs(pkgPath, prog.Statements, lines, aliases, out)
	}
}

func collectImportAliases(stmts []ast.Statement) map[string]string {
	aliases := map[string]string{}
	for _, stmt := range stmts {
		imp, ok := stmt.(*ast.ImportStatement)
		if !ok || imp.Path == nil || imp.Path.Value == "" {
			continue
		}
		path := imp.Path.Value
		alias := path[strings.LastIndexByte(path, '/')+1:]
		if imp.Alias != nil && imp.Alias.Value != "" {
			alias = imp.Alias.Value
		}
		aliases[alias] = path
	}
	return aliases
}

func collectStatementDocs(pkgPath string, stmts []ast.Statement, lines []string, aliases map[string]string, out map[string]map[string][]string) {
	record := func(path, name string, comments []string) {
		if len(comments) == 0 || name == "" {
			return
		}
		if out[path] == nil {
			out[path] = map[string][]string{}
		}
		if _, exists := out[path][name]; !exists {
			out[path][name] = comments
		}
	}
	for _, stmt := range stmts {
		switch d := stmt.(type) {
		case *ast.ModuleDeclaration:
			if d.Name != nil && d.Body != nil {
				nestedAliases := map[string]string{}
				for k, v := range aliases {
					nestedAliases[k] = v
				}
				for k, v := range collectImportAliases(d.Body.Statements) {
					nestedAliases[k] = v
				}
				collectStatementDocs(pkgPath+"/"+d.Name.Value, d.Body.Statements, lines, nestedAliases, out)
			}
		case *ast.FunctionStatement:
			if d.Name == nil || !d.Exported {
				continue
			}
			comments := docCommentsAbove(lines, declStartLine(d.Token, d.Name))
			if len(comments) == 0 {
				continue
			}
			if d.Receiver != nil && d.Receiver.Type != nil {
				recv := receiverDocKey(d.Receiver.Type)
				record(pkgPath, recv+"::"+d.Name.Value, comments)
				if dot := strings.IndexByte(recv, '.'); dot > 0 {
					if fullPath, ok := aliases[recv[:dot]]; ok {
						record(pkgPath, fullPath+recv[dot:]+"::"+d.Name.Value, comments)
					}
				}
				continue
			}
			record(pkgPath, d.Name.Value, comments)
		case *ast.ADTType:
			if d.Name == nil || !d.Exported {
				continue
			}
			record(pkgPath, d.Name.Value, docCommentsAbove(lines, declStartLine(d.Token, d.Name)))
		case *ast.InterfaceType:
			if d.Name == nil || !d.Exported {
				continue
			}
			record(pkgPath, d.Name.Value, docCommentsAbove(lines, declStartLine(d.Token, d.Name)))
		case *ast.TagDeclaration:
			if d.Name == nil || !d.Exported {
				continue
			}
			record(pkgPath, d.Name.Value, docCommentsAbove(lines, declStartLine(d.Token, d.Name)))
		case *ast.ProtocolDeclaration:
			if d.Name == nil || !d.Exported {
				continue
			}
			record(pkgPath, d.Name.Value, docCommentsAbove(lines, declStartLine(d.Token, d.Name)))
		case *ast.VariableDeclaration:
			if d.Name == nil || !d.Exported {
				continue
			}
			record(pkgPath, d.Name.Value, docCommentsAbove(lines, declStartLine(d.Token, d.Name)))
		}
	}
}

func declStartLine(tok token.Token, name *ast.Identifier) int {
	line := tok.Line
	if name != nil && name.Token.Line > 0 && (line <= 0 || name.Token.Line < line) {
		line = name.Token.Line
	}
	return line
}

func receiverDocKey(expr ast.Expression) string {
	switch e := expr.(type) {
	case *ast.IndexExpression:
		if e.Dot {
			return receiverDocKey(e.Left) + "." + receiverDocKey(e.Index)
		}
	}
	return strings.ReplaceAll(expr.String(), " ", "")
}

func lookupDoc(docs map[string][]string, exported, demangled string) []string {
	if len(docs) == 0 {
		return nil
	}
	if c := docs[exported]; len(c) > 0 {
		return c
	}
	if demangled != exported {
		if c := docs[demangled]; len(c) > 0 {
			return c
		}
	}
	norm := strings.ReplaceAll(demangled, " ", "")
	if c := docs[norm]; len(c) > 0 {
		return c
	}
	if sep := strings.Index(norm, "::"); sep > 0 {
		recv := norm[:sep]
		if slash := strings.LastIndexByte(recv, '/'); slash >= 0 {
			if c := docs[recv[slash+1:]+norm[sep:]]; len(c) > 0 {
				return c
			}
		}
	}
	return nil
}

type stdlibDecl struct {
	name string
	line string
	doc  []string
}

func documentStdlib(stdout, stderr io.Writer, pkgName, filter string) int {
	src := stdlib.Prelude
	if pkgName != "std" {
		var ok bool
		src, ok = stdlib.Packages[pkgName]
		if !ok {
			fmt.Fprintf(stderr, "oak doc: unknown standard library package %q\n", pkgName)
			return 1
		}
	}
	lines := strings.Split(src, "\n")
	p := parser.New(scanner.New(src))
	prog := p.ParseProgram()
	if prog == nil || len(p.Errors()) != 0 {
		fmt.Fprintf(stderr, "oak doc: failed to parse standard library package %s\n", pkgName)
		return 1
	}
	var decls []stdlibDecl
	for _, stmt := range prog.Statements {
		switch d := stmt.(type) {
		case *ast.FunctionStatement:
			if d.Name == nil || !d.Exported {
				continue
			}
			name := d.Name.Value
			if d.Receiver != nil && d.Receiver.Type != nil {
				name = receiverDocKey(d.Receiver.Type) + "::" + name
			}
			decls = append(decls, stdlibDecl{
				name: name,
				line: formatFuncSignature(d),
				doc:  docCommentsAbove(lines, declStartLine(d.Token, d.Name)),
			})
		case *ast.ADTType:
			if d.Name == nil || !d.Exported {
				continue
			}
			sig := formatADTSignature(d)
			decls = append(decls, stdlibDecl{
				name: d.Name.Value,
				line: sig,
				doc:  docCommentsAbove(lines, declStartLine(d.Token, d.Name)),
			})
		case *ast.InterfaceType:
			if d.Name == nil || !d.Exported {
				continue
			}
			decls = append(decls, stdlibDecl{
				name: d.Name.Value,
				line: fmt.Sprintf("pub %s: interface", d.Name.Value),
				doc:  docCommentsAbove(lines, declStartLine(d.Token, d.Name)),
			})
		case *ast.TagDeclaration:
			if d.Name == nil || !d.Exported {
				continue
			}
			sig := fmt.Sprintf("pub %s: tag", d.Name.Value)
			if d.Opaque {
				sig = fmt.Sprintf("pub(opaque) %s: tag", d.Name.Value)
			}
			decls = append(decls, stdlibDecl{
				name: d.Name.Value,
				line: sig,
				doc:  docCommentsAbove(lines, declStartLine(d.Token, d.Name)),
			})
		case *ast.VariableDeclaration:
			if d.Name == nil || !d.Exported {
				continue
			}
			typeText := ""
			if d.Type != nil {
				typeText = d.Type.String()
			}
			if d.Measured != nil {
				typeText += fmt.Sprintf(" (measured: %d, %d)", d.Measured.Lo, d.Measured.Hi)
			}
			decls = append(decls, stdlibDecl{
				name: d.Name.Value,
				line: fmt.Sprintf("pub %s: %s", d.Name.Value, typeText),
				doc:  docCommentsAbove(lines, declStartLine(d.Token, d.Name)),
			})
		case *ast.ProtocolDeclaration:
			if d.Name == nil || !d.Exported {
				continue
			}
			decls = append(decls, stdlibDecl{
				name: d.Name.Value,
				line: fmt.Sprintf("pub %s: protocol", d.Name.Value),
				doc:  docCommentsAbove(lines, declStartLine(d.Token, d.Name)),
			})
		}
	}
	var matched []stdlibDecl
	for _, decl := range decls {
		if filter == "" || decl.name == filter || strings.HasSuffix(decl.name, "::"+filter) {
			matched = append(matched, decl)
		}
	}
	if len(matched) == 0 {
		if filter != "" {
			fmt.Fprintf(stderr, "oak doc: no public declaration named %q in standard library package %s\n", filter, pkgName)
		} else {
			fmt.Fprintln(stdout, "(no public declarations)")
		}
		return 1
	}
	sort.SliceStable(matched, func(i, j int) bool { return matched[i].name < matched[j].name })
	fmt.Fprintf(stdout, "package %s\n", pkgName)
	for _, decl := range matched {
		for _, comment := range decl.doc {
			fmt.Fprintf(stdout, "    %s\n", comment)
		}
		fmt.Fprintf(stdout, "    %s\n", decl.line)
	}
	fmt.Fprintln(stdout)
	return 0
}

func docCommentsAbove(lines []string, declLine int) []string {
	if declLine <= 1 || declLine-1 > len(lines) {
		return nil
	}
	var rev []string
	for i := declLine - 2; i >= 0; i-- {
		trimmed := strings.TrimSpace(lines[i])
		if strings.HasPrefix(trimmed, "//") {
			rev = append(rev, trimmed)
		} else {
			break
		}
	}
	if len(rev) == 0 {
		return nil
	}
	for i, j := 0, len(rev)-1; i < j; i, j = i+1, j-1 {
		rev[i], rev[j] = rev[j], rev[i]
	}
	return rev
}

func formatFuncSignature(fn *ast.FunctionStatement) string {
	var b strings.Builder
	b.WriteString("pub ")
	if fn.Theorem {
		b.WriteString(fn.Name.Value)
		b.WriteString(": theorem (")
		for i, param := range fn.Parameters {
			if i > 0 {
				b.WriteString(", ")
			}
			if param.Name != nil {
				b.WriteString(param.Name.Value)
				b.WriteString(": ")
			}
			if param.Type != nil {
				b.WriteString(param.Type.String())
			}
		}
		b.WriteByte(')')
		return b.String()
	}
	if fn.Receiver != nil && fn.Receiver.Type != nil {
		b.WriteString(receiverDocKey(fn.Receiver.Type))
		b.WriteString("::")
	}
	b.WriteString(fn.Name.Value)
	if len(fn.TypeParams) > 0 {
		b.WriteByte('[')
		for i, tp := range fn.TypeParams {
			if i > 0 {
				b.WriteString(", ")
			}
			b.WriteString(tp.String())
		}
		b.WriteByte(']')
	}
	b.WriteString(": (")
	for i, param := range fn.Parameters {
		if i > 0 {
			b.WriteString(", ")
		}
		if param.Name != nil {
			b.WriteString(param.Name.Value)
			b.WriteString(": ")
		}
		if param.Variadic {
			b.WriteString("...")
		}
		if param.Type != nil {
			b.WriteString(param.Type.String())
		}
	}
	b.WriteString("): ")
	if fn.ReturnType != nil {
		b.WriteString(fn.ReturnType.String())
	} else {
		b.WriteString("()")
	}
	if fn.EffectsDeclared {
		if len(fn.Effects) == 0 {
			b.WriteString(" effects { }")
		} else {
			b.WriteString(" effects { ")
			for i, e := range fn.Effects {
				if i > 0 {
					b.WriteString(", ")
				}
				b.WriteString(e.Namespace + "." + e.Name)
			}
			b.WriteString(" }")
		}
	}
	if len(fn.Forbids) > 0 {
		b.WriteString(" forbids { ")
		for i, e := range fn.Forbids {
			if i > 0 {
				b.WriteString(", ")
			}
			b.WriteString(e.Namespace + "." + e.Name)
		}
		b.WriteString(" }")
	}
	if len(fn.Laws) > 0 {
		b.WriteString(" laws { ")
		for i, law := range fn.Laws {
			if i > 0 {
				b.WriteString(", ")
			}
			b.WriteString(law.String())
		}
		b.WriteString(" }")
	}
	return b.String()
}

func formatADTSignature(d *ast.ADTType) string {
	var b strings.Builder
	if d.Opaque {
		b.WriteString("pub(opaque) ")
	} else {
		b.WriteString("pub ")
	}
	b.WriteString(d.Name.Value)
	if len(d.TypeParams) > 0 {
		b.WriteByte('[')
		for i, tp := range d.TypeParams {
			if i > 0 {
				b.WriteString(", ")
			}
			b.WriteString(tp.String())
		}
		b.WriteByte(']')
	}
	if d.Opaque {
		b.WriteString(": type")
		return b.String()
	}
	b.WriteString(": type = ")
	if len(d.Variants) == 1 && d.Variants[0] != nil {
		v := d.Variants[0]
		if v.Literal != nil {
			if rec, ok := v.Literal.(*ast.RecordLiteral); ok {
				if rec.Token.TokenKind == token.STRUCT {
					b.WriteString("struct { ... }")
				} else {
					b.WriteString("{ ... }")
				}
				return b.String()
			}
		}
		if v.Name != nil && d.Name != nil && v.Name.Value == d.Name.Value && v.Payload != nil && v.Literal == nil {
			b.WriteString(v.Payload.String())
			if d.Refinement != nil {
				b.WriteString(" where ")
				b.WriteString(d.Refinement.String())
			}
			return b.String()
		}
	}
	for i, v := range d.Variants {
		if v == nil {
			continue
		}
		if i > 0 {
			b.WriteString(" | ")
		}
		if v.Name != nil {
			b.WriteString(v.Name.Value)
		}
		if v.Payload != nil {
			b.WriteString(": ")
			b.WriteString(v.Payload.String())
		}
	}
	return b.String()
}
