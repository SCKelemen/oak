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
		FlagOptions: clix.FlagOptions{Name: "package", Usage: "document one package under this import path (including standard library packages)"},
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

	snapshots, err := loadModuleSnapshots(dir, packageName)
	if err != nil {
		// If the user ran `oak doc <stdlib-pkg>` inside a directory without
		// a matching module (or broken module), fall back to stdlib if named.
		if packageName == "" && !dirExplicit && name != "" && isStdlibPackage(name) {
			return documentStdlib(stdout, stderr, name, "")
		}
		fmt.Fprintf(stderr, "oak doc: %v\n", err)
		return 1
	}

	shown := printSnapshots(stdout, snapshots, name)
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

func loadModuleSnapshots(dir, packageName string) ([]packageapi.Snapshot, error) {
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
		return []packageapi.Snapshot{one}, nil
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
		module, err := compiler.ModuleAPISnapshot(moduleDir, "0.0.0")
		if err != nil {
			return nil, err
		}
		var snapshots []packageapi.Snapshot
		for _, path := range matched {
			if snap, ok := module.Packages[path]; ok {
				snapshots = append(snapshots, snap)
			}
		}
		return snapshots, nil
	}

	module, err := compiler.ModuleAPISnapshot(dir, "0.0.0")
	if err != nil {
		return nil, err
	}
	paths := make([]string, 0, len(module.Packages))
	for path := range module.Packages {
		paths = append(paths, path)
	}
	sort.Strings(paths)
	snapshots := make([]packageapi.Snapshot, 0, len(paths))
	for _, path := range paths {
		snapshots = append(snapshots, module.Packages[path])
	}
	return snapshots, nil
}

func printSnapshots(stdout io.Writer, snapshots []packageapi.Snapshot, name string) int {
	shown := 0
	for _, snapshot := range snapshots {
		names := make([]string, 0, len(snapshot.Exports))
		for exported := range snapshot.Exports {
			if name == "" || exported == name || strings.HasSuffix(exported, "::"+name) {
				names = append(names, exported)
			}
		}
		if len(names) == 0 {
			continue
		}
		sort.Strings(names)
		fmt.Fprintf(stdout, "package %s\n", snapshot.Package)
		for _, exported := range names {
			export := snapshot.Exports[exported]
			switch export.Kind {
			case "function", "method", "value":
				fmt.Fprintf(stdout, "    pub %s: %s\n", exported, export.Type)
			case "opaque type":
				fmt.Fprintf(stdout, "    pub(opaque) %s: type\n", exported)
			default:
				fmt.Fprintf(stdout, "    pub %s: type = %s\n", exported, export.Type)
			}
			shown++
		}
		fmt.Fprintln(stdout)
	}
	return shown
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
				name = d.Receiver.Type.String() + "::" + name
			}
			decls = append(decls, stdlibDecl{
				name: name,
				line: formatFuncSignature(d),
				doc:  docCommentsAbove(lines, d.Token.Line),
			})
		case *ast.ADTType:
			if d.Name == nil || !d.Exported {
				continue
			}
			sig := formatADTSignature(d)
			decls = append(decls, stdlibDecl{
				name: d.Name.Value,
				line: sig,
				doc:  docCommentsAbove(lines, d.Token.Line),
			})
		case *ast.InterfaceType:
			if d.Name == nil || !d.Exported {
				continue
			}
			decls = append(decls, stdlibDecl{
				name: d.Name.Value,
				line: fmt.Sprintf("pub %s: interface", d.Name.Value),
				doc:  docCommentsAbove(lines, d.Token.Line),
			})
		case *ast.VariableDeclaration:
			if d.Name == nil || !d.Exported {
				continue
			}
			typeText := ""
			if d.Type != nil {
				typeText = d.Type.String()
			}
			decls = append(decls, stdlibDecl{
				name: d.Name.Value,
				line: fmt.Sprintf("pub %s: %s", d.Name.Value, typeText),
				doc:  docCommentsAbove(lines, d.Token.Line),
			})
		case *ast.ProtocolDeclaration:
			if d.Name == nil || !d.Exported {
				continue
			}
			decls = append(decls, stdlibDecl{
				name: d.Name.Value,
				line: fmt.Sprintf("pub %s: protocol", d.Name.Value),
				doc:  docCommentsAbove(lines, d.Token.Line),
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
	if fn.Receiver != nil && fn.Receiver.Type != nil {
		b.WriteString(fn.Receiver.Type.String())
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
		b.WriteString(" effects { ")
		for i, e := range fn.Effects {
			if i > 0 {
				b.WriteString(", ")
			}
			b.WriteString(e.Namespace + "." + e.Name)
		}
		b.WriteString(" }")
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
	if len(d.Variants) == 1 && d.Variants[0] != nil && d.Variants[0].Literal != nil {
		if rec, ok := d.Variants[0].Literal.(*ast.RecordLiteral); ok {
			if rec.Token.TokenKind == token.STRUCT {
				b.WriteString("struct { ... }")
			} else {
				b.WriteString("{ ... }")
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
