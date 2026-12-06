// Package protocolcmd implements `oak protocol` (docs/spec/112-protocols.md):
// the TLA+ projection of a protocol declaration, from the parsed source
// alone, and the conformance check of a hand-written module against it.
package protocolcmd

import (
	"encoding/json"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"slices"
	"strings"

	"github.com/SCKelemen/clix/v2"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/internal/cliapp"
	"github.com/SCKelemen/oak/internal/outpath"
)

// options are the flags of `oak protocol`.
type options struct {
	tla, output, cfg             string
	conform, against, againstCfg string
	mapping, outDir              string
	json, tlc                    bool
}

// NewCommand returns `oak protocol`.
func NewCommand() *clix.Command {
	cmd := clix.NewCommand("protocol")
	cmd.Short = "project a protocol to TLA+, or check a hand-written module against the projection"
	cmd.Usage = "oak protocol --tla Name [-o out.tla] [--cfg out.cfg] file.oak\n  oak protocol --conform Name --against module.tla [--against-cfg module.cfg] [--map a=b,...] [--tlc] [--out-dir dir] [--json] file.oak"
	var o options
	var file string
	str := func(name, short, usage string, value *string) {
		cmd.Flags.StringVar(clix.StringVarOptions{
			FlagOptions: clix.FlagOptions{Name: name, Short: short, Usage: usage},
			Value:       value,
		})
	}
	str("tla", "", "<name> protocol name to render as a TLA+ module", &o.tla)
	str("output", "o", "<file> write the module here instead of standard output", &o.output)
	str("cfg", "", "<file> also write a TLC configuration for the module here", &o.cfg)
	str("conform", "", "<name> protocol name whose projection a hand-written module must agree with", &o.conform)
	str("against", "", "<file> the hand-written TLA+ module to check (with --conform)", &o.against)
	str("against-cfg", "", "<file> with --conform, the hand-written module's TLC configuration (its constant values carry into the refinement check)", &o.againstCfg)
	str("map", "", "<pairs> with --conform, the refinement mapping of projection variables to the module's: renames (state=st) or TLA+ expressions (count=Cardinality({k \\in 0..1 : acked[k]})), comma-separated at the top level, `<-` accepted for `=`; @file reads the same pairs, one per line, from a file", &o.mapping)
	str("out-dir", "", "<dir> with --conform, write the refinement modules here (default: a fresh temporary directory)", &o.outDir)
	cmd.Flags.BoolVar(clix.BoolVarOptions{
		FlagOptions: clix.FlagOptions{Name: "json", Usage: "with --conform, print the report as JSON"},
		Value:       &o.json,
	})
	cmd.Flags.BoolVar(clix.BoolVarOptions{
		FlagOptions: clix.FlagOptions{Name: "tlc", Usage: "with --conform, run the TLC refinement check even when the normal form judged"},
		Value:       &o.tlc,
	})
	cmd.Flags.StringVar(clix.StringVarOptions{
		FlagOptions: clix.FlagOptions{Name: "source", Usage: "the Oak source file declaring the protocol", Positional: true},
		Value:       &file,
	})
	cmd.Run = func(ctx *clix.Context) error {
		return cliapp.Status(protocol(ctx.App.Out, ctx.App.Err, o, file))
	}
	return cmd
}

// protocol renders the TLA+ module of one protocol declaration, or with
// --conform checks a hand-written module against it.
func protocol(stdout, stderr io.Writer, o options, path string) int {
	if o.conform != "" {
		if o.against == "" || path == "" {
			fmt.Fprintln(stderr, "usage: oak protocol --conform Name --against module.tla [--against-cfg module.cfg] [--map a=b,...] [--tlc] [--out-dir dir] [--json] file.oak")
			return 2
		}
		renames, err := parseRefinementMapping(o.mapping, os.ReadFile)
		if err != nil {
			fmt.Fprintf(stderr, "oak protocol: %v\n", err)
			return 2
		}
		mappingFile := ""
		if spec := strings.TrimSpace(o.mapping); strings.HasPrefix(spec, "@") {
			mappingFile = strings.TrimPrefix(spec, "@")
		}
		return conform(o.conform, o.against, path, conformOptions{json: o.json, tlc: o.tlc, againstCfg: o.againstCfg, mapping: renames, mappingFile: mappingFile, outDir: o.outDir}, stdout, stderr)
	}
	if o.tla == "" || path == "" {
		fmt.Fprintln(stderr, "usage: oak protocol --tla Name [-o out.tla] [--cfg out.cfg] file.oak\n       oak protocol --conform Name --against module.tla [--json] file.oak")
		return 2
	}
	source, err := os.ReadFile(path)
	if err != nil {
		fmt.Fprintf(stderr, "oak protocol: %v\n", err)
		return 1
	}
	tree, err := compiler.New().WithSource(path, string(source)).Parse().Get()
	if err != nil {
		fmt.Fprintf(stderr, "oak protocol: %v\n", err)
		return 1
	}
	// The protocol is one the file declares, or, as `m.Name`, one of a
	// module nested in it, read among that module's declarations.
	if decl, program := protocolNamed(tree.Root, o.tla); decl != nil {
		if theorem := outsideTheorem(tree.Root, o.tla, decl); theorem != "" {
			fmt.Fprintf(stderr, "oak protocol: theorem %s states an invariant of %s from outside the module; this command writes the invariants declared in the module\n", theorem, o.tla)
			return 1
		}
		theorems := compiler.InvariantTheorems(program, decl)
		module, err := compiler.ProtocolTLADeclared(decl, path, compiler.ProtocolDeclarationsOf(program), theorems)
		if err != nil {
			fmt.Fprintf(stderr, "oak protocol: %v\n", err)
			return 1
		}
		// The command read one file, the source, and writes neither the
		// configuration nor the module over it (internal/outpath): both
		// are asked about before either is written.
		read := &outpath.Inputs{}
		read.Add(outpath.Source, path)
		for _, out := range []outpath.Output{outpath.Flag("--cfg", o.cfg), outpath.Flag("-o", o.output)} {
			if err := read.Check(out); err != nil {
				fmt.Fprintln(stderr, err)
				return 1
			}
		}
		if o.cfg != "" {
			if err := os.WriteFile(o.cfg, []byte(compiler.ProtocolTLCConfigDeclared(decl, compiler.ProtocolDeclarationsOf(program), theorems)), 0o644); err != nil {
				fmt.Fprintf(stderr, "oak protocol: %v\n", err)
				return 1
			}
		}
		if o.output == "" {
			fmt.Fprint(stdout, module)
			return 0
		}
		if err := os.WriteFile(o.output, []byte(module), 0o644); err != nil {
			fmt.Fprintf(stderr, "oak protocol: %v\n", err)
			return 1
		}
		return 0
	}
	fmt.Fprintf(stderr, "oak protocol: %s declares no protocol %s\n", path, o.tla)
	return 1
}

// conformOptions are the settings of the conformance check.
type conformOptions struct {
	json       bool
	tlc        bool
	againstCfg string
	mapping    map[string]string
	// mappingFile is the file of `--map @file`, which the command read.
	mappingFile string
	outDir      string
}

// conform implements `oak protocol --conform Name --against module.tla
// file.oak` (docs/spec/112-protocols.md section 4a): the checker's verdict
// on whether a hand-written module agrees with the projection. Exit 0 when
// it agrees, 1 when it differs or uses an unsupported form, 2 on usage or
// read errors.
func conform(name, against, path string, opts conformOptions, stdout, stderr io.Writer) int {
	jsonOut := opts.json
	source, err := os.ReadFile(path)
	if err != nil {
		fmt.Fprintf(stderr, "oak protocol: %v\n", err)
		return 2
	}
	module, err := os.ReadFile(against)
	if err != nil {
		fmt.Fprintf(stderr, "oak protocol: %v\n", err)
		return 2
	}
	tree, err := compiler.New().WithSource(path, string(source)).Parse().Get()
	if err != nil {
		fmt.Fprintf(stderr, "oak protocol: %v\n", err)
		return 2
	}
	if decl, program := protocolNamed(tree.Root, name); decl != nil {
		if theorem := outsideTheorem(tree.Root, name, decl); theorem != "" {
			fmt.Fprintf(stderr, "oak protocol: theorem %s states an invariant of %s from outside the module; this command writes the invariants declared in the module\n", theorem, name)
			return 2
		}
		report, err := compiler.ProtocolConformanceWith(decl, string(module), compiler.RecordDeclarations(program), compiler.InvariantTheorems(program, decl))
		if err != nil {
			fmt.Fprintf(stderr, "oak protocol: %v\n", err)
			return 2
		}
		// The TLC refinement fallback (docs/spec/112-protocols.md section
		// 4a): a module outside the normal form is checked semantically,
		// and any module on request.
		if len(report.Unsupported) > 0 || opts.tlc {
			handCfg := ""
			if opts.againstCfg != "" {
				text, err := os.ReadFile(opts.againstCfg)
				if err != nil {
					fmt.Fprintf(stderr, "oak protocol: %v\n", err)
					return 2
				}
				handCfg = string(text)
			}
			// One of the four modules the check writes is the hand-written
			// module under its own name. In the directory that module lies
			// in, that is the file the command was given: the check reads
			// it where it lies and does not write it.
			var given func(file string) bool
			if opts.outDir != "" {
				given = func(file string) bool { return outpath.Same(file, against) }
				// The check writes its modules into the directory it is
				// given. None is written over a file the command read
				// (internal/outpath): the source, the hand-written module
				// and its configuration, the file of a mapping.
				read := &outpath.Inputs{}
				read.Add(outpath.Source, path)
				read.AddNamed("--against", against)
				read.AddNamed("--against-cfg", opts.againstCfg)
				read.AddNamed("--map", opts.mappingFile)
				if planned, err := compiler.ProtocolRefinement(decl, string(module), compiler.RecordDeclarations(program), opts.mapping, handCfg); err == nil {
					for i, name := range compiler.RefinementFiles(planned) {
						file := filepath.Join(opts.outDir, name)
						if i == 0 && given(file) {
							continue
						}
						if err := read.Check(outpath.Derived("the module", file, "--out-dir "+opts.outDir)); err != nil {
							fmt.Fprintln(stderr, err)
							return 2
						}
					}
				}
			}
			ref, err := compiler.CheckRefinementBeside(nil, decl, string(module), compiler.RecordDeclarations(program), opts.mapping, handCfg, opts.outDir, given)
			if err != nil {
				fmt.Fprintf(stderr, "oak protocol: refinement: %v\n", err)
				return 2
			}
			report.Refinement = &ref
		}
		if jsonOut {
			encoded, _ := json.MarshalIndent(report, "", "  ")
			fmt.Fprintln(stdout, string(encoded))
		} else {
			fmt.Fprint(stdout, compiler.FormatTLAConformance(report))
		}
		if ref := report.Refinement; ref != nil {
			// Outside the normal form TLC's verdict is the verdict; on --tlc
			// for a module the normal form read, both must agree.
			switch {
			case !ref.Ran:
				return 2
			case ref.Refines && (len(report.Unsupported) > 0 || len(report.Differences) == 0):
				return 0
			default:
				return 1
			}
		}
		if report.Conforms {
			return 0
		}
		return 1
	}
	fmt.Fprintf(stderr, "oak protocol: %s declares no protocol %s\n", path, name)
	return 2
}

// parseRefinementMapping reads the --map flag of `oak protocol --conform`:
// `proj=hand` or `proj <- hand` pairs separated by top-level commas (a
// comma inside (), [], {} or << >> belongs to the expression), where `hand`
// is a variable of the hand-written module or any TLA+ expression over its
// variables — the refinement mapping of a hand-written MC module,
// `INSTANCE Projection WITH state <- st, count <- Cardinality({k \in 0..1 :
// acked[k]})`. `@path` reads the pairs from a file, one per line (or
// comma-separated), `\*` comments dropped, so a module's mapping lives
// next to it (the dbs pilot's round-five item 9). The value is spliced into
// the generated refinement module verbatim for TLC to parse; nothing here
// evaluates it.
func parseRefinementMapping(spec string, readFile func(string) ([]byte, error)) (map[string]string, error) {
	spec = strings.TrimSpace(spec)
	if strings.HasPrefix(spec, "@") {
		data, err := readFile(strings.TrimPrefix(spec, "@"))
		if err != nil {
			return nil, fmt.Errorf("--map: %v", err)
		}
		var lines []string
		for _, line := range strings.Split(string(data), "\n") {
			if i := strings.Index(line, "\\*"); i >= 0 {
				line = line[:i]
			}
			if line = strings.TrimSpace(line); line != "" {
				lines = append(lines, line)
			}
		}
		spec = strings.Join(lines, ",")
	}
	mapping := map[string]string{}
	for _, pair := range splitTopLevel(spec, ',') {
		if pair = strings.TrimSpace(pair); pair == "" {
			continue
		}
		name, value := "", ""
		if arrow := strings.Index(pair, "<-"); arrow > 0 {
			name, value = pair[:arrow], pair[arrow+2:]
		} else if eq := strings.Index(pair, "="); eq > 0 {
			name, value = pair[:eq], pair[eq+1:]
		}
		name, value = strings.TrimSpace(name), strings.TrimSpace(value)
		if name == "" || value == "" || strings.ContainsAny(name, " \t()[]{}<>.,") {
			return nil, fmt.Errorf("--map takes proj=hand or proj <- expression pairs, got %q", pair)
		}
		if _, dup := mapping[name]; dup {
			return nil, fmt.Errorf("--map names %s twice", name)
		}
		mapping[name] = value
	}
	return mapping, nil
}

// splitTopLevel splits on sep outside every (), [], {} and << >> pair.
func splitTopLevel(s string, sep rune) []string {
	var parts []string
	depth := 0
	start := 0
	runes := []rune(s)
	for i := 0; i < len(runes); i++ {
		switch runes[i] {
		case '(', '[', '{':
			depth++
		case ')', ']', '}':
			depth--
		case '<':
			if i+1 < len(runes) && runes[i+1] == '<' {
				depth++
				i++
			}
		case '>':
			if i+1 < len(runes) && runes[i+1] == '>' {
				depth--
				i++
			}
		case sep:
			if depth == 0 {
				parts = append(parts, string(runes[start:i]))
				start = i + 1
			}
		}
	}
	return append(parts, string(runes[start:]))
}

// protocolNamed finds the protocol a command names in a parsed file, and
// the declarations it is read among: `Name` is a protocol the file
// declares, and `m.Name` one that the module `m` nested in the file
// declares (docs/spec/83-modules.md section 3.5). A protocol is its
// package's: the file's own name for one does not name a module's.
func protocolNamed(root *ast.Program, name string) (*ast.ProtocolDeclaration, *ast.Program) {
	program := root
	parts := strings.Split(name, ".")
	for _, module := range parts[:len(parts)-1] {
		var body *ast.Program
		for _, stmt := range program.Statements {
			if nested, isModule := stmt.(*ast.ModuleDeclaration); isModule && nested.Name != nil && nested.Name.Value == module && nested.Body != nil {
				body = &ast.Program{Statements: nested.Body.Statements}
			}
		}
		if body == nil {
			return nil, nil
		}
		program = body
	}
	for _, stmt := range program.Statements {
		if decl, isProtocol := stmt.(*ast.ProtocolDeclaration); isProtocol && decl.Name != nil && decl.Name.Value == parts[len(parts)-1] {
			return decl, program
		}
	}
	return nil, nil
}

// outsideTheorem names a theorem of the file that states an invariant of
// the protocol a command names as `m.Name` and stands outside the module
// `m`. The prover reads a theorem over a protocol's state, and over its
// data where it has data, as an invariant of the protocol wherever the
// theorem stands (docs/spec/112-protocols.md section 4): in the package
// that encloses the module, which writes the types through the module's
// name (`m.NameState`), and in a module beside it, which writes them
// through the name its import of the module binds, or with no qualifier
// where the import is selective or open. This command reads the
// declarations of the module, and would write a module and a
// configuration without that invariant, which a model checker given them
// is then never asked. So it refuses, with the theorem's name, and leaves
// no invariant out in silence (library request D89).
//
// It returns "" where the file holds no such theorem, and for a protocol
// the file itself declares, whose theorems stand beside it. A type is the
// module's where the package of the theorem binds it to the module: a
// package's own type that is spelled like one the protocol projects is
// that package's.
//
// The command reads one file. A theorem in a file it was not given, the
// importer of a package in a directory, is beyond its reach.
func outsideTheorem(root *ast.Program, name string, decl *ast.ProtocolDeclaration) string {
	parts := strings.Split(name, ".")
	if len(parts) < 2 || decl == nil {
		return ""
	}
	module, protocol := parts[:len(parts)-1], parts[len(parts)-1]
	state, data := protocol+"State", protocol+"Data"
	// A module nested in a file is the package `<enclosing path>/name`
	// (docs/spec/83-modules.md section 3.5), which a module beside it
	// imports by that path.
	tail := strings.Join(module, "/")
	var search func(statements []ast.Statement, path []string) string
	search = func(statements []ast.Statement, path []string) string {
		// What this package reads the module's types by: the names it
		// binds to the module, and the types an import binds with none.
		qualifiers, bare := map[string]bool{}, map[string]bool{}
		for _, stmt := range statements {
			switch declared := stmt.(type) {
			case *ast.ModuleDeclaration:
				if declared.Name != nil && slices.Equal(append(append([]string{}, path...), declared.Name.Value), module) {
					qualifiers[declared.Name.Value] = true
				}
			case *ast.ImportStatement:
				if declared.Path == nil || declared.Path.Value != tail && !strings.HasSuffix(declared.Path.Value, "/"+tail) {
					continue
				}
				switch {
				case declared.Open:
					bare[state], bare[data] = true, true
				case len(declared.Names) > 0:
					for _, bound := range declared.Names {
						if bound != nil {
							bare[bound.Value] = true
						}
					}
				case declared.Alias != nil:
					qualifiers[declared.Alias.Value] = true
				default:
					qualifiers[declared.Path.Value[strings.LastIndex(declared.Path.Value, "/")+1:]] = true
				}
			}
		}
		// A type through a qualifier is one identifier, the dotted name
		// (parser: "the dotted name stays one identifier").
		names := func(typ ast.Expression, projected string) bool {
			written, isName := typ.(*ast.Identifier)
			if !isName {
				return false
			}
			if qualifier, member, qualified := strings.Cut(written.Value, "."); qualified {
				return qualifiers[qualifier] && member == projected
			}
			return written.Value == projected && bare[projected]
		}
		inside := slices.Equal(path, module)
		for _, stmt := range statements {
			switch declared := stmt.(type) {
			case *ast.ModuleDeclaration:
				if declared.Name == nil || declared.Body == nil {
					continue
				}
				if found := search(declared.Body.Statements, append(append([]string{}, path...), declared.Name.Value)); found != "" {
					return found
				}
			case *ast.FunctionStatement:
				// The shape that is read as an invariant
				// (compiler.InvariantTheorems): the state, and the data
				// where the protocol has data.
				if inside || !declared.Theorem || declared.Name == nil || len(declared.Parameters) == 0 || len(declared.Parameters) > 2 {
					continue
				}
				if (decl.Data != nil) != (len(declared.Parameters) == 2) || !names(declared.Parameters[0].Type, state) {
					continue
				}
				if decl.Data != nil && !names(declared.Parameters[1].Type, data) {
					continue
				}
				return declared.Name.Value
			}
		}
		return ""
	}
	return search(root.Statements, nil)
}
