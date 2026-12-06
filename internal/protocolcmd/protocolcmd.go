// Package protocolcmd implements `oak protocol` (docs/spec/112-protocols.md):
// the TLA+ projection of a protocol declaration with the invariants its
// program states over it, and the conformance check of a hand-written
// module against it. The program is the one `oak prove` reads for the
// same argument (section 4): a protocol's theorems are found in one
// place, the elaborated program (compiler.InvariantTheorems).
package protocolcmd

import (
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strings"

	"github.com/SCKelemen/clix/v2"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/internal/cliapp"
	"github.com/SCKelemen/oak/internal/outpath"
	"github.com/SCKelemen/oak/internal/pkgargs"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/testrunner"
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
	cmd.Usage = "oak protocol --tla Name [-o out.tla] [--cfg out.cfg] dir|file.oak\n  oak protocol --conform Name --against module.tla [--against-cfg module.cfg] [--map a=b,...] [--tlc] [--out-dir dir] [--json] dir|file.oak"
	var o options
	var file string
	str := func(name, short, usage string, value *string) {
		cmd.Flags.StringVar(clix.StringVarOptions{
			FlagOptions: clix.FlagOptions{Name: name, Short: short, Usage: usage},
			Value:       value,
		})
	}
	str("tla", "", "<name> the protocol to render as a TLA+ module: Name in the root package, q.Name in a package the root binds q to, or path.Name by a package's import path", &o.tla)
	str("output", "o", "<file> write the module here instead of standard output", &o.output)
	str("cfg", "", "<file> also write a TLC configuration for the module here", &o.cfg)
	str("conform", "", "<name> the protocol whose projection a hand-written module must agree with, named as for --tla", &o.conform)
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
		FlagOptions: clix.FlagOptions{Name: "source", Usage: "the program that declares the protocol: a package directory or an Oak source file, as `oak prove` takes one", Positional: true},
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
			fmt.Fprintln(stderr, "usage: oak protocol --conform Name --against module.tla [--against-cfg module.cfg] [--map a=b,...] [--tlc] [--out-dir dir] [--json] dir|file.oak")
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
		fmt.Fprintln(stderr, "usage: oak protocol --tla Name [-o out.tla] [--cfg out.cfg] dir|file.oak\n       oak protocol --conform Name --against module.tla [--json] dir|file.oak")
		return 2
	}
	subject, found := subjectOf(path, o.tla, stderr)
	if !found {
		return 1
	}
	module, err := compiler.ProtocolTLADeclared(subject.decl, subject.origin, subject.decls, subject.theorems)
	if err != nil {
		fmt.Fprintf(stderr, "oak protocol: %v\n", err)
		return 1
	}
	fmt.Fprint(stderr, subject.unread)
	// The command writes neither the configuration nor the module over a
	// file it read (internal/outpath), the one it was given and every
	// other of the program: both are asked about before either is
	// written.
	for _, out := range []outpath.Output{outpath.Flag("--cfg", o.cfg), outpath.Flag("-o", o.output)} {
		if err := subject.read.Check(out); err != nil {
			fmt.Fprintln(stderr, err)
			return 1
		}
	}
	if o.cfg != "" {
		if err := os.WriteFile(o.cfg, []byte(compiler.ProtocolTLCConfigDeclared(subject.decl, subject.decls, subject.theorems)), 0o644); err != nil {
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
// dir|file.oak` (docs/spec/112-protocols.md section 4a): the checker's
// verdict on whether a hand-written module agrees with the projection,
// the invariants its program states included (subjectOf). Exit 0 when it
// agrees, 1 when it differs or uses an unsupported form, 2 on usage or
// read errors.
func conform(name, against, path string, opts conformOptions, stdout, stderr io.Writer) int {
	jsonOut := opts.json
	// The program is asked for before the hand-written module, and a
	// source that cannot be read is said first, as it was.
	if info, err := os.Stat(path); err != nil || !info.IsDir() {
		if _, err := os.ReadFile(path); err != nil {
			fmt.Fprintf(stderr, "oak protocol: %v\n", err)
			return 2
		}
	}
	module, err := os.ReadFile(against)
	if err != nil {
		fmt.Fprintf(stderr, "oak protocol: %v\n", err)
		return 2
	}
	if subject, found := subjectOf(path, name, stderr); found {
		decl, records := subject.decl, subject.decls.Records
		report, err := compiler.ProtocolConformanceWith(decl, string(module), records, subject.theorems)
		if err != nil {
			fmt.Fprintf(stderr, "oak protocol: %v\n", err)
			return 2
		}
		fmt.Fprint(stderr, subject.unread)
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
				// (internal/outpath): the sources of the program, the
				// hand-written module and its configuration, the file of
				// a mapping.
				inputs := subject.read
				inputs.AddNamed("--against", against)
				inputs.AddNamed("--against-cfg", opts.againstCfg)
				inputs.AddNamed("--map", opts.mappingFile)
				if planned, err := compiler.ProtocolRefinement(decl, string(module), records, opts.mapping, handCfg); err == nil {
					for i, name := range compiler.RefinementFiles(planned) {
						file := filepath.Join(opts.outDir, name)
						if i == 0 && given(file) {
							continue
						}
						if err := inputs.Check(outpath.Derived("the module", file, "--out-dir "+opts.outDir)); err != nil {
							fmt.Fprintln(stderr, err)
							return 2
						}
					}
				}
			}
			ref, err := compiler.CheckRefinementBeside(nil, decl, string(module), records, opts.mapping, handCfg, opts.outDir, given)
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
// package's: the file's own name for one does not name a module's. It is
// asked for a file whose program does not check (parsedFile); a program
// that checks is asked compiler.ProtocolNamed.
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

// subject is the protocol a command names and what the command reads it
// among.
type subject struct {
	// decl is the declaration, under the name its source gives it.
	decl *ast.ProtocolDeclaration
	// decls are the records and the refinements the declaration is read
	// with: the program's.
	decls compiler.ProtocolDeclarations
	// theorems are the protocol's invariants (compiler.InvariantTheorems),
	// each under the name its source gives it.
	theorems []*ast.FunctionStatement
	// read holds every file the command read.
	read *outpath.Inputs
	// origin is what the module's header says it was generated from: the
	// argument as it was given, a directory with the separator after it.
	origin string
	// unread is the line that says what was not read, for a file whose
	// program does not check (parsedFile), and empty otherwise. It is
	// said once the module is made: a protocol that is refused says its
	// refusal alone, as it did.
	unread string
}

// subjectOf finds the protocol a command names in the program its argument
// names, with the invariants that program states over it
// (docs/spec/112-protocols.md section 4, library request D105). It says on
// stderr why there is none, and found is then false.
//
// The program is the one `oak prove` reads for the same argument: a file
// is the root package of one file with the packages it imports
// (internal/pkgargs), and a directory the package with its test files
// (testrunner.Package.ProofCompilation). It is checked as the prover
// checks it, and the protocol and its theorems are read in the elaborated
// program (compiler.ProtocolNamed, compiler.InvariantTheorems): `Name` is
// a protocol of the root package and `q.Name` one of the package the root
// binds `q` to, and a theorem over its state and data is its invariant
// wherever it stands, in another file of its package, in a test file, in
// the package that encloses or imports its own, in any package of the
// program, as it is to the prover. So the module and its configuration
// hold every invariant the prover decides for the same argument, and a
// model checker given them is asked each one.
//
// The command read a parsed file, and for `m.Name` the declarations of the
// module alone: a theorem that stood anywhere else was in neither the
// module nor the configuration, with exit status 0 and no word, and a
// check of the module passed what the prover refutes.
//
// A file whose program does not check has no elaborated program, and the
// prover reads nothing of it. The command writes the module of such a
// file from its parsed declaration, as it always has, with the invariants
// that stand beside the declaration, and says so in one line (parsedFile).
func subjectOf(path, name string, stderr io.Writer) (subject, bool) {
	fail := func(err error) (subject, bool) {
		fmt.Fprintf(stderr, "oak protocol: %v\n", err)
		return subject{}, false
	}
	var comp compiler.Compilation
	var parsed *ast.Program
	origin := path
	if info, err := os.Stat(path); err == nil && info.IsDir() {
		origin = strings.TrimSuffix(filepath.ToSlash(path), "/") + "/"
		pkg, err := testrunner.Load(path)
		if err != nil {
			return fail(err)
		}
		if comp, err = pkg.ProofCompilation(); err != nil {
			return fail(err)
		}
	} else {
		// A file that does not parse is refused in the parser's words,
		// before anything is built of it.
		source, err := os.ReadFile(path)
		if err != nil {
			return fail(err)
		}
		tree, err := compiler.New().WithSource(path, string(source)).Parse().Get()
		if err != nil {
			return fail(err)
		}
		parsed = tree.Root
		if comp, err = pkgargs.Compilation(path); err != nil {
			return fail(err)
		}
	}
	model, err := comp.Check().Get()
	if err != nil {
		if parsed == nil {
			// A directory names no one file to read in place of the
			// program.
			return fail(err)
		}
		return parsedFile(parsed, path, name, err, stderr)
	}
	built := compiler.ProtocolNamed(model.Tree, name)
	if built == nil {
		fmt.Fprintf(stderr, "oak protocol: %s declares no protocol %s\n", path, name)
		return subject{}, false
	}
	// A theorem is written under the name its source gives it,
	// `Invariant_<name>`. Two packages may each state an invariant of one
	// name over one protocol, and a module holds one definition of a name:
	// the command names both and writes nothing. It leaves no theorem out.
	var theorems []*ast.FunctionStatement
	first := map[string]string{}
	for _, theorem := range compiler.InvariantTheorems(model.Tree.Root, built) {
		written := theoremAsWritten(theorem)
		if other, twice := first[written.Name.Value]; twice {
			fmt.Fprintf(stderr, "oak protocol: two invariants of %s are named %s (%s and %s): the module would state both as Invariant_%s\n",
				name, written.Name.Value, modules.DemangleText(other), modules.DemangleText(theorem.Name.Value), written.Name.Value)
			return subject{}, false
		}
		first[written.Name.Value] = theorem.Name.Value
		theorems = append(theorems, written)
	}
	inputs := &outpath.Inputs{}
	inputs.Add(outpath.Source, path)
	if model.Tree.Modules != nil {
		for _, file := range model.Tree.Modules.SourceFiles {
			kind := outpath.Source
			if filepath.Base(file) == modules.ManifestFile {
				kind = outpath.Manifest
			}
			inputs.Add(kind, file)
		}
	}
	return subject{decl: protocolAsWritten(built), decls: compiler.ProtocolDeclarationsOf(model.Tree.Root), theorems: theorems, read: inputs, origin: origin}, true
}

// parsedFile is subjectOf for a file whose program does not check: the
// protocol among the declarations of the parsed file, `Name` at its top
// and `m.Name` in the module `m` nested in it, with the theorems that
// stand beside the declaration. That is all a parsed file can say. A
// theorem in another module, file or package is not read, and the line
// says so with the first error of the program, its code and its place: it
// is the one case in which the module may hold fewer invariants than the
// source states, and it is not left unsaid. The command says the line
// when the module is made (subject.unread).
func parsedFile(root *ast.Program, path, name string, failure error, stderr io.Writer) (subject, bool) {
	decl, program := protocolNamed(root, name)
	if decl == nil {
		fmt.Fprintf(stderr, "oak protocol: %s declares no protocol %s\n", path, name)
		return subject{}, false
	}
	unread := fmt.Sprintf("oak protocol: %s does not check (%s): the invariants are those declared beside the protocol alone, and no other module, file or package was read for one\n", path, firstError(failure))
	inputs := &outpath.Inputs{}
	inputs.Add(outpath.Source, path)
	return subject{decl: decl, decls: compiler.ProtocolDeclarationsOf(program), theorems: compiler.InvariantTheorems(program, decl), read: inputs, origin: path, unread: unread}, true
}

// firstError is the code and the place of the first error a program was
// refused with, as a diagnostic prints them, or the failure's first line
// where it carries no diagnostic.
func firstError(failure error) string {
	var refused *compiler.DiagnosticError
	if errors.As(failure, &refused) {
		for _, d := range refused.Diagnostics {
			if d == nil {
				continue
			}
			switch {
			case d.File != "":
				return fmt.Sprintf("%s at %s:%d:%d", d.Code, d.File, d.Range.Start.Line+1, d.Range.Start.Character+1)
			case d.HasPosition():
				return fmt.Sprintf("%s at %d:%d", d.Code, d.Range.Start.Line+1, d.Range.Start.Character+1)
			}
			return d.Code
		}
	}
	line, _, _ := strings.Cut(strings.TrimSpace(failure.Error()), "\n")
	return line
}

// protocolAsWritten is the declaration of the elaborated program under the
// name its source gives it. The declaration of a protocol of a package
// that is not the root carries the package's internal name there
// (compiler.ProtocolName), and the module is the protocol's under the
// name its reader wrote.
func protocolAsWritten(decl *ast.ProtocolDeclaration) *ast.ProtocolDeclaration {
	written, name := *decl, *decl.Name
	name.Value = compiler.ProtocolName(decl)
	written.Name = &name
	return &written
}

// theoremAsWritten is a theorem of the elaborated program under the name
// its source gives it: a theorem of a package that is not the root has
// the package's internal name there.
func theoremAsWritten(theorem *ast.FunctionStatement) *ast.FunctionStatement {
	written, name := *theorem, *theorem.Name
	if _, member, internal := modules.Demangle(name.Value); internal && member != "" {
		name.Value = member
	}
	written.Name = &name
	return &written
}
