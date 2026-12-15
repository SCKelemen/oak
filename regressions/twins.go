package regressions

import (
	"fmt"
	"os"
	"path"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
)

// The twins (twins/README.md). Every other suite of this package compares
// two things that compute: a recorded result with a build, one lane with
// another. A defect that every lane shares passes all of them, and the
// front end is shared by every lane. What shows such a defect is a twin: a
// second program that the specification says means the same as the first,
// and gives another result.
//
// This file holds what needs no compiler: the list of the transformations,
// the programs that are given twins, and the formats of the recorded files.
// The transformations themselves read a program with the parser
// (twins_make_test.go).

const (
	// TwinsDir holds the suite's page and its recorded files, relative to
	// this package's directory.
	TwinsDir = "twins"
	// TwinLedgerFile lists the twins that are known not to give what their
	// original is recorded to give.
	TwinLedgerFile = TwinsDir + "/ledger.tsv"
	// TwinFindingsFile says, by hand, what the specification says about
	// the lines of the ledger.
	TwinFindingsFile = TwinsDir + "/findings.txt"
)

const (
	// envTwins turns the suite on: 1 holds every twin to the line the
	// result differential records for its original, update writes the
	// ledger again. With update the test that needs no compiler executable
	// writes the ledger's judgments again as well.
	envTwins = "OAK_REGRESSIONS_TWINS"
	// envTwinSeed draws the shuffles from another seed.
	envTwinSeed = "OAK_REGRESSIONS_TWINS_SEED"
)

// DefaultTwinSeed seeds the shuffles. A run with another seed
// (OAK_REGRESSIONS_TWINS_SEED) makes other shuffles and does not record.
const DefaultTwinSeed uint64 = 20261201

// The transformations, by the names the ledger and the subtests give them.
const (
	TwinRenameLocals  = "rename-locals"
	TwinRenamePackage = "rename-package"
	TwinReverse       = "reverse-declarations"
	TwinShuffle       = "shuffle-declarations"
	TwinLocalFunction = "unused-local-function"
	TwinLocalGeneric  = "unused-local-generic"
	TwinPackageUnused = "unused-package-function"
	TwinHoist         = "hoist-operand"
	TwinInline        = "inline-local"
	TwinAsMatch       = "conditional-as-match"
	TwinAsConditional = "match-as-conditional"
	TwinBlockTail     = "block-around-tail"
	TwinWhileLayout   = "while-by-indentation"
	TwinWhileBraces   = "while-in-braces"
	TwinRemoveUnused  = "remove-unused"
	TwinParentheses   = "parenthesize-operands"
	TwinRenameReorder = "rename-then-reorder"
	TwinAddReorder    = "add-then-reorder"
	TwinSplit         = "split-file"
	TwinDirectory     = "directory-of-one"
)

// The lanes a twin is put to. On the build lane it is built at the
// compiler's defaults and run, and held to the line the expected file
// records for its original. On the session lane it is read by `oak repl`,
// which is the interpreter, and `main()` is evaluated: the twin is held to
// what the session says of the original in the same run.
const (
	twinLaneBuild   = "build"
	twinLaneSession = "session"
)

// twinComposed are the transformations that are others applied one after
// the other, each to what the one before made. A step that does not apply
// is left out, and a twin is made when two or more apply.
var twinComposed = map[string][]string{
	TwinRenameReorder: {TwinRenamePackage, TwinRenameLocals, TwinReverse},
	TwinAddReorder:    {TwinLocalFunction, TwinLocalGeneric, TwinReverse},
}

// twinSampleOne is the share of the programs a composed transformation is
// applied to: one in so many, drawn from the seed and the program's path.
const twinSampleOne = 4

// twinSameTree are the transformations that write a program another way
// the specification calls the same tree, each with the share of the
// programs whose twin is built and run: one in so many, drawn from the
// seed and the program's path. Every program's twin is held to the tree of
// its original without a compiler (TestTwinsFiles), and what reads one
// tree twice has one thing to say, so a sample is built. The two that go
// from the longer spelling to the shorter apply to few programs of the
// differential, and each of those is built.
var twinSameTree = map[string]int{
	TwinAsMatch: twinSampleOne, TwinAsConditional: 1, TwinWhileLayout: twinSampleOne, TwinWhileBraces: 1, TwinParentheses: twinSampleOne,
}

// twinTransformation is one rewrite of a program that keeps its meaning.
type twinTransformation struct {
	// Name is what the ledger and a subtest call it.
	Name string
	// Does says what is rewritten.
	Does string
	// Keeps names the sections of the specification by which the rewrite
	// keeps the meaning of the program.
	Keeps string
}

// twinTransformations are the transformations of the suite, in the order
// they are applied and reported. twins/README.md has a row for each, which
// TestTwinsFiles holds to this list, and twins_make_test.go the rewrite.
var twinTransformations = []twinTransformation{
	{
		Name:  TwinRenameLocals,
		Does:  "Every name that only bodies declare (a binding, a parameter, the binder of a pattern, a function declared in a body) is spelled another way, wherever the program spells it.",
		Keeps: "`docs/spec/83-modules.md` sections 3.4 and 7; `docs/spec/10-syntax.md` section 3",
	},
	{
		Name:  TwinRenamePackage,
		Does:  "Every function and binding of the package is spelled another way, wherever the program spells it: but `main`, an export, a foreign function, a method, an operator, a kernel and a theorem.",
		Keeps: "`docs/spec/83-modules.md` sections 3.4 and 7",
	},
	{
		Name:  TwinReverse,
		Does:  "The declarations of the package stand in the reverse order. The package clause and the imports stay first, and the declarations that are not functions, types or interfaces keep their order among themselves.",
		Keeps: "`docs/spec/83-modules.md` section 2; `docs/spec/60-effects-allocation.md` section 10a",
	},
	{
		Name:  TwinShuffle,
		Does:  "The same, in an order drawn from the seed that is neither the source's nor its reverse.",
		Keeps: "`docs/spec/83-modules.md` section 2; `docs/spec/60-effects-allocation.md` section 10a",
	},
	{
		Name:  TwinLocalFunction,
		Does:  "A function that nothing calls is added for each function of the package that is not generic. Its body declares a function under that name, with the same signature and another body.",
		Keeps: "`docs/spec/10-syntax.md` section 3; `docs/spec/83-modules.md` section 2",
	},
	{
		Name:  TwinLocalGeneric,
		Does:  "The same for each generic function of the package.",
		Keeps: "`docs/spec/10-syntax.md` section 3; `docs/spec/20-types.md` section 11.2; `docs/spec/83-modules.md` section 2",
	},
	{
		Name:  TwinPackageUnused,
		Does:  "A function of the package that nothing calls is added under each name that only bodies declare functions under, with the signature of the first of them and another body.",
		Keeps: "`docs/spec/10-syntax.md` section 3; `docs/spec/83-modules.md` section 2",
	},
	{
		Name:  TwinHoist,
		Does:  "In each statement of a body, the call that is evaluated first below the statement's own expression is bound to a local on the line before, and the local stands in its place: a call whose result is a number or a `Bool`.",
		Keeps: "`docs/spec/10-syntax.md` section 3d",
	},
	{
		Name:  TwinInline,
		Does:  "The other way: a local that holds the result of such a call and is read once, as the first thing the next statement evaluates, is taken away, and the call stands where it was read.",
		Keeps: "`docs/spec/10-syntax.md` section 3d",
	},
	{
		Name:  TwinAsMatch,
		Does:  "Every conditional written with positional branches (`c ? a | b`, `c ? { ... }`) is written as the match on `true` and `false` it is sugar for. One tree: built for one program in four.",
		Keeps: "`docs/spec/10-syntax.md` section 3a",
	},
	{
		Name:  TwinAsConditional,
		Does:  "The other way: every match whose two arms are `true` and then `false` is written with positional branches. One tree, and few programs have one: each is built.",
		Keeps: "`docs/spec/10-syntax.md` section 3a",
	},
	{
		Name:  TwinBlockTail,
		Does:  "In each brace block of a body, the statements after the first are put in a block of their own: up to the block's last expression, from the last statement that declares a name it reads, and from the last `defer`, the last `try` and the last `barrier()` or shuffle of a kernel.",
		Keeps: "`docs/spec/10-syntax.md` section 4c",
	},
	{
		Name:  TwinWhileLayout,
		Does:  "Every `while` body in braces is written by indentation. One tree: built for one program in four.",
		Keeps: "`docs/spec/00-constitution.md`, \"Syntax equivalence\"; `docs/spec/10-syntax.md` section 4",
	},
	{
		Name:  TwinWhileBraces,
		Does:  "The other way: every `while` body written by indentation is put in braces. One tree, and few programs have one: each is built.",
		Keeps: "`docs/spec/00-constitution.md`, \"Syntax equivalence\"; `docs/spec/10-syntax.md` section 4",
	},
	{
		Name:  TwinRemoveUnused,
		Does:  "A declaration of a body whose name the program spells nowhere else is taken away: a function, or a binding whose initializer is a literal, a conversion of one, or absent.",
		Keeps: "`docs/spec/10-syntax.md` sections 2, 3 and 3d",
	},
	{
		Name:  TwinParentheses,
		Does:  "Every operand of an operator, every argument of a call and every index is put in parentheses, but one that begins its line. One tree: built for one program in four.",
		Keeps: "`docs/spec/20-types.md` section 11.3, \"Grouping and evaluation order are semantics\"; `docs/spec/10-syntax.md` sections 3b, 4a and 15",
	},
	{
		Name:  TwinRenameReorder,
		Does:  "Two together, for one program in four drawn from the seed: the names of the package and of the bodies are spelled another way, and then the declarations stand in the reverse order.",
		Keeps: "The sections of `rename-package`, `rename-locals` and `reverse-declarations`",
	},
	{
		Name:  TwinSplit,
		Does:  "The file is cut in two files of one package, built as a directory: the second holds the declarations after the middle, which are functions, types and interfaces, in the order they had. Both begin with the package clause.",
		Keeps: "`docs/spec/83-modules.md` section 2",
	},
	{
		Name:  TwinAddReorder,
		Does:  "Two together, for one program in four drawn from the seed: the unused functions of `unused-local-function` and `unused-local-generic` are added, and then the declarations stand in the reverse order.",
		Keeps: "The sections of `unused-local-function`, `unused-local-generic` and `reverse-declarations`",
	},
	{
		Name:  TwinDirectory,
		Does:  "Nothing is rewritten. The file stands alone in a directory, under its own name, and the directory is built where the file was.",
		Keeps: "`docs/spec/83-modules.md` section 2; `docs/spec/115-tooling.md` section 1",
	},
}

// twinTransformationNamed returns the place of a transformation in the
// list, or -1.
func twinTransformationNamed(name string) int {
	return slices.IndexFunc(twinTransformations, func(t twinTransformation) bool { return t.Name == name })
}

// twinPrograms returns the programs of the result differential that are
// given twins, and for every other program that the expected file records
// as built, why it is given none. dir is this package's directory.
//
// A twin is held to the line of its original, so the original is a program
// that builds and ends. A program that stands in a module is built in a
// copy of the module (twinModule).
func twinPrograms(dir string, expected Expected) (programs []string, without map[string]string, err error) {
	without = map[string]string{}
	for _, result := range expected.Results {
		if result.Status != StatusBuilt {
			continue
		}
		if result.Exit == EndTimeout {
			without[result.Path] = "it does not end: there is no result to hold a twin to"
			continue
		}
		_, why, err := twinModuleOf(dir, result.Path)
		switch {
		case err != nil:
			return nil, nil, err
		case why != "":
			without[result.Path] = why
		default:
			programs = append(programs, result.Path)
		}
	}
	return programs, without, nil
}

// twinModule is the module a program stands in: the directory of its
// manifest and the directories the manifest replaces dependencies with, as
// paths relative to this package's directory, with slashes. A twin of the
// program is built in a copy of those directories, beside one another as
// they are, with the program's file rewritten.
type twinModule struct {
	Root   string
	Beside []string
}

// twinModuleOf returns the module a program stands in, or nil when it
// stands in none. why says, for a module the suite does not copy, what the
// manifest holds that it does not follow: a dependency replaced by a
// directory that is not beside the module, or one whose own manifest
// replaces another.
func twinModuleOf(dir, program string) (module *twinModule, why string, err error) {
	for at := path.Dir(program); at != "." && at != "/"; at = path.Dir(at) {
		manifest, err := os.ReadFile(filepath.Join(dir, filepath.FromSlash(at), "oak.mod"))
		if os.IsNotExist(err) {
			continue
		}
		if err != nil {
			return nil, "", err
		}
		module = &twinModule{Root: at}
		for _, line := range strings.Split(string(manifest), "\n") {
			fields := strings.Fields(line)
			if len(fields) == 0 || fields[0] != "replace" {
				continue
			}
			name, isBeside := "", false
			if len(fields) == 4 && fields[2] == "=>" {
				name, isBeside = strings.CutPrefix(fields[3], "../")
			}
			if !isBeside || name == "" || name == ".." || strings.Contains(name, "/") {
				return nil, "its module replaces a dependency by a directory that is not beside it: " + strings.TrimSpace(line), nil
			}
			beside := path.Join(path.Dir(at), name)
			replaced, err := os.ReadFile(filepath.Join(dir, filepath.FromSlash(beside), "oak.mod"))
			if err != nil {
				return nil, "", err
			}
			if strings.Contains(string(replaced), "\nreplace ") || strings.HasPrefix(string(replaced), "replace ") {
				return nil, "a dependency of its module replaces another: " + beside, nil
			}
			module.Beside = append(module.Beside, beside)
		}
		return module, "", nil
	}
	return nil, "", nil
}

// twinOutcome writes what a program did for the ledger: "built 7
// e3b0c44298" (the status, how the program ended and the digest of what it
// printed, as the expected file has them), "refused-oak OAK-T0501" with the
// first code of the refusal, "refused-c".
func twinOutcome(result Result, code string) string {
	switch {
	case result.Status == StatusBuilt:
		return strings.Join([]string{result.Status, result.Exit, result.Digest}, " ")
	case code != "":
		return result.Status + " " + code
	}
	return result.Status
}

// twinNoVerdict starts the outcome of a twin the compiler neither built
// nor refused: "no-verdict exit:70", "no-verdict signal:SIGSEGV". The
// compiler failing on a program is a result here, since the program's twin
// was built.
const twinNoVerdict = "no-verdict"

// twinSessionRefused starts what the session lane has for a twin one of
// whose declarations the session did not take: "refused-session
// OAK-P1001", with the first code it reported. What the session then says
// of `main()` follows from that, and is not recorded.
const twinSessionRefused = "refused-session"

// twinLine is one line of the ledger: a twin that does not give what its
// original is recorded to give.
type twinLine struct {
	// Program is the original's path in the expected file, Transformation
	// the name of the rewrite, and Lane the lane the two were put to.
	Program, Transformation, Lane string
	// Recorded is what the original gives and Gave what the twin did. On
	// the build lane Recorded is the original's line of the expected file,
	// and both are written as twinOutcome writes them. On the session lane
	// both are what the session answered (twinAnswer).
	Recorded, Gave string
	// Where is the section of the specification that says the two mean
	// the same, Owner who the line goes to, and Finding the block of the
	// findings file the two come from. A line no finding claims has "?"
	// in each.
	Where, Owner, Finding string
}

func (l twinLine) key() string { return l.Program + "\t" + l.Transformation + "\t" + l.Lane }

// twinLedger is the ledger file.
type twinLedger struct {
	// Host and Seed are the host and the seed the lines were recorded
	// with.
	Host  string
	Seed  uint64
	Lines []twinLine
}

func (l twinLedger) line(program, transformation, lane string) (twinLine, bool) {
	for _, line := range l.Lines {
		if line.Program == program && line.Transformation == transformation && line.Lane == lane {
			return line, true
		}
	}
	return twinLine{}, false
}

const twinLedgerHeader = `# The twins: the programs that do not give what the result differential
# records for them, or what the session says of them, when they are
# rewritten in a way that keeps their meaning (README.md). Written by
# OAK_REGRESSIONS_TWINS=update and never edited by hand. What the
# specification says comes from findings.txt, which is.
`

// twinLineOrder orders two lines: by program, then by the place of the
// transformation in the list, then by lane.
func twinLineOrder(a, b twinLine) int {
	if order := strings.Compare(a.Program, b.Program); order != 0 {
		return order
	}
	if order := twinTransformationNamed(a.Transformation) - twinTransformationNamed(b.Transformation); order != 0 {
		return order
	}
	return strings.Compare(a.Lane, b.Lane)
}

// formatTwinLedger renders the ledger, its lines in the order of the
// programs and then of the transformations.
func formatTwinLedger(ledger twinLedger) []byte {
	lines := slices.Clone(ledger.Lines)
	slices.SortFunc(lines, twinLineOrder)
	var text strings.Builder
	text.WriteString(twinLedgerHeader)
	fmt.Fprintf(&text, "# host: %s\n# seed: %d\n", ledger.Host, ledger.Seed)
	text.WriteString("# program\ttransformation\tlane\toriginal\ttwin\twhere\towner\tfinding\n")
	for _, line := range lines {
		fmt.Fprintf(&text, "%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n", line.Program, line.Transformation, line.Lane, line.Recorded, line.Gave, line.Where, line.Owner, line.Finding)
	}
	return []byte(text.String())
}

// parseTwinLedger reads the ledger file.
func parseTwinLedger(text []byte) (twinLedger, error) {
	ledger := twinLedger{Seed: DefaultTwinSeed}
	seen := map[string]int{}
	for number, line := range strings.Split(strings.TrimRight(string(text), "\n"), "\n") {
		number++
		switch {
		case strings.HasPrefix(line, "# host: "):
			ledger.Host = strings.TrimPrefix(line, "# host: ")
			continue
		case strings.HasPrefix(line, "# seed: "):
			seed, err := strconv.ParseUint(strings.TrimPrefix(line, "# seed: "), 10, 64)
			if err != nil {
				return twinLedger{}, fmt.Errorf("%s:%d: the seed is not a number", TwinLedgerFile, number)
			}
			ledger.Seed = seed
			continue
		case line == "" || strings.HasPrefix(line, "#"):
			continue
		}
		fields := strings.Split(line, "\t")
		if len(fields) == 7 {
			// A line written before the suite had lanes is of the build
			// lane: a branch that took such a ledger in is read, and the
			// next update writes it with its lanes.
			fields = slices.Insert(fields, 2, twinLaneBuild)
		}
		if len(fields) != 8 {
			return twinLedger{}, fmt.Errorf("%s:%d: want program, transformation, lane, original, twin, where, owner and finding, separated by tabs", TwinLedgerFile, number)
		}
		entry := twinLine{fields[0], fields[1], fields[2], fields[3], fields[4], fields[5], fields[6], fields[7]}
		switch {
		case !strings.HasSuffix(entry.Program, ".oak") || path.Clean(entry.Program) != entry.Program:
			return twinLedger{}, fmt.Errorf("%s:%d: %q is not the path of a program", TwinLedgerFile, number, entry.Program)
		case twinTransformationNamed(entry.Transformation) < 0:
			return twinLedger{}, fmt.Errorf("%s:%d: %q is not a transformation of the suite", TwinLedgerFile, number, entry.Transformation)
		case entry.Lane != twinLaneBuild && entry.Lane != twinLaneSession:
			return twinLedger{}, fmt.Errorf("%s:%d: %q is not a lane: %s or %s", TwinLedgerFile, number, entry.Lane, twinLaneBuild, twinLaneSession)
		case entry.Recorded == entry.Gave:
			return twinLedger{}, fmt.Errorf("%s:%d: the twin gave what the original gives for %s: the line records no difference", TwinLedgerFile, number, entry.Program)
		case entry.Lane == twinLaneBuild && !strings.HasPrefix(entry.Recorded, StatusBuilt+" "):
			return twinLedger{}, fmt.Errorf("%s:%d: %s is recorded as %q, and only a program that builds is given twins", TwinLedgerFile, number, entry.Program, entry.Recorded)
		}
		if first, twice := seen[entry.key()]; twice {
			return twinLedger{}, fmt.Errorf("%s:%d: the same twin of %s as line %d", TwinLedgerFile, number, entry.Program, first)
		}
		seen[entry.key()] = number
		ledger.Lines = append(ledger.Lines, entry)
	}
	return ledger, nil
}

// twinFinding is one block of the findings file: what the specification
// says about some lines of the ledger. It is written by hand, and it is
// the only part of the suite's records that is.
type twinFinding struct {
	// Name labels the finding in the ledger's lines.
	Name string
	// Transformations are the rewrites whose differences it is about.
	Transformations []string
	// Programs, when any is stated, are the programs it is about: a path,
	// or the beginning of paths when it ends in "/".
	Programs []string
	// Gave, when any is stated, are beginnings of what a twin of the
	// finding gave: "refused-oak OAK-T0501", "built".
	Gave []string
	// Lanes, when any is stated, are the lanes it is about.
	Lanes []string
	// ByHand, when it is stated, says why no twin shows the finding: it
	// was found by hand where a transformation was written, the suite
	// keeps its twins off it, and it names no transformation and claims
	// no line.
	ByHand string
	// Where is the section of the specification that says the twin means
	// what the original means.
	Where string
	// Owner is who the finding goes to, and Text the account of it.
	Owner, Text string
}

// claims reports whether a line of the ledger belongs to the finding. A
// finding about a transformation is also about the twins that apply it
// with others (twinComposed).
func (f twinFinding) claims(line twinLine) bool {
	about := slices.Contains(f.Transformations, line.Transformation)
	for _, step := range twinComposed[line.Transformation] {
		about = about || slices.Contains(f.Transformations, step)
	}
	if !about {
		return false
	}
	program := len(f.Programs) == 0
	for _, pattern := range f.Programs {
		program = program || line.Program == pattern || (strings.HasSuffix(pattern, "/") && strings.HasPrefix(line.Program, pattern))
	}
	gave := len(f.Gave) == 0
	for _, begins := range f.Gave {
		gave = gave || line.Gave == begins || strings.HasPrefix(line.Gave, begins+" ")
	}
	return program && gave && (len(f.Lanes) == 0 || slices.Contains(f.Lanes, line.Lane))
}

// parseTwinFindings reads the findings file: blocks separated by blank
// lines, each `key: value` lines and then text.
func parseTwinFindings(text []byte) ([]twinFinding, error) {
	var findings []twinFinding
	var current *twinFinding
	flush := func() error {
		if current == nil {
			return nil
		}
		f := *current
		current = nil
		switch {
		case f.ByHand != "" && len(f.Transformations)+len(f.Programs)+len(f.Gave)+len(f.Lanes) != 0:
			return fmt.Errorf("%s: the finding %s was found by hand, and no twin shows it: it names no transformation, program, lane or result", TwinFindingsFile, f.Name)
		case f.ByHand == "" && len(f.Transformations) == 0:
			return fmt.Errorf("%s: the finding %s names no transformation", TwinFindingsFile, f.Name)
		case f.Where == "" || f.Owner == "" || strings.TrimSpace(f.Text) == "":
			return fmt.Errorf("%s: the finding %s needs where, owner and a sentence that says what is wrong", TwinFindingsFile, f.Name)
		}
		for _, transformation := range f.Transformations {
			if twinTransformationNamed(transformation) < 0 {
				return fmt.Errorf("%s: the finding %s names the transformation %s, which is not one", TwinFindingsFile, f.Name, transformation)
			}
		}
		for _, lane := range f.Lanes {
			if lane != twinLaneBuild && lane != twinLaneSession {
				return fmt.Errorf("%s: the finding %s names the lane %s, which is not one", TwinFindingsFile, f.Name, lane)
			}
		}
		for _, other := range findings {
			if other.Name == f.Name {
				return fmt.Errorf("%s: two findings are named %s", TwinFindingsFile, f.Name)
			}
		}
		f.Text = strings.TrimSpace(f.Text)
		findings = append(findings, f)
		return nil
	}
	for number, line := range strings.Split(string(text), "\n") {
		number++
		if strings.HasPrefix(line, "#") {
			continue
		}
		if strings.TrimSpace(line) == "" {
			if err := flush(); err != nil {
				return nil, err
			}
			continue
		}
		key, value, isField := strings.Cut(line, ": ")
		if current == nil {
			name := strings.TrimSpace(value)
			if !isField || key != "finding" || name == "" || name == unjudged || strings.ContainsAny(name, " \t") {
				return nil, fmt.Errorf("%s:%d: a block starts with `finding: <name>`, a name without spaces", TwinFindingsFile, number)
			}
			current = &twinFinding{Name: name}
			continue
		}
		value = strings.TrimSpace(value)
		switch {
		case isField && key == "transformation":
			current.Transformations = append(current.Transformations, value)
		case isField && key == "program":
			current.Programs = append(current.Programs, value)
		case isField && key == "gave":
			current.Gave = append(current.Gave, value)
		case isField && key == "lane":
			current.Lanes = append(current.Lanes, value)
		case isField && key == "by hand" && value != "":
			current.ByHand = value
		case isField && key == "where":
			current.Where = value
		case isField && key == "owner":
			current.Owner = value
		default:
			current.Text += line + "\n"
		}
	}
	if err := flush(); err != nil {
		return nil, err
	}
	return findings, nil
}

// judgeTwinLine fills the fields of a line that say where the
// specification gives the twin its meaning and who the line goes to, from
// the first finding that claims the line. A line no finding claims is left
// unjudged.
func judgeTwinLine(line twinLine, findings []twinFinding) twinLine {
	line.Where, line.Owner, line.Finding = unjudged, unjudged, unjudged
	for _, finding := range findings {
		if finding.claims(line) {
			line.Where, line.Owner, line.Finding = finding.Where, finding.Owner, finding.Name
			return line
		}
	}
	return line
}
