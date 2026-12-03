package regressions

import (
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"slices"
	"strings"
)

// The catalog sweep (catalog/README.md) holds one generated program for
// every member of the two libraries the compiler knows by a catalog: the
// portable vector operations of `simd` (docs/spec/93-simd.md) and the
// instruction functions and machine operations of `arm64`
// (docs/spec/92-ffi.md section 3, 95-aarch64-barriers.md to
// 100-aarch64-control-transfer.md). The value differential compares the
// lanes on the builtin operations on scalars and leaves the vectors out;
// the census of instruction forms (asm/census) lists what the library and
// the corpus happen to call. The sweep is what both lack: every member,
// on every lane, and under the census.
//
// This file holds what needs no compiler and no test: the names of the
// suite's files, the table of members and the programs' places. The
// census reads the programs through it.

const (
	// CatalogDir holds the suite's page and its recorded files, relative
	// to this package's directory.
	CatalogDir = "catalog"
	// CatalogMembersFile lists the members of the two catalogs, each with
	// its signature: written from the type checker's own tables and held
	// to them by a test of the checker's package.
	CatalogMembersFile = CatalogDir + "/members.tsv"
	// CatalogSweepFile says what the suite does with each member: its
	// kind, whether its program is run and why not, and the value the
	// program gives.
	CatalogSweepFile = CatalogDir + "/sweep.tsv"
	// CatalogProgramsDir holds the generated programs, one for a member:
	// <library>/<member>.oak.
	CatalogProgramsDir = CatalogDir + "/programs"
	// CatalogLedgerFile lists the lanes that are known to differ on a
	// member, each with what the lane does and the finding that says what
	// is right; CatalogFindingsFile holds the findings, by hand.
	CatalogLedgerFile   = CatalogDir + "/ledger.tsv"
	CatalogFindingsFile = CatalogDir + "/findings.txt"
	// CatalogLawsDir holds laws of the members with a parameter, written
	// by hand: true ones and false neighbors of them, which a prover
	// settles by its lowering to terms. CatalogLawsFile records what each
	// mode of `oak prove` says of each.
	CatalogLawsDir  = CatalogDir + "/laws"
	CatalogLawsFile = CatalogDir + "/laws.tsv"
)

// CatalogFalseLaw starts the name of a law that is false.
const CatalogFalseLaw = "f_"

// The libraries the compiler knows by a catalog of members.
const (
	LibrarySimd  = "simd"
	LibraryArm64 = "arm64"
)

// A CatalogMember is one member of a catalog as the type checker declares
// it: a function of the library with the types of its parameters and of
// its result, each spelled as the checker spells a type.
type CatalogMember struct {
	Library, Name string
	Parameters    []string
	Result        string
}

// Qualified is the member as a program names it: `simd.add_u32x4`.
func (m CatalogMember) Qualified() string { return m.Library + "." + m.Name }

// Signature is the member's type: `(simd.U32x4, simd.U32x4) -> simd.U32x4`.
func (m CatalogMember) Signature() string {
	return "(" + strings.Join(m.Parameters, ", ") + ") -> " + m.Result
}

// catalogMembersHeader is the first lines of the table of members.
const catalogMembersHeader = `# The members of the simd and arm64 catalogs, as the type checker declares
# them (typechecker.simdOps, typechecker.arm64Intrinsics), each with its
# signature (regressions/catalog/README.md). Written by
#   OAK_REGRESSIONS_CATALOG=update go test ./typechecker -run '^TestLibraryCatalogs$' -count=1
# and never by hand.
#
# library	member	signature
`

// FormatCatalogMembers is the text of the table of members, sorted by
// library and then by name.
func FormatCatalogMembers(members []CatalogMember) []byte {
	sorted := slices.Clone(members)
	slices.SortFunc(sorted, func(a, b CatalogMember) int { return strings.Compare(a.Qualified(), b.Qualified()) })
	var text strings.Builder
	text.WriteString(catalogMembersHeader)
	for _, member := range sorted {
		fmt.Fprintf(&text, "%s\t%s\t%s\n", member.Library, member.Name, member.Signature())
	}
	return []byte(text.String())
}

// ParseCatalogMembers reads the table of members. It refuses a line that
// is not three fields, a library that has no catalog, a signature that is
// not `(types) -> type`, a member listed twice and lines out of order: the
// table is only ever written by FormatCatalogMembers.
func ParseCatalogMembers(name string, text []byte) ([]CatalogMember, error) {
	var members []CatalogMember
	for number, row := range strings.Split(string(text), "\n") {
		if row == "" || strings.HasPrefix(row, "#") {
			continue
		}
		fields := strings.Split(row, "\t")
		if len(fields) != 3 {
			return nil, fmt.Errorf("%s:%d: want library, member and signature, separated by tabs", name, number+1)
		}
		member := CatalogMember{Library: fields[0], Name: fields[1]}
		if member.Library != LibrarySimd && member.Library != LibraryArm64 {
			return nil, fmt.Errorf("%s:%d: %q is not a library with a catalog (%s, %s)", name, number+1, member.Library, LibrarySimd, LibraryArm64)
		}
		parameters, result, isSignature := strings.Cut(fields[2], ") -> ")
		if !isSignature || !strings.HasPrefix(parameters, "(") || result == "" || member.Name == "" {
			return nil, fmt.Errorf("%s:%d: %q is not a member and its signature, `(types) -> type`", name, number+1, row)
		}
		if parameters = parameters[1:]; parameters != "" {
			member.Parameters = splitTypes(parameters)
		}
		member.Result = result
		if n := len(members); n > 0 && strings.Compare(members[n-1].Qualified(), member.Qualified()) >= 0 {
			return nil, fmt.Errorf("%s:%d: %s does not come after %s: the members are sorted and each is listed once", name, number+1, member.Qualified(), members[n-1].Qualified())
		}
		members = append(members, member)
	}
	return members, nil
}

// splitTypes splits the types of a parameter list at the commas outside
// brackets: the type of a register handle is spelled with one inside
// (`arm64.MMIO[u32,read-only]`).
func splitTypes(list string) []string {
	var types []string
	depth, start := 0, 0
	for i, r := range list {
		switch r {
		case '[':
			depth++
		case ']':
			depth--
		case ',':
			if depth == 0 {
				types = append(types, strings.TrimSpace(list[start:i]))
				start = i + 1
			}
		}
	}
	return append(types, strings.TrimSpace(list[start:]))
}

// LoadCatalogMembers reads the table of members of the suite in dir, the
// suite's directory.
func LoadCatalogMembers(dir string) ([]CatalogMember, error) {
	path := filepath.Join(dir, filepath.Base(CatalogMembersFile))
	text, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	return ParseCatalogMembers(path, text)
}

// A CatalogProgram is one generated program of the suite.
type CatalogProgram struct {
	// Name is the program's path under the programs directory, with
	// slashes and without the .oak suffix: "simd/add_u32x4".
	Name string
	// Path is the source file.
	Path string
	// Library and Member name the member the program is for.
	Library, Member string
	// Other is "" for the program of a member, and for a second program of
	// the member what it does otherwise: "part" for the load through a
	// part of a view.
	Other string
}

// Key is the program as the suite's tables name it: the member as a
// program names it, and for a second program a dash and what it does
// otherwise: `simd.add_u32x4`, `simd.load_u32x4-part`.
func (p CatalogProgram) Key() string { return catalogKey(p.Library, p.Member, p.Other) }

// catalogKey is the key of a program of a member.
func catalogKey(library, member, other string) string {
	if other == "" {
		return library + "." + member
	}
	return library + "." + member + "-" + other
}

// CatalogPrograms lists the programs of the suite in dir, the suite's
// directory, sorted by name. A file that is not <library>/<member>.oak, or
// <library>/<member>-<other>.oak for a second program of a member, is an
// error: the programs are generated.
func CatalogPrograms(dir string) ([]CatalogProgram, error) {
	root := filepath.Join(dir, filepath.Base(CatalogProgramsDir))
	var programs []CatalogProgram
	err := filepath.WalkDir(root, func(path string, entry fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if entry.IsDir() {
			return nil
		}
		relative, err := filepath.Rel(root, path)
		if err != nil {
			return err
		}
		name, isOak := strings.CutSuffix(filepath.ToSlash(relative), ".oak")
		library, member, isMember := strings.Cut(name, "/")
		if !isOak || !isMember || strings.Contains(member, "/") || (library != LibrarySimd && library != LibraryArm64) {
			return fmt.Errorf("%s is not a program of the catalog sweep: a program is <library>/<member>.oak", path)
		}
		// No member's name holds a dash.
		member, other, _ := strings.Cut(member, "-")
		programs = append(programs, CatalogProgram{Name: name, Path: path, Library: library, Member: member, Other: other})
		return nil
	})
	if err != nil {
		return nil, err
	}
	slices.SortFunc(programs, func(a, b CatalogProgram) int { return strings.Compare(a.Name, b.Name) })
	return programs, nil
}

// A CatalogKnown is one line of the ledger of the sweep: a lane that is
// known to differ on a program.
type CatalogKnown struct {
	// Member is the program's key (CatalogProgram.Key), which is the
	// member as a program names it but for a member's second program, and
	// Lane the lane.
	Member, Lane string
	// Says starts what the lane's difference reads as: the lane is held to
	// differing in this way, and a lane that differs otherwise, or agrees,
	// fails the suite.
	Says string
	// Finding names the block of the findings file that says what is
	// right.
	Finding string
}

// ParseCatalogLedger reads the ledger. It refuses a line that is not four
// fields, a line with an empty field, and a member and lane listed twice.
func ParseCatalogLedger(name string, text []byte) ([]CatalogKnown, error) {
	var known []CatalogKnown
	listed := map[string]bool{}
	for number, row := range strings.Split(string(text), "\n") {
		if row == "" || strings.HasPrefix(row, "#") {
			continue
		}
		fields := strings.Split(row, "\t")
		if len(fields) != 4 || slices.Contains(fields, "") {
			return nil, fmt.Errorf("%s:%d: want member, lane, what the lane does and finding, separated by tabs", name, number+1)
		}
		line := CatalogKnown{Member: fields[0], Lane: fields[1], Says: fields[2], Finding: fields[3]}
		if key := line.Member + " " + line.Lane; listed[key] {
			return nil, fmt.Errorf("%s:%d: the %s lane of %s is listed twice", name, number+1, line.Lane, line.Member)
		} else {
			listed[key] = true
		}
		known = append(known, line)
	}
	return known, nil
}

// LoadCatalogLedger reads the ledger of the suite in dir, the suite's
// directory.
func LoadCatalogLedger(dir string) ([]CatalogKnown, error) {
	path := filepath.Join(dir, filepath.Base(CatalogLedgerFile))
	text, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	return ParseCatalogLedger(path, text)
}

// CatalogLaneNative is the lane of the native backend: the one lane of
// the sweep that the census of instruction forms shares, since a program
// the native build refuses is one the census cannot lower.
const CatalogLaneNative = "native"

// A CatalogFinding is one block of the findings file: the account of why
// some lines of the ledger differ and what is right.
type CatalogFinding struct {
	Name string
	// Members and Lane are what the finding's lines are about.
	Members []string
	Lane    string
	// Right names the lane whose outcome is the right one, Where the
	// section of the specification that says so, and Owner who the finding
	// goes to.
	Right, Where, Owner string
	// Account is the finding in sentences.
	Account string
}

// ParseCatalogFindings reads the findings file: blocks separated by blank
// lines, each a run of `key: value` lines that starts with `finding:` and
// then the account. It refuses a block without a name, a member, a lane,
// a right lane, a section, an owner or an account, and a name used twice.
func ParseCatalogFindings(name string, text []byte) ([]CatalogFinding, error) {
	var findings []CatalogFinding
	named := map[string]bool{}
	for _, block := range strings.Split(string(text), "\n\n") {
		var finding CatalogFinding
		var account []string
		for _, line := range strings.Split(block, "\n") {
			if strings.HasPrefix(line, "#") || line == "" {
				continue
			}
			key, value, isField := strings.Cut(line, ": ")
			if len(account) != 0 || !isField {
				account = append(account, line)
				continue
			}
			switch key {
			case "finding":
				finding.Name = value
			case "member":
				finding.Members = append(finding.Members, value)
			case "lane":
				finding.Lane = value
			case "right":
				finding.Right = value
			case "where":
				finding.Where = value
			case "owner":
				finding.Owner = value
			default:
				account = append(account, line)
			}
		}
		if finding.Name == "" && len(finding.Members) == 0 && len(account) == 0 {
			continue
		}
		finding.Account = strings.Join(account, "\n")
		if finding.Name == "" || len(finding.Members) == 0 || finding.Lane == "" || finding.Right == "" || finding.Where == "" || finding.Owner == "" || finding.Account == "" {
			return nil, fmt.Errorf("%s: the finding %q lacks a name, a member, a lane, the lane that is right, the section that says so, an owner or an account", name, finding.Name)
		}
		if named[finding.Name] {
			return nil, fmt.Errorf("%s: two findings are named %s", name, finding.Name)
		}
		named[finding.Name] = true
		findings = append(findings, finding)
	}
	return findings, nil
}
