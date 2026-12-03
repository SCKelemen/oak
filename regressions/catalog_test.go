package regressions

import (
	"bytes"
	"io/fs"
	"math"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/target"
	"github.com/SCKelemen/oak/typechecker"
)

// envCatalog turns the lanes of the catalog sweep on: 1 runs every
// program on every lane and holds the lanes to the recorded file, update
// writes the recorded files again. With update the tests that need no
// compiler executable write what they hold as well: the programs and the
// table of the sweep.
const envCatalog = "OAK_REGRESSIONS_CATALOG"

// catalogPlans reads the table of members and makes the plan of each.
func catalogPlans(t testing.TB) []CatalogPlan {
	t.Helper()
	members, err := LoadCatalogMembers(CatalogDir)
	if err != nil {
		t.Fatal(err)
	}
	if len(members) == 0 {
		t.Fatalf("%s lists no member", CatalogMembersFile)
	}
	plans, err := PlanCatalog(members)
	if err != nil {
		t.Fatal(err)
	}
	return plans
}

// TestCatalogFiles holds the files of the catalog sweep to each other and
// to the suite, without a compiler executable: there is a program for
// every member of the table of members (which a test of the type checker
// holds to its catalogs) and no other file; each program and the table of
// the sweep are as the suite writes them; and the type checker accepts
// every program. With OAK_REGRESSIONS_CATALOG=update it writes the
// programs and the table instead.
func TestCatalogFiles(t *testing.T) {
	plans := catalogPlans(t)
	update := os.Getenv(envCatalog) == "update"
	planned := map[string]bool{}
	wrote := 0
	for _, plan := range plans {
		planned[plan.Name()] = true
		path := filepath.Join(CatalogProgramsDir, filepath.FromSlash(plan.Name())+".oak")
		recorded, err := os.ReadFile(path)
		switch {
		case err == nil && string(recorded) == plan.Source:
		case update:
			if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
				t.Fatal(err)
			}
			if err := os.WriteFile(path, []byte(plan.Source), 0o644); err != nil {
				t.Fatal(err)
			}
			wrote++
		case err != nil:
			t.Errorf("%s has no program: %v", plan.Key(), err)
		default:
			t.Errorf("%s is not as the suite writes it: a program is generated and never edited by hand", path)
		}
	}
	programs, err := CatalogPrograms(CatalogDir)
	if err != nil {
		t.Fatal(err)
	}
	for _, program := range programs {
		if planned[program.Name] {
			continue
		}
		if !update {
			t.Errorf("%s is the program of no member of %s", program.Path, CatalogMembersFile)
			continue
		}
		if err := os.Remove(program.Path); err != nil {
			t.Fatal(err)
		}
		wrote++
	}
	sweep := FormatCatalogSweep(plans)
	switch recorded, err := os.ReadFile(CatalogSweepFile); {
	case err == nil && bytes.Equal(recorded, sweep):
	case update:
		if err := os.WriteFile(CatalogSweepFile, sweep, 0o644); err != nil {
			t.Fatal(err)
		}
		wrote++
	default:
		t.Errorf("%s is not as the suite writes it (%v)", CatalogSweepFile, err)
	}
	if t.Failed() {
		t.Fatalf("the files of the catalog sweep are not the suite's. When a catalog changed, write them again and run the sweep (catalog/README.md, \"When a catalog changes\"):\n  %s=update go test ./regressions -run '^TestCatalogFiles$' -count=1", envCatalog)
	}
	if update {
		t.Logf("wrote %d files of the catalog sweep", wrote)
	}

	// The checker accepts every program, a kernel is a function of the
	// program, and the member is known to the library it is called from.
	kinds := map[string]int{}
	run, kernels, members := 0, 0, 0
	keys := map[string]bool{}
	for _, plan := range plans {
		if keys[plan.Key()] {
			t.Errorf("two programs are named %s", plan.Key())
		}
		keys[plan.Key()] = true
		if plan.Other == "" {
			members++
			kinds[plan.Kind]++
		}
		kernels += len(plan.Kernels)
		if plan.NotRun == "" {
			run++
		}
		if !slices.Contains(CatalogKinds, plan.Kind) {
			t.Errorf("%s is of the kind %q, which is not one", plan.Member.Qualified(), plan.Kind)
		}
		if !typechecker.KnownLibraryMember(plan.Member.Library, plan.Member.Name) {
			t.Errorf("the type checker knows no %s", plan.Member.Qualified())
		}
		if len(plan.Kernels) == 0 || plan.Rows == 0 {
			t.Errorf("%s: the program has %d kernels and makes %d calls", plan.Member.Qualified(), len(plan.Kernels), plan.Rows)
		}
		for _, kernel := range plan.Kernels {
			if !strings.HasPrefix(kernel, CatalogKernelPrefix) || !strings.Contains(plan.Source, "\n"+kernel+": (") {
				t.Errorf("%s: the kernel %s is not a function of the program whose name starts with %s", plan.Member.Qualified(), kernel, CatalogKernelPrefix)
			}
		}
		if calls := strings.Count(plan.Source, plan.Member.Qualified()+"("); calls < len(plan.Kernels) && plan.Member.Name != "count" {
			t.Errorf("%s: the program calls the member %d times in %d kernels", plan.Member.Qualified(), calls, len(plan.Kernels))
		}
		valued := strings.HasPrefix(plan.Kind, "simd-") || plan.Kind == KindInstruction || plan.Kind == KindVectorInstruction
		if plan.Machine == valued || plan.Machine && plan.Value != catalogMachineValue {
			t.Errorf("%s: a member is a machine operation, whose program gives %d, or a member with a value on every lane, by its kind (%s)", plan.Member.Qualified(), catalogMachineValue, plan.Kind)
		}
		if !plan.Machine && plan.NotRun != "" {
			t.Errorf("%s has a value on every lane, and its program is not run: %s", plan.Member.Qualified(), plan.NotRun)
		}
		if _, err := compiler.New().WithSource(plan.Name()+".oak", plan.Source).WithTarget(target.Host()).Check().Get(); err != nil {
			t.Errorf("%s: the type checker refuses the program:\n%v", plan.Member.Qualified(), err)
		}
	}
	var counts []string
	for _, kind := range CatalogKinds {
		counts = append(counts, kind+" "+strconv.Itoa(kinds[kind]))
	}
	t.Logf("%d members and %d programs, %d of them a member's second program; %d kernels; %d programs are run and %d are not; the members by kind: %s", members, len(plans), len(plans)-members, kernels, run, len(plans)-run, strings.Join(counts, ", "))

	// What the standard library and the corpus call of the catalogs today,
	// by the spelling of their sources: the census of instruction forms
	// is as wide as these calls, and the sweep is what covers the rest.
	for _, from := range []struct{ what, dir string }{{"the standard library", "../stdlib"}, {"the regression corpus", "cases"}} {
		called := catalogCalls(t, from.dir)
		var spelled []string
		for _, plan := range plans {
			if plan.Other == "" && called[plan.Member.Qualified()] {
				spelled = append(spelled, plan.Member.Qualified())
			}
		}
		t.Logf("%s spells a call of %d of the %d members: %s", from.what, len(spelled), members, strings.Join(spelled, " "))
	}
}

// libraryCall matches a call spelled as a member of a library with a
// catalog.
var libraryCall = regexp.MustCompile(`\b(simd|arm64)\.([a-z][a-z0-9_]*)\(`)

// catalogCalls are the members of the catalogs that the Oak sources under
// dir spell a call of. It is the spelling: a program may bind the
// library's name, and its call is then its own (docs/spec/92-ffi.md
// section 2); the corpus has a few cases that do, each beside a call of
// the library.
func catalogCalls(t *testing.T, dir string) map[string]bool {
	t.Helper()
	called := map[string]bool{}
	err := filepath.WalkDir(dir, func(path string, entry fs.DirEntry, err error) error {
		if err != nil || entry.IsDir() || !strings.HasSuffix(path, ".oak") {
			return err
		}
		text, err := os.ReadFile(path)
		if err != nil {
			return err
		}
		for _, match := range libraryCall.FindAllSubmatch(text, -1) {
			called[string(match[1])+"."+string(match[2])] = true
		}
		return nil
	})
	if err != nil {
		t.Fatal(err)
	}
	return called
}

// TestCatalogModels holds the suite's models of the floating-point
// operations to the host's arithmetic, which is IEEE 754 at both widths:
// on every pair of the edge values the sum, the product and the quotient
// are the host's, bit for bit or NaN for NaN, and so are the square root
// and, at binary64, the fused multiply-add. The models round an exact
// rational once; the host rounds in its own way, and the two agreeing on
// the edges is what lets a program's value be trusted where the lanes do
// not give it.
func TestCatalogModels(t *testing.T) {
	for _, f := range []floatFormat{binary32, binary64} {
		edges := append(boundaryFloats(f), moreFloats(f)...)
		host := func(pattern uint64) float64 { return f.value(pattern) }
		pattern := func(value float64) uint64 {
			if f.bits == 32 {
				return uint64(math.Float32bits(float32(value)))
			}
			return math.Float64bits(value)
		}
		same := func(model, host uint64) bool {
			return model == host || f.nan(model) && f.nan(host)
		}
		for _, x := range edges {
			if got, want := f.root(x), pattern(math.Sqrt(host(x))); !same(got, want) {
				t.Errorf("binary%d: the square root of %#x is %#x, and the host's is %#x", f.bits, x, got, want)
			}
			for _, y := range edges {
				// At binary32 the host computes the sum and the product
				// in binary64, and the conversion rounds a second time.
				// The result is the correctly rounded one all the same: a
				// product of two values of 24 digits has 48 and is exact
				// in 53, and a sum rounded to 53 digits and then to 24 is
				// the sum rounded once, 53 being at least twice 24 and
				// two more (S. A. Figueroa, "When is double rounding
				// innocuous?", ACM SIGNUM Newsletter 30(3), 1995,
				// https://doi.org/10.1145/221332.221334). The square
				// root above is rounded twice in the same way. The
				// quotient is computed at the width, as a lane computes
				// it.
				sum, times, over := host(x)+host(y), host(x)*host(y), host(x)/host(y)
				if f.bits == 32 {
					over = float64(float32(host(x)) / float32(host(y)))
				}
				if got, want := f.sum(x, y), pattern(sum); !same(got, want) {
					t.Errorf("binary%d: %#x + %#x is %#x, and the host's is %#x", f.bits, x, y, got, want)
				}
				if got, want := f.product(x, y), pattern(times); !same(got, want) {
					t.Errorf("binary%d: %#x * %#x is %#x, and the host's is %#x", f.bits, x, y, got, want)
				}
				if got, want := f.quotient(x, y), pattern(over); !same(got, want) {
					t.Errorf("binary%d: %#x / %#x is %#x, and the host's is %#x", f.bits, x, y, got, want)
				}
				if got, want := f.least(x, y), pattern(min(host(x), host(y))); !same(got, want) {
					t.Errorf("binary%d: the minimum of %#x and %#x is %#x, and the host's is %#x", f.bits, x, y, got, want)
				}
				if got, want := f.greatest(x, y), pattern(max(host(x), host(y))); !same(got, want) {
					t.Errorf("binary%d: the maximum of %#x and %#x is %#x, and the host's is %#x", f.bits, x, y, got, want)
				}
			}
		}
		if f.bits != 64 {
			continue
		}
		for _, triple := range fusedTriples(f) {
			if got, want := f.fused(triple[0], triple[1], triple[2]), pattern(math.FMA(host(triple[0]), host(triple[1]), host(triple[2]))); !same(got, want) {
				t.Errorf("binary64: fma(%#x, %#x, %#x) is %#x, and the host's is %#x", triple[0], triple[1], triple[2], got, want)
			}
		}
	}
	// The triples that tell one rounding from two do: rounded first, the
	// product gives another result.
	for _, f := range []floatFormat{binary32, binary64} {
		told := 0
		for _, triple := range fusedTriples(f) {
			if once, twice := f.fused(triple[0], triple[1], triple[2]), f.sum(f.product(triple[0], triple[1]), triple[2]); once != twice && !f.nan(once) {
				told++
			}
		}
		if told < 4 {
			t.Errorf("binary%d: %d triples of the fused multiply-add differ from the product rounded first; the suite means to hold at least four", f.bits, told)
		}
	}
}

// TestCatalogMembersTable holds the format of the table of members: it
// reads back as it was written, and a line that is not one is refused.
func TestCatalogMembersTable(t *testing.T) {
	members := []CatalogMember{
		{Library: LibrarySimd, Name: "add_u32x4", Parameters: []string{"simd.U32x4", "simd.U32x4"}, Result: "simd.U32x4"},
		{Library: LibraryArm64, Name: "mmio_write_rw_u8", Parameters: []string{"arm64.MMIO[u8,read-write]", "u8"}, Result: "()"},
		{Library: LibraryArm64, Name: "isb", Result: "()"},
	}
	text := FormatCatalogMembers(members)
	read, err := ParseCatalogMembers("table", text)
	if err != nil {
		t.Fatal(err)
	}
	if len(read) != 3 || read[0].Qualified() != "arm64.isb" || len(read[0].Parameters) != 0 || read[1].Signature() != "(arm64.MMIO[u8,read-write], u8) -> ()" || len(read[1].Parameters) != 2 || read[2].Signature() != "(simd.U32x4, simd.U32x4) -> simd.U32x4" {
		t.Errorf("the table reads back as %+v", read)
	}
	if again := FormatCatalogMembers(read); string(again) != string(text) {
		t.Errorf("the table is not written again as it was:\n%s", again)
	}
	for _, bad := range []string{
		"simd\tadd_u32x4\n",                                                // two fields
		"bits\treverse\t(u32) -> u32\n",                                    // not a library with a catalog
		"simd\tadd_u32x4\tu32\n",                                           // not a signature
		"simd\tb\t() -> ()\nsimd\ta\t() -> ()\n",                           // not sorted
		"arm64\tisb\t() -> ()\narm64\tisb\t() -> ()\n",                     // twice
		"simd\t\t() -> ()\n",                                               // no member
		"simd\tadd_u32x4\t(simd.U32x4, simd.U32x4) -> \n",                  // no result
		"simd\tadd_u32x4\t(simd.U32x4, simd.U32x4) -> simd.U32x4\textra\n", // four fields
	} {
		if _, err := ParseCatalogMembers("table", []byte(bad)); err == nil {
			t.Errorf("this table is accepted:\n%s", bad)
		}
	}
}

// TestCatalogLedger holds the ledger of the sweep and its findings to
// each other and to the suite, without a compiler executable: a line
// names a member of the table and a lane of the suite, and its finding is
// a block of the findings file that names the member and the lane; a
// block has a line for each of its members, names a lane as the right
// one, and says where the specification gives it.
func TestCatalogLedger(t *testing.T) {
	ledger, err := LoadCatalogLedger(CatalogDir)
	if err != nil {
		t.Fatal(err)
	}
	text, err := os.ReadFile(CatalogFindingsFile)
	if err != nil {
		t.Fatal(err)
	}
	findings, err := ParseCatalogFindings(CatalogFindingsFile, text)
	if err != nil {
		t.Fatal(err)
	}
	members := map[string]bool{}
	for _, plan := range catalogPlans(t) {
		members[plan.Key()] = true
	}
	lanes := []string{"frontend", "build", "build-opt0", "build-opt2", "sanitize", CatalogLaneNative, "run", "repl", "prove", "prove-go"}
	blocks := map[string]CatalogFinding{}
	for _, finding := range findings {
		blocks[finding.Name] = finding
		if !slices.Contains(lanes, finding.Lane) || !slices.Contains(lanes, finding.Right) || finding.Lane == finding.Right {
			t.Errorf("%s: the finding %s is about the lane %q and names %q as the right one: each is a lane of the suite (%s), and they differ", CatalogFindingsFile, finding.Name, finding.Lane, finding.Right, strings.Join(lanes, ", "))
		}
		if !strings.HasPrefix(finding.Where, "docs/spec/") {
			t.Errorf("%s: the finding %s says %q for where the specification gives what is right: a file of docs/spec and its section", CatalogFindingsFile, finding.Name, finding.Where)
		}
		for _, member := range finding.Members {
			if !slices.ContainsFunc(ledger, func(line CatalogKnown) bool {
				return line.Member == member && line.Lane == finding.Lane && line.Finding == finding.Name
			}) {
				t.Errorf("%s: the finding %s names %s, and the ledger has no line for its %s lane with that finding: a finding whose line left the ledger gives up the member, and its block when no member is left", CatalogFindingsFile, finding.Name, member, finding.Lane)
			}
		}
	}
	for _, line := range ledger {
		if !members[line.Member] {
			t.Errorf("%s: %s is no program of the suite: a member of %s, or a member and after a dash what its second program does otherwise", CatalogLedgerFile, line.Member, CatalogMembersFile)
		}
		finding, written := blocks[line.Finding]
		switch {
		case !written:
			t.Errorf("%s: the %s lane of %s cites the finding %s, which %s does not hold", CatalogLedgerFile, line.Lane, line.Member, line.Finding, CatalogFindingsFile)
		case finding.Lane != line.Lane || !slices.Contains(finding.Members, line.Member):
			t.Errorf("%s: the %s lane of %s cites the finding %s, which is about the %s lane of %s", CatalogLedgerFile, line.Lane, line.Member, line.Finding, finding.Lane, strings.Join(finding.Members, ", "))
		}
	}
	t.Logf("%d lines of the ledger in %d findings", len(ledger), len(findings))
}

// lawName matches the declaration of a theorem at the start of a line.
var lawName = regexp.MustCompile(`(?m)^([A-Za-z_][A-Za-z0-9_]*): theorem `)

// A catalogLawFile is one file of laws: its name without the suffix, its
// text, and the names of its theorems in order.
type catalogLawFile struct {
	Name, Source string
	Laws         []string
}

// catalogLaws reads the files of laws.
func catalogLaws(t testing.TB) []catalogLawFile {
	t.Helper()
	entries, err := os.ReadDir(CatalogLawsDir)
	if err != nil {
		t.Fatal(err)
	}
	var files []catalogLawFile
	for _, entry := range entries {
		name, isOak := strings.CutSuffix(entry.Name(), ".oak")
		if entry.IsDir() || !isOak {
			t.Fatalf("%s is not a file of laws: a file of laws is <name>.oak", filepath.Join(CatalogLawsDir, entry.Name()))
		}
		text, err := os.ReadFile(filepath.Join(CatalogLawsDir, entry.Name()))
		if err != nil {
			t.Fatal(err)
		}
		file := catalogLawFile{Name: name, Source: string(text)}
		for _, match := range lawName.FindAllStringSubmatch(file.Source, -1) {
			file.Laws = append(file.Laws, match[1])
		}
		files = append(files, file)
	}
	if len(files) == 0 {
		t.Fatalf("%s holds no file of laws", CatalogLawsDir)
	}
	return files
}

// TestCatalogLaws holds the files of laws without a compiler executable:
// the type checker accepts each, a law is named once, each file has true
// laws and false ones, every law calls a member of a catalog, and the
// recorded file has a line for every law and no other.
func TestCatalogLaws(t *testing.T) {
	members := map[string]bool{}
	for _, plan := range catalogPlans(t) {
		members[plan.Member.Qualified()] = true
	}
	text, err := os.ReadFile(CatalogLawsFile)
	if err != nil {
		t.Fatal(err)
	}
	recorded := map[string]bool{}
	for _, row := range strings.Split(string(text), "\n") {
		if row == "" || strings.HasPrefix(row, "#") {
			continue
		}
		fields := strings.Split(row, "\t")
		if len(fields) != 3 {
			t.Fatalf("%s: %q is not a law and what the two modes of oak prove say of it, separated by tabs", CatalogLawsFile, row)
		}
		recorded[fields[0]] = true
	}
	called := map[string]bool{}
	laws, falses := 0, 0
	for _, file := range catalogLaws(t) {
		if _, err := compiler.New().WithSource(file.Name+".oak", file.Source).WithTarget(target.Host()).Check().Get(); err != nil {
			t.Errorf("%s: the type checker refuses the file of laws:\n%v", file.Name, err)
		}
		seen := map[string]bool{}
		these := 0
		for _, law := range file.Laws {
			if seen[law] {
				t.Errorf("%s: the law %s is stated twice", file.Name, law)
			}
			seen[law] = true
			laws++
			if strings.HasPrefix(law, CatalogFalseLaw) {
				these++
			}
			if key := file.Name + ":" + law; !recorded[key] {
				t.Errorf("%s has no line for the law %s: run the laws and record what the provers say (%s=update go test ./regressions -run '^TestCatalog$/^laws$' -count=1)", CatalogLawsFile, key, envCatalog)
			} else {
				delete(recorded, key)
			}
		}
		falses += these
		if these == 0 || these == len(file.Laws) {
			t.Errorf("%s: %d of %d laws are false ones (their names start with %s): a file holds true laws and false neighbors of them", file.Name, these, len(file.Laws), CatalogFalseLaw)
		}
		for _, match := range libraryCall.FindAllStringSubmatch(file.Source, -1) {
			member := match[1] + "." + match[2]
			if !members[member] {
				t.Errorf("%s: a law calls %s, which is no member of %s", file.Name, member, CatalogMembersFile)
			}
			called[member] = true
		}
	}
	for key := range recorded {
		t.Errorf("%s has a line for %s, which is no law of %s", CatalogLawsFile, key, CatalogLawsDir)
	}
	t.Logf("%d laws, %d of them false, about %d members of the catalogs", laws, falses, len(called))
}
