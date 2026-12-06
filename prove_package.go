package main

import (
	"fmt"
	"io"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/prove"
	"github.com/SCKelemen/oak/testrunner"
)

// proofPackage is a package directory as `oak prove <dir>` loads it
// (docs/spec/125-verification.md section 4.2). A package's theorems include
// the ones its *_test.oak files declare, so a directory that has test files
// is the program `oak test` compiles, read by the test runner's own loader
// (testrunner.Load): a module package through the module loader with its
// test files, a bootstrap package as its concatenated source. A theorem
// there names what a test names, the package's private functions and the
// test helpers included. A directory without test files loads through the
// module loader, as `oak build` loads it.
type proofPackage struct {
	dir string
	// comp is the program whose theorems are discharged.
	comp compiler.Compilation
	// tests reports that comp is the test build; theorems names the
	// theorems its test files declare.
	tests    bool
	theorems map[string]bool
}

// loadProofPackage reads dir for `oak prove`.
func loadProofPackage(dir string) (proofPackage, error) {
	pkg, err := testrunner.Load(dir)
	if err != nil {
		return proofPackage{}, err
	}
	// The program is the package's own to name (testrunner.Package.
	// ProofCompilation): `oak protocol` reads the same one.
	comp, err := pkg.ProofCompilation()
	if err != nil {
		return proofPackage{}, err
	}
	if len(pkg.TestFiles) == 0 {
		return proofPackage{dir: dir, comp: comp}, nil
	}
	theorems := map[string]bool{}
	for _, theorem := range pkg.Theorems {
		theorems[theorem.Name] = true
	}
	return proofPackage{dir: dir, comp: comp, tests: true, theorems: theorems}, nil
}

// witnesses is compiledWitnesses for the package. The test build links only
// inside the test harness, which defines its host boundary (testing_fail_host
// and the rest of stdlib/testing.oak), so the driver of a package with test
// files is compiled from the package as `oak build` compiles it, and a
// decided theorem that a test file declares keeps the decider's verdict: it
// is counted in the line that names what the witness left out, never
// reported as witnessed.
func (p proofPackage) witnesses(comp compiler.Compilation, results []prove.Result, cases int, stdout, stderr io.Writer) (string, error) {
	if !p.tests {
		return compiledWitnesses(comp, results, cases, stdout, stderr)
	}
	decided, left := 0, 0
	for _, r := range results {
		if r.Status != prove.Decided || r.Invariant || r.Advisory {
			continue
		}
		decided++
		name := r.Name
		// The end of the row's name is read here, and not the origin of
		// its declaration, and no row is taken for another by it: a test
		// file's theorem is the root's, whose name holds no separator, so
		// a row that ends as an obligation does and is none, a theorem
		// `step` of another package (`<path>__step`), is declared by no
		// test file of this one under either name.
		if invariant, generated := prove.IsObligation(name); generated {
			name = invariant
		}
		if p.theorems[name] {
			left++
		}
	}
	plain := compiler.New().WithPackageDir(p.dir).WithSyntaxRewrite(prove.Obligations)
	model, err := plain.Check().Get()
	if err != nil {
		// A test-only package, or one whose other files name a test file's
		// declarations: there is no program to compile outside the harness.
		if decided == 0 {
			return "", nil
		}
		return "every decided row (the package does not build without its test files, and the test build links only under oak test)", nil
	}
	// The rows of the theorems the package declares without its test files
	// are witnessed as they were before the test files joined the proof.
	declared := map[string]bool{}
	for _, name := range prove.Names(model) {
		declared[name] = true
	}
	var rows []prove.Result
	for _, r := range results {
		if declared[r.Name] {
			rows = append(rows, r)
		}
	}
	skips, err := compiledWitnesses(plain, rows, cases, stdout, stderr)
	if err != nil {
		return "", err
	}
	witnessed := map[string]prove.Result{}
	for _, r := range rows {
		witnessed[r.Name] = r
	}
	for i, r := range results {
		if row, found := witnessed[r.Name]; found {
			results[i] = row
		}
	}
	if left != 0 {
		if skips != "" {
			skips += ", "
		}
		skips += fmt.Sprintf("decided rows of test-file theorems: %d (the test build links only under oak test)", left)
	}
	return skips, nil
}
