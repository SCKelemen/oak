package stdlib

import (
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"testing"
)

// VERIFICATION.md is written by hand. These tests hold its table to the
// tree (docs/notes/v1-roadmap-2026-12/stdlib-core.md, SC-16): they check
// that the rows cover the registry and that the files a row names exist,
// not what a cell claims.
//
// A row's key is the list of backquoted names that opens its first cell,
// up to the first word that is not one: "`sync`, `syncnative`, `syncsim`
// (mutex, ...)" covers three packages. A name `pkg.member` covers pkg, and
// the bare names after it in the same list are further members.

// verificationRowAlso lists the packages a row covers beyond its key: the
// row is about one package and reports the others inside its cells.
var verificationRowAlso = map[string][]string{
	// The uuid row's first cell continues "with `uuidsecure` ... and
	// `uuidsimd`", and its cells report both.
	"uuid": {"uuidsecure", "uuidsimd"},
}

// verificationNotPackages are row keys that are not registry entries.
var verificationNotPackages = map[string]string{
	"std":         "the core prelude, std.oak, is not a package",
	"testing":     "testing.oak is part of the flat prelude",
	"sim_storage": "sim_storage.oak is part of the flat prelude",
	"sim_sched":   "sim_sched.oak is part of the flat prelude",
}

// verificationNotFiles are names in the file that end like a path and are
// not one in this repository.
var verificationNotFiles = map[string]string{
	"Ml/ViewArena.lean": "a module of the ml repository, named as not ported",
}

var (
	verificationKey  = regexp.MustCompile("^`[^`]+`(?:, `[^`]+`)*")
	verificationName = regexp.MustCompile("`([^`\\s]+)`")
)

func verificationTable(t *testing.T) (table []string, whole string) {
	t.Helper()
	data, err := os.ReadFile("VERIFICATION.md")
	if err != nil {
		t.Fatal(err)
	}
	section := ""
	for _, line := range strings.Split(string(data), "\n") {
		if strings.HasPrefix(line, "## ") {
			section = line
		}
		if section == "## The table" && strings.HasPrefix(line, "| `") {
			table = append(table, line)
		}
	}
	if len(table) == 0 {
		t.Fatal(`VERIFICATION.md: no rows under "## The table"`)
	}
	return table, string(data)
}

func TestVerificationTableCoversEveryPackage(t *testing.T) {
	table, _ := verificationTable(t)
	covered := map[string]bool{}
	usedNot := map[string]bool{}
	for _, row := range table {
		cell := strings.TrimSpace(strings.Split(row, "|")[1])
		key := verificationKey.FindString(cell)
		member := false
		for i, m := range verificationName.FindAllStringSubmatch(key, -1) {
			name := m[1]
			if dot := strings.Index(name, "."); dot > 0 {
				if _, ok := Packages[name[:dot]]; ok {
					name = name[:dot]
					member = member || i == 0
				}
			}
			switch {
			case Packages[name] != "":
				covered[name] = true
				for _, also := range verificationRowAlso[name] {
					covered[also] = true
				}
			case verificationNotPackages[name] != "":
				usedNot[name] = true
			case member:
				// A further member of the package the row opened with.
			default:
				t.Errorf("row %q: %q is not a registered package", cell, name)
			}
		}
	}
	var missing []string
	for name := range Packages {
		if !covered[name] {
			missing = append(missing, name)
		}
	}
	sort.Strings(missing)
	for _, name := range missing {
		t.Errorf("package %q has no row in VERIFICATION.md", name)
	}
	for name, also := range verificationRowAlso {
		for _, a := range append([]string{name}, also...) {
			if Packages[a] == "" {
				t.Errorf("verificationRowAlso names %q, which is not a registered package", a)
			}
		}
	}
	for name := range verificationNotPackages {
		if !usedNot[name] {
			t.Errorf("verificationNotPackages lists %q, which no row opens with", name)
		}
		if Packages[name] != "" {
			t.Errorf("verificationNotPackages lists %q, which is a registered package", name)
		}
	}
}

func TestVerificationNamedFilesExist(t *testing.T) {
	_, whole := verificationTable(t)
	root := ".."
	places := map[string][]string{
		"_test.go": {"", "compiler", "testrunner", "stdlib"},
		".lean":    {"", "spec/lean", "spec/lean/Oak", "spec/lean/Oak/Stdlib"},
	}
	seen := map[string]bool{}
	usedNot := map[string]bool{}
	for _, m := range verificationName.FindAllStringSubmatch(whole, -1) {
		name := m[1]
		if seen[name] || strings.ContainsAny(name, "*<{") {
			continue // a pattern or a placeholder, not a file
		}
		seen[name] = true
		for suffix, dirs := range places {
			if !strings.HasSuffix(name, suffix) {
				continue
			}
			if verificationNotFiles[name] != "" {
				usedNot[name] = true
				continue
			}
			found := false
			for _, dir := range dirs {
				if _, err := os.Stat(filepath.Join(root, dir, filepath.FromSlash(name))); err == nil {
					found = true
					break
				}
			}
			if !found {
				t.Errorf("VERIFICATION.md names %q, which is not under %q", name, dirs)
			}
		}
	}
	for name := range verificationNotFiles {
		if !usedNot[name] {
			t.Errorf("verificationNotFiles lists %q, which the file no longer names", name)
		}
	}
}
