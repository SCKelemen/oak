package typechecker

import (
	"bytes"
	"os"
	"path/filepath"
	"sort"
	"testing"

	"github.com/SCKelemen/oak/regressions"
)

// TestLibraryCatalogs holds the table of members of the catalog sweep
// (regressions/catalog/members.tsv) to the two catalogs of this package:
// the operations of the portable vector library (simdOps,
// docs/spec/93-simd.md sections 1.2, 1.2a and 4) and the instruction
// functions and machine operations of the architecture library
// (arm64Intrinsics, docs/spec/92-ffi.md section 3.2 and the chapters
// 95-aarch64-barriers.md to 100-aarch64-control-transfer.md). The sweep
// generates a program for every line of the table and runs it on every
// lane, so a member that is added, taken away or given another signature
// fails here until the table is written again and the sweep has a program
// for it:
//
//	OAK_REGRESSIONS_CATALOG=update go test ./typechecker -run '^TestLibraryCatalogs$' -count=1
//
// It holds both ways of asking, too: a member of a catalog is one the
// exported predicate knows (KnownLibraryMember), and the names of the
// architecture library are the ones Arm64IntrinsicNames gives.
func TestLibraryCatalogs(t *testing.T) {
	var members []regressions.CatalogMember
	add := func(library string, catalog map[string]*FunctionType) {
		for name, signature := range catalog {
			if signature == nil || signature.ReturnType == nil {
				t.Errorf("%s.%s has no signature", library, name)
				continue
			}
			member := regressions.CatalogMember{Library: library, Name: name, Result: signature.ReturnType.String()}
			for _, parameter := range signature.Parameters {
				member.Parameters = append(member.Parameters, parameter.String())
			}
			members = append(members, member)
			if !KnownLibraryMember(library, name) {
				t.Errorf("%s.%s is in the catalog, and KnownLibraryMember does not know it", library, name)
			}
		}
	}
	add(regressions.LibrarySimd, simdOps)
	add(regressions.LibraryArm64, arm64Intrinsics)
	exported := Arm64IntrinsicNames()
	sort.Strings(exported)
	listed := make([]string, 0, len(arm64Intrinsics))
	for name := range arm64Intrinsics {
		listed = append(listed, name)
	}
	sort.Strings(listed)
	if len(exported) != len(listed) {
		t.Errorf("Arm64IntrinsicNames gives %d names, and the catalog has %d", len(exported), len(listed))
	}
	for i := range min(len(exported), len(listed)) {
		if exported[i] != listed[i] {
			t.Errorf("Arm64IntrinsicNames gives %s where the catalog has %s", exported[i], listed[i])
			break
		}
	}

	path := filepath.Join("..", "regressions", regressions.CatalogMembersFile)
	text := regressions.FormatCatalogMembers(members)
	if os.Getenv("OAK_REGRESSIONS_CATALOG") == "update" {
		if old, err := os.ReadFile(path); err == nil && bytes.Equal(old, text) {
			t.Logf("%s is up to date: %d members", path, len(members))
			return
		}
		if err := os.WriteFile(path, text, 0o644); err != nil {
			t.Fatal(err)
		}
		t.Logf("wrote %s: %d members", path, len(members))
		return
	}
	recorded, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	if bytes.Equal(recorded, text) {
		return
	}
	was, err := regressions.ParseCatalogMembers(path, recorded)
	if err != nil {
		t.Fatal(err)
	}
	signatures := map[string]string{}
	for _, member := range was {
		signatures[member.Qualified()] = member.Signature()
	}
	for _, member := range members {
		old, listed := signatures[member.Qualified()]
		switch {
		case !listed:
			t.Errorf("%s: %s is a member of the catalog, and the table does not list it", member.Qualified(), member.Signature())
		case old != member.Signature():
			t.Errorf("%s is %s, and the table says %s", member.Qualified(), member.Signature(), old)
		}
		delete(signatures, member.Qualified())
	}
	for name := range signatures {
		t.Errorf("%s is in the table, and no catalog has it", name)
	}
	t.Errorf("%s is not the catalogs of the type checker. A member that is new has no program in the catalog sweep, so no lane is compared on it and the census of instruction forms does not see what it emits. Write the table again, then the programs, and run the sweep (regressions/catalog/README.md, \"When a catalog changes\"):\n  OAK_REGRESSIONS_CATALOG=update go test ./typechecker -run '^TestLibraryCatalogs$' -count=1", path)
}
