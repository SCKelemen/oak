package leansources

import (
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"fmt"
	"sort"
	"strings"
	"testing"
)

// Reviewed source identities, not values regenerated from the test input.
const expectedObjectIdentity = "1b590b4f9bf5404a2b08980702a2a1a8ed9da9f5ad7e8d7225d0a00fc1e38b25"
const expectedImageIdentity = "6069d25f9460670a1000d619bbadcf2000ba55c61e57cc3a2f4dcc80b2cfa9b7"

// Independently attest the returned source bytes and the runtime build order.
// Every Oak import must already have been built from this same closed source
// inventory; a matching unordered digest alone cannot establish that order.
func auditClosureCustody(sources []Source, domain, expected string) error {
	known := make(map[string][]byte)
	var paths []string
	for _, source := range sources {
		if _, duplicate := known[source.Path]; duplicate ||
			!strings.HasSuffix(source.Path, ".lean") || strings.Contains(source.Path, "..") {
			return fmt.Errorf("invalid or duplicate path %q", source.Path)
		}
		for line := range strings.SplitSeq(string(source.Bytes), "\n") {
			if !strings.HasPrefix(line, "import ") {
				continue
			}
			for _, module := range strings.Fields(strings.TrimPrefix(line, "import ")) {
				if strings.HasPrefix(module, "Oak.") {
					path := strings.ReplaceAll(module, ".", "/") + ".lean"
					if _, built := known[path]; !built {
						return fmt.Errorf("unbuilt import %s in %s", module, source.Path)
					}
				}
			}
		}
		known[source.Path] = source.Bytes
		paths = append(paths, source.Path)
	}
	sort.Strings(paths)
	digest := sha256.New()
	digest.Write([]byte(domain))
	var length [8]byte
	for _, path := range paths {
		binary.BigEndian.PutUint64(length[:], uint64(len(path)))
		digest.Write(length[:])
		digest.Write([]byte(path))
		binary.BigEndian.PutUint64(length[:], uint64(len(known[path])))
		digest.Write(length[:])
		digest.Write(known[path])
	}
	if hex.EncodeToString(digest.Sum(nil)) != expected {
		return fmt.Errorf("source bytes do not match the reviewed closure identity")
	}
	return nil
}

func checkClosureCustodyControls(t *testing.T, sources []Source, domain, expected string) {
	t.Helper()
	if err := auditClosureCustody(sources, domain, expected); err != nil {
		t.Fatal(err)
	}
	const shared = "Oak/ControlFlowPlan.lean"
	index := -1
	for i, source := range sources {
		if source.Path == shared {
			index = i
		}
	}
	if index < 0 {
		t.Fatal("missing shared control-flow dependency")
	}
	clone := func() []Source {
		out := make([]Source, len(sources))
		for i, source := range sources {
			out[i] = Source{source.Path, append([]byte(nil), source.Bytes...)}
		}
		return out
	}
	// Keep the existing exact required-test inventory: these controls execute
	// within both required custody roots, not in optional or unselected tests.
	for _, name := range []string{"removed", "reordered", "mutated", "duplicated"} {
		changed := clone()
		switch name {
		case "removed":
			changed = append(changed[:index], changed[index+1:]...)
		case "reordered":
			dependency := changed[index]
			changed = append(append(changed[:index], changed[index+1:]...), dependency)
		case "mutated":
			// Preserve imports and the import graph; only byte custody can
			// reject this changed transitive dependency.
			changed[index].Bytes = append(changed[index].Bytes, '\n')
		case "duplicated":
			changed = append(changed, changed[index])
		}
		if err := auditClosureCustody(changed, domain, expected); err == nil {
			t.Fatalf("%s shared dependency accepted", name)
		} else {
			t.Logf("%s shared dependency refused: %v", name, err)
		}
	}
}
