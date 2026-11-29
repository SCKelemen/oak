package compiler

import (
	"fmt"
	"os"
	"path/filepath"

	"github.com/SCKelemen/oak/target"
)

// ResolveSDKLinks locates target-specific standard library archives alongside
// the Oak executable. Source analysis can load the packages without an SDK.
// The ordinary object linker then hashes the archive into its build identity.
func ResolveSDKLinks(inputs []LinkInput, t target.Target) ([]LinkInput, error) {
	var resolved []LinkInput
	for _, input := range inputs {
		if input.Kind != "sdk" {
			resolved = append(resolved, input)
			continue
		}
		executable, err := os.Executable()
		if err != nil {
			return nil, err
		}
		executable, err = filepath.EvalSymlinks(executable)
		if err != nil {
			return nil, err
		}
		if t.OS == "" {
			t = target.Host()
		}
		path := filepath.Join(filepath.Dir(executable), "oak-libs", t.OS, t.Arch, input.Path)
		info, err := os.Stat(path)
		if err != nil || !info.Mode().IsRegular() {
			return nil, fmt.Errorf("missing Oak networking archive for %s at %s (build it with make -C lib/net native OAK=/path/to/oak)", t, path)
		}
		resolved = append(resolved, LinkInput{Module: input.Module, Kind: "object", Path: path})
		if t.MachO() {
			for _, name := range []string{"CoreFoundation", "Security"} {
				resolved = append(resolved, LinkInput{Module: input.Module, Kind: "framework", Path: name})
			}
		}
	}
	return resolved, nil
}
