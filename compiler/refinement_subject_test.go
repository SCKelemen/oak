package compiler

import (
	"path/filepath"
	"testing"
)

// The subject of a refinement's predicate is `value`, bound by the
// checker for the predicate: no declaration of the package or the root
// under that spelling may take it (compiler/unscoped_names.go). A root
// with a declaration under `value` refused every refinement of every
// package it imported, and a package with a member `value` refused its
// own (undefined variable: value).
func TestE2EModulesRefinementSubjectKeepsItsSpelling(t *testing.T) {
	for _, tc := range []struct{ name, src string }{
		{"root member", `module p {
  pub small: type = u32 where value < 10
  pub run: (): u32 = 5
}
value: u32 = 1
main: (): i32 = i32_bits_u32(p.run())
`},
		{"package member", `module p {
  value: u32 = 1
  pub small: type = u32 where value < 10
  pub run: (): u32 = 5
}
main: (): i32 = i32_bits_u32(p.run())
`},
	} {
		t.Run(tc.name, func(t *testing.T) {
			path := filepath.Join(t.TempDir(), "refine.oak")
			if _, err := New().WithFile(path, tc.src).EmitC().Get(); err != nil {
				t.Fatalf("compilation failed: %v", err)
			}
		})
	}
}
