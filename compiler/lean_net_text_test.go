package compiler

import (
	"os"
	"path/filepath"
	"testing"
)

// Use normal package loading so qualification, specialization and transitive
// callees come from the same checked declarations that applications import.
func TestLeanNetTextExtract(t *testing.T) {
	for _, tc := range []struct {
		pkg, module, member string
		roots               []string
	}{
		{"net", "Net", "IP", []string{"net__join_uhost_uport", "net__join_uport",
			"net__is_uloopback", "net__is_uprivate", "net__is_ulink_ulocal_uunicast",
			"net__is_ulink_ulocal_umulticast", "net__is_uinterface_ulocal_umulticast", "net__is_uunspecified",
			"net__prefix_ufrom", "net__prefix_umasked", "net__prefix_ucontains", "net__prefix_uoverlaps",
			"net__ip_ufrom_ubytes", "net__ip_uto_ubytes", "net__decimal_uport"}},
		{"regex", "RegexRange", "Pattern", []string{"regex__checked_urange"}},
		{"protobuf", "Protobuf", "Field", []string{"protobuf__read", "protobuf__put_uint32", "protobuf__next_ubytes"}},
	} {
		t.Run(tc.pkg, func(t *testing.T) {
			root := writeModule(t, map[string]string{"oak.mod": helloManifest, "main.oak": "package main\nimport(\"" + tc.pkg + "\")\nuse_type: (value: " + tc.pkg + "." + tc.member + "): i32 = i32(0)\nmain: (): i32 = i32(0)\n"})
			source, err := New().WithPackageDir(root).EmitLeanRoots("Oak.Stdlib."+tc.module, tc.roots).Get()
			if err != nil {
				t.Fatal(err)
			}
			file := filepath.Join("..", "spec", "lean", "Oak", "Stdlib", tc.module+"Extracted.lean")
			if os.Getenv("OAK_LEAN_EXTRACT_UPDATE") == "1" {
				if err := os.WriteFile(file, []byte(source), 0644); err != nil {
					t.Fatal(err)
				}
			}
			committed, err := os.ReadFile(file)
			if err != nil {
				t.Fatal(err)
			}
			if string(committed) != source {
				t.Fatalf("%s differs from the current Oak extraction", file)
			}
		})
	}
}
