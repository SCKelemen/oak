package compiler

import (
	"os"
	"path/filepath"
	"slices"
	"testing"
)

// An HTTP-only consumer can resolve the normal and test APIs with no module
// dependency, no installed archive at analysis time, and no gRPC package.
func TestE2EOakLibrariesNetworkImports(t *testing.T) {
	for _, tc := range []struct{ pkg, member string }{
		{"regex", "regex.Pattern"}, {"net", "net.IP"}, {"net/http", "http.Protocol"}, {"net/http/httptest", "httptest.Exchange"},
		{"net/tls", "tls.Version"}, {"net/status", "status.Code"}, {"net/grpc/grpctest", "grpctest.Exchange"},
	} {
		pkg := tc.pkg
		t.Run(pkg, func(t *testing.T) {
			dir := t.TempDir()
			source := "package main\nimport(\"" + pkg + "\")\nuse_type: (value: " + tc.member + "): i32 = i32(0)\nmain: (): i32 = i32(0)\n"
			if err := os.WriteFile(filepath.Join(dir, "main.oak"), []byte(source), 0600); err != nil {
				t.Fatal(err)
			}
			tree, err := New().WithPackageDir(dir).Parse().Get()
			if err != nil {
				t.Fatal(err)
			}
			m := tree.Modules
			if !slices.Contains(m.Packages, pkg) {
				t.Fatalf("missing %s from %v", pkg, m.Packages)
			}
			if pkg != "net/grpc/grpctest" && slices.Contains(m.Packages, "net/grpc") {
				t.Fatalf("%s imports gRPC", pkg)
			}
			count := 0
			for _, input := range m.Links {
				if input.Kind == "sdk" {
					count++
				}
			}
			want := 1
			if pkg == "net/tls" || pkg == "net/status" {
				want = 0
			}
			if count != want {
				t.Fatalf("%s carries %d SDK links, want %d", pkg, count, want)
			}
		})
	}
}
