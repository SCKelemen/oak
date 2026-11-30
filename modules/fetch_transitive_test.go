package modules

import (
	"context"
	"fmt"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/packageapi"
)

// modules-packages F5: Download must fetch transitive pinned requirements in
// dependency-first order so a dependency is cached before its dependents'
// Verify hook runs, regardless of require ordering in the root manifest.
func TestFetchDownloadsTransitiveDependenciesBeforeVerify(t *testing.T) {
	var server *httptest.Server
	var libArchive, midArchive, midUnpinnedArchive []byte
	server = httptest.NewTLSServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		switch r.URL.Path {
		case "/lib.tar.gz":
			_, _ = w.Write(libArchive)
		case "/mid.tar.gz":
			_, _ = w.Write(midArchive)
		case "/mid-unpinned.tar.gz":
			_, _ = w.Write(midUnpinnedArchive)
		default:
			http.NotFound(w, r)
		}
	}))
	t.Cleanup(server.Close)

	libArchive = buildTarGz(t, []archiveEntry{
		{name: "oak.mod", body: "module example.org/lib\nversion 0.1.0\n"},
		{name: "geom/geom.oak", body: "package geom\npub one: (): i32 = 1\n"},
	})
	libDigest := digestOf(libArchive)

	midArchive = buildTarGz(t, []archiveEntry{
		{name: "oak.mod", body: fmt.Sprintf("module example.org/mid\nversion 0.1.0\nrequire example.org/lib 0.1.0 %s/lib.tar.gz %s\n", server.URL, libDigest)},
		{name: "wrap/wrap.oak", body: "package wrap\nimport(\"example.org/lib/geom\")\npub two: (): i32 = geom.one() + 1\n"},
	})
	midDigest := digestOf(midArchive)

	midUnpinnedArchive = buildTarGz(t, []archiveEntry{
		{name: "oak.mod", body: "module example.org/mid\nversion 0.1.0\nrequire example.org/lib 0.1.0\n"},
		{name: "wrap/wrap.oak", body: "package wrap\nimport(\"example.org/lib/geom\")\npub two: (): i32 = geom.one() + 1\n"},
	})
	midUnpinnedDigest := digestOf(midUnpinnedArchive)

	// Case 1: root pins only mid; mid's manifest pins lib.
	cache1 := t.TempDir()
	var verifyOrder []string
	fetcher1 := &Fetcher{
		Client: server.Client(),
		Cache:  cache1,
		Verify: func(dir string, version packageapi.Version) error {
			raw, err := os.ReadFile(filepath.Join(dir, ManifestFile))
			if err != nil {
				return err
			}
			m, err := ParseManifest(string(raw))
			if err != nil {
				return err
			}
			verifyOrder = append(verifyOrder, m.Path)
			if m.Path == "example.org/mid" {
				libMod := filepath.Join(CacheDir(cache1, "example.org/lib", packageapi.Version{Minor: 1}), ManifestFile)
				if _, err := os.Stat(libMod); err != nil {
					return fmt.Errorf("lib was not cached before mid Verify ran: %v", err)
				}
			}
			return nil
		},
	}
	rootOnlyMid := Manifest{
		Path: "example.org/top",
		Requires: []Requirement{{
			Path: "example.org/mid", Version: packageapi.Version{Minor: 1},
			Location: server.URL + "/mid.tar.gz", Digest: midDigest,
		}},
		Replaces: map[string]string{},
	}
	if err := fetcher1.Download(context.Background(), rootOnlyMid); err != nil {
		t.Fatalf("root-only-mid transitive download failed: %v", err)
	}
	if strings.Join(verifyOrder, ",") != "example.org/lib,example.org/mid" {
		t.Fatalf("verify order = %v, want [example.org/lib example.org/mid]", verifyOrder)
	}

	// Case 2: root lists mid BEFORE lib, and mid requires lib unpinned.
	cache2 := t.TempDir()
	verifyOrder = nil
	fetcher2 := &Fetcher{
		Client: server.Client(),
		Cache:  cache2,
		Verify: func(dir string, version packageapi.Version) error {
			raw, err := os.ReadFile(filepath.Join(dir, ManifestFile))
			if err != nil {
				return err
			}
			m, err := ParseManifest(string(raw))
			if err != nil {
				return err
			}
			verifyOrder = append(verifyOrder, m.Path)
			if m.Path == "example.org/mid" {
				libMod := filepath.Join(CacheDir(cache2, "example.org/lib", packageapi.Version{Minor: 1}), ManifestFile)
				if _, err := os.Stat(libMod); err != nil {
					return fmt.Errorf("lib was not cached before mid Verify ran: %v", err)
				}
			}
			return nil
		},
	}
	rootMidBeforeLib := Manifest{
		Path: "example.org/top",
		Requires: []Requirement{
			{
				Path: "example.org/mid", Version: packageapi.Version{Minor: 1},
				Location: server.URL + "/mid-unpinned.tar.gz", Digest: midUnpinnedDigest,
			},
			{
				Path: "example.org/lib", Version: packageapi.Version{Minor: 1},
				Location: server.URL + "/lib.tar.gz", Digest: libDigest,
			},
		},
		Replaces: map[string]string{},
	}
	if err := fetcher2.Download(context.Background(), rootMidBeforeLib); err != nil {
		t.Fatalf("mid-before-lib transitive download failed: %v", err)
	}
	if strings.Join(verifyOrder, ",") != "example.org/lib,example.org/mid" {
		t.Fatalf("verify order = %v, want [example.org/lib example.org/mid]", verifyOrder)
	}
}

// modules-packages F5: an unpinned requirement with no replace directive and
// no cached copy must fail closed rather than silently succeeding with exit 0.
func TestFetchRejectsUnpinnedMissingRequirement(t *testing.T) {
	cache := t.TempDir()
	fetcher := &Fetcher{Cache: cache}
	missing := Manifest{
		Path: "example.org/app",
		Requires: []Requirement{{
			Path:    "example.org/unpinned",
			Version: packageapi.Version{Major: 1},
		}},
		Replaces: map[string]string{},
	}
	err := fetcher.Download(context.Background(), missing)
	if err == nil || !strings.Contains(err.Error(), "unpinned requirement") {
		t.Fatalf("unpinned requirement missing from cache and replace must fail closed, got: %v", err)
	}
	// With a replace directive, an unpinned requirement is satisfied locally.
	replaced := Manifest{
		Path:     "example.org/app",
		Requires: missing.Requires,
		Replaces: map[string]string{"example.org/unpinned": "../local"},
	}
	if err := fetcher.Download(context.Background(), replaced); err != nil {
		t.Fatalf("replaced unpinned requirement should succeed, got: %v", err)
	}
}
