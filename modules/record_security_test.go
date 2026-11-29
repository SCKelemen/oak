package modules

import (
	"context"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/packageapi"
)

func TestVerifyCacheEnforcesPinnedArchiveDigest(t *testing.T) {
	archiveA := buildTarGz(t, []archiveEntry{
		{name: "oak.mod", body: "module example.com/dep\nversion 1.0.0\n"},
		{name: "math/math.oak", body: "package math\npub one: (): i32 = 1\n"},
	})
	archiveB := buildTarGz(t, []archiveEntry{
		{name: "oak.mod", body: "module example.com/dep\nversion 1.0.0\n"},
		{name: "math/math.oak", body: "package math\npub one: (): i32 = 2\n"},
	})
	server := serve(t, archiveA)
	cache := t.TempDir()
	fetcher := &Fetcher{Client: server.Client(), Cache: cache}
	manifestA := Manifest{
		Path: "example.com/app",
		Requires: []Requirement{{
			Path:     "example.com/dep",
			Version:  packageapi.Version{Major: 1},
			Location: server.URL + "/dep.tar.gz",
			Digest:   digestOf(archiveA),
		}},
		Replaces: map[string]string{},
	}
	if err := fetcher.Download(context.Background(), manifestA); err != nil {
		t.Fatal(err)
	}
	manifestB := Manifest{
		Path: "example.com/other",
		Requires: []Requirement{{
			Path:     "example.com/dep",
			Version:  packageapi.Version{Major: 1},
			Location: server.URL + "/dep.tar.gz",
			Digest:   digestOf(archiveB),
		}},
		Replaces: map[string]string{},
	}
	results := VerifyCache(cache, manifestB)
	if len(results) != 1 || results[0].State != "modified" || !strings.Contains(results[0].Detail, "pinned") {
		t.Fatalf("VerifyCache must fail closed on archive pin mismatch, got %+v", results)
	}
	if err := fetcher.Download(context.Background(), manifestB); err == nil || !strings.Contains(err.Error(), "pinned") {
		t.Fatalf("Fetcher.Download must refuse cached entry with mismatched pin, got %v", err)
	}
}

func TestTreeHashRefusesSymlinksAndIsInjective(t *testing.T) {
	outside := t.TempDir()
	targetFile := filepath.Join(outside, "evil.oak")
	if err := os.WriteFile(targetFile, []byte("package p\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "oak.mod"), []byte("module example.com/p\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(targetFile, filepath.Join(dir, "evil.oak")); err != nil {
		t.Fatal(err)
	}
	if _, err := TreeHash(dir); err == nil || !strings.Contains(err.Error(), "symbolic link") {
		t.Fatalf("TreeHash must reject symbolic links, got %v", err)
	}

	// Length-prefixed framing prevents NUL-embedded content collisions.
	dirOne := t.TempDir()
	if err := os.WriteFile(filepath.Join(dirOne, "a"), []byte("x\x00b\x00y"), 0o644); err != nil {
		t.Fatal(err)
	}
	dirTwo := t.TempDir()
	if err := os.WriteFile(filepath.Join(dirTwo, "a"), []byte("x"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dirTwo, "b"), []byte("y"), 0o644); err != nil {
		t.Fatal(err)
	}
	h1, err := TreeHash(dirOne)
	if err != nil {
		t.Fatal(err)
	}
	h2, err := TreeHash(dirTwo)
	if err != nil {
		t.Fatal(err)
	}
	if h1 == h2 {
		t.Fatalf("TreeHash collided between one-file and two-file trees: %s", h1)
	}
}
