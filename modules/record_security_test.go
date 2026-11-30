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

// modules-packages F4 (critical): editing cached module files AND rewriting the
// co-located .oakdigest file's tree hash while keeping the pinned archive line
// must still fail verification because verification checks the extracted tree
// directly against the verified archive bound to the manifest's pinned digest.
func TestVerifyCacheRejectsRewrittenOakdigestAndTamperedArchive(t *testing.T) {
	archive := buildTarGz(t, []archiveEntry{
		{name: "dep-1.0.0/oak.mod", body: "module example.com/dep\nversion 1.0.0\n"},
		{name: "dep-1.0.0/math/math.oak", body: "package math\npub one: (): i32 = 1\n"},
	})
	pinned := digestOf(archive)
	server := serve(t, archive)
	cache := t.TempDir()
	fetcher := &Fetcher{Client: server.Client(), Cache: cache}
	manifest := Manifest{
		Path: "example.com/app",
		Requires: []Requirement{{
			Path:     "example.com/dep",
			Version:  packageapi.Version{Major: 1},
			Location: server.URL + "/dep.tar.gz",
			Digest:   pinned,
		}},
		Replaces: map[string]string{},
	}
	if err := fetcher.Download(context.Background(), manifest); err != nil {
		t.Fatal(err)
	}

	entryDir := CacheDir(cache, "example.com/dep", packageapi.Version{Major: 1})
	// Baseline passes, and ArchiveTreeHash agrees with TreeHash.
	if results := VerifyCache(cache, manifest); len(results) != 1 || results[0].State != "ok" {
		t.Fatalf("baseline VerifyCache failed: %+v", results)
	}
	wantTree, err := ArchiveTreeHash(archive)
	if err != nil {
		t.Fatal(err)
	}
	gotTree, err := TreeHash(entryDir)
	if err != nil {
		t.Fatal(err)
	}
	if wantTree != gotTree {
		t.Fatalf("ArchiveTreeHash = %s != TreeHash = %s", wantTree, gotTree)
	}

	// Attack 1: tamper with cached source AND rewrite .oakdigest to match the
	// tampered tree while keeping the pinned archive digest line.
	mathFile := filepath.Join(entryDir, "math", "math.oak")
	if err := os.WriteFile(mathFile, []byte("package math\npub one: (): i32 = 999\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := WriteRecord(entryDir, pinned); err != nil {
		t.Fatal(err)
	}
	if results := VerifyCache(cache, manifest); len(results) != 1 || results[0].State != "modified" || !strings.Contains(results[0].Detail, "pinned archive tree") {
		t.Fatalf("VerifyCache must reject rewritten .oakdigest after source edit, got %+v", results)
	}
	if state, _ := VerifyCachedEntry(entryDir, pinned); state != "modified" {
		t.Fatalf("VerifyCachedEntry(dir, pinned) must reject rewritten .oakdigest, got %q", state)
	}
	if err := fetcher.Download(context.Background(), manifest); err == nil || !strings.Contains(err.Error(), "pinned archive tree") {
		t.Fatalf("Fetcher.Download must reject tampered cache with rewritten .oakdigest, got %v", err)
	}

	// Restore original file + record so baseline passes again.
	if err := os.WriteFile(mathFile, []byte("package math\npub one: (): i32 = 1\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := WriteRecord(entryDir, pinned); err != nil {
		t.Fatal(err)
	}
	if results := VerifyCache(cache, manifest); len(results) != 1 || results[0].State != "ok" {
		t.Fatalf("restored VerifyCache failed: %+v", results)
	}

	// Attack 2: replace the cached archive blob with a tampered archive.
	archivePath, err := ArchiveCachePath(cache, pinned)
	if err != nil {
		t.Fatal(err)
	}
	tamperedArchive := buildTarGz(t, []archiveEntry{
		{name: "oak.mod", body: "module example.com/dep\nversion 1.0.0\n"},
		{name: "math/math.oak", body: "package math\npub one: (): i32 = 999\n"},
	})
	if err := os.WriteFile(archivePath, tamperedArchive, 0o600); err != nil {
		t.Fatal(err)
	}
	if results := VerifyCache(cache, manifest); len(results) != 1 || results[0].State != "modified" || !strings.Contains(results[0].Detail, "does not match pinned") {
		t.Fatalf("VerifyCache must reject tampered archive blob, got %+v", results)
	}

	// Attack 3: delete the cached archive blob completely.
	if err := os.Remove(archivePath); err != nil {
		t.Fatal(err)
	}
	if results := VerifyCache(cache, manifest); len(results) != 1 || results[0].State != "modified" || !strings.Contains(results[0].Detail, "missing") {
		t.Fatalf("VerifyCache must fail closed when cached archive is deleted, got %+v", results)
	}
}
