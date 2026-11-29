package compiler

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/modules"
)

// modules-packages F4: the module loader must verify a cached dependency's
// digest pin and reject symlink smuggling before compiling it.
func TestModuleLoaderEnforcesCachePinAndRefusesSymlinks(t *testing.T) {
	cache := t.TempDir()
	entry := filepath.Join(cache, "example.org", "dep@v1.0.0")
	if err := os.MkdirAll(filepath.Join(entry, "p"), 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(entry, "oak.mod"), []byte("module example.org/dep\nversion 1.0.0\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(entry, "p", "p.oak"), []byte("package p\n\npub v: (): i32 = 42\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	actualDigest := "sha256:" + strings.Repeat("a", 64)
	wrongDigest := "sha256:" + strings.Repeat("b", 64)
	if err := modules.WriteRecord(entry, actualDigest); err != nil {
		t.Fatal(err)
	}

	app := t.TempDir()
	if err := os.WriteFile(filepath.Join(app, "main.oak"), []byte("package main\n\nimport(\"example.org/dep/p\")\n\nmain: (): i32 = p.v()\n"), 0o644); err != nil {
		t.Fatal(err)
	}

	// Matching pin succeeds.
	okMod := "module example.org/app\noak 0.1.0\nrequire example.org/dep 1.0.0 https://example.invalid/dep.tgz " + actualDigest + "\n"
	if err := os.WriteFile(filepath.Join(app, "oak.mod"), []byte(okMod), 0o644); err != nil {
		t.Fatal(err)
	}
	if _, err := New().WithPackageDir(app).WithModuleCache(cache).Check().Get(); err != nil {
		t.Fatalf("matching cached pin failed: %v", err)
	}

	// Mismatched pin is refused.
	badMod := "module example.org/app\noak 0.1.0\nrequire example.org/dep 1.0.0 https://example.invalid/dep.tgz " + wrongDigest + "\n"
	if err := os.WriteFile(filepath.Join(app, "oak.mod"), []byte(badMod), 0o644); err != nil {
		t.Fatal(err)
	}
	if _, err := New().WithPackageDir(app).WithModuleCache(cache).Check().Get(); err == nil || !strings.Contains(err.Error(), "pinned") {
		t.Fatalf("mismatched cached pin must fail closed, got: %v", err)
	}

	// Symlink smuggled into the cached module is refused even with matching pin.
	if err := os.WriteFile(filepath.Join(app, "oak.mod"), []byte(okMod), 0o644); err != nil {
		t.Fatal(err)
	}
	outside := filepath.Join(t.TempDir(), "injected.oak")
	if err := os.WriteFile(outside, []byte("package p\n\npub w: (): i32 = 1\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(outside, filepath.Join(entry, "p", "injected.oak")); err != nil {
		t.Fatal(err)
	}
	if _, err := New().WithPackageDir(app).WithModuleCache(cache).Check().Get(); err == nil || !strings.Contains(err.Error(), "symbolic link") {
		t.Fatalf("symlink inside cached module must fail closed, got: %v", err)
	}
}

// modules-packages F1: private and pub(opaque) structs with non-ABI field
// types must not break public API snapshots, and public structs with float
// fields must resolve their ABI cleanly.
func TestPublicAPISnapshotAdmitsPrivateOpaqueAndFloatStructs(t *testing.T) {
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "oak.mod"), []byte("module example.org/f1\noak 0.1.0\nversion 1.0.0\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	pkgDir := filepath.Join(dir, "p")
	if err := os.MkdirAll(pkgDir, 0o755); err != nil {
		t.Fatal(err)
	}
	src := `package p

Hidden: type = struct { label: string, ratio: f64 }
pub(opaque) Handle: type = struct { label: string, id: u32 }
pub Vec2: type = struct { x: f64, y: f32 }
pub count: (): u32 = u32(1)
`
	if err := os.WriteFile(filepath.Join(pkgDir, "p.oak"), []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	snap, err := New().WithPackageDir(pkgDir).APISnapshot("1.0.0").Get()
	if err != nil {
		t.Fatalf("APISnapshot failed: %v", err)
	}
	if _, err := ModuleAPISnapshot(dir, "1.0.0"); err != nil {
		t.Fatalf("ModuleAPISnapshot failed: %v", err)
	}
	if _, ok := snap.Exports["Vec2"]; !ok {
		t.Fatalf("snapshot missing Vec2 export: %+v", snap.Exports)
	}
	if snap.Exports["Vec2"].ABI == "" {
		t.Fatalf("Vec2 missing resolved ABI: %+v", snap.Exports["Vec2"])
	}
	if snap.Exports["Handle"].Kind != "opaque type" {
		t.Fatalf("Handle export = %+v, want opaque type", snap.Exports["Handle"])
	}
	if _, leaked := snap.Exports["Hidden"]; leaked {
		t.Fatalf("private struct Hidden leaked into public snapshot")
	}
}
