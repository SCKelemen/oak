package buildcache

import (
	"errors"
	"os"
	"path/filepath"
	"runtime"
	"testing"
)

func TestKeyStoreLookupClean(t *testing.T) {
	t.Setenv("OAKCACHE", t.TempDir())
	a, b := Key("int main(){}", "", "cc|1|2", "-O1"), Key("int main(){return 1;}", "", "cc|1|2", "-O1")
	if a == b || len(a) != 64 {
		t.Fatalf("keys must differ and be hex digests: %s %s", a, b)
	}
	if Key("a", "b") == Key("ab", "") {
		t.Fatal("key must be injective over part boundaries")
	}
	if _, ok := Lookup(a); ok {
		t.Fatal("empty cache must miss")
	}
	binary := filepath.Join(t.TempDir(), "prog")
	if err := os.WriteFile(binary, []byte("#!/bin/sh\nexit 0\n"), 0o700); err != nil {
		t.Fatal(err)
	}
	if err := Store(a, binary); err != nil {
		t.Fatal(err)
	}
	cached, ok := Lookup(a)
	if !ok {
		t.Fatal("stored entry must hit")
	}
	if info, err := os.Stat(cached); err != nil || info.Mode()&0o111 == 0 {
		t.Fatalf("cached entry must be executable: %v", err)
	}
	out := filepath.Join(t.TempDir(), "copy")
	if err := Copy(cached, out); err != nil {
		t.Fatal(err)
	}
	if data, _ := os.ReadFile(out); string(data) != "#!/bin/sh\nexit 0\n" {
		t.Fatalf("copy = %q", data)
	}
	if _, err := Clean(); err != nil {
		t.Fatal(err)
	}
	if _, ok := Lookup(a); ok {
		t.Fatal("clean must empty the cache")
	}
	t.Setenv("OAKCACHE", "off")
	if _, err := Dir(); err != ErrDisabled {
		t.Fatalf("OAKCACHE=off must disable: %v", err)
	}
	if _, ok := Lookup(a); ok {
		t.Fatal("disabled cache must miss")
	}
}

func TestBuildCacheEnforcesPrivacy(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("unix permissions test")
	}
	root := t.TempDir()
	t.Setenv("OAKCACHE", root)
	key := Key("privacy-check")
	source := filepath.Join(t.TempDir(), "prog")
	if err := os.WriteFile(source, []byte("#!/bin/sh\nexit 0\n"), 0o700); err != nil {
		t.Fatal(err)
	}
	if err := Store(key, source); err != nil {
		t.Fatal(err)
	}
	path, err := entryPath(key)
	if err != nil {
		t.Fatal(err)
	}
	shard := filepath.Dir(path)
	if info, err := os.Lstat(shard); err != nil || info.Mode().Perm() != 0o700 {
		t.Fatalf("shard mode = %v, %v; want 0700", info.Mode().Perm(), err)
	}
	cached, ok := Lookup(key)
	if !ok {
		t.Fatal("private entry must hit")
	}
	// Group-writable cached binary must be refused.
	if err := os.Chmod(cached, 0o770); err != nil {
		t.Fatal(err)
	}
	if _, ok := Lookup(key); ok {
		t.Fatal("group-writable binary must miss")
	}
	if err := os.Chmod(cached, 0o700); err != nil {
		t.Fatal(err)
	}
	// Group-writable manifest must be refused.
	if err := os.Chmod(path+".json", 0o660); err != nil {
		t.Fatal(err)
	}
	if _, ok := Lookup(key); ok {
		t.Fatal("group-writable manifest must miss")
	}
	if err := os.Chmod(path+".json", 0o600); err != nil {
		t.Fatal(err)
	}
	// World-writable shard directory must fail both Lookup and Store.
	if err := os.Chmod(shard, 0o777); err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { _ = os.Chmod(shard, 0o700) })
	if _, ok := Lookup(key); ok {
		t.Fatal("world-writable shard must miss")
	}
	var untrusted *UntrustedError
	if err := Store(key, source); !errors.As(err, &untrusted) {
		t.Fatalf("Store in world-writable shard = %v; want UntrustedError", err)
	}
}
