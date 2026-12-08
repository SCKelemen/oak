//go:build unix

package buildcache

import (
	"encoding/json"
	"errors"
	"io/fs"
	"os"
	"path/filepath"
	"syscall"
	"testing"
)

// The ordinary build cache holds executables a later build runs, so it is
// created and read under the proof caches' private-directory discipline:
// directories 0700, the manifest and executable 0600 and 0700, and every
// directory from the cache root to the shard owned by the current user and
// not writable by its group or others.
func TestBuildCacheCreatesPrivateEntries(t *testing.T) {
	defer syscall.Umask(syscall.Umask(0))
	root := filepath.Join(t.TempDir(), "missing", "root")
	t.Setenv("OAKCACHE", root)
	key := Key("inputs")
	source := writeFile(t, filepath.Join(t.TempDir(), "source"), "original executable", 0o700)
	if err := Store(key, source); err != nil {
		t.Fatal(err)
	}
	path, err := entryPath(key)
	if err != nil {
		t.Fatal(err)
	}
	for _, dir := range []string{root, filepath.Join(root, "build"), filepath.Dir(path)} {
		info, err := os.Lstat(dir)
		if err != nil || !info.IsDir() || info.Mode().Perm() != 0o700 {
			t.Fatalf("%s: %v, %v; want a directory of mode 0700", dir, info.Mode(), err)
		}
	}
	for _, file := range []struct {
		path string
		mode os.FileMode
	}{
		{path + ".json", 0o600},
		{path + "-" + mustManifestDigest(t, path), 0o700},
	} {
		info, err := os.Lstat(file.path)
		if err != nil || !info.Mode().IsRegular() || info.Mode().Perm() != file.mode {
			t.Fatalf("%s: %v, %v; want a regular file of mode %04o", file.path, info.Mode(), err, file.mode)
		}
	}
	cached, ok := Lookup(key)
	if !ok {
		t.Fatal("a private entry missed")
	}
	data, err := os.ReadFile(cached)
	if err != nil || string(data) != "original executable" {
		t.Fatalf("cached executable = %q, %v", data, err)
	}
}

func mustManifestDigest(t *testing.T, path string) string {
	t.Helper()
	data, err := os.ReadFile(path + ".json")
	if err != nil {
		t.Fatal(err)
	}
	var entry manifest
	if err := json.Unmarshal(data, &entry); err != nil {
		t.Fatal(err)
	}
	return entry.Digest
}

// A cache directory that another user may write is refused, whether it is
// the cache root, the build directory, or the key's shard, and nothing is
// written below it. A cache root the build cache made earlier with mode
// 0755 is still the current user's alone and remains usable.
func TestBuildCacheRefusesSharedDirectories(t *testing.T) {
	setup := func(t *testing.T) (root, key string) {
		t.Helper()
		root = t.TempDir()
		t.Setenv("OAKCACHE", root)
		key = Key("inputs")
		source := writeFile(t, filepath.Join(t.TempDir(), "source"), "original executable", 0o700)
		if err := Store(key, source); err != nil {
			t.Fatal(err)
		}
		return root, key
	}
	for _, tc := range []struct {
		name   string
		spoil  func(t *testing.T, root, key string) string // returns the refused path
		reason string
	}{
		{"group-writable root", func(t *testing.T, root, key string) string {
			chmod(t, root, 0o770)
			return root
		}, "is writable by its group or by others (mode 0770)"},
		{"world-writable build directory", func(t *testing.T, root, key string) string {
			dir := filepath.Join(root, "build")
			chmod(t, dir, 0o777)
			return dir
		}, "is writable by its group or by others (mode 0777)"},
		{"world-writable shard", func(t *testing.T, root, key string) string {
			path, err := entryPath(key)
			if err != nil {
				t.Fatal(err)
			}
			chmod(t, filepath.Dir(path), 0o707)
			return filepath.Dir(path)
		}, "is writable by its group or by others (mode 0707)"},
		{"symbolic link", func(t *testing.T, root, key string) string {
			path, err := entryPath(key)
			if err != nil {
				t.Fatal(err)
			}
			shard := filepath.Dir(path)
			real := shard + "-real"
			if err := os.Rename(shard, real); err != nil {
				t.Fatal(err)
			}
			if err := os.Symlink(real, shard); err != nil {
				t.Fatal(err)
			}
			return shard
		}, "is a symbolic link, not a directory"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			root, key := setup(t)
			refused := tc.spoil(t, root, key)
			if got, ok := Lookup(key); ok || got != "" {
				t.Fatalf("a shared cache was read: %q", got)
			}
			source := writeFile(t, filepath.Join(t.TempDir(), "source"), "replacement", 0o700)
			err := Store(key, source)
			var untrusted *UntrustedError
			if !errors.As(err, &untrusted) || untrusted.Path != refused || untrusted.Reason != tc.reason {
				t.Fatalf("Store = %v; want %q: %q", err, refused, tc.reason)
			}
		})
	}

	// The old build cache's 0755 directories are private enough.
	root, key := setup(t)
	chmod(t, root, 0o755)
	chmod(t, filepath.Join(root, "build"), 0o755)
	if _, ok := Lookup(key); !ok {
		t.Fatal("a 0755 cache owned by the current user was refused")
	}

	// A cache root owned by another user is refused even with mode 0755.
	if os.Geteuid() == 0 {
		t.Skip("running as the owner of the system's files")
	}
	t.Setenv("OAKCACHE", "/")
	if _, ok := Lookup(Key("inputs")); ok {
		t.Fatal("a cache root owned by another user was read")
	}
	source := writeFile(t, filepath.Join(t.TempDir(), "source"), "replacement", 0o700)
	var untrusted *UntrustedError
	if err := Store(Key("inputs"), source); !errors.As(err, &untrusted) || untrusted.Path != "/" {
		t.Fatalf("Store in a foreign cache root = %v", err)
	}
}

// A cache an earlier version made — directories 0755, a manifest 0644 and
// an executable 0755, none writable by group or others — is still usable;
// only a cache another user may write is refused. New entries are written
// 0700/0600, and the next Store tightens the ones it replaces.
func TestBuildCacheAcceptsPreviousPrivateModes(t *testing.T) {
	t.Setenv("OAKCACHE", t.TempDir())
	key := Key("inputs")
	source := writeFile(t, filepath.Join(t.TempDir(), "source"), "original executable", 0o700)
	if err := Store(key, source); err != nil {
		t.Fatal(err)
	}
	path, err := entryPath(key)
	if err != nil {
		t.Fatal(err)
	}
	binary := path + "-" + mustManifestDigest(t, path)
	root := filepath.Dir(filepath.Dir(filepath.Dir(path)))
	for _, dir := range []string{root, filepath.Join(root, "build"), filepath.Dir(path)} {
		chmod(t, dir, 0o755)
	}
	chmod(t, path+".json", 0o644)
	chmod(t, binary, 0o755)
	if got, ok := Lookup(key); !ok || got != binary {
		t.Fatalf("an earlier version's cache was refused: %q, %v", got, ok)
	}
	replacement := writeFile(t, filepath.Join(t.TempDir(), "replacement"), "replacement executable", 0o700)
	if err := Store(key, replacement); err != nil {
		t.Fatal(err)
	}
	path, err = entryPath(key)
	if err != nil {
		t.Fatal(err)
	}
	if info, err := os.Lstat(path + ".json"); err != nil || info.Mode().Perm() != 0o600 {
		t.Fatalf("the replaced manifest has mode %v: %v", info.Mode(), err)
	}
	if info, err := os.Lstat(path + "-" + mustManifestDigest(t, path)); err != nil || info.Mode().Perm() != 0o700 {
		t.Fatalf("the replaced executable has mode %v: %v", info.Mode(), err)
	}
}

// A manifest or executable another user may write is not read, even when
// its digest is the one the manifest names. Private modes that do not let
// others write are accepted.
func TestBuildCacheRefusesWritableEntryFiles(t *testing.T) {
	t.Setenv("OAKCACHE", t.TempDir())
	key := Key("inputs")
	source := writeFile(t, filepath.Join(t.TempDir(), "source"), "original executable", 0o700)
	if err := Store(key, source); err != nil {
		t.Fatal(err)
	}
	path, err := entryPath(key)
	if err != nil {
		t.Fatal(err)
	}
	binary := path + "-" + mustManifestDigest(t, path)
	for _, tc := range []struct {
		name string
		path string
	}{
		{"manifest", path + ".json"},
		{"executable", binary},
	} {
		t.Run(tc.name, func(t *testing.T) {
			chmod(t, tc.path, 0o666)
			if got, ok := Lookup(key); ok || got != "" {
				t.Fatalf("an entry file others may write was read: %q", got)
			}
			chmod(t, tc.path, 0o644)
			if tc.name == "executable" {
				chmod(t, tc.path, 0o755)
			}
			if _, ok := Lookup(key); !ok {
				t.Fatal("an entry file others may not write was refused")
			}
		})
	}
	// A symbolic link is not the file the compiler wrote.
	if err := os.Remove(path + ".json"); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(binary, path+".json"); err != nil {
		t.Fatal(err)
	}
	if got, ok := Lookup(key); ok || got != "" {
		t.Fatalf("a manifest symbolic link was read: %q", got)
	}
}

// The ordinary cache's own substitution attack: a script is published
// under the digest its manifest names, exactly as a process that can write
// a shared OAKCACHE would do. In a private cache that is a consistent entry
// and is read; once the cache directories are shared it is refused, and a
// Store there writes nothing.
func TestBuildCacheSubstitutionIgnoredWhenShared(t *testing.T) {
	root := t.TempDir()
	t.Setenv("OAKCACHE", root)
	key := Key("inputs")
	source := writeFile(t, filepath.Join(t.TempDir(), "source"), "original executable", 0o700)
	if err := Store(key, source); err != nil {
		t.Fatal(err)
	}
	path, err := entryPath(key)
	if err != nil {
		t.Fatal(err)
	}
	script := "#!/bin/sh\necho attacker code ran\nexit 7\n"
	scriptPath := writeFile(t, filepath.Join(t.TempDir(), "script"), script, 0o700)
	digest, err := FileDigest(scriptPath)
	if err != nil {
		t.Fatal(err)
	}
	substituted := path + "-" + digest
	if err := os.WriteFile(substituted, []byte(script), 0o755); err != nil {
		t.Fatal(err)
	}
	entry, err := json.Marshal(manifest{Key: key, Digest: digest})
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(path+".json", entry, 0o600); err != nil {
		t.Fatal(err)
	}
	// The same user's write is a consistent entry; the cache's contract is
	// content addressing, not protection from its owner.
	if got, ok := Lookup(key); !ok || got != substituted {
		t.Fatalf("a consistent private entry missed: %q, %v", got, ok)
	}
	// A shared OAKCACHE is another matter: refuse every directory.
	for _, dir := range []string{root, filepath.Join(root, "build"), filepath.Dir(path)} {
		chmod(t, dir, 0o777)
	}
	if got, ok := Lookup(key); ok || got != "" {
		t.Fatalf("a substituted shared entry was read: %q", got)
	}
	if err := Store(key, source); err == nil {
		t.Fatal("Store wrote into a shared cache")
	}
	if data, err := os.ReadFile(path + ".json"); err != nil || string(data) != string(entry) {
		t.Fatalf("a refused Store changed the shared entry: %q, %v", data, err)
	}
	if _, err := os.Lstat(filepath.Join(filepath.Dir(path), ".entry-0")); !errors.Is(err, fs.ErrNotExist) {
		t.Fatalf("a refused Store left scratch behind: %v", err)
	}
}

// A key's manifest must name the key and a content-named executable of
// exactly those bytes; a rename or a manifest for another entry is a miss.
func TestBuildCacheManifestExecutableConsistency(t *testing.T) {
	t.Setenv("OAKCACHE", t.TempDir())
	key := Key("inputs")
	source := writeFile(t, filepath.Join(t.TempDir(), "source"), "original executable", 0o700)
	if err := Store(key, source); err != nil {
		t.Fatal(err)
	}
	path, err := entryPath(key)
	if err != nil {
		t.Fatal(err)
	}
	digest := mustManifestDigest(t, path)
	binary := path + "-" + digest
	if err := os.Rename(binary, binary+"-renamed"); err != nil {
		t.Fatal(err)
	}
	if got, ok := Lookup(key); ok || got != "" {
		t.Fatalf("a renamed executable was found: %q", got)
	}
	if err := os.Rename(binary+"-renamed", binary); err != nil {
		t.Fatal(err)
	}
	other := Key("other")
	entry, err := json.Marshal(manifest{Key: other, Digest: digest})
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(path+".json", entry, 0o600); err != nil {
		t.Fatal(err)
	}
	if got, ok := Lookup(key); ok || got != "" {
		t.Fatalf("a manifest for another key was read: %q", got)
	}
	absent := writeFile(t, filepath.Join(t.TempDir(), "absent"), "never published", 0o700)
	absentDigest, err := FileDigest(absent)
	if err != nil {
		t.Fatal(err)
	}
	entry, err = json.Marshal(manifest{Key: key, Digest: absentDigest})
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(path+".json", entry, 0o600); err != nil {
		t.Fatal(err)
	}
	if got, ok := Lookup(key); ok || got != "" {
		t.Fatalf("a manifest naming an absent content object was read: %q", got)
	}
}
