//go:build unix

package buildcache

import (
	"errors"
	"io/fs"
	"os"
	"path/filepath"
	"strings"
	"syscall"
	"testing"
)

// The proof caches' directories are created for the current user alone,
// below a cache root that may already exist with another mode.
func TestProofCacheDirIsPrivate(t *testing.T) {
	// Whatever the umask, the mode is the one asked for.
	defer syscall.Umask(syscall.Umask(0))
	for _, named := range []bool{false, true} {
		root := filepath.Join(t.TempDir(), "missing", "root")
		t.Setenv("OAKCACHE", root)
		t.Setenv("OAKPROOFCACHE", "")
		proof := filepath.Join(root, "proof")
		if named {
			t.Setenv("OAKCACHE", "off")
			t.Setenv("OAKPROOFCACHE", root)
			proof = root
		}
		for _, cache := range []string{ProofVerdicts, ProofSolver} {
			dir, err := ProofCacheDir(cache)
			if err != nil || dir != filepath.Join(proof, cache) {
				t.Fatalf("ProofCacheDir(%s) = %q, %v", cache, dir, err)
			}
			for _, made := range []string{root, proof, dir} {
				info, err := os.Lstat(made)
				if err != nil || !info.IsDir() || info.Mode().Perm() != 0o700 {
					t.Fatalf("%s: %v, %v; want a directory of mode 0700", made, info.Mode(), err)
				}
			}
		}
	}
	// A cache root the build cache made earlier (mode 0755) is the
	// user's and nobody else can write it.
	root := t.TempDir()
	if err := os.Chmod(root, 0o755); err != nil {
		t.Fatal(err)
	}
	t.Setenv("OAKCACHE", root)
	t.Setenv("OAKPROOFCACHE", "")
	if _, err := ProofCacheDir(ProofVerdicts); err != nil {
		t.Fatal(err)
	}
}

// A directory on the way to a proof cache that someone else may write, or
// that is not a directory, makes the cache unusable, and nothing is created
// below it.
func TestProofCacheDirRefusesSharedDirectories(t *testing.T) {
	for _, c := range []struct {
		name   string
		spoil  func(t *testing.T, root string) string // returns the refused path
		reason string
		below  string // must not exist afterwards, relative to root
	}{
		{"group-writable root", func(t *testing.T, root string) string {
			chmod(t, root, 0o770)
			return root
		}, "is writable by its group or by others (mode 0770)", "proof"},
		{"other-writable proof directory", func(t *testing.T, root string) string {
			proof := filepath.Join(root, "proof")
			mkdir(t, proof, 0o700)
			chmod(t, proof, 0o707)
			return proof
		}, "is writable by its group or by others (mode 0707)", "proof/verdict"},
		{"world-writable cache directory", func(t *testing.T, root string) string {
			dir := filepath.Join(root, "proof", "verdict")
			mkdir(t, dir, 0o700)
			chmod(t, dir, 0o777)
			return dir
		}, "is writable by its group or by others (mode 0777)", ""},
		{"symbolic link", func(t *testing.T, root string) string {
			proof := filepath.Join(root, "proof")
			if err := os.Symlink(t.TempDir(), proof); err != nil {
				t.Fatal(err)
			}
			return proof
		}, "is a symbolic link, not a directory", ""},
		{"regular file", func(t *testing.T, root string) string {
			proof := filepath.Join(root, "proof")
			if err := os.WriteFile(proof, nil, 0o600); err != nil {
				t.Fatal(err)
			}
			return proof
		}, "is not a directory", ""},
	} {
		t.Run(c.name, func(t *testing.T) {
			root := t.TempDir()
			t.Setenv("OAKCACHE", root)
			t.Setenv("OAKPROOFCACHE", "")
			refused := c.spoil(t, root)
			dir, err := ProofCacheDir(ProofVerdicts)
			var untrusted *UntrustedError
			if !errors.As(err, &untrusted) {
				t.Fatalf("ProofCacheDir = %q, %v; want an UntrustedError", dir, err)
			}
			if untrusted.Path != refused || untrusted.Reason != c.reason {
				t.Fatalf("refused %q: %q; want %q: %q", untrusted.Path, untrusted.Reason, refused, c.reason)
			}
			if c.below != "" {
				if _, err := os.Lstat(filepath.Join(root, c.below)); !errors.Is(err, fs.ErrNotExist) {
					t.Fatalf("%s was created below a refused directory: %v", c.below, err)
				}
			}
		})
	}
}

// A cached file is read only when it is a regular file of the current
// user's that neither group nor others may write.
func TestReadPrivateFile(t *testing.T) {
	dir := t.TempDir()
	path := filepath.Join(dir, "entry")
	if err := os.WriteFile(path, []byte("contents"), 0o600); err != nil {
		t.Fatal(err)
	}
	for _, mode := range []os.FileMode{0o600, 0o644, 0o400, 0o755} {
		chmod(t, path, mode)
		data, err := ReadPrivateFile(path)
		if err != nil || string(data) != "contents" || CheckPrivateFile(path) != nil {
			t.Fatalf("mode %04o: %q, %v, %v", mode, data, err, CheckPrivateFile(path))
		}
	}
	for _, mode := range []os.FileMode{0o620, 0o602, 0o666, 0o775} {
		chmod(t, path, mode)
		var untrusted *UntrustedError
		if _, err := ReadPrivateFile(path); !errors.As(err, &untrusted) || untrusted.Path != path {
			t.Fatalf("mode %04o was read: %v", mode, err)
		}
		if err := CheckPrivateFile(path); !errors.As(err, &untrusted) {
			t.Fatalf("mode %04o passed CheckPrivateFile: %v", mode, err)
		}
	}
	chmod(t, path, 0o600)
	link := filepath.Join(dir, "link")
	if err := os.Symlink(path, link); err != nil {
		t.Fatal(err)
	}
	var untrusted *UntrustedError
	if _, err := ReadPrivateFile(link); !errors.As(err, &untrusted) || untrusted.Reason != "is not a regular file" {
		t.Fatalf("a symbolic link was read: %v", err)
	}
	if err := CheckPrivateFile(link); !errors.As(err, &untrusted) {
		t.Fatalf("a symbolic link passed CheckPrivateFile: %v", err)
	}
	if err := CheckPrivateFile(dir); !errors.As(err, &untrusted) {
		t.Fatalf("a directory passed CheckPrivateFile: %v", err)
	}
	if _, err := ReadPrivateFile(filepath.Join(dir, "absent")); !errors.Is(err, fs.ErrNotExist) || errors.As(err, &untrusted) {
		t.Fatalf("a missing file must be an ordinary miss: %v", err)
	}
	if err := CheckPrivateDir(filepath.Join(dir, "absent")); !errors.Is(err, fs.ErrNotExist) || errors.As(err, &untrusted) {
		t.Fatalf("a missing directory must be an ordinary miss: %v", err)
	}
}

// What another user owns is refused whatever its mode: the root directory
// and the password file are root's on every Unix.
func TestCheckPrivateRefusesAnotherOwner(t *testing.T) {
	if os.Geteuid() == 0 {
		t.Skip("running as the owner of the system's files")
	}
	var untrusted *UntrustedError
	if err := CheckPrivateDir("/"); !errors.As(err, &untrusted) || !strings.HasPrefix(untrusted.Reason, "is owned by user 0, not by the current user") {
		t.Fatalf("the root directory passed as the current user's: %v", err)
	}
	const file = "/etc/passwd"
	if info, err := os.Lstat(file); err != nil || !info.Mode().IsRegular() {
		t.Skipf("%s is not a regular file here", file)
	}
	if err := CheckPrivateFile(file); !errors.As(err, &untrusted) || !strings.HasPrefix(untrusted.Reason, "is owned by user 0") {
		t.Fatalf("%s passed as the current user's: %v", file, err)
	}
	if data, err := ReadPrivateFile(file); !errors.As(err, &untrusted) || data != nil {
		t.Fatalf("%s was read as the current user's: %v", file, err)
	}
}

func chmod(t *testing.T, path string, mode os.FileMode) {
	t.Helper()
	if err := os.Chmod(path, mode); err != nil {
		t.Fatal(err)
	}
}

func mkdir(t *testing.T, path string, mode os.FileMode) {
	t.Helper()
	if err := os.MkdirAll(path, mode); err != nil {
		t.Fatal(err)
	}
}
