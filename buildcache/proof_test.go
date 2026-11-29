package buildcache

import (
	"errors"
	"io"
	"io/fs"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// The proof-cache directory (docs/spec/115-tooling.md §3.2) is proof/ under
// the cache root unless OAKPROOFCACHE names it; off turns it off, and so
// does a cache root that is off when OAKPROOFCACHE does not name a
// directory.
func TestProofDir(t *testing.T) {
	root, explicit := t.TempDir(), t.TempDir()
	for _, c := range []struct {
		name, cache, proof, want string
	}{
		{"under the cache root", root, "", filepath.Join(root, "proof")},
		{"cache root off", "off", "", ""},
		{"named", root, explicit, explicit},
		{"named, cache root off", "off", explicit, explicit},
		{"proof caches off alone", root, "off", ""},
		{"both off", "off", "off", ""},
	} {
		t.Run(c.name, func(t *testing.T) {
			t.Setenv("OAKCACHE", c.cache)
			t.Setenv("OAKPROOFCACHE", c.proof)
			dir, err := ProofDir()
			if c.want == "" {
				if !errors.Is(err, ErrDisabled) {
					t.Fatalf("ProofDir() = %q, %v; want ErrDisabled", dir, err)
				}
				if _, err := ProofCacheDir(ProofVerdicts); !errors.Is(err, ErrDisabled) {
					t.Fatalf("ProofCacheDir: %v; want ErrDisabled", err)
				}
				return
			}
			if err != nil || dir != c.want {
				t.Fatalf("ProofDir() = %q, %v; want %q", dir, err, c.want)
			}
		})
	}
	t.Run("relative", func(t *testing.T) {
		t.Chdir(root)
		t.Setenv("OAKCACHE", "off")
		t.Setenv("OAKPROOFCACHE", "rel")
		dir, err := ProofDir()
		if err != nil || !filepath.IsAbs(dir) || filepath.Base(dir) != "rel" {
			t.Fatalf("ProofDir() = %q, %v; want an absolute path ending in rel", dir, err)
		}
	})
}

// oak clean --cache: both proof caches go, the proof-cache directory and
// whatever else it holds stay.
func TestCleanProof(t *testing.T) {
	root := t.TempDir()
	t.Setenv("OAKCACHE", root)
	t.Setenv("OAKPROOFCACHE", "")
	var entries []string
	for _, cache := range []string{ProofVerdicts, ProofSolver} {
		dir, err := ProofCacheDir(cache)
		if err != nil {
			t.Fatal(err)
		}
		entry := filepath.Join(dir, "entry")
		if err := os.WriteFile(entry, []byte("cached"), 0o600); err != nil {
			t.Fatal(err)
		}
		entries = append(entries, entry)
	}
	kept := filepath.Join(root, "proof", "kept")
	if err := os.WriteFile(kept, nil, 0o600); err != nil {
		t.Fatal(err)
	}
	removed, err := CleanProof()
	want := []string{filepath.Join(root, "proof", ProofVerdicts), filepath.Join(root, "proof", ProofSolver)}
	if err != nil || strings.Join(removed, "\n") != strings.Join(want, "\n") {
		t.Fatalf("CleanProof() = %q, %v; want %q", removed, err, want)
	}
	for _, gone := range append(entries, want...) {
		if _, err := os.Lstat(gone); !errors.Is(err, fs.ErrNotExist) {
			t.Fatalf("%s survived CleanProof: %v", gone, err)
		}
	}
	if _, err := os.Lstat(kept); err != nil {
		t.Fatalf("CleanProof removed a file that is not a proof cache: %v", err)
	}
	if _, err := CleanProof(); err != nil {
		t.Fatalf("cleaning an empty cache: %v", err)
	}
	t.Setenv("OAKCACHE", "off")
	if _, err := CleanProof(); !errors.Is(err, ErrDisabled) {
		t.Fatalf("CleanProof with the caches off: %v", err)
	}

	// A link in place of proof/ must not send the removal elsewhere.
	elsewhere := t.TempDir()
	precious := filepath.Join(elsewhere, ProofVerdicts)
	if err := os.Mkdir(precious, 0o700); err != nil {
		t.Fatal(err)
	}
	root = t.TempDir()
	if err := os.Symlink(elsewhere, filepath.Join(root, "proof")); err != nil {
		t.Skipf("no symbolic links here: %v", err)
	}
	t.Setenv("OAKCACHE", root)
	var untrusted *UntrustedError
	if _, err := CleanProof(); !errors.As(err, &untrusted) || untrusted.Path != filepath.Join(root, "proof") {
		t.Fatalf("CleanProof through a symbolic link: %v", err)
	}
	if _, err := os.Lstat(precious); err != nil {
		t.Fatalf("CleanProof removed a directory through a symbolic link: %v", err)
	}
}

// A refusal is said once for each cache and scope.
func TestNoticeOncePerScope(t *testing.T) {
	saved := os.Stderr
	reader, writer, err := os.Pipe()
	if err != nil {
		t.Fatal(err)
	}
	os.Stderr = writer
	defer func() { os.Stderr = saved }()
	scope := t.TempDir()
	refusal := &UntrustedError{scope, "is writable by its group or by others (mode 0777)"}
	for range 3 {
		Notice("verdict cache", scope, refusal, "the bodies are verified")
	}
	Notice("solver cache", scope, refusal, "the solver is rebuilt")
	writer.Close()
	os.Stderr = saved
	out, err := io.ReadAll(reader)
	if err != nil {
		t.Fatal(err)
	}
	want := "oak: verdict cache not used: " + scope + " is writable by its group or by others (mode 0777); the bodies are verified\n" +
		"oak: solver cache not used: " + scope + " is writable by its group or by others (mode 0777); the solver is rebuilt\n"
	if string(out) != want {
		t.Fatalf("notices:\n%s\nwant:\n%s", out, want)
	}
}
