package main

import (
	"errors"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"testing"

	"github.com/SCKelemen/oak/buildcache"
	"github.com/SCKelemen/oak/target"
	"github.com/SCKelemen/oak/toolchain"
)

func TestOakSolverCacheBuildSettings(t *testing.T) {
	key := func(native bool) string {
		t.Helper()
		value, err := oakSolverCacheKey("oak", "cc", target.Host(), toolchain.Driver{}, native, nil)
		if err != nil {
			t.Fatal(err)
		}
		return value
	}
	for _, tc := range []struct {
		name       string
		value      string
		nativeOnly bool
	}{
		{"OAK_NATIVE_ONLY", "sat_lit_true", true},
		{"OAK_NATIVE_LOOP_RESULT_HOMES", "1", true},
		{"OAK_NATIVE_UNROLL_SMALL", "1", true},
		{"OAK_OPT_BEAM", "2", true},
		{"OAK_OPT_SKIP", "elide-guards", true},
		{"OAK_VERIFY_ONLY", "lrat_fits", false},
		{"OAK_VERIFY_OFF", "components", false},
		{"OAK_VERIFY_BUDGET", "high", false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Setenv(tc.name, "")
			hosted, native := key(false), key(true)
			t.Setenv(tc.name, tc.value)
			if native == key(true) {
				t.Fatal("native build reused the previous cache key")
			}
			if same := hosted == key(false); same != tc.nativeOnly {
				t.Fatalf("hosted build kept the previous key: %v, want %v", same, tc.nativeOnly)
			}
			t.Setenv(tc.name, "")
			if hosted != key(false) || native != key(true) {
				t.Fatal("restoring the build settings changed the cache key")
			}
		})
	}
}

// The solver is compiled by the C driver, so the environment that changes
// that compiler's output is part of its cache key, as it is for an
// ordinary build (toolchain.EnvironmentIdentity, including OAK_CC_ENV).
func TestOakSolverCacheKeyHoldsCompilerEnvironment(t *testing.T) {
	key := func() string {
		t.Helper()
		value, err := oakSolverCacheKey("oak", "cc", target.Host(), toolchain.Driver{Kind: "clang"}, false, nil)
		if err != nil {
			t.Fatal(err)
		}
		return value
	}
	t.Setenv("OAK_CC_ENV", "")
	t.Setenv("SDKROOT", "")
	empty := key()
	t.Setenv("SDKROOT", "/sdk")
	set := key()
	if empty == set {
		t.Fatal("SDKROOT did not change the solver cache key")
	}
	t.Setenv("SDKROOT", "")
	if key() != empty {
		t.Fatal("restoring SDKROOT did not restore the solver cache key")
	}

	t.Setenv("OAK_CC_ENV", "STANDIN_MODE")
	t.Setenv("STANDIN_MODE", "fast")
	fast := key()
	t.Setenv("STANDIN_MODE", "slow")
	if fast == key() {
		t.Fatal("a variable OAK_CC_ENV names did not change the solver cache key")
	}
	slow := key()
	t.Setenv("UNRELATED", "value")
	if key() != slow {
		t.Fatal("an unrelated environment variable changed the solver cache key")
	}
}

func TestOakSolverCacheIntegrity(t *testing.T) {
	for _, fault := range []string{"unchanged", "modified", "truncated", "missing", "symlink", "not-executable", "missing-manifest", "malformed-manifest", "wrong-key", "path-digest", "unknown-field", "trailing-data"} {
		t.Run(fault, func(t *testing.T) {
			dir := filepath.Join(t.TempDir(), "cache")
			builds := 0
			build := func(work, binary string) error {
				builds++
				if work == dir {
					t.Fatal("build shares published cache directory")
				}
				return os.WriteFile(binary, []byte("original executable"), 0o700)
			}
			binary, err := oakSolverCachedBinary(dir, "key", build)
			if err != nil {
				t.Fatal(err)
			}
			check := func(err error) {
				t.Helper()
				if err != nil {
					t.Fatal(err)
				}
			}
			manifest := filepath.Join(dir, "manifest.json")
			switch fault {
			case "modified":
				check(os.WriteFile(binary, []byte("replaced executable"), 0o700))
			case "truncated":
				check(os.Truncate(binary, 0))
			case "missing":
				check(os.Remove(binary))
			case "symlink":
				target := filepath.Join(t.TempDir(), "target")
				check(os.WriteFile(target, []byte("original executable"), 0o700))
				check(os.Remove(binary))
				check(os.Symlink(target, binary))
			case "not-executable":
				check(os.Chmod(binary, 0o600))
			case "missing-manifest":
				check(os.Remove(manifest))
			case "malformed-manifest":
				check(os.WriteFile(manifest, []byte("{"), 0o600))
			case "wrong-key":
				data, err := os.ReadFile(manifest)
				check(err)
				check(os.WriteFile(manifest, []byte(strings.Replace(string(data), `"key":"key"`, `"key":"other"`, 1)), 0o600))
			case "path-digest":
				check(os.WriteFile(manifest, []byte(`{"key":"key","sha256":"../../outside"}`), 0o600))
			case "unknown-field":
				data, err := os.ReadFile(manifest)
				check(err)
				check(os.WriteFile(manifest, []byte(strings.Replace(string(data), `}`, `,"extra":true}`, 1)), 0o600))
			case "trailing-data":
				data, err := os.ReadFile(manifest)
				check(err)
				check(os.WriteFile(manifest, append(data, []byte(" trailing")...), 0o600))
			}
			rebuilt, err := oakSolverCachedBinary(dir, "key", build)
			check(err)
			want := 2
			if fault == "unchanged" {
				want = 1
			}
			if builds != want {
				t.Fatalf("build count %d, want %d", builds, want)
			}
			data, err := os.ReadFile(rebuilt)
			check(err)
			if string(data) != "original executable" {
				t.Fatalf("returned corrupt executable: %q", data)
			}
		})
	}
}

func TestOakSolverCacheFailedBuild(t *testing.T) {
	dir := filepath.Join(t.TempDir(), "cache")
	failed := errors.New("compiler failed")
	path, err := oakSolverCachedBinary(dir, "key", func(work, binary string) error {
		if err := os.WriteFile(binary, []byte("partial"), 0o700); err != nil {
			return err
		}
		return failed
	})
	if !errors.Is(err, failed) || path != "" {
		t.Fatalf("got %q, %v", path, err)
	}
	entries, err := os.ReadDir(dir)
	if err != nil {
		t.Fatal(err)
	}
	if len(entries) != 0 {
		t.Fatalf("failed build left published or staging files: %v", entries)
	}
}

func TestOakSolverCacheConcurrent(t *testing.T) {
	dir := filepath.Join(t.TempDir(), "cache")
	builds := 0
	var wg sync.WaitGroup
	for range 8 {
		wg.Go(func() {
			_, err := oakSolverCachedBinary(dir, "key", func(_, binary string) error {
				builds++
				return os.WriteFile(binary, []byte("executable"), 0o700)
			})
			if err != nil {
				t.Error(err)
			}
		})
	}
	wg.Wait()
	if builds != 1 {
		t.Fatalf("built %d times", builds)
	}
}

func TestOakSolverCompilerContentIdentity(t *testing.T) {
	path := filepath.Join(t.TempDir(), "compiler")
	if err := os.WriteFile(path, []byte("first"), 0o700); err != nil {
		t.Fatal(err)
	}
	info, err := os.Stat(path)
	if err != nil {
		t.Fatal(err)
	}
	first, err := buildcache.FileDigest(path)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(path, []byte("other"), 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.Chtimes(path, info.ModTime(), info.ModTime()); err != nil {
		t.Fatal(err)
	}
	second, err := buildcache.FileDigest(path)
	if err != nil {
		t.Fatal(err)
	}
	if first == second {
		t.Fatal("same-sized compiler replacement preserving mtime reused identity")
	}
}
