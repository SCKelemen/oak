package buildcache

import (
	"encoding/json"
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"sync"
	"testing"
)

func testFrontendFixture(t *testing.T) (FrontendManifest, string, string) {
	t.Helper()
	t.Setenv("OAKCACHE", t.TempDir())
	t.Setenv("OAK_TEST_TRACKED", "alpha")
	t.Setenv("OAK_MEASURED_TEST_TILE", "16")

	srcDir := t.TempDir()
	mainPath := filepath.Join(srcDir, "main.oak")
	writeFile(t, mainPath, "main: (): i32 = 42\n", 0o644)
	mainDigest, err := FileDigest(mainPath)
	if err != nil {
		t.Fatal(err)
	}
	mainReal, err := filepath.EvalSymlinks(mainPath)
	if err != nil {
		t.Fatal(err)
	}
	dirReal, err := filepath.EvalSymlinks(srcDir)
	if err != nil {
		t.Fatal(err)
	}

	exeKey := Key("frontend-test-exe")
	exeSource := writeFile(t, filepath.Join(t.TempDir(), "prog"), "#!/bin/sh\nexit 42\n", 0o755)
	if err := Store(exeKey, exeSource); err != nil {
		t.Fatal(err)
	}

	feKey := Key("frontend-test-manifest")
	absentPath := filepath.Join(srcDir, "oak.mod")
	noSrcDir := filepath.Join(srcDir, "nested")
	m := FrontendManifest{
		Version:       FrontendManifestVersion,
		Key:           feKey,
		ExeKey:        exeKey,
		DefaultOutput: "prog",
		InputSpelling: mainPath,
		Stderr:        "warning[OAK-D0102]: sample\n",
		Inputs: []FrontendInput{{
			Path:     mainPath,
			RealPath: mainReal,
			SHA256:   mainDigest,
		}},
		Dirs: []FrontendDir{{
			Path:       srcDir,
			RealPath:   dirReal,
			IncludeAsm: true,
			Files:      []string{"main.oak"},
		}},
		AbsentFiles:  []string{absentPath},
		NoSourceDirs: []string{noSrcDir},
		Env:          CaptureEnv([]string{"OAK_TEST_TRACKED", "OAK_TEST_UNSET"}),
		MeasuredEnv:  CaptureEnvPrefix("OAK_MEASURED_"),
	}
	return m, srcDir, mainPath
}

func TestFrontendManifestStoreLookupVerifyClean(t *testing.T) {
	m, _, _ := testFrontendFixture(t)
	envNames := []string{"OAK_TEST_TRACKED", "OAK_TEST_UNSET"}

	if _, ok := LookupFrontend(m.Key); ok {
		t.Fatal("empty cache must miss")
	}
	if err := StoreFrontend(m); err != nil {
		t.Fatalf("StoreFrontend: %v", err)
	}
	got, ok := LookupFrontend(m.Key)
	if !ok {
		t.Fatal("LookupFrontend missed after StoreFrontend")
	}
	if got.Stderr != m.Stderr || got.DefaultOutput != m.DefaultOutput || got.ExeKey != m.ExeKey {
		t.Fatalf("manifest mismatch: got %+v, want %+v", got, m)
	}
	bin, ok := VerifyFrontend(got, envNames, "OAK_MEASURED_", nil)
	if !ok || bin == "" {
		t.Fatalf("VerifyFrontend missed on unchanged inputs: bin=%q ok=%v", bin, ok)
	}

	// Clean removes front-end manifests as well as executable entries.
	if _, err := Clean(); err != nil {
		t.Fatal(err)
	}
	if _, ok := LookupFrontend(m.Key); ok {
		t.Fatal("Clean must remove front-end manifests")
	}

	// OAKCACHE=off disables both lookup and store.
	t.Setenv("OAKCACHE", "off")
	if err := StoreFrontend(m); err != ErrDisabled {
		t.Fatalf("StoreFrontend under OAKCACHE=off = %v, want ErrDisabled", err)
	}
	if _, ok := LookupFrontend(m.Key); ok {
		t.Fatal("LookupFrontend under OAKCACHE=off must miss")
	}
}

func TestFrontendManifestInvalidation(t *testing.T) {
	envNames := []string{"OAK_TEST_TRACKED", "OAK_TEST_UNSET"}

	t.Run("edit input same size and mtime", func(t *testing.T) {
		m, _, mainPath := testFrontendFixture(t)
		if err := StoreFrontend(m); err != nil {
			t.Fatal(err)
		}
		before, err := os.Stat(mainPath)
		if err != nil {
			t.Fatal(err)
		}
		writeFile(t, mainPath, "main: (): i32 = 43\n", 0o644)
		if err := os.Chtimes(mainPath, before.ModTime(), before.ModTime()); err != nil {
			t.Fatal(err)
		}
		got, ok := LookupFrontend(m.Key)
		if !ok {
			t.Fatal("manifest itself should still read")
		}
		if _, ok := VerifyFrontend(got, envNames, "OAK_MEASURED_", nil); ok {
			t.Fatal("edited input file with same size and mtime must invalidate")
		}
	})

	t.Run("delete input file", func(t *testing.T) {
		m, _, mainPath := testFrontendFixture(t)
		if err := StoreFrontend(m); err != nil {
			t.Fatal(err)
		}
		if err := os.Remove(mainPath); err != nil {
			t.Fatal(err)
		}
		got, _ := LookupFrontend(m.Key)
		if _, ok := VerifyFrontend(got, envNames, "OAK_MEASURED_", nil); ok {
			t.Fatal("deleted input file must invalidate")
		}
	})

	t.Run("add and delete oak and oakasm files in dir", func(t *testing.T) {
		m, srcDir, _ := testFrontendFixture(t)
		if err := StoreFrontend(m); err != nil {
			t.Fatal(err)
		}
		got, _ := LookupFrontend(m.Key)

		// Adding a _test.oak file does not affect non-test builds.
		writeFile(t, filepath.Join(srcDir, "foo_test.oak"), "// test\n", 0o644)
		if _, ok := VerifyFrontend(got, envNames, "OAK_MEASURED_", nil); !ok {
			t.Fatal("adding _test.oak when IncludeTests=false should stay valid")
		}

		// Adding a new .oak file invalidates immediately.
		extra := filepath.Join(srcDir, "extra.oak")
		writeFile(t, extra, "helper: (): i32 = 1\n", 0o644)
		if _, ok := VerifyFrontend(got, envNames, "OAK_MEASURED_", nil); ok {
			t.Fatal("adding .oak file to tracked dir must invalidate")
		}
		_ = os.Remove(extra)

		// Adding a .oakasm file when IncludeAsm=true invalidates immediately.
		asmFile := filepath.Join(srcDir, "fast.oakasm")
		writeFile(t, asmFile, "; asm\n", 0o644)
		if _, ok := VerifyFrontend(got, envNames, "OAK_MEASURED_", nil); ok {
			t.Fatal("adding .oakasm file when IncludeAsm=true must invalidate")
		}
	})

	t.Run("create absent manifest file", func(t *testing.T) {
		m, srcDir, _ := testFrontendFixture(t)
		if err := StoreFrontend(m); err != nil {
			t.Fatal(err)
		}
		writeFile(t, filepath.Join(srcDir, "oak.mod"), "module example.com/app\n", 0o644)
		got, _ := LookupFrontend(m.Key)
		if _, ok := VerifyFrontend(got, envNames, "OAK_MEASURED_", nil); ok {
			t.Fatal("creating a previously absent oak.mod must invalidate")
		}
	})

	t.Run("create oak file in nested no-source dir", func(t *testing.T) {
		m, srcDir, _ := testFrontendFixture(t)
		if err := StoreFrontend(m); err != nil {
			t.Fatal(err)
		}
		nested := filepath.Join(srcDir, "nested")
		if err := os.MkdirAll(nested, 0o755); err != nil {
			t.Fatal(err)
		}
		got, _ := LookupFrontend(m.Key)
		if _, ok := VerifyFrontend(got, envNames, "OAK_MEASURED_", nil); !ok {
			t.Fatal("empty conflict directory without .oak files should stay valid")
		}
		writeFile(t, filepath.Join(nested, "conflict.oak"), "package nested\n", 0o644)
		if _, ok := VerifyFrontend(got, envNames, "OAK_MEASURED_", nil); ok {
			t.Fatal("adding .oak file in nested conflict dir must invalidate")
		}
	})

	t.Run("env unset vs empty vs changed", func(t *testing.T) {
		m, _, _ := testFrontendFixture(t)
		if err := StoreFrontend(m); err != nil {
			t.Fatal(err)
		}
		got, _ := LookupFrontend(m.Key)

		t.Setenv("OAK_TEST_UNSET", "")
		if _, ok := VerifyFrontend(got, envNames, "OAK_MEASURED_", nil); ok {
			t.Fatal("setting previously unset env var to empty must invalidate")
		}
	})

	t.Run("measured env added changed removed", func(t *testing.T) {
		m, _, _ := testFrontendFixture(t)
		if err := StoreFrontend(m); err != nil {
			t.Fatal(err)
		}
		got, _ := LookupFrontend(m.Key)

		t.Setenv("OAK_MEASURED_EXTRA", "8")
		if _, ok := VerifyFrontend(got, envNames, "OAK_MEASURED_", nil); ok {
			t.Fatal("adding OAK_MEASURED_* env var must invalidate")
		}
		_ = os.Unsetenv("OAK_MEASURED_EXTRA")

		t.Setenv("OAK_MEASURED_TEST_TILE", "32")
		if _, ok := VerifyFrontend(got, envNames, "OAK_MEASURED_", nil); ok {
			t.Fatal("changing OAK_MEASURED_* env var must invalidate")
		}
	})

	t.Run("cached module verifier fail-closed", func(t *testing.T) {
		m, srcDir, _ := testFrontendFixture(t)
		m.CachedModules = []FrontendCachedModule{{Dir: srcDir, TreeHash: "sha256:abc"}}
		if err := StoreFrontend(m); err != nil {
			t.Fatal(err)
		}
		got, _ := LookupFrontend(m.Key)
		if _, ok := VerifyFrontend(got, envNames, "OAK_MEASURED_", nil); ok {
			t.Fatal("nil cached module verifier must fail closed when CachedModules is non-empty")
		}
		if _, ok := VerifyFrontend(got, envNames, "OAK_MEASURED_", func(FrontendCachedModule) bool { return false }); ok {
			t.Fatal("failing cached module verifier must invalidate")
		}
		if _, ok := VerifyFrontend(got, envNames, "OAK_MEASURED_", func(FrontendCachedModule) bool { return true }); !ok {
			t.Fatal("passing cached module verifier should hit")
		}
	})

	t.Run("missing or empty exe artifact removes stale manifest", func(t *testing.T) {
		m, _, _ := testFrontendFixture(t)
		if err := StoreFrontend(m); err != nil {
			t.Fatal(err)
		}
		exePath, err := entryPath(m.ExeKey)
		if err != nil {
			t.Fatal(err)
		}
		emptyDigest := "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
		emptyBin := exePath + "-" + emptyDigest
		writeFile(t, emptyBin, "", 0o755)
		data, err := json.Marshal(manifest{Key: m.ExeKey, Digest: emptyDigest})
		if err != nil {
			t.Fatal(err)
		}
		writeFile(t, exePath+".json", string(data), 0o600)

		got, ok := LookupFrontend(m.Key)
		if !ok {
			t.Fatal("manifest should exist before VerifyFrontend")
		}
		if _, ok := VerifyFrontend(got, envNames, "OAK_MEASURED_", nil); ok {
			t.Fatal("empty exe artifact must miss")
		}
		if _, err := os.Lstat(emptyBin); !os.IsNotExist(err) {
			t.Fatalf("empty exe artifact must be removed: %v", err)
		}
		if _, ok := LookupFrontend(m.Key); ok {
			t.Fatal("stale front-end manifest must be removed when ExeKey misses")
		}
	})
}

func TestFrontendManifestIntegrityAndPrivacy(t *testing.T) {
	for _, fault := range []string{"malformed", "wrong-version", "wrong-key", "invalid-exe-key", "empty-inputs", "symlink-manifest"} {
		t.Run(fault, func(t *testing.T) {
			m, _, _ := testFrontendFixture(t)
			if err := StoreFrontend(m); err != nil {
				t.Fatal(err)
			}
			_, shard, err := frontendShardDir(m.Key)
			if err != nil {
				t.Fatal(err)
			}
			path := filepath.Join(shard, m.Key+".json")
			switch fault {
			case "malformed":
				writeFile(t, path, "{", 0o600)
			case "wrong-version":
				bad := m
				bad.Version = FrontendManifestVersion + 99
				data, _ := json.Marshal(bad)
				writeFile(t, path, string(data), 0o600)
			case "wrong-key":
				bad := m
				bad.Key = Key("other-key")
				data, _ := json.Marshal(bad)
				writeFile(t, path, string(data), 0o600)
			case "invalid-exe-key":
				bad := m
				bad.ExeKey = "../../outside"
				data, _ := json.Marshal(bad)
				writeFile(t, path, string(data), 0o600)
			case "empty-inputs":
				bad := m
				bad.Inputs = nil
				data, _ := json.Marshal(bad)
				writeFile(t, path, string(data), 0o600)
			case "symlink-manifest":
				other := writeFile(t, filepath.Join(t.TempDir(), "other.json"), "{}", 0o600)
				_ = os.Remove(path)
				if err := os.Symlink(other, path); err != nil {
					t.Fatal(err)
				}
			}
			if _, ok := LookupFrontend(m.Key); ok {
				t.Fatalf("corrupt manifest (%s) must not hit", fault)
			}
		})
	}

	if runtime.GOOS != "windows" {
		t.Run("refuses group or world writable frontend dir", func(t *testing.T) {
			m, _, _ := testFrontendFixture(t)
			root, err := frontendRoot()
			if err != nil {
				t.Fatal(err)
			}
			if err := os.MkdirAll(root, 0o755); err != nil {
				t.Fatal(err)
			}
			if err := os.Chmod(root, 0o777); err != nil {
				t.Fatal(err)
			}
			if err := StoreFrontend(m); err == nil {
				t.Fatal("StoreFrontend must refuse world-writable frontend dir")
			}
			if _, ok := LookupFrontend(m.Key); ok {
				t.Fatal("LookupFrontend must refuse world-writable frontend dir")
			}
		})
	}
}

func TestFrontendManifestConcurrentPublication(t *testing.T) {
	m, _, _ := testFrontendFixture(t)
	var wg sync.WaitGroup
	for i := range 4 {
		i := i
		wg.Go(func() {
			for range 12 {
				entry := m
				entry.DefaultOutput = strings.Repeat("a", i+1)
				if err := StoreFrontend(entry); err != nil {
					t.Error(err)
					return
				}
				if got, ok := LookupFrontend(m.Key); ok {
					if got.Key != m.Key || got.ExeKey != m.ExeKey {
						t.Errorf("corrupt concurrent manifest: %+v", got)
						return
					}
				}
			}
		})
	}
	wg.Wait()
	_, shard, err := frontendShardDir(m.Key)
	if err != nil {
		t.Fatal(err)
	}
	entries, err := os.ReadDir(shard)
	if err != nil {
		t.Fatal(err)
	}
	for _, e := range entries {
		if strings.HasPrefix(e.Name(), ".frontend-") {
			t.Fatalf("leaked staging directory %s", e.Name())
		}
	}
}

func TestCachedExecutableDigestMatchesAndRejectsStaleMemo(t *testing.T) {
	m, _, _ := testFrontendFixture(t)
	want, err := ExecutableDigest()
	if err != nil {
		t.Fatal(err)
	}
	if err := StoreFrontend(m); err != nil {
		t.Fatal(err)
	}
	// Reset in-process cache to force reading from self.memo.
	selfDigestMu.Lock()
	selfDigestCached = ""
	selfDigestMu.Unlock()

	got, err := CachedExecutableDigest()
	if err != nil || got != want {
		t.Fatalf("CachedExecutableDigest from memo = %q (%v), want %q", got, err, want)
	}

	// Tampering with stat in self.memo must fall back to full ExecutableDigest.
	root, err := frontendRoot()
	if err != nil {
		t.Fatal(err)
	}
	memoPath := filepath.Join(root, "self.memo")
	data, err := os.ReadFile(memoPath)
	if err != nil {
		t.Fatal(err)
	}
	var memo selfDigestMemo
	if err := json.Unmarshal(data, &memo); err != nil {
		t.Fatal(err)
	}
	memo.Stat.Size++
	memo.SHA256 = strings.Repeat("0", 64)
	bad, _ := json.Marshal(memo)
	writeFile(t, memoPath, string(bad), 0o600)

	selfDigestMu.Lock()
	selfDigestCached = ""
	selfDigestMu.Unlock()

	got, err = CachedExecutableDigest()
	if err != nil || got != want {
		t.Fatalf("stale stat memo must not be trusted: got %q (%v), want %q", got, err, want)
	}
}
