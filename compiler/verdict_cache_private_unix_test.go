//go:build unix

package compiler

import (
	"io"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
)

// capturedStderr runs f and returns what it wrote to standard error.
func capturedStderr(t *testing.T, f func()) string {
	t.Helper()
	saved := os.Stderr
	reader, writer, err := os.Pipe()
	if err != nil {
		t.Fatal(err)
	}
	os.Stderr = writer
	f()
	os.Stderr = saved
	writer.Close()
	out, err := io.ReadAll(reader)
	if err != nil {
		t.Fatal(err)
	}
	return string(out)
}

// A verdict is read only from a directory and a file that the current user
// owns and that neither group nor others may write
// (docs/spec/115-tooling.md §3.2). Anything else is passed over, said once,
// and nothing is written there.
func TestVerdictCacheIgnoresSharedEntries(t *testing.T) {
	functions := map[string]*ast.FunctionStatement{}
	proven := asm.Verdict{Kind: asm.VerdictProven, Message: "planted"}
	key, other := strings.Repeat("a", 64), strings.Repeat("b", 64)
	for _, mode := range []os.FileMode{0o770, 0o707, 0o777, 0o720} {
		dir := filepath.Join(t.TempDir(), "verdict")
		storeVerdict(dir, key, proven)
		if _, ok := cachedVerdict(dir, key, functions); !ok {
			t.Fatal("a verdict in a private directory was not read")
		}
		if info, err := os.Lstat(dir); err != nil || info.Mode().Perm() != 0o700 {
			t.Fatalf("the verdict directory was created with mode %v: %v", info.Mode(), err)
		}
		if err := os.Chmod(dir, mode); err != nil {
			t.Fatal(err)
		}
		stderr := capturedStderr(t, func() {
			for range 3 {
				if verdict, ok := cachedVerdict(dir, key, functions); ok {
					t.Fatalf("mode %04o: a verdict was read from a directory others may write: %#v", mode, verdict)
				}
				storeVerdict(dir, other, proven)
			}
		})
		if strings.Count(stderr, "oak: verdict cache not used: "+dir+" is writable by its group or by others") != 1 || strings.Count(stderr, "\n") != 1 {
			t.Fatalf("mode %04o: the refusal must be said once:\n%s", mode, stderr)
		}
		if _, err := os.Lstat(filepath.Join(dir, other+".verdict")); !os.IsNotExist(err) {
			t.Fatalf("mode %04o: a verdict was written into a directory others may write: %v", mode, err)
		}
		if err := os.Chmod(dir, 0o700); err != nil {
			t.Fatal(err)
		}
		if _, ok := cachedVerdict(dir, key, functions); !ok {
			t.Fatalf("mode %04o: the verdict was lost once the directory was private again", mode)
		}
	}

	dir := t.TempDir()
	storeVerdict(dir, key, proven)
	file := filepath.Join(dir, key+".verdict")
	if info, err := os.Lstat(file); err != nil || info.Mode().Perm() != 0o600 {
		t.Fatalf("the verdict was written with mode %v: %v", info.Mode(), err)
	}
	for _, mode := range []os.FileMode{0o620, 0o602, 0o666} {
		if err := os.Chmod(file, mode); err != nil {
			t.Fatal(err)
		}
		if verdict, ok := cachedVerdict(dir, key, functions); ok {
			t.Fatalf("mode %04o: a verdict file others may write was read: %#v", mode, verdict)
		}
	}
	// The verdict the build then reaches replaces the refused file.
	storeVerdict(dir, key, asm.Verdict{Kind: asm.VerdictProven, Message: "verified again"})
	if verdict, ok := cachedVerdict(dir, key, functions); !ok || verdict.Message != "verified again" {
		t.Fatalf("the refused file was not replaced: %#v, %v", verdict, ok)
	}
	if info, err := os.Lstat(file); err != nil || info.Mode().Perm() != 0o600 {
		t.Fatalf("the replacement has mode %v: %v", info.Mode(), err)
	}
	// A symbolic link is not the file the compiler wrote, whatever it names.
	if err := os.Symlink(file, filepath.Join(dir, other+".verdict")); err != nil {
		t.Fatal(err)
	}
	if verdict, ok := cachedVerdict(dir, other, functions); ok {
		t.Fatalf("a verdict was read through a symbolic link: %#v", verdict)
	}
	if _, ok := cachedVerdict(dir, key, functions); !ok {
		t.Fatal("the verdict was lost once its file was private again")
	}
}

// The whole build: verdicts planted as proven in a directory others may
// write are not what the build reports, and every body is verified.
func TestVerdictCacheBuildIgnoresSharedDirectory(t *testing.T) {
	requireArm64Host(t)
	verdictCacheEnvironment(t)
	root := t.TempDir()
	t.Setenv("OAKCACHE", root)
	dir := filepath.Join(root, "proof", "verdict")
	_, total, _ := verdictTally(t)
	files := verdictFiles(t, dir)
	if hits, _, _ := verdictTally(t); hits != total || len(files) == 0 {
		t.Fatalf("the cache did not warm: %d of %d, %d files", hits, total, len(files))
	}
	for _, shared := range []string{dir, filepath.Join(root, "proof"), root} {
		if err := os.Chmod(shared, 0o777); err != nil {
			t.Fatal(err)
		}
		hits, count, stderr := verdictTally(t)
		if hits != 0 || count != total {
			t.Fatalf("%s writable by others: %d of %d verdicts from the cache, want 0 of %d", shared, hits, count, total)
		}
		if strings.Count(stderr, "oak: verdict cache not used: "+shared+" is writable by its group or by others (mode 0777); the bodies are verified\n") != 1 {
			t.Fatalf("%s writable by others: the refusal must be said once:\n%s", shared, stderr)
		}
		if got := verdictFiles(t, dir); len(got) != len(files) {
			t.Fatalf("%s writable by others: the build wrote verdicts there: %d files, were %d", shared, len(got), len(files))
		}
		if err := os.Chmod(shared, 0o700); err != nil {
			t.Fatal(err)
		}
	}
	if hits, count, stderr := verdictTally(t); hits != total || count != total || stderr != "" {
		t.Fatalf("private again: %d of %d verdicts from the cache; stderr %q", hits, count, stderr)
	}
}
