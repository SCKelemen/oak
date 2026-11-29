package compiler

import (
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/buildcache"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

const verdictRootProgram = "inc: (a: u32) -> u32 = a + u32(1)\n" +
	"twice: (a: u32) -> u32 = inc(a) + inc(a)\n" +
	"main: (): i32 { assert(twice(u32(1)) > u32(0))\n  0 }\n"

// verdictTally builds the program through the native backend and returns
// how many verdicts the build took from the verdict cache, how many bodies
// it judged, and what it wrote to standard error.
func verdictTally(t *testing.T) (fromCache, verified int, stderr string) {
	t.Helper()
	saved := os.Stderr
	reader, writer, err := os.Pipe()
	if err != nil {
		t.Fatal(err)
	}
	written := make(chan string, 1)
	go func() {
		out, _ := io.ReadAll(reader)
		written <- string(out)
	}()
	os.Stderr = writer
	comp := New().WithSource("root.oak", verdictRootProgram).WithNativeBodies().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
		if d.Source == "native" {
			fmt.Sscanf(d.Message, "native backend: %d of %d verdicts from the verdict cache", &fromCache, &verified)
		}
	})
	_, err = comp.Check().Get()
	os.Stderr = saved
	writer.Close()
	stderr = <-written
	if err != nil {
		t.Fatalf("compile: %v\n%s", err, stderr)
	}
	if verified == 0 {
		t.Fatalf("the build judged no body:\n%s", stderr)
	}
	return fromCache, verified, stderr
}

// verdictCacheEnvironment clears what would turn the verdict cache off or
// move it, and points the system temporary directory at an empty one.
func verdictCacheEnvironment(t *testing.T) (tmp string) {
	t.Helper()
	tmp = t.TempDir()
	t.Setenv("TMPDIR", tmp)
	for _, name := range []string{"OAK_VERIFY_CACHE", "OAK_VERIFY_ONLY", "OAK_VERIFY_OFF", "OAK_NATIVE_ONLY", "OAKPROOFCACHE"} {
		t.Setenv(name, "")
	}
	return tmp
}

func verdictFiles(t *testing.T, dir string) []string {
	t.Helper()
	files, err := filepath.Glob(filepath.Join(dir, "*.verdict"))
	if err != nil {
		t.Fatal(err)
	}
	return files
}

func requireEmpty(t *testing.T, dir string) {
	t.Helper()
	entries, err := os.ReadDir(dir)
	if err != nil || len(entries) != 0 {
		t.Fatalf("%s must stay empty: %v, %v", dir, entries, err)
	}
}

// The verdict cache is the verdict/ directory of the proof-cache
// directory (docs/spec/115-tooling.md §3.2): under the cache root OAKCACHE
// names, or where OAKPROOFCACHE says, and never under the system temporary
// directory. With the proof caches off no verdict is read or written.
func TestVerdictCacheUnderCacheRoot(t *testing.T) {
	requireArm64Host(t)
	tmp := verdictCacheEnvironment(t)
	root, named := t.TempDir(), t.TempDir()

	t.Setenv("OAKCACHE", root)
	dir := filepath.Join(root, "proof", "verdict")
	if got := verdictCacheDir(); got != dir {
		t.Fatalf("verdictCacheDir() = %q, want %q", got, dir)
	}
	cold, total, _ := verdictTally(t)
	if cold != 0 || len(verdictFiles(t, dir)) == 0 {
		t.Fatalf("a cold build took %d of %d verdicts from the cache and left %d under %s", cold, total, len(verdictFiles(t, dir)), dir)
	}
	if warm, again, _ := verdictTally(t); warm != total || again != total {
		t.Fatalf("a second build took %d of %d verdicts from the cache, want %d of %d", warm, again, total, total)
	}

	t.Setenv("OAKCACHE", "off")
	if got := verdictCacheDir(); got != "" {
		t.Fatalf("OAKCACHE=off: verdictCacheDir() = %q", got)
	}
	for range 2 {
		if hits, count, stderr := verdictTally(t); hits != 0 || count != total || stderr != "" {
			t.Fatalf("OAKCACHE=off: %d of %d verdicts from the cache, want 0 of %d; stderr %q", hits, count, total, stderr)
		}
	}

	// OAKPROOFCACHE keeps the proof caches while the build cache is off.
	t.Setenv("OAKPROOFCACHE", named)
	if got := verdictCacheDir(); got != filepath.Join(named, "verdict") {
		t.Fatalf("OAKPROOFCACHE: verdictCacheDir() = %q", got)
	}
	if hits, _, _ := verdictTally(t); hits != 0 {
		t.Fatalf("an empty named cache gave %d verdicts", hits)
	}
	if hits, count, _ := verdictTally(t); hits != total || count != total || len(verdictFiles(t, filepath.Join(named, "verdict"))) == 0 {
		t.Fatalf("OAKPROOFCACHE: %d of %d verdicts from the cache, want %d of %d", hits, count, total, total)
	}
	t.Setenv("OAKPROOFCACHE", "off")
	t.Setenv("OAKCACHE", root)
	if hits, count, stderr := verdictTally(t); hits != 0 || count != total || stderr != "" {
		t.Fatalf("OAKPROOFCACHE=off: %d of %d verdicts from the cache; stderr %q", hits, count, stderr)
	}
	requireEmpty(t, tmp)
}

// A verdict is keyed on the contents of the compiler that reached it. Two
// compilers of equal size and modification time, which the key once took
// for one, do not share a verdict.
func TestVerdictCacheKeyNamesCompilerContents(t *testing.T) {
	p := parser.New(layout.New(scanner.New("root: (x: u32): u32 = x\n")))
	root := p.ParseProgram().Statements[0].(*ast.FunctionStatement)
	machine := &asm.Function{Name: "root", Arch: asm.ArchArm64, Signature: root}
	functions := map[string]*ast.FunctionStatement{"root": root}

	// The running compiler's key is the key of its own contents.
	exe, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	own, err := buildcache.FileDigest(exe)
	if err != nil {
		t.Fatal(err)
	}
	if key := verdictCacheKey(machine, root, functions, ""); !validVerdictCacheKey(key) || key != verdictCacheKeyFor(own, machine, root, functions, "") {
		t.Fatalf("verdictCacheKey = %q, not the key of the executable's contents", key)
	}

	// Two compilers: the same length, the same time, one byte apart.
	stamp := time.Unix(123456789, 0)
	compilers := t.TempDir()
	var keys []string
	var sizes []int64
	for _, image := range []string{"oak compiler, verifier revision 1", "oak compiler, verifier revision 2"} {
		path := filepath.Join(compilers, fmt.Sprintf("oak-%d", len(keys)))
		if err := os.WriteFile(path, []byte(image), 0o700); err != nil {
			t.Fatal(err)
		}
		if err := os.Chtimes(path, stamp, stamp); err != nil {
			t.Fatal(err)
		}
		info, err := os.Stat(path)
		if err != nil || !info.ModTime().Equal(stamp) {
			t.Fatalf("%s: %v, %v", path, info, err)
		}
		digest, err := buildcache.FileDigest(path)
		if err != nil {
			t.Fatal(err)
		}
		sizes = append(sizes, info.Size())
		keys = append(keys, verdictCacheKeyFor(digest, machine, root, functions, ""))
	}
	if sizes[0] != sizes[1] {
		t.Fatalf("the two compilers must agree in size: %d, %d", sizes[0], sizes[1])
	}
	if keys[0] == keys[1] || !validVerdictCacheKey(keys[0]) || !validVerdictCacheKey(keys[1]) {
		t.Fatalf("two compilers of equal size and modification time share a verdict key: %q, %q", keys[0], keys[1])
	}
	dir := t.TempDir()
	storeVerdict(dir, keys[1], asm.Verdict{Kind: asm.VerdictProven, Message: "proven by the other compiler"})
	if verdict, ok := cachedVerdict(dir, keys[0], functions); ok {
		t.Fatalf("a verdict of another compiler was reused: %#v", verdict)
	}
	if verdict, ok := cachedVerdict(dir, keys[1], functions); !ok || !strings.Contains(verdict.Message, "other compiler") {
		t.Fatalf("the other compiler lost its own verdict: %#v, %v", verdict, ok)
	}
}
