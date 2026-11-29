package main

import (
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/buildcache"
)

// The proof caches (docs/spec/115-tooling.md §3.2): where the solver cache
// lives, what is trusted in it, what OAKCACHE=off does, and what `oak clean
// --cache` removes. The solver here is a stand-in file, so none of these
// tests builds the real one.

const proofCacheLaw = "add_commutes: theorem (x: u8, y: u8) { x + y == y + x }\n"

// proofCacheEnvironment points the system temporary directory at an empty
// one and the cache root at another, with OAKPROOFCACHE unset.
func proofCacheEnvironment(t *testing.T) (root, tmp string) {
	t.Helper()
	root, tmp = t.TempDir(), t.TempDir()
	t.Setenv("TMPDIR", tmp)
	t.Setenv("OAKCACHE", root)
	t.Setenv("OAKPROOFCACHE", "")
	t.Cleanup(removeOakSolverPrivateDir)
	return root, tmp
}

// solverStandIn counts builds of a file that stands for the solver, written
// with the mode a C compiler gives its output under a permissive umask.
func solverStandIn(builds *int) func(work, binary string) error {
	return func(work, binary string) error {
		*builds++
		if err := os.WriteFile(binary, []byte("stand-in solver"), 0o700); err != nil {
			return err
		}
		return os.Chmod(binary, 0o775)
	}
}

func stderrOf(t *testing.T, f func()) string {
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

func entriesOf(t *testing.T, dir string) []string {
	t.Helper()
	entries, err := os.ReadDir(dir)
	if err != nil {
		t.Fatal(err)
	}
	var names []string
	for _, entry := range entries {
		names = append(names, entry.Name())
	}
	return names
}

func modeOf(t *testing.T, path string) os.FileMode {
	t.Helper()
	info, err := os.Lstat(path)
	if err != nil {
		t.Fatal(err)
	}
	return info.Mode().Perm()
}

// The solver is kept under the cache root, in solver/<key>/ of the
// proof-cache directory, for the current user alone, and nothing of it is
// left in the system temporary directory. OAKPROOFCACHE names the
// proof-cache directory when the build cache is off.
func TestOakSolverCacheUnderCacheRoot(t *testing.T) {
	root, tmp := proofCacheEnvironment(t)
	key, builds := strings.Repeat("c", 64), 0
	binary, err := oakSolverCached(key, solverStandIn(&builds))
	if err != nil {
		t.Fatal(err)
	}
	entry := filepath.Join(root, "proof", "solver", key)
	if filepath.Dir(binary) != entry || !strings.HasPrefix(filepath.Base(binary), "solver-") {
		t.Fatalf("the solver is at %s, want it in %s", binary, entry)
	}
	for path, want := range map[string]os.FileMode{
		filepath.Join(root, "proof"):           0o700,
		filepath.Join(root, "proof", "solver"): 0o700,
		entry:                                  0o700,
		binary:                                 0o700,
		filepath.Join(entry, "manifest.json"):  0o600,
	} {
		if got := modeOf(t, path); got != want {
			t.Errorf("%s has mode %04o, want %04o", path, got, want)
		}
	}
	again, err := oakSolverCached(key, solverStandIn(&builds))
	if err != nil || again != binary || builds != 1 {
		t.Fatalf("second request: %s, %v after %d builds; want %s after 1", again, err, builds, binary)
	}
	if left := entriesOf(t, tmp); len(left) != 0 {
		t.Fatalf("left in the temporary directory: %v", left)
	}

	named := t.TempDir()
	t.Setenv("OAKCACHE", "off")
	t.Setenv("OAKPROOFCACHE", named)
	binary, err = oakSolverCached(key, solverStandIn(&builds))
	if err != nil || filepath.Dir(binary) != filepath.Join(named, "solver", key) || builds != 2 {
		t.Fatalf("OAKPROOFCACHE: the solver is at %s, %v after %d builds", binary, err, builds)
	}
	if left := entriesOf(t, tmp); len(left) != 0 {
		t.Fatalf("left in the temporary directory: %v", left)
	}
}

// With the proof caches off the solver is built once for the process, in a
// directory of its own under the system temporary directory, and removed
// when the command ends.
func TestOakSolverCacheOff(t *testing.T) {
	for _, off := range []string{"OAKCACHE", "OAKPROOFCACHE"} {
		t.Run(off+"=off", func(t *testing.T) {
			root, tmp := proofCacheEnvironment(t)
			t.Setenv(off, "off")
			key, builds := strings.Repeat("d", 64), 0
			var binary string
			stderr := stderrOf(t, func() {
				var err error
				if binary, err = oakSolverCached(key, solverStandIn(&builds)); err != nil {
					t.Fatal(err)
				}
			})
			if stderr != "" {
				t.Fatalf("turning the caches off is not a refusal to report: %q", stderr)
			}
			private := entriesOf(t, tmp)
			if len(private) != 1 || !strings.HasPrefix(private[0], "oak-solver-") || modeOf(t, filepath.Join(tmp, private[0])) != 0o700 {
				t.Fatalf("want one private oak-solver-* directory in the temporary directory, got %v", private)
			}
			if !strings.HasPrefix(binary, filepath.Join(tmp, private[0])+string(filepath.Separator)) {
				t.Fatalf("the solver is at %s, not in %s", binary, private[0])
			}
			if again, err := oakSolverCached(key, solverStandIn(&builds)); err != nil || again != binary || builds != 1 {
				t.Fatalf("the process must keep its build: %s, %v after %d builds", again, err, builds)
			}
			if left := entriesOf(t, root); len(left) != 0 {
				t.Fatalf("written under the cache root with the proof caches off: %v", left)
			}
			removeOakSolverPrivateDir()
			if left := entriesOf(t, tmp); len(left) != 0 {
				t.Fatalf("left in the temporary directory: %v", left)
			}
			if _, err := oakSolverCached(key, solverStandIn(&builds)); err != nil || builds != 2 {
				t.Fatalf("after the directory is removed the solver is built again: %v after %d builds", err, builds)
			}
		})
	}
}

// `oak prove` removes the solver it built for the run when it ends.
func TestProveRemovesPrivateSolver(t *testing.T) {
	_, tmp := proofCacheEnvironment(t)
	t.Setenv("OAKCACHE", "off")
	builds := 0
	binary, err := oakSolverCached(strings.Repeat("e", 64), solverStandIn(&builds))
	if err != nil {
		t.Fatal(err)
	}
	file := filepath.Join(t.TempDir(), "law.oak")
	if err := os.WriteFile(file, []byte(proofCacheLaw), 0o644); err != nil {
		t.Fatal(err)
	}
	if code, out := oak(t, "prove", "--solver", "go", file); code != 0 || !strings.Contains(out, "decided   add_commutes") {
		t.Fatalf("exit %d:\n%s", code, out)
	}
	if _, err := os.Lstat(binary); !os.IsNotExist(err) {
		t.Fatalf("the private solver outlived the command: %v", err)
	}
	if left := entriesOf(t, tmp); len(left) != 0 {
		t.Fatalf("left in the temporary directory: %v", left)
	}
}

// The review's reproduction: a solver planted with a manifest that names
// its digest, in an entry directory others may write. It is not run; the
// solver is built in a private directory and the refusal is said once. The
// same holds for every directory above the entry up to the cache root.
func TestOakSolverCacheIgnoresSharedDirectory(t *testing.T) {
	root, tmp := proofCacheEnvironment(t)
	key, builds := strings.Repeat("f", 64), 0
	binary, err := oakSolverCached(key, solverStandIn(&builds))
	if err != nil {
		t.Fatal(err)
	}
	entry := filepath.Dir(binary)
	planted := filepath.Join(entry, "planted")
	if err := os.WriteFile(planted, []byte("#!/bin/sh\nexit 3\n"), 0o755); err != nil {
		t.Fatal(err)
	}
	digest, err := buildcache.FileDigest(planted)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.Rename(planted, filepath.Join(entry, "solver-"+digest)); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(entry, "manifest.json"), fmt.Appendf(nil, `{"key":%q,"sha256":%q}`, key, digest), 0o600); err != nil {
		t.Fatal(err)
	}
	for _, shared := range []string{entry, filepath.Join(root, "proof", "solver"), filepath.Join(root, "proof"), root} {
		if err := os.Chmod(shared, 0o777); err != nil {
			t.Fatal(err)
		}
		before := builds
		var got string
		stderr := stderrOf(t, func() {
			for range 2 {
				var err error
				if got, err = oakSolverCached(key, solverStandIn(&builds)); err != nil {
					t.Fatal(err)
				}
			}
		})
		if builds != before+1 {
			t.Fatalf("%s writable by others: %d builds, want one for the process", shared, builds-before)
		}
		if data, err := os.ReadFile(got); err != nil || string(data) != "stand-in solver" || !strings.HasPrefix(got, tmp+string(filepath.Separator)) {
			t.Fatalf("%s writable by others: got %s (%q, %v), want a solver built in a private directory", shared, got, data, err)
		}
		want := "oak: solver cache not used: " + shared + " is writable by its group or by others (mode 0777); the solver is built in a private directory for this run\n"
		if stderr != want {
			t.Fatalf("%s writable by others: the refusal must be said once:\n%s\nwant:\n%s", shared, stderr, want)
		}
		removeOakSolverPrivateDir()
		if err := os.Chmod(shared, 0o700); err != nil {
			t.Fatal(err)
		}
	}
	if left := entriesOf(t, tmp); len(left) != 0 {
		t.Fatalf("left in the temporary directory: %v", left)
	}
}

// A manifest or an executable that others may write is a miss: the solver
// is rebuilt in place and replaces it.
func TestOakSolverCacheIgnoresSharedFiles(t *testing.T) {
	for _, name := range []string{"manifest", "executable"} {
		t.Run(name, func(t *testing.T) {
			proofCacheEnvironment(t)
			key, builds := strings.Repeat("9", 64), 0
			binary, err := oakSolverCached(key, solverStandIn(&builds))
			if err != nil {
				t.Fatal(err)
			}
			shared := binary
			if name == "manifest" {
				shared = filepath.Join(filepath.Dir(binary), "manifest.json")
			}
			if err := os.Chmod(shared, 0o777); err != nil {
				t.Fatal(err)
			}
			var rebuilt string
			stderr := stderrOf(t, func() {
				var err error
				if rebuilt, err = oakSolverCached(key, solverStandIn(&builds)); err != nil {
					t.Fatal(err)
				}
			})
			if rebuilt != binary || builds != 2 {
				t.Fatalf("got %s after %d builds, want %s rebuilt in place", rebuilt, builds, binary)
			}
			want := "oak: cached solver not used: " + shared + " is writable by its group or by others (mode 0777); the solver is rebuilt\n"
			if stderr != want {
				t.Fatalf("stderr:\n%s\nwant:\n%s", stderr, want)
			}
			if mode := modeOf(t, shared); mode&0o022 != 0 {
				t.Fatalf("%s is still writable by others after the rebuild: %04o", shared, mode)
			}
			if again, err := oakSolverCached(key, solverStandIn(&builds)); err != nil || again != binary || builds != 2 {
				t.Fatalf("the rebuilt entry was not reused: %s, %v after %d builds", again, err, builds)
			}
		})
	}
}

// A cache that cannot be used at all (here: the cache root is a file) is a
// miss, not a failed proof.
func TestOakSolverCacheUnusableRoot(t *testing.T) {
	_, tmp := proofCacheEnvironment(t)
	file := filepath.Join(t.TempDir(), "not-a-directory")
	if err := os.WriteFile(file, nil, 0o600); err != nil {
		t.Fatal(err)
	}
	t.Setenv("OAKCACHE", file)
	builds := 0
	var binary string
	stderr := stderrOf(t, func() {
		var err error
		if binary, err = oakSolverCached(strings.Repeat("8", 64), solverStandIn(&builds)); err != nil {
			t.Fatal(err)
		}
	})
	if builds != 1 || !strings.HasPrefix(binary, tmp+string(filepath.Separator)) {
		t.Fatalf("got %s after %d builds, want a private build", binary, builds)
	}
	if !strings.HasPrefix(stderr, "oak: solver cache not used: ") || strings.Count(stderr, "\n") != 1 {
		t.Fatalf("stderr: %q", stderr)
	}
	// A build that fails is the command's failure and is not tried again
	// in a private directory.
	failed := fmt.Errorf("the compiler failed")
	for _, cache := range []string{t.TempDir(), file} {
		t.Setenv("OAKCACHE", cache)
		builds = 0
		if _, err := oakSolverCached(strings.Repeat("7", 64), func(work, binary string) error {
			builds++
			return failed
		}); err != failed || builds != 1 {
			t.Fatalf("OAKCACHE=%s: a failed build: %v after %d builds", cache, err, builds)
		}
	}
}

// `oak clean --cache` removes the build cache and both proof caches, and
// the proof caches alone when the build cache is off.
func TestCleanCacheRemovesProofCaches(t *testing.T) {
	root, _ := proofCacheEnvironment(t)
	populate := func(t *testing.T, dirs ...string) {
		t.Helper()
		for _, dir := range dirs {
			if err := os.MkdirAll(dir, 0o700); err != nil {
				t.Fatal(err)
			}
			if err := os.WriteFile(filepath.Join(dir, "entry"), []byte("cached"), 0o600); err != nil {
				t.Fatal(err)
			}
		}
	}
	gone := func(t *testing.T, dirs ...string) {
		t.Helper()
		for _, dir := range dirs {
			if _, err := os.Lstat(dir); !os.IsNotExist(err) {
				t.Errorf("%s survived oak clean --cache: %v", dir, err)
			}
		}
	}
	build := filepath.Join(root, "build")
	verdicts, solver := filepath.Join(root, "proof", "verdict"), filepath.Join(root, "proof", "solver")
	populate(t, filepath.Join(build, "ab"), verdicts, filepath.Join(solver, strings.Repeat("a", 64)))
	code, out := oak(t, "clean", "--cache")
	if code != 0 || out != "removed build cache "+build+"\nremoved proof cache "+verdicts+"\nremoved proof cache "+solver+"\n" {
		t.Fatalf("clean --cache: %d\n%s", code, out)
	}
	gone(t, build, verdicts, solver)

	named := t.TempDir()
	t.Setenv("OAKCACHE", "off")
	t.Setenv("OAKPROOFCACHE", named)
	verdicts, solver = filepath.Join(named, "verdict"), filepath.Join(named, "solver")
	populate(t, verdicts, solver)
	code, out = oak(t, "clean", "--cache")
	if code != 0 || out != "removed proof cache "+verdicts+"\nremoved proof cache "+solver+"\n" {
		t.Fatalf("clean --cache with the build cache off: %d\n%s", code, out)
	}
	gone(t, verdicts, solver)

	t.Setenv("OAKPROOFCACHE", "")
	if code, out := oak(t, "clean", "--cache"); code != 1 || !strings.Contains(out, "oak clean: build cache disabled") {
		t.Fatalf("clean --cache with every cache off: %d\n%s", code, out)
	}
}

// `oak env` and `oak help environment` name the proof-cache directory.
func TestEnvProofCache(t *testing.T) {
	root, _ := proofCacheEnvironment(t)
	for _, c := range []struct{ cache, proof, want string }{
		{root, "", filepath.Join(root, "proof")},
		{"off", "", "off"},
		{"off", root, root},
		{root, "off", "off"},
	} {
		t.Setenv("OAKCACHE", c.cache)
		t.Setenv("OAKPROOFCACHE", c.proof)
		if code, out := oak(t, "env", "OAKPROOFCACHE"); code != 0 || strings.TrimSpace(out) != c.want {
			t.Errorf("OAKCACHE=%s OAKPROOFCACHE=%s: oak env OAKPROOFCACHE: %d %q, want %q", c.cache, c.proof, code, out, c.want)
		}
	}
	if code, out := oak(t, "help", "environment"); code != 0 || !strings.Contains(out, "OAKPROOFCACHE") || !strings.Contains(out, "proof/") {
		t.Fatalf("oak help environment: %d\n%s", code, out)
	}
}

// The solver's key names the C compiler that builds it. A driver that
// only launches the compiler selected elsewhere — the /usr/bin stubs of
// macOS — has the same contents whatever it launches, so the compiler's
// own report is part of the identity, asked once per process.
func TestOakSolverCCIdentity(t *testing.T) {
	dir := t.TempDir()
	driver, asked := filepath.Join(dir, "cc"), filepath.Join(dir, "asked")
	script := "#!/bin/sh\necho asked >> " + asked + "\necho \"compiler of ${DEVELOPER_DIR:-the default directory}\"\n"
	if err := os.WriteFile(driver, []byte(script), 0o755); err != nil {
		t.Fatal(err)
	}
	digest, err := buildcache.FileDigest(driver)
	if err != nil {
		t.Fatal(err)
	}
	// An ordinary driver is its contents; it is not run.
	if identity, err := oakSolverCCIdentity(driver); err != nil || identity != digest {
		t.Fatalf("identity %q, %v; want the digest of the driver", identity, err)
	}
	if _, err := os.Lstat(asked); !os.IsNotExist(err) {
		t.Fatalf("an ordinary driver was run for its identity: %v", err)
	}
	t.Setenv("DEVELOPER_DIR", "")
	first, err := oakSolverCCReport(driver)
	if err != nil || first != "compiler of the default directory\n" {
		t.Fatalf("report %q, %v", first, err)
	}
	if again, err := oakSolverCCReport(driver); err != nil || again != first {
		t.Fatalf("second report %q, %v", again, err)
	}
	if data, err := os.ReadFile(asked); err != nil || string(data) != "asked\n" {
		t.Fatalf("the compiler must be asked once per process: %q, %v", data, err)
	}
	t.Setenv("DEVELOPER_DIR", "/another/toolchain")
	if other, err := oakSolverCCReport(driver); err != nil || other == first {
		t.Fatalf("another selected compiler gave the same report: %q, %v", other, err)
	}
}

// On macOS the host compiler is such a launcher: /usr/bin/cc is one stub
// under many names, and the solver's key carries what the compiler behind
// it reports.
func TestOakSolverCCIdentityOfHostLauncher(t *testing.T) {
	const stub = "/usr/bin/cc"
	if runtime.GOOS != "darwin" {
		if oakSolverCCLauncher(stub) {
			t.Fatal("only macOS has compiler launchers under /usr/bin")
		}
		t.Skip("the /usr/bin compiler launchers are macOS's")
	}
	if err := exec.Command(stub, "--version").Run(); err != nil {
		t.Skipf("%s --version: %v", stub, err)
	}
	stubDigest, err := buildcache.FileDigest(stub)
	if err != nil {
		t.Fatal(err)
	}
	identity, err := oakSolverCCIdentity(stub)
	if err != nil {
		t.Fatal(err)
	}
	report, found := strings.CutPrefix(identity, stubDigest+"\n")
	if !oakSolverCCLauncher(stub) || !found || !strings.Contains(report, "version") {
		t.Fatalf("the identity of %s must carry the selected compiler's report: %q", stub, identity)
	}
}

// `oak prove` leaves nothing in the system temporary directory: the solver
// it builds on first use is kept in the proof-cache directory.
func TestProveKeepsSolverOutOfTemporaryDirectory(t *testing.T) {
	if _, err := exec.LookPath("cc"); err != nil {
		t.Skip("no C compiler")
	}
	tmp := t.TempDir()
	t.Setenv("TMPDIR", tmp)
	file := filepath.Join(t.TempDir(), "law.oak")
	if err := os.WriteFile(file, []byte(proofCacheLaw), 0o644); err != nil {
		t.Fatal(err)
	}
	if code, out := oak(t, "prove", file); code != 0 || !strings.Contains(out, "decided   add_commutes") {
		t.Fatalf("exit %d:\n%s", code, out)
	}
	if left := entriesOf(t, tmp); len(left) != 0 {
		t.Fatalf("left in the temporary directory: %v", left)
	}
	solvers, err := buildcache.ProofCacheDir(buildcache.ProofSolver)
	if err != nil {
		return // the proof caches are off here: the solver was built for the run
	}
	kept := false
	for _, key := range entriesOf(t, solvers) {
		if _, err := os.Lstat(filepath.Join(solvers, key, "manifest.json")); err == nil {
			kept = modeOf(t, filepath.Join(solvers, key)) == 0o700
		}
	}
	if !kept {
		t.Fatalf("no solver entry of mode 0700 under %s", solvers)
	}
}
