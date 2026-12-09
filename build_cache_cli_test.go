package main

import (
	"bytes"
	"context"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/SCKelemen/oak/buildcache"
)

// The staged build of docs/spec/115-tooling.md section 3.1: the C compiler
// writes into a private directory and never the output path; what it wrote
// is checked, stored in the build cache, and then put at the output path.

// stagedBuildFixture gives a test its own build cache and a package whose
// program exits 42. It skips without a C compiler.
func stagedBuildFixture(t *testing.T) string {
	t.Helper()
	if _, err := exec.LookPath("cc"); err != nil {
		t.Skip("no C compiler")
	}
	t.Setenv("OAKCACHE", t.TempDir())
	return writeTree(t, map[string]string{"oak.mod": "module example.com/app\n", "main.oak": "package main\n\nmain: (): i32 = 42\n"})
}

// wantProgram fails unless path is a non-empty executable that exits 42.
func wantProgram(t *testing.T, path, when string) {
	t.Helper()
	info, err := os.Stat(path)
	if err != nil {
		t.Fatalf("%s: %v", when, err)
	}
	if info.Size() == 0 {
		t.Fatalf("%s: %s is an empty file", when, path)
	}
	if err := exec.Command(path).Run(); exitCode(t, err) != 42 {
		t.Fatalf("%s: %s exit = %v, want 42", when, path, err)
	}
}

// wantNames fails unless dir holds exactly the named entries: a build
// leaves no staging directory or temporary file behind.
func wantNames(t *testing.T, dir string, names ...string) {
	t.Helper()
	entries, err := os.ReadDir(dir)
	if err != nil {
		t.Fatal(err)
	}
	var found []string
	for _, entry := range entries {
		found = append(found, entry.Name())
	}
	if strings.Join(found, " ") != strings.Join(names, " ") {
		t.Fatalf("%s holds %q, want %q", dir, found, names)
	}
}

// cacheFiles lists what a build left in the cache: its staging directories
// when hidden is set, its entries' manifests otherwise.
func cacheFiles(t *testing.T, hidden bool) []string {
	t.Helper()
	if os.Getenv("OAKCACHE") == "off" {
		return nil
	}
	patterns := []string{filepath.Join("*", "*.json")}
	if hidden {
		patterns = []string{".*", filepath.Join("*", ".*")}
	}
	var found []string
	for _, pattern := range patterns {
		matches, err := filepath.Glob(filepath.Join(os.Getenv("OAKCACHE"), "build", pattern))
		if err != nil {
			t.Fatal(err)
		}
		found = append(found, matches...)
	}
	return found
}

// oakBuildArgv is the argument vector of `oak build args...` as a process
// of its own, for the tests that need a umask or two builds at once: the
// test binary stands in as the compiler (TestMain).
func oakBuildArgv(t *testing.T, args ...string) []string {
	t.Helper()
	exe, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	return append([]string{exe, "build"}, args...)
}

// fakeCompiler writes a shell script to stand in for the C compiler
// (OAK_CC). Every script starts by finding its -o argument in $out.
func fakeCompiler(t *testing.T, body string) string {
	t.Helper()
	if _, err := exec.LookPath("sh"); err != nil {
		t.Skip("no sh")
	}
	path := filepath.Join(t.TempDir(), "fakecc")
	script := "#!/bin/sh\nout=\nprev=\nfor arg in \"$@\"; do\n  if [ \"$prev\" = \"-o\" ]; then out=$arg; fi\n  prev=$arg\ndone\n[ -n \"$out\" ] || exit 95\n" + body
	if err := os.WriteFile(path, []byte(script), 0o755); err != nil {
		t.Fatal(err)
	}
	return path
}

// An entry another process could substitute in a shared OAKCACHE is not
// used: the cache directories must be private to the user, so the build
// compiles and the substituted executable never runs.
func TestBuildCacheRefusesSubstitutedEntryInSharedCache(t *testing.T) {
	cache := t.TempDir()
	t.Setenv("OAKCACHE", cache)
	t.Setenv("OAK_CC", fakeCompiler(t, "printf '#!/bin/sh\\nexit 42\\n' > \"$out\"\nchmod +x \"$out\"\n"))
	app := writeTree(t, map[string]string{"oak.mod": "module example.com/app\n", "main.oak": "package main\n\nmain: (): i32 = 42\n"})
	dir := t.TempDir()
	output := filepath.Join(dir, "app")
	if code, out := oak(t, "build", "-o", output, app); code != 0 {
		t.Fatalf("first build: %d\n%s", code, out)
	}
	wantProgram(t, output, "the first build")

	manifests, err := filepath.Glob(filepath.Join(cache, "build", "*", "*.json"))
	if err != nil || len(manifests) != 1 {
		t.Fatalf("cache manifests: %v, %v", manifests, err)
	}
	manifestPath := manifests[0]
	data, err := os.ReadFile(manifestPath)
	if err != nil {
		t.Fatal(err)
	}
	var entry struct {
		Key    string `json:"key"`
		Digest string `json:"sha256"`
	}
	if err := json.Unmarshal(data, &entry); err != nil {
		t.Fatal(err)
	}
	// A process with write access to a shared cache replaces the binary
	// and updates the manifest to the replacement's digest.
	evil := filepath.Join(t.TempDir(), "evil")
	if err := os.WriteFile(evil, []byte("#!/bin/sh\necho substituted\nexit 7\n"), 0o755); err != nil {
		t.Fatal(err)
	}
	digest, err := buildcache.FileDigest(evil)
	if err != nil {
		t.Fatal(err)
	}
	shard := filepath.Dir(manifestPath)
	if err := os.WriteFile(filepath.Join(shard, entry.Key+"-"+digest), []byte("#!/bin/sh\necho substituted\nexit 7\n"), 0o755); err != nil {
		t.Fatal(err)
	}
	entry.Digest = digest
	data, err = json.Marshal(entry)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(manifestPath, data, 0o600); err != nil {
		t.Fatal(err)
	}
	for _, shared := range []string{cache, filepath.Join(cache, "build"), shard} {
		if err := os.Chmod(shared, 0o777); err != nil {
			t.Fatal(err)
		}
	}

	substituted := filepath.Join(dir, "substituted")
	code, out := oak(t, "build", "-o", substituted, app)
	if code != 0 || strings.Contains(out, "(cached)") {
		t.Fatalf("a shared cache entry was used: %d\n%s", code, out)
	}
	wantProgram(t, substituted, "the build with a shared cache")
}

// The C compiler is given a file of the output's name in a private
// directory of its own in the temporary directory, never the output path
// and never a path beside it; the directory is gone when the build returns.
func TestBuildStagesCompilerOutput(t *testing.T) {
	app := stagedBuildFixture(t)
	marks := t.TempDir()
	t.Setenv("OAK_TEST_MARKS", marks)
	t.Setenv("OAK_CC", fakeCompiler(t, `printf '%s\n' "$out" > "$OAK_TEST_MARKS/out"
ls -ld "$(dirname "$out")" | cut -c1-10 > "$OAK_TEST_MARKS/mode"
exec cc "$@"
`))
	dir := t.TempDir()
	staged := func(output string) string {
		t.Helper()
		if code, out := oak(t, "build", "-o", output, app); code != 0 || strings.Contains(out, "(cached)") {
			t.Fatalf("build -o %s: %d\n%s", output, code, out)
		}
		path, err := os.ReadFile(filepath.Join(marks, "out"))
		if err != nil {
			t.Fatal(err)
		}
		if mode, err := os.ReadFile(filepath.Join(marks, "mode")); err != nil || strings.TrimSpace(string(mode)) != "drwx------" {
			t.Fatalf("the staging directory must be private: %q, %v", mode, err)
		}
		stage := filepath.Dir(strings.TrimSpace(string(path)))
		if _, err := os.Lstat(stage); !os.IsNotExist(err) {
			t.Fatalf("the staging directory %s must be removed: %v", stage, err)
		}
		return strings.TrimSpace(string(path))
	}
	temp := filepath.Clean(os.TempDir())
	output := filepath.Join(dir, "app")
	if path := staged(output); filepath.Base(path) != "app" || filepath.Dir(filepath.Dir(path)) != temp || strings.HasPrefix(path, dir+string(filepath.Separator)) {
		t.Fatalf("compiled into %s, want a file named app in a directory of its own in %s, not beside %s", path, temp, output)
	}
	wantProgram(t, output, "a staged build")
	wantNames(t, dir, "app")
	if info, err := os.Stat("/dev/null"); err != nil || info.Mode()&os.ModeCharDevice == 0 {
		t.Skip("no /dev/null device")
	}
	t.Setenv("OAKCACHE", "off")
	if path := staged("/dev/null"); filepath.Base(path) != "null" || filepath.Dir(filepath.Dir(path)) != temp {
		t.Fatalf("compiled into %s, want a file named null in a directory of its own in %s", path, temp)
	}
}

// A build changes nothing in the output's directory but the output, so a
// file watcher there sees the output replaced and nothing else. The
// directory lists the same entries while the C compiler runs as before the
// build; after a build that succeeds, those and the output; after one that
// fails, exactly those, the output still the file it was. No staging
// directory or temporary file (.oak-*) remains.
func TestBuildLeavesOnlyTheOutput(t *testing.T) {
	app := stagedBuildFixture(t)
	cache := os.Getenv("OAKCACHE")
	marks, dir := t.TempDir(), t.TempDir()
	t.Setenv("OAK_TEST_MARKS", marks)
	t.Setenv("OAK_TEST_OUTPUT_DIR", dir)
	// The C compiler lists the output's directory while it runs.
	t.Setenv("OAK_CC", fakeCompiler(t, `ls -A "$OAK_TEST_OUTPUT_DIR" > "$OAK_TEST_MARKS/during"
case "$OAK_TEST_FAIL" in
status) exit 1 ;;
silent) exit 0 ;;
esac
exec cc "$@"
`))
	if err := os.WriteFile(filepath.Join(dir, "notes.txt"), []byte("not a build's file\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	list := func() []string {
		t.Helper()
		entries, err := os.ReadDir(dir)
		if err != nil {
			t.Fatal(err)
		}
		var names []string
		for _, entry := range entries {
			if strings.HasPrefix(entry.Name(), ".oak-") {
				t.Errorf("%s remains in the output's directory", entry.Name())
			}
			names = append(names, entry.Name())
		}
		return names
	}
	output := filepath.Join(dir, "app")
	for _, step := range []struct {
		name, cache, fail string
		code              int
		compiles          bool
	}{
		{"a compiler that fails, no output yet", "off", "status", 1, true},
		{"a first build", "off", "", 0, true},
		{"a build over the output", "off", "", 0, true},
		{"a compiler that fails", "off", "status", 1, true},
		{"a compiler that writes nothing", "off", "silent", 1, true},
		{"a compiler that fails, cache on", cache, "status", 1, true},
		{"a build that fills the cache", cache, "", 0, true},
		{"a build from the cache", cache, "", 0, false},
	} {
		t.Setenv("OAKCACHE", step.cache)
		t.Setenv("OAK_TEST_FAIL", step.fail)
		if err := os.Remove(filepath.Join(marks, "during")); err != nil && !os.IsNotExist(err) {
			t.Fatal(err)
		}
		before := list()
		previous, _ := os.Lstat(output)
		if code, out := oak(t, "build", "-o", output, app); code != step.code {
			t.Fatalf("%s: exit %d, want %d\n%s", step.name, code, step.code, out)
		}
		during, err := os.ReadFile(filepath.Join(marks, "during"))
		if step.compiles != (err == nil) {
			t.Fatalf("%s: the C compiler ran: %v, want %v", step.name, err == nil, step.compiles)
		}
		if seen := strings.Fields(string(during)); step.compiles && !slices.Equal(seen, before) {
			t.Errorf("%s: the output's directory held %q while the C compiler ran, %q before the build", step.name, seen, before)
		}
		want := before
		if step.code == 0 && !slices.Contains(before, "app") {
			want = append([]string{"app"}, before...)
		}
		if after := list(); !slices.Equal(after, want) {
			t.Errorf("%s: the output's directory holds %q, want %q (%q before the build)", step.name, after, want, before)
		}
		if !slices.Contains(want, "app") {
			continue
		}
		if current, err := os.Lstat(output); step.code != 0 && (err != nil || !os.SameFile(previous, current)) {
			t.Errorf("%s: a failed build replaced the output (%v)", step.name, err)
		}
		wantProgram(t, output, step.name)
	}
}

// `oak build -o /dev/null` is the "does it compile" idiom. The cache entry
// is stored from the staged executable, not read back from the device, so
// the next build of the program delivers a working executable, and a good
// entry survives a later build to the device (review cli-dx, finding 3:
// the entry became a 0-byte file that every later build delivered, exit 0).
func TestBuildCacheIgnoresDevNullOutput(t *testing.T) {
	app := stagedBuildFixture(t)
	if info, err := os.Stat("/dev/null"); err != nil || info.Mode()&os.ModeCharDevice == 0 {
		t.Skip("no /dev/null device")
	}
	dir := t.TempDir()
	if code, out := oak(t, "build", "-o", "/dev/null", app); code != 0 || !strings.Contains(out, "-> /dev/null") || strings.Contains(out, "(cached)") {
		t.Fatalf("build to /dev/null: %d\n%s", code, out)
	}
	first := filepath.Join(dir, "first")
	if code, out := oak(t, "build", "-o", first, app); code != 0 || !strings.Contains(out, "(cached)") {
		t.Fatalf("the build to /dev/null must have stored the executable: %d\n%s", code, out)
	}
	wantProgram(t, first, "after a build to /dev/null")
	// The entry is good now; a build to the device is a hit and leaves it.
	if code, out := oak(t, "build", "-o", "/dev/null", app); code != 0 || !strings.Contains(out, "(cached)") {
		t.Fatalf("cached build to /dev/null: %d\n%s", code, out)
	}
	second := filepath.Join(dir, "second")
	if code, out := oak(t, "build", "-o", second, app); code != 0 || !strings.Contains(out, "(cached)") {
		t.Fatalf("build after a cached build to /dev/null: %d\n%s", code, out)
	}
	wantProgram(t, second, "after a cached build to /dev/null")
	if code, out := oak(t, "run", app); code != 42 {
		t.Fatalf("run from the cache: %d\n%s", code, out)
	}
	// With the cache off, the build to the device still compiles and
	// succeeds.
	t.Setenv("OAKCACHE", "off")
	if code, out := oak(t, "build", "-o", "/dev/null", app); code != 0 || !strings.Contains(out, "-> /dev/null") {
		t.Fatalf("uncached build to /dev/null: %d\n%s", code, out)
	}
	// The device is written through, never replaced by a file.
	if info, err := os.Stat("/dev/null"); err != nil || info.Mode()&os.ModeCharDevice == 0 {
		t.Fatalf("/dev/null is no longer a character device: %v", err)
	}
	wantNames(t, dir, "first", "second")
}

// A C compiler that exits 0 without writing a regular, non-empty output
// has failed: the build says so, names the compiler, stores nothing, and
// leaves the previous output alone (review cli-dx, finding 3:
// OAK_CC=/usr/bin/true printed `Built` with exit 0 and wrote no file).
func TestBuildRefusesCompilerWithoutOutput(t *testing.T) {
	app := stagedBuildFixture(t)
	silent, err := exec.LookPath("true")
	if err != nil {
		t.Skip("no true(1)")
	}
	empty := fakeCompiler(t, ": > \"$out\"\n")
	for _, tc := range []struct{ name, cc, wrote string }{
		{"no file", silent, "it wrote no file"},
		{"empty file", empty, "it wrote an empty file"},
	} {
		for _, cache := range []string{"on", "off"} {
			t.Run(tc.name+"/cache "+cache, func(t *testing.T) {
				if cache == "on" {
					cache = t.TempDir()
				}
				t.Setenv("OAKCACHE", cache)
				t.Setenv("OAK_CC", tc.cc)
				dir := t.TempDir()
				output := filepath.Join(dir, "app")
				if err := os.WriteFile(output, []byte("the previous build"), 0o755); err != nil {
					t.Fatal(err)
				}
				// Twice: a failed build stores no entry for the next to hit.
				for attempt := range 2 {
					code, out := oak(t, "build", "-o", output, app)
					// The parenthesized command starts with the compiler's path; the
					// driver's arguments follow it (Linux adds -fstack-clash-protection).
					if code != 1 || !strings.Contains(out, "oak build: the C compiler produced no output") || !strings.Contains(out, "("+tc.cc) || !strings.Contains(out, tc.wrote) || strings.Contains(out, "Built") {
						t.Fatalf("attempt %d: exit %d\n%s", attempt, code, out)
					}
				}
				if data, err := os.ReadFile(output); err != nil || string(data) != "the previous build" {
					t.Fatalf("a failed build must leave the previous output: %q, %v", data, err)
				}
				wantNames(t, dir, "app")
				if left := append(cacheFiles(t, true), cacheFiles(t, false)...); len(left) != 0 {
					t.Fatalf("a failed build left staging or an entry in the cache: %v", left)
				}
				if code, out := oak(t, "run", app); code != 1 || !strings.Contains(out, "oak run: the C compiler produced no output") {
					t.Fatalf("run: exit %d\n%s", code, out)
				}
				bin := t.TempDir()
				t.Setenv("OAKBIN", bin)
				if code, out := oak(t, "install", app); code != 1 || !strings.Contains(out, "oak install: the C compiler produced no output") || strings.Contains(out, "installed") {
					t.Fatalf("install: exit %d\n%s", code, out)
				}
				wantNames(t, bin)
			})
		}
	}
}

// An entry whose executable is empty, under a manifest whose digest matches
// it, is what a build to /dev/null used to store. It is not a hit: the
// entry is removed and the program is compiled again.
func TestBuildCacheDiscardsEmptyEntry(t *testing.T) {
	app := stagedBuildFixture(t)
	dir := t.TempDir()
	if code, out := oak(t, "build", "-o", filepath.Join(dir, "first"), app); code != 0 || strings.Contains(out, "(cached)") {
		t.Fatalf("first build: %d\n%s", code, out)
	}
	manifests := cacheFiles(t, false)
	if len(manifests) != 1 {
		t.Fatalf("want one cache entry, found %v", manifests)
	}
	var entry struct {
		Key    string `json:"key"`
		Digest string `json:"sha256"`
	}
	data, err := os.ReadFile(manifests[0])
	if err != nil {
		t.Fatal(err)
	}
	if err := json.Unmarshal(data, &entry); err != nil {
		t.Fatal(err)
	}
	// The SHA-256 of no bytes: the entry passes the digest check.
	entry.Digest = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
	empty := strings.TrimSuffix(manifests[0], ".json") + "-" + entry.Digest
	if err := os.WriteFile(empty, nil, 0o755); err != nil {
		t.Fatal(err)
	}
	if data, err = json.Marshal(entry); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(manifests[0], data, 0o600); err != nil {
		t.Fatal(err)
	}
	second := filepath.Join(dir, "second")
	if code, out := oak(t, "build", "-o", second, app); code != 0 || strings.Contains(out, "(cached)") {
		t.Fatalf("an empty entry must be a miss: %d\n%s", code, out)
	}
	wantProgram(t, second, "after an empty entry")
	if _, err := os.Lstat(empty); !os.IsNotExist(err) {
		t.Fatalf("the empty entry must be removed: %v", err)
	}
	third := filepath.Join(dir, "third")
	if code, out := oak(t, "build", "-o", third, app); code != 0 || !strings.Contains(out, "(cached)") {
		t.Fatalf("the rebuilt entry must hit: %d\n%s", code, out)
	}
	wantProgram(t, third, "from the rebuilt entry")
}

// A cached output has the mode a compiled one has under the invoking user's
// umask: an executable's, or a plain file's for an object (review cli-dx,
// finding 18: a hit was 0755 whatever the umask, and for an object too).
func TestBuildCacheHitAppliesUmask(t *testing.T) {
	app := stagedBuildFixture(t)
	sh, err := exec.LookPath("sh")
	if err != nil {
		t.Skip("no sh")
	}
	dir := t.TempDir()
	// Store the executable and the object.
	for _, name := range []string{"app", "app.o"} {
		if code, out := oak(t, "build", "-o", filepath.Join(dir, name), app); code != 0 || strings.Contains(out, "(cached)") {
			t.Fatalf("build %s: %d\n%s", name, code, out)
		}
	}
	for _, tc := range []struct {
		umask, name string
		want        os.FileMode
	}{
		{"077", "private", 0o700},
		{"027", "group.o", 0o640},
	} {
		output := filepath.Join(dir, tc.name)
		argv := append([]string{"-c", `umask "$1" && shift && exec "$@"`, "sh", tc.umask}, oakBuildArgv(t, "-o", output, app)...)
		out, err := exec.CommandContext(t.Context(), sh, argv...).CombinedOutput()
		if err != nil || !strings.Contains(string(out), "(cached)") {
			t.Fatalf("cached build of %s under umask %s: %v\n%s", tc.name, tc.umask, err, out)
		}
		info, err := os.Stat(output)
		if err != nil {
			t.Fatal(err)
		}
		if got := info.Mode().Perm(); got != tc.want {
			t.Errorf("cached %s under umask %s: mode %04o, want %04o", tc.name, tc.umask, got, tc.want)
		}
	}
	wantProgram(t, filepath.Join(dir, "private"), "a cached build under umask 077")
}

// Two builds of one program at once, into one output path, with a linker
// that rewrites its output in place as GNU ld does (review cli-dx, finding
// 18). The first build finishes while the second build's linker has
// truncated its output and not yet rewritten it. Each linker writes its own
// staging file, so the first build stores and delivers a whole executable;
// compiled into the output path, it stored and delivered the truncated one.
func TestBuildCacheConcurrentBuilds(t *testing.T) {
	app := stagedBuildFixture(t)
	marks := t.TempDir()
	t.Setenv("OAK_TEST_MARKS", marks)
	t.Setenv("OAK_CC", fakeCompiler(t, `await() {
  tries=0
  until [ -e "$OAK_TEST_MARKS/$1" ]; do
    tries=$((tries + 1))
    if [ "$tries" -gt 2400 ]; then echo "fakecc: no $1" >&2; exit 97; fi
    sleep 0.05 2>/dev/null || sleep 1
  done
}
cc "$@" || exit $?
case "$OAK_TEST_ROLE" in
first)
  : > "$OAK_TEST_MARKS/first-linked"
  await second-truncated
  ;;
second)
  await first-linked
  cp "$out" "$OAK_TEST_MARKS/whole" || exit 96
  : > "$out"
  : > "$OAK_TEST_MARKS/second-truncated"
  await first-exited
  cat "$OAK_TEST_MARKS/whole" > "$out"
  ;;
esac
`))
	ctx, cancel := context.WithTimeout(t.Context(), 4*time.Minute)
	defer cancel()
	dir := t.TempDir()
	output := filepath.Join(dir, "app")
	start := func(role string) (*exec.Cmd, *bytes.Buffer) {
		t.Helper()
		argv := oakBuildArgv(t, "-o", output, app)
		process := exec.CommandContext(ctx, argv[0], argv[1:]...)
		process.Env = append(os.Environ(), "OAK_TEST_ROLE="+role)
		log := &bytes.Buffer{}
		process.Stdout, process.Stderr = log, log
		if err := process.Start(); err != nil {
			t.Fatal(err)
		}
		return process, log
	}
	first, firstLog := start("first")
	second, secondLog := start("second")
	released := false
	release := func() {
		if !released {
			released = true
			if err := os.WriteFile(filepath.Join(marks, "first-exited"), nil, 0o644); err != nil {
				t.Error(err)
			}
			if err := second.Wait(); err != nil || !strings.Contains(secondLog.String(), "Built") || strings.Contains(secondLog.String(), "(cached)") {
				t.Errorf("second build: %v\n%s", err, secondLog)
			}
		}
	}
	defer release()
	// The first build's linker returns only once the second build's holds
	// its output truncated.
	if err := first.Wait(); err != nil || !strings.Contains(firstLog.String(), "Built") || strings.Contains(firstLog.String(), "(cached)") {
		t.Fatalf("first build: %v\n%s", err, firstLog)
	}
	wantProgram(t, output, "the first build's output, the second still linking")
	hit := filepath.Join(dir, "hit")
	if code, out := oak(t, "build", "-o", hit, app); code != 0 || !strings.Contains(out, "(cached)") {
		t.Fatalf("build from the first build's entry: %d\n%s", code, out)
	}
	wantProgram(t, hit, "the first build's entry, the second still linking")
	release()
	wantProgram(t, output, "the output after both builds")
	if code, out := oak(t, "build", "-o", hit, app); code != 0 || !strings.Contains(out, "(cached)") {
		t.Fatalf("build from the entry after both builds: %d\n%s", code, out)
	}
	wantProgram(t, hit, "the entry after both builds")
	wantNames(t, dir, "app", "hit")
	if left := cacheFiles(t, true); len(left) != 0 {
		t.Fatalf("staging left in the cache: %v", left)
	}
}

// environment sets a variable for the rest of the test, or unsets it for
// "-", and the test's end puts back what it was.
func environment(t *testing.T, name, value string) {
	t.Helper()
	t.Setenv(name, value)
	if value == "-" {
		if err := os.Unsetenv(name); err != nil {
			t.Fatal(err)
		}
	}
}

// The build cache's key holds the environment the C compiler reads
// (docs/spec/115-tooling.md section 3.1). The stand-in compiler writes a
// program that prints what it found in two variables: one a clang reads,
// MACOSX_DEPLOYMENT_TARGET, and one of its own. A build under another
// value of the first is compiled, not served the first build's program;
// an empty value is not an unset one; and going back is a hit. The
// stand-in's own variable is in no list, so the key does not hold it until
// OAK_CC_ENV names it. Found by the re-run of 2026-11-29: a stand-in
// compiler that wrote a dying program was served to four later runs under
// other settings.
func TestBuildCacheKeyHoldsCompilerEnvironment(t *testing.T) {
	t.Setenv("OAKCACHE", t.TempDir())
	app := writeTree(t, map[string]string{"oak.mod": "module example.com/app\n", "main.oak": "package main\n\nmain: (): i32 = 42\n"})
	t.Setenv("OAK_CC", fakeCompiler(t, `if [ "${MACOSX_DEPLOYMENT_TARGET+set}" = set ]; then target="\"$MACOSX_DEPLOYMENT_TARGET\""; else target=unset; fi
if [ "${STANDIN_MODE+set}" = set ]; then mode="\"$STANDIN_MODE\""; else mode=unset; fi
printf '#!/bin/sh\necho %s\n' "'target $target, mode $mode'" > "$out"
chmod +x "$out"
`))
	dir := t.TempDir()
	for i, step := range []struct {
		target, mode, named string // "-" leaves the variable unset
		cached              bool
		prints              string
	}{
		{"-", "-", "-", false, `target unset, mode unset`},
		{"-", "-", "-", true, `target unset, mode unset`},
		{"13.0", "-", "-", false, `target "13.0", mode unset`},
		{"15.0", "-", "-", false, `target "15.0", mode unset`},
		{"", "-", "-", false, `target "", mode unset`},
		{"13.0", "-", "-", true, `target "13.0", mode unset`},
		// No list names STANDIN_MODE: the first build's program is served.
		{"-", "fast", "-", true, `target unset, mode unset`},
		// OAK_CC_ENV names it, and its values are told apart as a listed
		// variable's are.
		{"-", "fast", "STANDIN_MODE", false, `target unset, mode "fast"`},
		{"-", "slow", "STANDIN_MODE", false, `target unset, mode "slow"`},
		{"-", "fast", "STANDIN_MODE", true, `target unset, mode "fast"`},
	} {
		environment(t, "MACOSX_DEPLOYMENT_TARGET", step.target)
		environment(t, "STANDIN_MODE", step.mode)
		environment(t, "OAK_CC_ENV", step.named)
		output := filepath.Join(dir, "app")
		code, out := oak(t, "build", "-o", output, app)
		if code != 0 || strings.Contains(out, "(cached)") != step.cached {
			t.Fatalf("build %d (target %s, mode %s, OAK_CC_ENV %s): exit %d, want cached %v\n%s", i, step.target, step.mode, step.named, code, step.cached, out)
		}
		printed, err := exec.Command(output).Output()
		if err != nil || strings.TrimSpace(string(printed)) != step.prints {
			t.Fatalf("build %d (target %s, mode %s, OAK_CC_ENV %s): the program prints %q (%v), want %q", i, step.target, step.mode, step.named, printed, err, step.prints)
		}
	}
	if code, out := oak(t, "help", "environment"); code != 0 || !strings.Contains(out, "OAK_CC_ENV") {
		t.Fatalf("oak help environment does not list OAK_CC_ENV: %d\n%s", code, out)
	}
}

// A compiler replaced at its path is another compiler: the key holds the
// content of the driver's file, so a replacement of the same size and
// modification time is not served the old compiler's program.
func TestBuildCacheKeyHoldsCompilerContent(t *testing.T) {
	t.Setenv("OAKCACHE", t.TempDir())
	app := writeTree(t, map[string]string{"oak.mod": "module example.com/app\n", "main.oak": "package main\n\nmain: (): i32 = 42\n"})
	cc := fakeCompiler(t, "printf '#!/bin/sh\\necho first\\n' > \"$out\"\nchmod +x \"$out\"\n")
	t.Setenv("OAK_CC", cc)
	output := filepath.Join(t.TempDir(), "app")
	build := func(cached bool, prints string) {
		t.Helper()
		code, out := oak(t, "build", "-o", output, app)
		if code != 0 || strings.Contains(out, "(cached)") != cached {
			t.Fatalf("build: exit %d, want cached %v\n%s", code, cached, out)
		}
		if printed, err := exec.Command(output).Output(); err != nil || strings.TrimSpace(string(printed)) != prints {
			t.Fatalf("the program prints %q (%v), want %q", printed, err, prints)
		}
	}
	build(false, "first")
	build(true, "first")
	before, err := os.Stat(cc)
	if err != nil {
		t.Fatal(err)
	}
	script, err := os.ReadFile(cc)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(cc, bytes.Replace(script, []byte("first"), []byte("other"), 1), 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.Chtimes(cc, before.ModTime(), before.ModTime()); err != nil {
		t.Fatal(err)
	}
	if after, err := os.Stat(cc); err != nil || after.Size() != before.Size() || !after.ModTime().Equal(before.ModTime()) {
		t.Fatalf("the replacement must have the size and time of the compiler it replaces: %v", err)
	}
	build(false, "other")
	build(true, "other")
}
