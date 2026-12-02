package main

import (
	"bytes"
	"encoding/json"
	"io"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"regexp"
	"runtime"
	"sort"
	"strings"
	"testing"
)

// repository is the Oak checkout this package belongs to.
func repository(t *testing.T) string {
	t.Helper()
	root, err := filepath.Abs(filepath.Join("..", ".."))
	if err != nil {
		t.Fatal(err)
	}
	return root
}

// tree writes files, keyed by slash-separated path, under a new directory.
func tree(t *testing.T, files map[string]string) string {
	t.Helper()
	root := t.TempDir()
	for name, text := range files {
		target := filepath.Join(root, filepath.FromSlash(name))
		if err := os.MkdirAll(filepath.Dir(target), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(target, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	return root
}

func names(files []file) []string {
	var out []string
	for _, f := range files {
		out = append(out, f.name)
	}
	return out
}

func TestNoticeKind(t *testing.T) {
	for name, want := range map[string]int{
		"LICENSE":             licenseText,
		"LICENSE.md":          licenseText,
		"LICENSE.txt":         licenseText,
		"License":             licenseText,
		"license":             licenseText,
		"LICENCE":             licenseText,
		"LICENSE-MIT":         licenseText,
		"LICENSE-APACHE-LLVM": licenseText,
		"LICENSE_BSD":         licenseText,
		"COPYING":             licenseText,
		"COPYING.LESSER":      licenseText,
		"UNLICENSE":           licenseText,
		"NOTICE":              noticeText,
		"NOTICE.txt":          noticeText,
		"PATENTS":             noticeText,
		"AUTHORS":             noticeText,
		"COPYRIGHT":           noticeText,
		"license.go":          notNotice,
		"license_test.go":     notNotice,
		"notice.go":           notNotice,
		"LICENSES":            notNotice,
		"licenser.txt":        notNotice,
		"CONTRIBUTORS":        notNotice,
		"README.md":           notNotice,
		"go.mod":              notNotice,
	} {
		if got := noticeKind(name); got != want {
			t.Errorf("noticeKind(%q) = %d, want %d", name, got, want)
		}
	}
}

// A module's notices are the files beside the packages in use and above
// them: a license nested with one package covers that package only, and a
// license in a directory without packages (a logo, say) covers no code.
func TestNoticeFilesCoverThePackagesInUse(t *testing.T) {
	project := tree(t, map[string]string{
		"LICENSE":            "root terms\n",
		"NOTICE":             "attributions\n",
		"PATENTS":            "grant\n",
		"README.md":          "about\n",
		"license.go":         "package m\n",
		"plain/plain.go":     "package plain\n",
		"vendored/LICENSE":   "other terms\n",
		"vendored/v.go":      "package vendored\n",
		"vendored/deep/d.go": "package deep\n",
		"assets/LICENSE.md":  "logo terms\n",
	})
	for _, c := range []struct {
		packages []string
		want     []string
	}{
		{[]string{"plain"}, []string{"LICENSE", "NOTICE", "PATENTS"}},
		{[]string{"."}, []string{"LICENSE", "NOTICE", "PATENTS"}},
		{[]string{"vendored/deep"}, []string{"LICENSE", "NOTICE", "PATENTS", "vendored/LICENSE"}},
		{[]string{"plain", "vendored", "vendored/deep", "."}, []string{"LICENSE", "NOTICE", "PATENTS", "vendored/LICENSE"}},
	} {
		var dirs []string
		for _, p := range c.packages {
			dirs = append(dirs, filepath.Join(project, filepath.FromSlash(p)))
		}
		files, err := noticeFiles(project, dirs)
		if err != nil {
			t.Fatalf("%v: %v", c.packages, err)
		}
		if got := names(files); !reflect.DeepEqual(got, c.want) {
			t.Errorf("packages %v: files %v, want %v", c.packages, got, c.want)
		}
		for _, f := range files {
			if want := filepath.Join(project, filepath.FromSlash(f.name)); f.from != want {
				t.Errorf("%s is copied from %s, want %s", f.name, f.from, want)
			}
		}
	}

	if _, err := noticeFiles(project, []string{filepath.Dir(project)}); err == nil {
		t.Error("a package directory outside the module was accepted")
	}
}

// A project that ships no license text fails: nothing stands in for it.
func TestNoticeFilesFailWithoutALicense(t *testing.T) {
	for label, files := range map[string]map[string]string{
		"nothing":        {"README.md": "about\n", "p/p.go": "package p\n"},
		"a notice alone": {"NOTICE": "attributions\n", "PATENTS": "grant\n", "p/p.go": "package p\n"},
		"elsewhere":      {"other/LICENSE": "terms of another package\n", "p/p.go": "package p\n"},
		"a directory":    {"LICENSE/README": "not a file\n", "p/p.go": "package p\n"},
	} {
		project := tree(t, files)
		_, err := noticeFiles(project, []string{filepath.Join(project, "p")})
		if err == nil || !strings.Contains(err.Error(), "ships no license file") {
			t.Errorf("%s: err = %v, want a missing-license error", label, err)
		}
	}
	project := tree(t, map[string]string{"p/p.go": "package p\n"})
	modules := []*module{{path: "example.com/bare", version: "v1.2.3", dir: project, packages: []string{filepath.Join(project, "p")}}}
	if _, err := moduleComponents(modules); err == nil || !strings.Contains(err.Error(), "example.com/bare@v1.2.3") {
		t.Errorf("err = %v, want one that names the module and its version", err)
	}
}

func TestWriteCopiesEveryFileUnchanged(t *testing.T) {
	shipped := tree(t, map[string]string{
		"a/LICENSE":     "Terms of A.\n\nSecond paragraph.\n",
		"a/NOTICE":      "no newline at the end",
		"b/LICENSE.md":  "Terms of B.\r\nWith carriage returns.\r\n",
		"b/sub/COPYING": "\xff\xfe not UTF-8 \x00\n",
	})
	at := func(name string) string { return filepath.Join(shipped, filepath.FromSlash(name)) }
	components := []component{
		{name: "example.com/a", version: "v1.0.0", dir: "example.com/a@v1.0.0", in: []string{"oak", "solver.wasm"},
			files: []file{{"LICENSE", at("a/LICENSE")}, {"NOTICE", at("a/NOTICE")}}},
		{name: "Project B", version: "2.5", dir: "b@2.5", in: []string{"oak"},
			files: []file{{"LICENSE.md", at("b/LICENSE.md")}, {"sub/COPYING", at("b/sub/COPYING")}}},
	}
	dir := tree(t, map[string]string{
		"licenses/stale@v0/LICENSE": "left by an earlier run\n",
		noticesName:                 "left by an earlier run\n",
	})
	if err := write(dir, components); err != nil {
		t.Fatal(err)
	}

	copies := map[string]string{
		"licenses/example.com/a@v1.0.0/LICENSE": "a/LICENSE",
		"licenses/example.com/a@v1.0.0/NOTICE":  "a/NOTICE",
		"licenses/b@2.5/LICENSE.md":             "b/LICENSE.md",
		"licenses/b@2.5/sub/COPYING":            "b/sub/COPYING",
	}
	notices, err := os.ReadFile(filepath.Join(dir, noticesName))
	if err != nil {
		t.Fatal(err)
	}
	for copied, from := range copies {
		want, err := os.ReadFile(at(from))
		if err != nil {
			t.Fatal(err)
		}
		got, err := os.ReadFile(filepath.Join(dir, filepath.FromSlash(copied)))
		if err != nil {
			t.Fatal(err)
		}
		if !bytes.Equal(got, want) {
			t.Errorf("%s = %q, want the bytes of %s, %q", copied, got, from, want)
		}
		if !bytes.Contains(notices, append([]byte("\n"+copied+":\n\n"), want...)) {
			t.Errorf("%s does not reproduce %s under its path", noticesName, copied)
		}
	}
	if got := archiveFiles(t, filepath.Join(dir, licensesDir)); len(got) != len(copies) {
		t.Errorf("licenses holds %v, want exactly %d files", got, len(copies))
	}

	text := string(notices)
	for _, want := range []string{
		"\noak\n\n    example.com/a v1.0.0\n    Project B 2.5\n",
		"\nsolver.wasm\n\n    example.com/a v1.0.0\n",
		"\n" + rule + "example.com/a v1.0.0\n" + rule,
		"\n" + rule + "Project B 2.5\n" + rule,
		"no newline at the end\n\n" + rule,
	} {
		if !strings.Contains(text, want) {
			t.Errorf("%s lacks %q:\n%s", noticesName, want, text)
		}
	}
	if !strings.HasPrefix(text, preamble) {
		t.Errorf("%s does not open with the preamble", noticesName)
	}

	if err := write(dir, components); err != nil {
		t.Fatal(err)
	}
	if again, _ := os.ReadFile(filepath.Join(dir, noticesName)); !bytes.Equal(again, notices) {
		t.Error("a second run wrote different notices")
	}
}

func TestWriteRefusesWhatItCannotReproduce(t *testing.T) {
	shipped := tree(t, map[string]string{"LICENSE": "terms\n"})
	license := filepath.Join(shipped, "LICENSE")
	for label, components := range map[string][]component{
		"no files": {{name: "example.com/a", version: "v1.0.0", dir: "example.com/a@v1.0.0"}},
		"a missing file": {{name: "example.com/a", version: "v1.0.0", dir: "example.com/a@v1.0.0",
			files: []file{{"LICENSE", filepath.Join(shipped, "absent")}}}},
		"paths that differ only in case": {
			{name: "example.com/A", version: "v1.0.0", dir: "example.com/A@v1.0.0", files: []file{{"LICENSE", license}}},
			{name: "example.com/a", version: "v1.0.0", dir: "example.com/a@v1.0.0", files: []file{{"LICENSE", license}}},
		},
	} {
		if err := write(t.TempDir(), components); err == nil {
			t.Errorf("%s: write succeeded", label)
		}
	}
}

func TestInventory(t *testing.T) {
	staged := map[string]string{
		"oak":                               "compiler",
		"oak-libs/linux/arm64/liboaknet.a":  "archive",
		"oak-libs/linux/arm64/liboaknet.h":  "header",
		"oak-libs/darwin/arm64/liboaknet.a": "archive",
		"solver.wasm":                       "module",
		"README.md":                         "readme",
		"UNICODE-LICENSE.txt":               "license",
		"THIRD-PARTY-NOTICES.txt":           "earlier run",
		"licenses/go@go1/LICENSE":           "earlier run",
	}
	dir := tree(t, staged)
	held, err := inventory(dir)
	if err != nil {
		t.Fatal(err)
	}
	want := contents{
		oak:    filepath.Join(dir, "oak"),
		libs:   []platform{{"darwin", "arm64"}, {"linux", "arm64"}},
		solver: true,
	}
	if !reflect.DeepEqual(held, want) {
		t.Errorf("inventory = %+v, want %+v", held, want)
	}
	if got := want.libs[0].archive(); got != "oak-libs/darwin/arm64/liboaknet.a" {
		t.Errorf("archive() = %q", got)
	}

	// A file without a rule stops the run and is named.
	for _, extra := range []string{"oakfmt", "runtime.wasm", "oak-libs/linux/arm64/libextra.a", "oak-libs/liboaknet.a"} {
		files := map[string]string{extra: "new"}
		for name, text := range staged {
			files[name] = text
		}
		_, err := inventory(tree(t, files))
		if err == nil || !strings.Contains(err.Error(), extra+": no rule") {
			t.Errorf("with %s: err = %v, want an error naming it", extra, err)
		}
	}
	if _, err := inventory(tree(t, map[string]string{"README.md": "readme"})); err == nil {
		t.Error("a directory without the compiler was accepted")
	}
}

func TestZigEnv(t *testing.T) {
	for label, c := range map[string]struct{ out, lib, version string }{
		"ZON, Zig 0.15 and later": {`.{
    .zig_exe = "/opt/zig-aarch64-linux-0.15.2/zig",
    .lib_dir = "/opt/zig-aarch64-linux-0.15.2/lib",
    .std_dir = "/opt/zig-aarch64-linux-0.15.2/lib/std",
    .global_cache_dir = "/home/runner/.cache/zig",
    .version = "0.15.2",
    .target = "aarch64-linux.6.8...6.8-gnu.2.39",
    .env = .{
        .ZIG_LIB_DIR = null,
    },
}
`, "/opt/zig-aarch64-linux-0.15.2/lib", "0.15.2"},
		"JSON, before Zig 0.15": {`{
 "zig_exe": "/usr/local/zig/zig",
 "lib_dir": "/usr/local/zig/lib",
 "std_dir": "/usr/local/zig/lib/std",
 "version": "0.14.1",
 "env": {
  "ZIG_LIB_DIR": null
 }
}
`, "/usr/local/zig/lib", "0.14.1"},
		"an escaped path": {`.{ .x = 1,
    .lib_dir = "C:\\zig\\lib",
    .version = "0.15.2",
}`, `C:\zig\lib`, "0.15.2"},
	} {
		lib, version, err := zigEnv([]byte(c.out))
		if err != nil || lib != c.lib || version != c.version {
			t.Errorf("%s: zigEnv = %q, %q, %v; want %q, %q", label, lib, version, err, c.lib, c.version)
		}
	}
	for label, out := range map[string]string{
		"no lib_dir":       `.{ .x = 1,` + "\n" + `    .version = "0.15.2",` + "\n}",
		"an empty lib_dir": "    .lib_dir = \"\",\n    .version = \"0.15.2\",\n",
		"an error message": "error: unable to find zig installation directory\n",
	} {
		if lib, version, err := zigEnv([]byte(out)); err == nil {
			t.Errorf("%s: zigEnv = %q, %q, want an error", label, lib, version)
		}
	}
}

// The files of a Zig installation that matter are its own LICENSE and the
// license files of the WASI C library under lib/libc/wasi, in the layout of
// a release tarball (LICENSE beside lib) and of a prefix (lib/zig).
func TestZigComponent(t *testing.T) {
	wasi := map[string]string{
		"libc/wasi/LICENSE":                                "wasi-libc terms\n",
		"libc/wasi/LICENSE-MIT":                            "MIT\n",
		"libc/wasi/LICENSE-APACHE":                         "Apache\n",
		"libc/wasi/LICENSE-APACHE-LLVM":                    "Apache with exception\n",
		"libc/wasi/libc-bottom-half/cloudlibc/LICENSE":     "cloudlibc terms\n",
		"libc/wasi/libc-top-half/musl/COPYRIGHT":           "musl terms\n",
		"libc/wasi/libc-top-half/musl/src/string/strlen.c": "size_t strlen(const char *s);\n",
		"libc/musl/COPYRIGHT":                              "musl terms, for other targets\n",
		"libc/glibc/LICENSES":                              "glibc terms, for other targets\n",
		"std/std.zig":                                      "",
	}
	want := []string{
		"LICENSE",
		"lib/libc/wasi/LICENSE",
		"lib/libc/wasi/LICENSE-APACHE",
		"lib/libc/wasi/LICENSE-APACHE-LLVM",
		"lib/libc/wasi/LICENSE-MIT",
		"lib/libc/wasi/libc-bottom-half/cloudlibc/LICENSE",
		"lib/libc/wasi/libc-top-half/musl/COPYRIGHT",
	}
	for label, lib := range map[string]string{"release tarball": "lib", "prefix": "lib/zig"} {
		files := map[string]string{"LICENSE": "Zig terms\n"}
		for name, text := range wasi {
			files[lib+"/"+name] = text
		}
		root := tree(t, files)
		c, err := zigComponent(filepath.Join(root, filepath.FromSlash(lib)), "0.16.0")
		if err != nil {
			t.Fatalf("%s: %v", label, err)
		}
		if got := names(c.files); !reflect.DeepEqual(got, want) {
			t.Errorf("%s: files %v, want %v", label, got, want)
		}
		if c.dir != "zig@0.16.0" || c.version != "0.16.0" {
			t.Errorf("%s: component %q version %q", label, c.dir, c.version)
		}
		if got := filepath.Join(root, "LICENSE"); filepath.Clean(c.files[0].from) != got {
			t.Errorf("%s: Zig's LICENSE is copied from %s, want %s", label, c.files[0].from, got)
		}
	}

	// Zig 0.15 bundles the emmalloc allocator, whose only notice is the
	// header of its source file.
	files := map[string]string{"LICENSE": "Zig terms\n", "lib/libc/wasi/emmalloc/emmalloc.c": "/* Copyright notice */\n"}
	for name, text := range wasi {
		files["lib/"+name] = text
	}
	root := tree(t, files)
	c, err := zigComponent(filepath.Join(root, "lib"), "0.15.2")
	if err != nil {
		t.Fatal(err)
	}
	with := append([]string{}, want...)
	with = append(with, "lib/libc/wasi/emmalloc/emmalloc.c")
	sort.Strings(with)
	if got := names(c.files); !reflect.DeepEqual(got, with) {
		t.Errorf("with emmalloc: files %v, want %v", got, with)
	}

	for label, absent := range map[string]string{"Zig's LICENSE": "LICENSE", "the WASI libc LICENSE": "lib/libc/wasi/LICENSE"} {
		root := tree(t, files)
		if err := os.Remove(filepath.Join(root, filepath.FromSlash(absent))); err != nil {
			t.Fatal(err)
		}
		if _, err := zigComponent(filepath.Join(root, "lib"), "0.15.2"); err == nil {
			t.Errorf("without %s: zigComponent succeeded", label)
		}
	}
}

// liboaknet.a records no module list, so its modules come from `go list`
// with the tags of the build. Keep those the tags lib/net/Makefile builds
// the archive with.
func TestNetworkingTagsAreTheMakefiles(t *testing.T) {
	makefile, err := os.ReadFile(filepath.Join(repository(t), "lib", "net", "Makefile"))
	if err != nil {
		t.Fatal(err)
	}
	var builds []string
	for _, line := range strings.Split(string(makefile), "\n") {
		if strings.Contains(line, "-buildmode=c-archive") {
			builds = append(builds, strings.TrimSpace(line))
		}
	}
	want := "cd " + filepath.Base(netModule) + " && go build -tags " + netTags + " "
	if len(builds) != 1 || !strings.HasPrefix(builds[0], want) || !strings.Contains(builds[0], "liboaknet.a") {
		t.Errorf("lib/net/Makefile builds the archive with %q; tools/notices assumes one build starting %q", builds, want)
	}
}

func TestUnicodeData(t *testing.T) {
	root := repository(t)
	c, err := unicodeData(root)
	if err != nil {
		t.Fatal(err)
	}
	// The Unicode test files in the tree carry the same version in their names.
	if _, err := os.Stat(filepath.Join(root, "stdlib", "testdata", "NormalizationTest-"+c.version+".txt")); err != nil {
		t.Errorf("version %q from stdlib/unicode.oak: %v", c.version, err)
	}
	if c.dir != "unicode@"+c.version || len(c.files) != 1 || c.files[0].from != filepath.Join(root, "stdlib", "UNICODE-LICENSE.txt") {
		t.Errorf("component %+v", c)
	}

	for label, files := range map[string]map[string]string{
		"no version": {"stdlib/unicode.oak": "// Generated.\n", "stdlib/UNICODE-LICENSE.txt": "terms\n"},
		"no license": {"stdlib/unicode.oak": "// Generated by generate_unicode.py. Unicode 17.0.0; see UNICODE-LICENSE.txt.\n"},
	} {
		if c, err := unicodeData(tree(t, files)); err == nil {
			t.Errorf("%s: unicodeData = %+v, want an error", label, c)
		}
	}
}

// The math source ships in oak, and the committed Lean module is a
// translation of those same routines. Check the entire notices in both, and
// confirm stdlib/notices holds no unlisted notice files that tools/notices
// would silently omit from release archives.
func TestMathSourceNotices(t *testing.T) {
	root := repository(t)
	wantFiles := []string{"fdlibm.txt", "musl-math.txt"}
	entries, err := os.ReadDir(filepath.Join(root, "stdlib", "notices"))
	if err != nil {
		t.Fatal(err)
	}
	var gotFiles []string
	for _, entry := range entries {
		if !entry.IsDir() {
			gotFiles = append(gotFiles, entry.Name())
		}
	}
	sort.Strings(gotFiles)
	if !reflect.DeepEqual(gotFiles, wantFiles) {
		t.Fatalf("stdlib/notices holds %v, want %v (add any new notice file to tools/notices)", gotFiles, wantFiles)
	}
	var notices []string
	for _, name := range wantFiles {
		text, err := os.ReadFile(filepath.Join(root, "stdlib", "notices", name))
		if err != nil {
			t.Fatal(err)
		}
		if len(text) == 0 {
			t.Fatalf("%s is empty", name)
		}
		notices = append(notices, string(text))
	}
	for path, prefix := range map[string]string{
		"stdlib/math.oak":                         "//",
		"spec/lean/Oak/Stdlib/MathExtracted.lean": "--",
	} {
		source, err := os.ReadFile(filepath.Join(root, filepath.FromSlash(path)))
		if err != nil {
			t.Fatal(err)
		}
		var block strings.Builder
		for line := range strings.Lines(strings.Join(notices, "\n")) {
			block.WriteString(prefix)
			if line != "\n" {
				block.WriteByte(' ')
			}
			block.WriteString(line)
		}
		block.WriteByte('\n')
		if !bytes.Contains(source, []byte(block.String())) {
			t.Errorf("%s does not preserve the full math notices", path)
		}
	}
}

// goOutput runs the go command for the test and returns its standard output.
func goOutput(t *testing.T, dir string, env []string, args ...string) string {
	t.Helper()
	cmd := exec.Command("go", args...)
	cmd.Dir = dir
	cmd.Env = append(os.Environ(), env...)
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	out, err := cmd.Output()
	if err != nil {
		t.Fatalf("go %s (in %s): %v\n%s", strings.Join(args, " "), dir, err, stderr.Bytes())
	}
	return string(out)
}

// A shipped is one component the test expects in the archive, found without
// the command's own code.
type shipped struct {
	header   string   // "name version", its line in the notices
	dir      string   // its directory under licenses/
	from     string   // where the project ships its files
	licenses []string // its license texts, relative to from
}

// moduleGraph returns the version and module-cache directory of every
// module `go list -m all` names in dir.
func moduleGraph(t *testing.T, dir string) map[string][2]string {
	t.Helper()
	graph := map[string][2]string{}
	decoder := json.NewDecoder(strings.NewReader(goOutput(t, dir, nil, "list", "-m", "-json", "all")))
	for decoder.More() {
		var m struct{ Path, Version, Dir string }
		if err := decoder.Decode(&m); err != nil {
			t.Fatal(err)
		}
		graph[m.Path] = [2]string{m.Version, m.Dir}
	}
	return graph
}

// licenseTexts returns the license files at the top of a shipped project.
func licenseTexts(t *testing.T, dir string) []string {
	t.Helper()
	var found []string
	for _, pattern := range []string{"LICEN[SC]E*", "COPYING*"} {
		matches, err := filepath.Glob(filepath.Join(dir, pattern))
		if err != nil {
			t.Fatal(err)
		}
		for _, match := range matches {
			found = append(found, filepath.Base(match))
		}
	}
	return found
}

// expected builds the set of components an archive holding the compiler oak
// and a networking archive for this platform must carry notices for:
// the modules `go version -m` reads from the compiler, the modules of
// `go list -m all` in lib/net/native that provide a package to the archive,
// and Go itself, the Unicode data and the math routines.
func expected(t *testing.T, root, oak string) []shipped {
	t.Helper()
	var want []shipped
	add := func(graph map[string][2]string, path, version string) {
		t.Helper()
		selected, ok := graph[path]
		if !ok || selected[0] != version || selected[1] == "" {
			t.Fatalf("%s %s is not the version in the module graph (%v)", path, version, selected)
		}
		want = append(want, shipped{header: path + " " + version, dir: path + "@" + version, from: selected[1], licenses: licenseTexts(t, selected[1])})
	}

	lines := strings.Split(goOutput(t, root, nil, "version", "-m", oak), "\n")
	goVersion := lines[0][strings.LastIndex(lines[0], " ")+1:]
	graph := moduleGraph(t, root)
	for _, line := range lines[1:] {
		if fields := strings.Fields(line); len(fields) >= 3 && fields[0] == "dep" {
			add(graph, fields[1], fields[2])
		}
	}

	// `go list -m all` names every module of the graph, most of them needed
	// only to test a dependency. The archive redistributes the ones that
	// provide a package to its build, which `go list -deps` fetches.
	native := filepath.Join(root, filepath.FromSlash(netModule))
	providers := map[string]bool{}
	for _, path := range strings.Fields(goOutput(t, native, []string{"CGO_ENABLED=1"}, "list", "-deps", "-tags", netTags,
		"-f", "{{with .Module}}{{if not .Main}}{{.Path}}{{end}}{{end}}", ".")) {
		providers[path] = true
	}
	graph = moduleGraph(t, native)
	if len(providers) == 0 || len(providers) >= len(graph) {
		t.Fatalf("%d of the %d modules in %s provide a package to the archive", len(providers), len(graph), netModule)
	}
	var paths []string
	for path := range providers {
		paths = append(paths, path)
	}
	sort.Strings(paths)
	for _, path := range paths {
		add(graph, path, graph[path][0])
	}

	// Go itself, from the toolchain of each build. The networking module is
	// not the compiler's, and the go command may select another Go for it.
	goroot := strings.TrimSpace(goOutput(t, root, nil, "env", "GOROOT"))
	want = append(want, shipped{header: "Go runtime and standard library " + goVersion, dir: "go@" + goVersion, from: goroot, licenses: []string{"LICENSE"}})
	selected := strings.Split(strings.TrimSpace(goOutput(t, native, nil, "env", "GOROOT", "GOVERSION")), "\n")
	if len(selected) != 2 {
		t.Fatalf("go env GOROOT GOVERSION in %s: %q", netModule, selected)
	}
	if selected[1] != goVersion {
		want = append(want, shipped{header: "Go runtime and standard library " + selected[1], dir: "go@" + selected[1], from: selected[0], licenses: []string{"LICENSE"}})
	}

	tests, err := filepath.Glob(filepath.Join(root, "stdlib", "testdata", "NormalizationTest-*.txt"))
	if err != nil || len(tests) != 1 {
		t.Fatalf("Unicode test files: %v, %v", tests, err)
	}
	unicode := strings.TrimSuffix(strings.TrimPrefix(filepath.Base(tests[0]), "NormalizationTest-"), ".txt")
	want = append(want, shipped{header: "Unicode data files " + unicode, dir: "unicode@" + unicode, from: filepath.Join(root, "stdlib"), licenses: []string{"UNICODE-LICENSE.txt"}})
	mathDir := filepath.Join(root, "stdlib", "notices")
	want = append(want,
		shipped{header: "fdlibm notices from FreeBSD msun 14.3-RELEASE", dir: "msun@14.3-RELEASE", from: mathDir, licenses: []string{"fdlibm.txt"}},
		shipped{header: "musl math notice 1.2.5", dir: "musl@1.2.5", from: mathDir, licenses: []string{"musl-math.txt"}},
	)
	return want
}

// missing returns what the archive in dir lacks for the components in want:
// a component without a license file of its own, without its line in the
// notices, or with a license text that the notices do not reproduce or that
// licenses/ does not hold byte for byte.
func missing(t *testing.T, dir string, notices []byte, want []shipped) []string {
	t.Helper()
	var problems []string
	for _, c := range want {
		if len(c.licenses) == 0 {
			problems = append(problems, c.header+": the project ships no license file")
		}
		if !bytes.Contains(notices, []byte("\n"+rule+c.header+"\n"+rule)) {
			problems = append(problems, c.header+": not named in "+noticesName)
		}
		for _, name := range c.licenses {
			text, err := os.ReadFile(filepath.Join(c.from, name))
			if err != nil {
				t.Fatal(err)
			}
			if !bytes.Contains(notices, text) {
				problems = append(problems, c.header+": "+noticesName+" does not reproduce "+name)
			}
			copied, err := os.ReadFile(filepath.Join(dir, licensesDir, filepath.FromSlash(c.dir), name))
			if err != nil || !bytes.Equal(copied, text) {
				problems = append(problems, c.header+": licenses/"+c.dir+"/"+name+" is not a copy of the project's file")
			}
		}
	}
	return problems
}

// archiveFiles lists the regular files under dir, slash-separated.
func archiveFiles(t *testing.T, dir string) []string {
	t.Helper()
	var files []string
	err := filepath.WalkDir(dir, func(name string, entry fs.DirEntry, err error) error {
		if err != nil || entry.IsDir() {
			return err
		}
		rel, err := filepath.Rel(dir, name)
		files = append(files, filepath.ToSlash(rel))
		return err
	})
	if err != nil {
		t.Fatal(err)
	}
	return files
}

// stageCompiler puts a compiler built from root at dir/oak: $OAK when set,
// else a fresh build with the settings of a release.
func stageCompiler(t *testing.T, root, dir string) string {
	t.Helper()
	oak := filepath.Join(dir, "oak")
	if built := os.Getenv("OAK"); built != "" {
		source, err := os.Open(built)
		if err != nil {
			t.Fatal(err)
		}
		defer source.Close()
		target, err := os.OpenFile(oak, os.O_CREATE|os.O_WRONLY, 0o755)
		if err != nil {
			t.Fatal(err)
		}
		if _, err := io.Copy(target, source); err != nil {
			t.Fatal(err)
		}
		if err := target.Close(); err != nil {
			t.Fatal(err)
		}
		return oak
	}
	goOutput(t, root, []string{"CGO_ENABLED=0"}, "build", "-trimpath", "-buildvcs=false", "-o", oak, ".")
	return oak
}

var header = regexp.MustCompile("(?m)^" + regexp.QuoteMeta(rule) + "(.+)\n" + regexp.QuoteMeta(rule))

// The notices of a staged archive name every third-party component in it
// and reproduce a license text for each, and nothing else.
func TestArchiveCarriesTheNoticesOfItsContents(t *testing.T) {
	root := repository(t)
	dir := t.TempDir()
	oak := stageCompiler(t, root, dir)
	// The command reads which platform the networking archive is for from
	// its path, not from the archive: a C archive records no module list.
	lib := filepath.Join(dir, "oak-libs", runtime.GOOS, runtime.GOARCH)
	if err := os.MkdirAll(lib, 0o755); err != nil {
		t.Fatal(err)
	}
	for name, text := range map[string]string{
		filepath.Join(lib, "liboaknet.a"):         "!<arch>\n",
		filepath.Join(lib, "liboaknet.h"):         "/* Code generated by cmd/cgo; DO NOT EDIT. */\n",
		filepath.Join(dir, "README.md"):           "# Oak\n",
		filepath.Join(dir, "UNICODE-LICENSE.txt"): "UNICODE LICENSE V3\n",
	} {
		if err := os.WriteFile(name, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	want := expected(t, root, oak)

	// solver.wasm carries what Zig links into it, when there is a Zig to ask.
	zig := os.Getenv("ZIG")
	if zig == "" {
		zig = "zig"
	}
	zigHeader := ""
	if version, err := exec.Command(zig, "version").Output(); err != nil {
		t.Logf("no Zig (%v): staging no solver.wasm; TestZigComponent covers its notices", err)
	} else {
		if err := os.WriteFile(filepath.Join(dir, "solver.wasm"), []byte("\x00asm"), 0o644); err != nil {
			t.Fatal(err)
		}
		zigHeader = "Zig compiler runtime and WASI C library " + strings.TrimSpace(string(version))
	}

	if err := run(root, dir); err != nil {
		t.Fatal(err)
	}
	notices, err := os.ReadFile(filepath.Join(dir, noticesName))
	if err != nil {
		t.Fatal(err)
	}

	for _, problem := range missing(t, dir, notices, want) {
		t.Error(problem)
	}

	// Nothing else is named: the notices describe this archive exactly.
	var named, wanted []string
	for _, match := range header.FindAllSubmatch(notices, -1) {
		named = append(named, string(match[1]))
	}
	for _, c := range want {
		wanted = append(wanted, c.header)
	}
	if zigHeader != "" {
		wanted = append(wanted, zigHeader)
	}
	sort.Strings(named)
	sort.Strings(wanted)
	if !reflect.DeepEqual(named, wanted) {
		t.Errorf("%s names\n%s\nwant\n%s", noticesName, strings.Join(named, "\n"), strings.Join(wanted, "\n"))
	}

	// Every file under licenses/ is reproduced in the notices under its
	// path, and is a byte copy of the file the project ships.
	sources := map[string]string{}
	for _, c := range want {
		sources[c.dir] = c.from
	}
	copies := archiveFiles(t, filepath.Join(dir, licensesDir))
	for _, name := range copies {
		text, err := os.ReadFile(filepath.Join(dir, licensesDir, filepath.FromSlash(name)))
		if err != nil {
			t.Fatal(err)
		}
		if len(text) == 0 || !bytes.Contains(notices, append([]byte("\n"+licensesDir+"/"+name+":\n\n"), text...)) {
			t.Errorf("%s does not reproduce licenses/%s", noticesName, name)
		}
		at := strings.LastIndex(name, "@")
		slash := strings.Index(name[at:], "/")
		from, ok := sources[name[:at+slash]]
		if !ok {
			if zigHeader == "" || !strings.HasPrefix(name, "zig@") {
				t.Errorf("licenses/%s belongs to no expected component", name)
			}
			continue
		}
		original, err := os.ReadFile(filepath.Join(from, filepath.FromSlash(name[at+slash+1:])))
		if err != nil || !bytes.Equal(original, text) {
			t.Errorf("licenses/%s is not a copy of the file in %s (%v)", name, from, err)
		}
	}
	if zigHeader != "" {
		version := zigHeader[strings.LastIndex(zigHeader, " ")+1:]
		for _, name := range []string{"LICENSE", "lib/libc/wasi/LICENSE"} {
			if info, err := os.Stat(filepath.Join(dir, licensesDir, "zig@"+version, filepath.FromSlash(name))); err != nil || info.Size() == 0 {
				t.Errorf("licenses/zig@%s/%s: %v", version, name, err)
			}
		}
	}
	t.Logf("%d components, %d files under licenses/, %d bytes of notices", len(named), len(copies), len(notices))
	if t.Failed() {
		return
	}

	// The check above is not vacuous: without a module's license text in
	// the notices, or with a module that ships none, it reports the module.
	victim := want[0]
	text, err := os.ReadFile(filepath.Join(victim.from, victim.licenses[0]))
	if err != nil {
		t.Fatal(err)
	}
	// Other components may ship the same text, so remove every copy.
	stripped := bytes.ReplaceAll(notices, text, nil)
	found := false
	for _, problem := range missing(t, dir, stripped, want) {
		found = found || problem == victim.header+": "+noticesName+" does not reproduce "+victim.licenses[0]
	}
	if !found {
		t.Errorf("removing the license text of %s from the notices went unreported", victim.header)
	}
	bare := append([]shipped{{header: "example.com/bare v1.0.0", dir: "example.com/bare@v1.0.0", from: t.TempDir()}}, want...)
	problems := missing(t, dir, notices, bare)
	if len(problems) != 2 || problems[0] != "example.com/bare v1.0.0: the project ships no license file" {
		t.Errorf("a module without a license text was reported as %q", problems)
	}
}
