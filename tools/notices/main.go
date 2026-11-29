// Command notices writes the third-party notices of a release archive.
//
// The binaries in an archive redistribute other projects' code: the Go
// runtime and the Go modules linked into oak and liboaknet.a, the C library
// and compiler runtime Zig links into solver.wasm, and the Unicode data
// behind the standard library's tables. Their licenses ask that the
// copyright notice and the license text accompany every copy. Given the
// staged archive directory, this command writes into it
//
//	THIRD-PARTY-NOTICES.txt        which file contains which project, then
//	                               every license and notice file in full
//	licenses/<project>@<version>/  the same files, byte for byte
//
// Every text is a copy of a file that ships with the project: in the module
// cache for a Go module, in GOROOT for Go, in Zig's installation for what Zig
// links, in this repository for the Unicode license. Nothing is written from
// a template, so a project that ships no license file fails the run.
//
// What the archive contains is read from the archive and from the builds that
// made it:
//
//   - oak: the modules of the packages `go list -deps` reports for the
//     compiler under the build settings recorded in the binary. They must be
//     exactly the modules, versions and checksums the binary itself records
//     (`go version -m oak`).
//   - oak-libs/<os>/<arch>/liboaknet.a: a C archive records no module list,
//     so the same `go list -deps` query runs in lib/net/native for that
//     platform with the build tags of lib/net/Makefile.
//   - solver.wasm: the license files in the installation of the Zig that
//     tools/solver-wasi/build.sh linked it with ($ZIG, else zig).
//   - Go itself and the Unicode data, from GOROOT and from stdlib.
//
// A file in the archive that no rule here covers fails the run: a new binary
// needs a decision about the notices it must carry. Material whose notice
// text is not in the repository yet is listed in pending and reported on
// standard error.
//
// Usage, from the repository root:
//
//	go build -o notices ./tools/notices
//	./notices <staged archive directory>
//
// .github/scripts/build-release.sh runs the built command rather than
// `go run`, which puts the toolchain that runs it first on PATH. The command
// asks the go command which toolchain builds each module, and must get the
// answer the builds of the archive got.
package main

import (
	"bufio"
	"bytes"
	"debug/buildinfo"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io/fs"
	"os"
	"os/exec"
	"path"
	"path/filepath"
	"regexp"
	"sort"
	"strconv"
	"strings"
)

const (
	noticesName = "THIRD-PARTY-NOTICES.txt"
	licensesDir = "licenses"

	// netModule is the Go module that lib/net/Makefile builds into
	// liboaknet.a, and netTags are the build tags of that build.
	netModule = "lib/net/native"
	netTags   = "netgo"
)

// A component is one third-party project redistributed in the archive.
type component struct {
	name    string   // a module path, or a project name for what is not a Go module
	version string   // as the project states it
	dir     string   // its directory under licenses/, slash-separated
	in      []string // the archive files that contain it
	files   []file   // its license and notice files, sorted by name
}

// A file is one license or notice file of a component.
type file struct {
	name string // slash-separated path below the component's directory
	from string // the file that ships with the project, copied unchanged
}

// A gap is third-party material in the archive whose notice text is not in
// this repository, so there is nothing to copy yet.
type gap struct {
	item   string                          // the road-map item that adds the notice
	what   string                          // the material and what is missing
	landed func(root string) (bool, error) // whether the notice is in the tree now
}

// pending lists the gaps. A gap is reported on every run and does not fail
// it. Once its notice is in the tree the run fails until the entry here is
// replaced by a component that copies the file holding the notice.
var pending = []gap{
	{
		item: "RH-02",
		what: "stdlib/math.oak, embedded in oak, ports fdlibm and musl routines; " +
			"the Sun Microsystems notice and musl's copyright line are not in the tree",
		landed: func(root string) (bool, error) {
			source, err := os.ReadFile(filepath.Join(root, "stdlib", "math.oak"))
			return sunNotice.Match(source), err
		},
	},
}

// sunNotice matches the copyright line of the fdlibm notice. The prose
// attribution math.oak carries today names Sun Microsystems without it.
var sunNotice = regexp.MustCompile(`(?i)copyright[^\n]*sun microsystems`)

func main() {
	root := flag.String("root", ".", "the Oak repository the archive was built from")
	flag.Usage = func() {
		fmt.Fprintln(os.Stderr, "usage: notices [--root dir] <staged archive directory>")
		flag.PrintDefaults()
	}
	flag.Parse()
	if flag.NArg() != 1 {
		flag.Usage()
		os.Exit(2)
	}
	gaps, err := run(*root, flag.Arg(0))
	if err != nil {
		fmt.Fprintln(os.Stderr, "notices:", err)
		os.Exit(1)
	}
	for _, g := range gaps {
		fmt.Fprintf(os.Stderr, "notices: %s pending: %s\n", g.item, g.what)
	}
}

// run writes the notices of the staged archive in dir, built from the
// repository at root, and returns the gaps that remain.
func run(root, dir string) ([]gap, error) {
	root, err := filepath.Abs(root)
	if err != nil {
		return nil, err
	}
	held, err := inventory(dir)
	if err != nil {
		return nil, err
	}
	for _, g := range pending {
		landed, err := g.landed(root)
		if err != nil {
			return nil, err
		}
		if landed {
			return nil, fmt.Errorf("%s has landed (%s): replace its entry in pending with a component that copies the file holding the notice", g.item, g.what)
		}
	}
	components, err := redistributed(root, held)
	if err != nil {
		return nil, err
	}
	return pending, write(dir, components)
}

// contents is what a staged archive holds.
type contents struct {
	oak    string     // the compiler
	libs   []platform // one per oak-libs/<os>/<arch>/liboaknet.a
	solver bool       // solver.wasm
}

type platform struct{ goos, goarch string }

func (p platform) archive() string {
	return path.Join("oak-libs", p.goos, p.goarch, "liboaknet.a")
}

// inventory reads the staged archive in dir. Every entry must be one this
// command has a rule for, so that a file added to the archive later cannot
// ship without a decision about its notices.
func inventory(dir string) (contents, error) {
	var held contents
	entries, err := os.ReadDir(dir)
	if err != nil {
		return held, err
	}
	for _, entry := range entries {
		switch name := entry.Name(); name {
		case "oak":
			held.oak = filepath.Join(dir, name)
		case "oak-libs":
			if held.libs, err = networkingLibraries(filepath.Join(dir, name)); err != nil {
				return held, err
			}
		case "solver.wasm":
			held.solver = true
		case "README.md":
			// Oak's own text.
		case "UNICODE-LICENSE.txt":
			// The Unicode license, also reproduced among the notices.
		case noticesName, licensesDir:
			// The output of an earlier run, replaced by this one.
		default:
			return held, unknownFile(name)
		}
	}
	if held.oak == "" {
		return held, fmt.Errorf("%s holds no oak binary: it is not a staged release archive", dir)
	}
	return held, nil
}

// networkingLibraries returns the platforms of the networking archives under
// dir, the archive's oak-libs directory.
func networkingLibraries(dir string) ([]platform, error) {
	var libs []platform
	err := filepath.WalkDir(dir, func(name string, entry fs.DirEntry, err error) error {
		if err != nil || entry.IsDir() {
			return err
		}
		rel, err := filepath.Rel(dir, name)
		if err != nil {
			return err
		}
		parts := strings.Split(filepath.ToSlash(rel), "/")
		switch {
		case len(parts) == 3 && parts[2] == "liboaknet.a":
			libs = append(libs, platform{goos: parts[0], goarch: parts[1]})
		case len(parts) == 3 && parts[2] == "liboaknet.h":
			// The header cgo generates for the archive beside it.
		default:
			return unknownFile(path.Join("oak-libs", filepath.ToSlash(rel)))
		}
		return nil
	})
	return libs, err
}

func unknownFile(name string) error {
	return fmt.Errorf("%s: no rule in tools/notices says what third-party code this file carries; add one before it ships", name)
}

// redistributed returns the third-party components in the archive, sorted by
// their directory under licenses/.
func redistributed(root string, held contents) ([]component, error) {
	byDir := map[string]*component{}
	add := func(artifact string, found ...component) {
		for _, c := range found {
			have := byDir[c.dir]
			if have == nil {
				c.in = []string{artifact}
				byDir[c.dir] = &c
				continue
			}
			// The same project in a second file: the packages in use there
			// may be covered by further notice files.
			have.in = append(have.in, artifact)
			named := map[string]bool{}
			for _, f := range have.files {
				named[f.name] = true
			}
			for _, f := range c.files {
				if !named[f.name] {
					have.files = append(have.files, f)
				}
			}
			sortFiles(have.files)
		}
	}

	goVersion, compiler, err := compilerComponents(root, held.oak)
	if err != nil {
		return nil, err
	}
	toolchain, err := goToolchain(root)
	if err != nil {
		return nil, err
	}
	if toolchain.version != goVersion {
		return nil, fmt.Errorf("the compiler was built with %s, but the go command in %s is %s: generate the notices with the toolchain that built the release", goVersion, root, toolchain.version)
	}
	unicode, err := unicodeData(root)
	if err != nil {
		return nil, err
	}
	add("oak", toolchain, unicode)
	add("oak", compiler...)

	native := filepath.Join(root, filepath.FromSlash(netModule))
	for _, lib := range held.libs {
		// The archive is built for the platform its directory names, with
		// cgo (-buildmode=c-archive). Its module is not the compiler's, so
		// the go command may select a different toolchain for it.
		env := []string{"GOOS=" + lib.goos, "GOARCH=" + lib.goarch, "CGO_ENABLED=1"}
		modules, err := linked(native, env, netTags, "")
		if err != nil {
			return nil, err
		}
		networking, err := moduleComponents(modules)
		if err != nil {
			return nil, err
		}
		toolchain, err := goToolchain(native)
		if err != nil {
			return nil, err
		}
		add(lib.archive(), toolchain)
		add(lib.archive(), networking...)
	}

	if held.solver {
		zig, err := zigLibraries()
		if err != nil {
			return nil, err
		}
		add("solver.wasm", zig)
	}

	components := make([]component, 0, len(byDir))
	for _, c := range byDir {
		components = append(components, *c)
	}
	sort.Slice(components, func(i, j int) bool { return components[i].dir < components[j].dir })
	return components, nil
}

// A module is a Go module that provides packages to a build.
type module struct {
	path, version string
	sum           string   // its go.sum hash
	dir           string   // its root in the module cache
	packages      []string // the directories of its packages in the build
}

// goTool runs the go command in dir and returns its standard output.
func goTool(dir string, env []string, args ...string) ([]byte, error) {
	cmd := exec.Command("go", args...)
	cmd.Dir = dir
	cmd.Env = append(os.Environ(), env...)
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	out, err := cmd.Output()
	if err != nil {
		return nil, fmt.Errorf("go %s (in %s): %v\n%s", strings.Join(args, " "), dir, err, bytes.TrimSpace(stderr.Bytes()))
	}
	return out, nil
}

// linked returns the third-party modules that provide a package to the build
// of the main package in dir under env and tags, sorted by path. These are
// the modules whose code the build's output redistributes: `go build`
// compiles exactly the packages `go list -deps` reports for the same
// settings. A non-empty mainPackage must be that main package's import path.
func linked(dir string, env []string, tags, mainPackage string) ([]*module, error) {
	args := []string{"list", "-deps", "-json=ImportPath,Dir,Module"}
	if tags != "" {
		args = append(args, "-tags", tags)
	}
	out, err := goTool(dir, env, append(args, ".")...)
	if err != nil {
		return nil, err
	}
	byPath := map[string]*module{}
	var modules []*module
	built := mainPackage == ""
	for decoder := json.NewDecoder(bytes.NewReader(out)); decoder.More(); {
		var pkg struct {
			ImportPath string
			Dir        string
			Module     *struct {
				Path, Version string
				Main          bool
				Replace       *struct{ Path, Version string }
			}
		}
		if err := decoder.Decode(&pkg); err != nil {
			return nil, fmt.Errorf("go list in %s: %v", dir, err)
		}
		switch {
		case pkg.Module == nil:
			// The standard library, covered by Go's own license.
		case pkg.Module.Main:
			// Oak's own code.
			built = built || pkg.ImportPath == mainPackage
		case pkg.Module.Replace != nil:
			return nil, fmt.Errorf("%s is replaced by %s in %s: the notices of a replaced module must come from the replacement, which this command does not locate",
				pkg.Module.Path, pkg.Module.Replace.Path, dir)
		default:
			m := byPath[pkg.Module.Path]
			if m == nil {
				m = &module{path: pkg.Module.Path, version: pkg.Module.Version}
				byPath[m.path] = m
				modules = append(modules, m)
			}
			m.packages = append(m.packages, pkg.Dir)
		}
	}
	if !built {
		return nil, fmt.Errorf("the main package in %s is not %s", dir, mainPackage)
	}
	sort.Slice(modules, func(i, j int) bool { return modules[i].path < modules[j].path })
	return modules, download(dir, modules)
}

// download fills in each module's root in the module cache and its go.sum
// hash, fetching the module (verified against go.sum) if it is absent.
func download(dir string, modules []*module) error {
	if len(modules) == 0 {
		return nil
	}
	args := []string{"mod", "download", "-json"}
	byPath := map[string]*module{}
	for _, m := range modules {
		args = append(args, m.path+"@"+m.version)
		byPath[m.path] = m
	}
	out, err := goTool(dir, nil, args...)
	if err != nil {
		return err
	}
	for decoder := json.NewDecoder(bytes.NewReader(out)); decoder.More(); {
		var got struct{ Path, Version, Dir, Sum, Error string }
		if err := decoder.Decode(&got); err != nil {
			return fmt.Errorf("go mod download in %s: %v", dir, err)
		}
		m := byPath[got.Path]
		if m == nil || got.Version != m.version || got.Error != "" || got.Dir == "" {
			return fmt.Errorf("go mod download in %s: unexpected answer for %s@%s: %s", dir, got.Path, got.Version, got.Error)
		}
		m.dir, m.sum = got.Dir, got.Sum
	}
	for _, m := range modules {
		if m.dir == "" {
			return fmt.Errorf("go mod download in %s: no answer for %s@%s", dir, m.path, m.version)
		}
	}
	return nil
}

// compilerComponents returns the Go version that built the compiler binary
// oak and the third-party modules linked into it. The modules are computed
// as for any other build (see linked) and must be exactly the ones the binary
// records, so that the notices describe the binary that ships.
func compilerComponents(root, oak string) (goVersion string, components []component, err error) {
	info, err := buildinfo.ReadFile(oak)
	if err != nil {
		return "", nil, fmt.Errorf("reading the build information of %s: %v", oak, err)
	}
	settings := map[string]string{}
	for _, setting := range info.Settings {
		settings[setting.Key] = setting.Value
	}
	var env []string
	for _, key := range []string{"GOOS", "GOARCH", "CGO_ENABLED"} {
		if value, ok := settings[key]; ok {
			env = append(env, key+"="+value)
		}
	}
	modules, err := linked(root, env, settings["-tags"], info.Path)
	if err != nil {
		return "", nil, err
	}

	recorded := map[string]string{}
	for _, dep := range info.Deps {
		if dep.Replace != nil {
			return "", nil, fmt.Errorf("%s records %s as replaced by %s: the notices of a replaced module must come from the replacement, which this command does not locate",
				oak, dep.Path, dep.Replace.Path)
		}
		recorded[dep.Path+"@"+dep.Version] = dep.Sum
	}
	for _, m := range modules {
		key := m.path + "@" + m.version
		sum, ok := recorded[key]
		if !ok {
			return "", nil, fmt.Errorf("%s builds with %s, which %s does not record: the binary was not built from this tree", root, key, oak)
		}
		if sum != m.sum {
			return "", nil, fmt.Errorf("%s records %s with checksum %s, but the module cache holds %s", oak, key, sum, m.sum)
		}
		delete(recorded, key)
	}
	for key := range recorded {
		return "", nil, fmt.Errorf("%s records %s, which %s does not build with: the binary was not built from this tree", oak, key, root)
	}
	components, err = moduleComponents(modules)
	return info.GoVersion, components, err
}

// moduleComponents turns linked modules into components with the license
// and notice files that cover their packages.
func moduleComponents(modules []*module) ([]component, error) {
	var components []component
	for _, m := range modules {
		files, err := noticeFiles(m.dir, m.packages)
		if err != nil {
			return nil, fmt.Errorf("%s@%s: %v", m.path, m.version, err)
		}
		components = append(components, component{
			name:    m.path,
			version: m.version,
			dir:     m.path + "@" + m.version,
			files:   files,
		})
	}
	return components, nil
}

// goToolchain returns Go's runtime and standard library as a component, from
// the toolchain the go command selects in dir, which is the one that builds
// the main package there: the LICENSE in its GOROOT covers the runtime it
// links in. The golang.org/x packages vendored into the standard library
// carry the same LICENSE and PATENTS.
func goToolchain(dir string) (component, error) {
	out, err := goTool(dir, nil, "env", "GOROOT", "GOVERSION")
	if err != nil {
		return component{}, err
	}
	lines := strings.Split(strings.TrimSpace(string(out)), "\n")
	if len(lines) != 2 {
		return component{}, fmt.Errorf("go env GOROOT GOVERSION (in %s) printed %q", dir, out)
	}
	goroot, version := strings.TrimSpace(lines[0]), strings.TrimSpace(lines[1])
	files, err := noticeFiles(goroot, []string{goroot})
	if err != nil {
		return component{}, fmt.Errorf("Go %s: %v", version, err)
	}
	return component{name: "Go runtime and standard library", version: version, dir: "go@" + version, files: files}, nil
}

// unicodeHeader matches the Unicode version in the first line of
// stdlib/unicode.oak, which stdlib/generate_unicode.py writes.
var unicodeHeader = regexp.MustCompile(`Unicode ([0-9]+\.[0-9]+\.[0-9]+)`)

// unicodeData returns the Unicode data files behind the standard library's
// tables as a component. The tables are embedded in the compiler, and the
// license comes from stdlib/UNICODE-LICENSE.txt.
func unicodeData(root string) (component, error) {
	tables := filepath.Join(root, "stdlib", "unicode.oak")
	source, err := os.Open(tables)
	if err != nil {
		return component{}, err
	}
	defer source.Close()
	header, err := bufio.NewReader(source).ReadString('\n')
	if err != nil {
		return component{}, fmt.Errorf("%s: %v", tables, err)
	}
	version := unicodeHeader.FindStringSubmatch(header)
	if version == nil {
		return component{}, fmt.Errorf("%s: the first line names no Unicode version: %q", tables, header)
	}
	license := filepath.Join(root, "stdlib", "UNICODE-LICENSE.txt")
	if err := regular(license); err != nil {
		return component{}, err
	}
	return component{
		name:    "Unicode data files",
		version: version[1],
		dir:     "unicode@" + version[1],
		files:   []file{{name: "UNICODE-LICENSE.txt", from: license}},
	}, nil
}

// zigLibraries returns what Zig links into solver.wasm as a component, from
// the installation of the Zig that tools/solver-wasi/build.sh uses.
func zigLibraries() (component, error) {
	zig := os.Getenv("ZIG")
	if zig == "" {
		zig = "zig"
	}
	out, err := exec.Command(zig, "env").Output()
	if err != nil {
		return component{}, fmt.Errorf("solver.wasm is in the archive, and its notices come from the Zig that linked it, but `%s env` failed: %v", zig, err)
	}
	lib, version, err := zigEnv(out)
	if err != nil {
		return component{}, fmt.Errorf("%s env: %v", zig, err)
	}
	return zigComponent(lib, version)
}

// zigField matches the lib_dir and version fields of `zig env`, which prints
// ZON (.lib_dir = "...") since Zig 0.15 and printed JSON ("lib_dir": "...")
// before.
var zigField = regexp.MustCompile(`(?m)^\s*[."](lib_dir|version)"?\s*[=:]\s*("(?:[^"\\]|\\.)*")`)

// zigEnv returns the lib directory and the version in the output of
// `zig env`.
func zigEnv(out []byte) (lib, version string, err error) {
	fields := map[string]string{}
	for _, match := range zigField.FindAllSubmatch(out, -1) {
		value, err := strconv.Unquote(string(match[2]))
		if err != nil {
			return "", "", fmt.Errorf("unreadable %s %s: %v", match[1], match[2], err)
		}
		fields[string(match[1])] = value
	}
	if fields["lib_dir"] == "" || fields["version"] == "" {
		return "", "", errors.New("no lib_dir or no version in its output")
	}
	return fields["lib_dir"], fields["version"], nil
}

// zigComponent returns the code Zig links into a wasm32-wasi program as a
// component: its own compiler runtime and C library routines, under Zig's
// LICENSE, and the WASI C library it bundles (wasi-libc with its musl and
// cloudlibc parts), whose license files are under lib/libc/wasi.
//
// wasi-libc's LICENSE says the notice of its emmalloc allocator is in
// emmalloc.c, and Zig ships no other file with it. Where a Zig bundles that
// allocator (0.15 does), the source file is copied whole for its notice.
func zigComponent(lib, version string) (component, error) {
	// A release tarball keeps LICENSE beside lib. An installation under a
	// prefix, as Homebrew lays it out, has lib/zig and keeps it at the top.
	license := filepath.Join(lib, "..", "LICENSE")
	if regular(license) != nil && filepath.Base(lib) == "zig" {
		license = filepath.Join(lib, "..", "..", "LICENSE")
	}
	if err := regular(license); err != nil {
		return component{}, fmt.Errorf("Zig %s: its LICENSE is not beside its lib directory %s: %v", version, lib, err)
	}
	files := []file{{name: "LICENSE", from: license}}

	wasi := filepath.Join(lib, "libc", "wasi")
	if err := regular(filepath.Join(wasi, "LICENSE")); err != nil {
		return component{}, fmt.Errorf("Zig %s: the WASI C library it bundles ships no license file: %v", version, err)
	}
	err := filepath.WalkDir(wasi, func(name string, entry fs.DirEntry, err error) error {
		if err != nil || entry.IsDir() {
			return err
		}
		rel, err := filepath.Rel(lib, name)
		if err != nil {
			return err
		}
		rel = filepath.ToSlash(rel)
		if noticeKind(entry.Name()) != notNotice || rel == "libc/wasi/emmalloc/emmalloc.c" {
			files = append(files, file{name: path.Join("lib", rel), from: name})
		}
		return nil
	})
	if err != nil {
		return component{}, err
	}
	sortFiles(files)
	return component{name: "Zig compiler runtime and WASI C library", version: version, dir: "zig@" + version, files: files}, nil
}

func sortFiles(files []file) {
	sort.Slice(files, func(i, j int) bool { return files[i].name < files[j].name })
}

// regular reports an error unless name is a regular file.
func regular(name string) error {
	info, err := os.Stat(name)
	if err != nil {
		return err
	}
	if !info.Mode().IsRegular() {
		return fmt.Errorf("%s is not a regular file", name)
	}
	return nil
}

// The kinds of file this command copies from a project.
const (
	notNotice   = iota
	licenseText // the terms; a project without one cannot have its notice reproduced
	noticeText  // what the terms ask to be passed on, or grant in addition
)

// noticeStems are the names projects give those files, alone or with a
// suffix (LICENSE.md, LICENSE-MIT, NOTICE.txt). NOTICE holds the attributions
// that section 4(d) of the Apache License 2.0 asks a redistribution to carry,
// PATENTS is the patent grant Go ships beside its LICENSE, and AUTHORS and
// COPYRIGHT name the holders a notice refers to.
var noticeStems = []struct {
	stem string
	kind int
}{
	{"LICENSE", licenseText}, {"LICENCE", licenseText}, {"COPYING", licenseText}, {"UNLICENSE", licenseText},
	{"NOTICE", noticeText}, {"PATENTS", noticeText}, {"AUTHORS", noticeText}, {"COPYRIGHT", noticeText},
}

// noticeKind classifies a file by its name, in any case.
func noticeKind(name string) int {
	upper := strings.ToUpper(name)
	if strings.HasSuffix(upper, ".GO") {
		return notNotice // source code, whatever it is called
	}
	for _, s := range noticeStems {
		if rest, ok := strings.CutPrefix(upper, s.stem); ok && (rest == "" || strings.ContainsRune(".-_", rune(rest[0]))) {
			return s.kind
		}
	}
	return notNotice
}

// noticeFiles returns the license and notice files that cover the packages
// in dirs: those in each package's directory and in every directory above it
// up to root, the project's top, where its license normally is. It fails
// when none of them is a license text.
func noticeFiles(root string, dirs []string) ([]file, error) {
	root = filepath.Clean(root)
	var files []file
	licensed := false
	visited := map[string]bool{}
	for _, dir := range dirs {
		dir = filepath.Clean(dir)
		rel, err := filepath.Rel(root, dir)
		if err != nil || rel == ".." || strings.HasPrefix(rel, ".."+string(filepath.Separator)) {
			return nil, fmt.Errorf("package directory %s is outside %s", dir, root)
		}
		// Once a directory has been visited, so has everything above it.
		for ; !visited[dir]; dir = filepath.Dir(dir) {
			visited[dir] = true
			entries, err := os.ReadDir(dir)
			if err != nil {
				return nil, err
			}
			for _, entry := range entries {
				kind := noticeKind(entry.Name())
				from := filepath.Join(dir, entry.Name())
				if kind == notNotice || regular(from) != nil {
					continue
				}
				rel, err := filepath.Rel(root, from)
				if err != nil {
					return nil, err
				}
				files = append(files, file{name: filepath.ToSlash(rel), from: from})
				licensed = licensed || kind == licenseText
			}
			if dir == root {
				break
			}
		}
	}
	if !licensed {
		return nil, fmt.Errorf("%s ships no license file (LICENSE, LICENCE, COPYING or UNLICENSE) for the packages in use; its notice cannot be reproduced", root)
	}
	sortFiles(files)
	return files, nil
}

// preamble opens the notices. It describes the third-party material only.
const preamble = `THIRD-PARTY NOTICES

The files in this archive contain software and data from the projects
listed below. The first part says which file contains which project. The
second part reproduces, for each project, the license and notice files
that ship with it. The same files are copied unchanged into the licenses
directory, under the project's name and version.

Each text applies only to the project it is printed under.
`

const rule = "================================================================================\n"

// render returns the text of THIRD-PARTY-NOTICES.txt for components whose
// file contents are in texts, keyed by the file's path in the archive.
func render(components []component, texts map[string][]byte) []byte {
	var out bytes.Buffer
	out.WriteString(preamble)

	artifacts := map[string][]component{}
	var names []string
	for _, c := range components {
		for _, artifact := range c.in {
			if artifacts[artifact] == nil {
				names = append(names, artifact)
			}
			artifacts[artifact] = append(artifacts[artifact], c)
		}
	}
	sort.Strings(names)
	for _, artifact := range names {
		fmt.Fprintf(&out, "\n%s\n\n", artifact)
		for _, c := range artifacts[artifact] {
			fmt.Fprintf(&out, "    %s %s\n", c.name, c.version)
		}
	}

	for _, c := range components {
		// The line between the rules is the project's name and version alone,
		// so that a script can look a project up (grep -Fx).
		fmt.Fprintf(&out, "\n%s%s %s\n%s", rule, c.name, c.version, rule)
		for _, f := range c.files {
			name := archivePath(c, f)
			fmt.Fprintf(&out, "\n%s:\n\n", name)
			text := texts[name]
			out.Write(text)
			if !bytes.HasSuffix(text, []byte("\n")) {
				out.WriteByte('\n')
			}
		}
	}
	return out.Bytes()
}

// archivePath is the slash-separated path of a component's file in the
// archive.
func archivePath(c component, f file) string {
	return path.Join(licensesDir, c.dir, f.name)
}

// write replaces the notices in dir with those of components: each file
// copied byte for byte under licenses/, and THIRD-PARTY-NOTICES.txt.
func write(dir string, components []component) error {
	if err := os.RemoveAll(filepath.Join(dir, licensesDir)); err != nil {
		return err
	}
	texts := map[string][]byte{}
	// A case-insensitive file system, the default on macOS and Windows, must
	// be able to unpack the archive.
	folded := map[string]string{}
	for _, c := range components {
		if len(c.files) == 0 {
			return fmt.Errorf("%s %s has no license file to reproduce", c.name, c.version)
		}
		for _, f := range c.files {
			name := archivePath(c, f)
			if other, clash := folded[strings.ToLower(name)]; clash {
				return fmt.Errorf("%s and %s differ only in case", other, name)
			}
			folded[strings.ToLower(name)] = name
			text, err := os.ReadFile(f.from)
			if err != nil {
				return err
			}
			texts[name] = text
			target := filepath.Join(dir, filepath.FromSlash(name))
			if err := os.MkdirAll(filepath.Dir(target), 0o755); err != nil {
				return err
			}
			if err := os.WriteFile(target, text, 0o644); err != nil {
				return err
			}
		}
	}
	return os.WriteFile(filepath.Join(dir, noticesName), render(components, texts), 0o644)
}
