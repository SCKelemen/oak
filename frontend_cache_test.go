package main

import (
	"bytes"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/buildcache"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/internal/stats"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/target"
)

func requireCC(t *testing.T) {
	t.Helper()
	if _, err := exec.LookPath("cc"); err != nil {
		t.Skip("no C compiler")
	}
}

func runCountedOak(t *testing.T, args ...string) (code int, out string, hits, compiles int64) {
	t.Helper()
	h0 := frontendCacheHits.Load()
	c0 := frontendCompiles.Load()
	code, out = oak(t, args...)
	return code, out, frontendCacheHits.Load() - h0, frontendCompiles.Load() - c0
}

func TestFrontendCacheWarmHitsSkipFrontend(t *testing.T) {
	requireCC(t)
	t.Setenv("OAKCACHE", t.TempDir())

	cases := []struct {
		name     string
		files    map[string]string
		entry    string // relative path to build/run ("" for root dir)
		wantExit int
		wantOut  string
	}{
		{
			name:     "standalone file",
			files:    map[string]string{"main.oak": "main: (): i32 = 42\n"},
			entry:    "main.oak",
			wantExit: 42,
		},
		{
			name: "import host",
			files: map[string]string{
				"hello.oak": `import("host")

main: (): i32 {
  host.host_write_all(host.host_stdout(), str_bytes("hello-cache\n"))
  7
}
`,
			},
			entry:    "hello.oak",
			wantExit: 7,
			wantOut:  "hello-cache\n",
		},
		{
			name: "import std",
			files: map[string]string{
				"stdprog.oak": `import(std)

main: (): i32 {
  13
}
`,
			},
			entry:    "stdprog.oak",
			wantExit: 13,
		},
		{
			name: "multi-package module",
			files: map[string]string{
				"oak.mod":         "module example.com/demo\n",
				"math/add.oak":    "package math\n\npub add: (a: i32, b: i32): i32 = a + b\n",
				"cmd/app/app.oak": "package main\n\nimport(\"example.com/demo/math\")\n\nmain: (): i32 = math.add(20, 22)\n",
			},
			entry:    "cmd/app",
			wantExit: 42,
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			root := writeTree(t, tc.files)
			targetPath := filepath.Join(root, filepath.FromSlash(tc.entry))
			outDir := t.TempDir()
			bin1 := filepath.Join(outDir, "bin1")
			bin2 := filepath.Join(outDir, "bin2")

			// Cold build invokes front end once.
			code, out, hits, compiles := runCountedOak(t, "build", "-o", bin1, targetPath)
			if code != 0 || strings.Contains(out, "(cached)") || hits != 0 || compiles != 1 {
				t.Fatalf("cold build: code=%d hits=%d compiles=%d\n%s", code, hits, compiles, out)
			}

			// Warm build skips front end completely and reports (cached).
			code, out, hits, compiles = runCountedOak(t, "build", "-o", bin2, targetPath)
			if code != 0 || !strings.Contains(out, "(cached)") || hits != 1 || compiles != 0 {
				t.Fatalf("warm build must hit front-end cache: code=%d hits=%d compiles=%d\n%s", code, hits, compiles, out)
			}

			// Both executables produce identical exit code and stdout.
			for _, bin := range []string{bin1, bin2} {
				cmd := exec.Command(bin)
				gotOut, err := cmd.CombinedOutput()
				if exitCode(t, err) != tc.wantExit {
					t.Fatalf("%s exited %v, want %d", bin, err, tc.wantExit)
				}
				if string(gotOut) != tc.wantOut {
					t.Fatalf("%s stdout = %q, want %q", bin, gotOut, tc.wantOut)
				}
			}

			// `oak run` reuses the exact same front-end cache entry and skips front end!
			code, out, hits, compiles = runCountedOak(t, "run", targetPath)
			if code != tc.wantExit || hits != 1 || compiles != 0 {
				t.Fatalf("warm oak run must hit front-end cache: code=%d (want %d) hits=%d compiles=%d\n%s", code, tc.wantExit, hits, compiles, out)
			}
			if out != tc.wantOut {
				t.Fatalf("warm oak run stdout = %q, want %q", out, tc.wantOut)
			}
		})
	}
}

// TestFrontendCacheOneFileEditSkipsFlatLibraryRecheck records what PERF-5
// removed. The front-end cache is keyed by the whole input set
// (buildcache/frontend.go), so editing one file of a package misses even
// though the flat standard library is unchanged: the second build still
// parses the library's file and tokens. It no longer type-checks the
// library's declarations again: post-specialization canonicalization leaves
// the unchanged flat library alone, so it forces no validation pass. A
// control build without import(std) separates the library's contribution
// from the two root files.
func TestFrontendCacheOneFileEditSkipsFlatLibraryRecheck(t *testing.T) {
	requireCC(t)
	t.Setenv("OAKCACHE", t.TempDir())

	const (
		manifest = "module example.com/perf5\n"
		mainOak  = `package main

import(std)

main: (): i32 {
  helper()
}
`
		controlMainOak = `package main

main: (): i32 {
  helper()
}
`
	)
	helperOak := func(value string) string {
		return "package main\n\nhelper: (): i32 = " + value + "\n"
	}

	type measuredBuild struct {
		code     int
		out      string
		hits     int64
		compiles int64
		counts   stats.Counts
	}
	measure := func(dir, bin string) measuredBuild {
		t.Helper()
		before := stats.Snapshot()
		hits0 := frontendCacheHits.Load()
		compiles0 := frontendCompiles.Load()
		code, out := oak(t, "build", "-o", bin, dir)
		return measuredBuild{
			code:     code,
			out:      out,
			hits:     frontendCacheHits.Load() - hits0,
			compiles: frontendCompiles.Load() - compiles0,
			counts:   stats.Snapshot().Since(before),
		}
	}
	count := func(counts stats.Counts, name string) uint64 {
		t.Helper()
		value, _ := counts.Value(name)
		return value
	}

	root := writeTree(t, map[string]string{
		"oak.mod":    manifest,
		"main.oak":   mainOak,
		"helper.oak": helperOak("7"),
	})
	bin := filepath.Join(t.TempDir(), "app")

	cold := measure(root, bin)
	if cold.code != 0 || cold.hits != 0 || cold.compiles != 1 {
		t.Fatalf("cold build: code=%d hits=%d compiles=%d\n%s", cold.code, cold.hits, cold.compiles, cold.out)
	}

	// One file of the root package changes; the standard library does not.
	if err := os.WriteFile(filepath.Join(root, "helper.oak"), []byte(helperOak("8")), 0o644); err != nil {
		t.Fatal(err)
	}
	second := measure(root, bin)
	if second.code != 0 || second.hits != 0 || second.compiles != 1 || strings.Contains(second.out, "(cached)") {
		t.Fatalf("edited build must miss the whole-build cache: code=%d hits=%d compiles=%d\n%s",
			second.code, second.hits, second.compiles, second.out)
	}
	if err := exec.Command(bin).Run(); exitCode(t, err) != 8 {
		t.Fatalf("edited program exited %v, want 8", err)
	}

	// The same two root files with no library import. The difference is what
	// the flat library costs this build.
	control := writeTree(t, map[string]string{
		"oak.mod":    manifest,
		"main.oak":   controlMainOak,
		"helper.oak": helperOak("8"),
	})
	controlBuild := measure(control, filepath.Join(t.TempDir(), "control"))
	if controlBuild.code != 0 || controlBuild.hits != 0 || controlBuild.compiles != 1 {
		t.Fatalf("control build: code=%d hits=%d compiles=%d\n%s",
			controlBuild.code, controlBuild.hits, controlBuild.compiles, controlBuild.out)
	}

	secondFiles := count(second.counts, "files")
	secondTokens := count(second.counts, "tokens")
	secondChecks := count(second.counts, "type-checks")
	controlFiles := count(controlBuild.counts, "files")
	controlTokens := count(controlBuild.counts, "tokens")
	controlChecks := count(controlBuild.counts, "type-checks")
	if secondFiles < controlFiles || secondTokens < controlTokens || secondChecks < controlChecks {
		t.Fatalf("control exceeded the library build: second=(files=%d tokens=%d type-checks=%d) control=(files=%d tokens=%d type-checks=%d)",
			secondFiles, secondTokens, secondChecks, controlFiles, controlTokens, controlChecks)
	}
	libraryFiles := secondFiles - controlFiles
	libraryTokens := secondTokens - controlTokens
	libraryChecks := secondChecks - controlChecks

	t.Logf("one-file edit re-read the unchanged flat library: files=%d tokens=%d extra whole-program type-check passes=%d; totals files=%d tokens=%d type-checks=%d",
		libraryFiles, libraryTokens, libraryChecks, secondFiles, secondTokens, secondChecks)
	if libraryFiles == 0 || libraryTokens == 0 {
		t.Fatalf("the edited build no longer measures the flat library it re-read (files=%d tokens=%d)", libraryFiles, libraryTokens)
	}
	if libraryChecks != 0 {
		t.Fatalf("PERF-5 regression: the edited build re-typechecked the unchanged flat library %d extra time(s) (files=%d tokens=%d)", libraryChecks, libraryFiles, libraryTokens)
	}
}

// Make an edit at a deterministic point between parsing and cache storage.
// The resulting binary and manifest must both describe the original package.
func TestFrontendCacheEditDuringBuild(t *testing.T) {
	requireCC(t)
	const dep = "package calc\n\npub value: (): i32 = 42\n"
	for _, edit := range []struct{ name, path, text string }{
		{"imported source", "calc/value.oak", strings.Replace(dep, "42", "43", 1)},
		{"module manifest", "oak.mod", "module example.com/app\n\n"},
		{"new package source", "calc/extra.oak", "package calc\n"},
		{"new assembly unit", "extra.arm64.oakasm", ""},
	} {
		t.Run(edit.name, func(t *testing.T) {
			t.Setenv("OAKCACHE", t.TempDir())
			files := map[string]string{
				"oak.mod":        "module example.com/app\n",
				"main.oak":       "package main\nimport(\"example.com/app/calc\")\nmain: (): i32 = calc.value()\n",
				"calc/value.oak": dep,
			}
			dir := writeTree(t, files)
			path := filepath.Join(dir, edit.path)
			spec := frontendBuildSpec{input: dir, target: target.Host(), asmMode: "c", optLevel: cOptLevel}
			_, state, _ := lookupFrontendBuild(spec)
			comp := compiler.New().WithPackageDir(dir).WithEntryReachable().WithSyntaxRewrite(func(*compiler.SyntaxTree) error {
				return os.WriteFile(path, []byte(edit.text), 0o644)
			})
			out, err := emitFor(comp, spec.asmMode, spec.target, "")
			if err != nil {
				t.Fatal(err)
			}
			manifest, ok := prepareFrontendManifest(state, out.Inputs, "app")
			if !ok {
				t.Fatal("missing manifest for emitted package")
			}
			bin := filepath.Join(t.TempDir(), "app")
			var log bytes.Buffer
			_, manifest.ExeKey, err = compileCWithKey(&log, &log, &log, spec.target, state.drv, out.C, out.Object, out.Inputs.Links, bin)
			if err != nil {
				t.Fatalf("compile: %v\n%s", err, log.String())
			}
			wantProgram(t, bin, "emitted program")
			if err := buildcache.StoreFrontend(*manifest); err != nil {
				t.Fatal(err)
			}
			if _, _, hit := lookupFrontendBuild(spec); hit {
				t.Fatal("cache reused the old executable for the edited package")
			}
			if original, existed := files[edit.path]; existed {
				err = os.WriteFile(path, []byte(original), 0o644)
			} else {
				err = os.Remove(path)
			}
			if err != nil {
				t.Fatal(err)
			}
			if _, _, hit := lookupFrontendBuild(spec); !hit {
				t.Fatal("restoring the exact compiled inputs did not recover the cache hit")
			}
		})
	}
}

func TestFrontendCacheFileAndDirectoryInvalidation(t *testing.T) {
	requireCC(t)
	t.Setenv("OAKCACHE", t.TempDir())

	dep := writeTree(t, map[string]string{
		"oak.mod":      "module example.com/dep\nversion 1.0.0\n",
		"calc/val.oak": "package calc\n\npub val: (): i32 = 10\n",
	})
	app := writeTree(t, map[string]string{
		"oak.mod":  "module example.com/app\nrequire example.com/dep 1.0.0\nreplace example.com/dep => " + dep + "\n",
		"main.oak": "package main\n\nimport(\"example.com/dep/calc\")\n\nmain: (): i32 = calc.val() + base()\n",
		"base.oak": "package main\n\nbase: (): i32 = 1\n",
	})
	outBin := filepath.Join(t.TempDir(), "app")

	buildAndRun := func(wantHit bool, wantExit int) {
		t.Helper()
		code, out, hits, compiles := runCountedOak(t, "build", "-o", outBin, app)
		if code != 0 {
			t.Fatalf("build failed (%d):\n%s", code, out)
		}
		if wantHit {
			if hits != 1 || compiles != 0 || !strings.Contains(out, "(cached)") {
				t.Fatalf("expected front-end hit: hits=%d compiles=%d\n%s", hits, compiles, out)
			}
		} else {
			if hits != 0 || compiles != 1 || strings.Contains(out, "(cached)") {
				t.Fatalf("expected front-end miss: hits=%d compiles=%d\n%s", hits, compiles, out)
			}
		}
		if err := exec.Command(outBin).Run(); exitCode(t, err) != wantExit {
			t.Fatalf("program exit = %v, want %d", err, wantExit)
		}
	}

	// 1. Cold build -> warm hit.
	buildAndRun(false, 11)
	buildAndRun(true, 11)

	// 2. Edit root .oak file with identical size and mtime -> must invalidate!
	basePath := filepath.Join(app, "base.oak")
	beforeInfo, err := os.Stat(basePath)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(basePath, []byte("package main\n\nbase: (): i32 = 2\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.Chtimes(basePath, beforeInfo.ModTime(), beforeInfo.ModTime()); err != nil {
		t.Fatal(err)
	}
	buildAndRun(false, 12)
	buildAndRun(true, 12)

	// 3. Edit imported package's .oak file -> must invalidate!
	if err := os.WriteFile(filepath.Join(dep, "calc", "val.oak"), []byte("package calc\n\npub val: (): i32 = 20\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	buildAndRun(false, 22)
	buildAndRun(true, 22)

	// 4. Add a new .oak file to root package directory -> must invalidate!
	extraRoot := filepath.Join(app, "extra.oak")
	if err := os.WriteFile(extraRoot, []byte("package main\n\nextra: (): i32 = 5\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	// Note: emitted C may differ because extra() is added, so front end must run.
	code, out, hits, compiles := runCountedOak(t, "build", "-o", outBin, app)
	if code != 0 || hits != 0 || compiles != 1 {
		t.Fatalf("adding root .oak file must invalidate front-end cache: code=%d hits=%d compiles=%d\n%s", code, hits, compiles, out)
	}
	buildAndRun(true, 22)

	// 5. Add a new .oak file to imported package directory -> must invalidate!
	extraDep := filepath.Join(dep, "calc", "extra_dep.oak")
	if err := os.WriteFile(extraDep, []byte("package calc\n\nunused: (): i32 = 9\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	code, out, hits, compiles = runCountedOak(t, "build", "-o", outBin, app)
	if code != 0 || hits != 0 || compiles != 1 {
		t.Fatalf("adding imported .oak file must invalidate front-end cache: code=%d hits=%d compiles=%d\n%s", code, hits, compiles, out)
	}
	buildAndRun(true, 22)

	// 6. Delete a .oak file from package directory -> must invalidate!
	if err := os.Remove(extraRoot); err != nil {
		t.Fatal(err)
	}
	code, out, hits, compiles = runCountedOak(t, "build", "-o", outBin, app)
	if code != 0 || hits != 0 || compiles != 1 {
		t.Fatalf("deleting root .oak file must invalidate front-end cache: code=%d hits=%d compiles=%d\n%s", code, hits, compiles, out)
	}
	buildAndRun(true, 22)

	// 7. Edit oak.mod (e.g. switch replace to a second dependency) -> must invalidate!
	dep2 := writeTree(t, map[string]string{
		"oak.mod":      "module example.com/dep\nversion 1.0.0\n",
		"calc/val.oak": "package calc\n\npub val: (): i32 = 30\n",
	})
	if err := os.WriteFile(filepath.Join(app, "oak.mod"), []byte("module example.com/app\nrequire example.com/dep 1.0.0\nreplace example.com/dep => "+dep2+"\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	buildAndRun(false, 32)
	buildAndRun(true, 32)

	// 8. Adding a vendored copy overrides replace -> must invalidate!
	vendorCalc := filepath.Join(app, modules.VendorDir, "example.com", "dep", "calc")
	if err := os.MkdirAll(vendorCalc, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(app, modules.VendorDir, "example.com", "dep", "oak.mod"), []byte("module example.com/dep\nversion 1.0.0\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(vendorCalc, "val.oak"), []byte("package calc\n\npub val: (): i32 = 40\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	buildAndRun(false, 42)
	buildAndRun(true, 42)
}

func TestFrontendCacheFlagsAndEnvInvalidation(t *testing.T) {
	requireCC(t)
	t.Setenv("OAKCACHE", t.TempDir())
	t.Cleanup(func() { cOptLevel = defaultOptLevel() })

	src := writeTree(t, map[string]string{
		"main.oak": `alt: (): i32 = 9

main: (): i32 {
  arr: [4]u8 = [1, 2, 3, 4]
  i32(arr[2])
}
`,
	})
	file := filepath.Join(src, "main.oak")
	outBin := filepath.Join(t.TempDir(), "prog")

	// Baseline build + warm hit.
	code, out, hits, compiles := runCountedOak(t, "build", "-o", outBin, file)
	if code != 0 || hits != 0 || compiles != 1 {
		t.Fatalf("baseline cold: code=%d hits=%d compiles=%d\n%s", code, hits, compiles, out)
	}
	code, out, hits, compiles = runCountedOak(t, "build", "-o", outBin, file)
	if code != 0 || hits != 1 || compiles != 0 {
		t.Fatalf("baseline warm: code=%d hits=%d compiles=%d\n%s", code, hits, compiles, out)
	}

	// Changing --opt invalidates.
	code, out, hits, compiles = runCountedOak(t, "build", "--opt", "0", "-o", outBin, file)
	if code != 0 || hits != 0 || compiles != 1 {
		t.Fatalf("--opt 0 must miss: code=%d hits=%d compiles=%d\n%s", code, hits, compiles, out)
	}
	code, out, hits, compiles = runCountedOak(t, "build", "--opt", "0", "-o", outBin, file)
	if code != 0 || hits != 1 || compiles != 0 {
		t.Fatalf("--opt 0 warm must hit: code=%d hits=%d compiles=%d\n%s", code, hits, compiles, out)
	}

	// Changing OAKOPT invalidates.
	t.Setenv("OAKOPT", "2")
	code, out, hits, compiles = runCountedOak(t, "build", "-o", outBin, file)
	if code != 0 || hits != 0 || compiles != 1 {
		t.Fatalf("OAKOPT=2 must miss: code=%d hits=%d compiles=%d\n%s", code, hits, compiles, out)
	}
	t.Setenv("OAKOPT", "")

	// Changing --profile invalidates.
	code, out, hits, compiles = runCountedOak(t, "build", "--profile", "strict", "-o", outBin, file)
	if code != 0 || hits != 0 || compiles != 1 {
		t.Fatalf("--profile strict must miss: code=%d hits=%d compiles=%d\n%s", code, hits, compiles, out)
	}

	// Changing --sanitize=elision invalidates.
	code, out, hits, compiles = runCountedOak(t, "build", "--sanitize=elision", "-o", outBin, file)
	if code != 0 || hits != 0 || compiles != 1 {
		t.Fatalf("--sanitize=elision must miss: code=%d hits=%d compiles=%d\n%s", code, hits, compiles, out)
	}

	// Changing --entry invalidates and produces a binary with the new entry.
	code, out, hits, compiles = runCountedOak(t, "build", "--entry", "alt", "-o", outBin, file)
	if code != 0 || hits != 0 || compiles != 1 {
		t.Fatalf("--entry alt must miss: code=%d hits=%d compiles=%d\n%s", code, hits, compiles, out)
	}
	if err := exec.Command(outBin).Run(); exitCode(t, err) != 9 {
		t.Fatalf("--entry alt exit = %v, want 9", err)
	}

	// Changing --target (e.g. freestanding or alternate valid target if supported) invalidates.
	// Using a fake OAK_CC lets us verify --target without needing a cross compiler installed.
	fakeCC := fakeCompiler(t, "printf '#!/bin/sh\\nexit 0\\n' > \"$out\"\nchmod +x \"$out\"\n")
	t.Setenv("OAK_CC", fakeCC)
	otherTarget := "linux/amd64"
	if runtime.GOOS == "linux" && runtime.GOARCH == "amd64" {
		otherTarget = "linux/arm64"
	}
	code, out, hits, compiles = runCountedOak(t, "build", "-o", outBin, file)
	if code != 0 || hits != 0 || compiles != 1 {
		t.Fatalf("changing OAK_CC must miss: code=%d hits=%d compiles=%d\n%s", code, hits, compiles, out)
	}
	code, out, hits, compiles = runCountedOak(t, "build", "--target", otherTarget, "-o", outBin, file)
	if code != 0 || hits != 0 || compiles != 1 {
		t.Fatalf("changing --target must miss: code=%d hits=%d compiles=%d\n%s", code, hits, compiles, out)
	}

	// Changing OAK_CFLAGS invalidates.
	t.Setenv("OAK_CFLAGS", "-DOAK_TEST_FLAG=1")
	code, out, hits, compiles = runCountedOak(t, "build", "-o", outBin, file)
	if code != 0 || hits != 0 || compiles != 1 {
		t.Fatalf("changing OAK_CFLAGS must miss: code=%d hits=%d compiles=%d\n%s", code, hits, compiles, out)
	}
	code, out, hits, compiles = runCountedOak(t, "build", "-o", outBin, file)
	if code != 0 || hits != 1 || compiles != 0 {
		t.Fatalf("same OAK_CFLAGS must hit: code=%d hits=%d compiles=%d\n%s", code, hits, compiles, out)
	}

	// Changing OAK_MEASURED_* invalidates.
	t.Setenv("OAK_MEASURED_TILE", "64")
	code, out, hits, compiles = runCountedOak(t, "build", "-o", outBin, file)
	if code != 0 || hits != 0 || compiles != 1 {
		t.Fatalf("setting OAK_MEASURED_* must miss: code=%d hits=%d compiles=%d\n%s", code, hits, compiles, out)
	}
	t.Setenv("OAK_MEASURED_TILE", "128")
	code, out, hits, compiles = runCountedOak(t, "build", "-o", outBin, file)
	if code != 0 || hits != 0 || compiles != 1 {
		t.Fatalf("changing OAK_MEASURED_* must miss: code=%d hits=%d compiles=%d\n%s", code, hits, compiles, out)
	}

	// OAKCACHE=off bypasses the cache completely.
	t.Setenv("OAKCACHE", "off")
	code, out, hits, compiles = runCountedOak(t, "build", "-o", outBin, file)
	if code != 0 || hits != 0 || compiles != 1 || strings.Contains(out, "(cached)") {
		t.Fatalf("OAKCACHE=off must bypass cache: code=%d hits=%d compiles=%d\n%s", code, hits, compiles, out)
	}
}

func TestFrontendCacheDevNullNeverPoisons(t *testing.T) {
	requireCC(t)
	if info, err := os.Stat("/dev/null"); err != nil || info.Mode()&os.ModeCharDevice == 0 {
		t.Skip("no /dev/null device")
	}
	t.Setenv("OAKCACHE", t.TempDir())
	root := writeTree(t, map[string]string{"main.oak": "main: (): i32 = 42\n"})
	file := filepath.Join(root, "main.oak")

	// Cold build to /dev/null compiles & stores valid staged executable + manifest.
	code, out, hits, compiles := runCountedOak(t, "build", "-o", "/dev/null", file)
	if code != 0 || hits != 0 || compiles != 1 || strings.Contains(out, "(cached)") {
		t.Fatalf("cold /dev/null build: code=%d hits=%d compiles=%d\n%s", code, hits, compiles, out)
	}
	// Real output build hits front-end cache and delivers a working executable!
	bin := filepath.Join(t.TempDir(), "real")
	code, out, hits, compiles = runCountedOak(t, "build", "-o", bin, file)
	if code != 0 || hits != 1 || compiles != 0 || !strings.Contains(out, "(cached)") {
		t.Fatalf("warm real build after /dev/null: code=%d hits=%d compiles=%d\n%s", code, hits, compiles, out)
	}
	wantProgram(t, bin, "after cold /dev/null build")
	// Warm build to /dev/null hits front-end cache without poisoning.
	code, out, hits, compiles = runCountedOak(t, "build", "-o", "/dev/null", file)
	if code != 0 || hits != 1 || compiles != 0 || !strings.Contains(out, "(cached)") {
		t.Fatalf("warm /dev/null build: code=%d hits=%d compiles=%d\n%s", code, hits, compiles, out)
	}
	bin2 := filepath.Join(t.TempDir(), "real2")
	code, out, hits, compiles = runCountedOak(t, "build", "-o", bin2, file)
	if code != 0 || hits != 1 || compiles != 0 || !strings.Contains(out, "(cached)") {
		t.Fatalf("warm real2 build after warm /dev/null: code=%d hits=%d compiles=%d\n%s", code, hits, compiles, out)
	}
	wantProgram(t, bin2, "after warm /dev/null build")
}

func TestFrontendCacheReplaysWarningsAndAssumptions(t *testing.T) {
	requireCC(t)
	t.Setenv("OAKCACHE", t.TempDir())

	root := writeTree(t, map[string]string{
		"recorded.oak": tailCyclePrograms["recorded.oak"],
		"unsafe_prog.oak": `buf: [16]u8

main: (): i32 {
  unsafe {
    a: [*]u8 = span(&buf)
    b: [*]u8 = span(&buf)
  }
  42
}
`,
	})
	recorded := filepath.Join(root, "recorded.oak")
	unsafeProg := filepath.Join(root, "unsafe_prog.oak")
	outDir := t.TempDir()

	// 1. OAK-D0102 warning is printed on cold build, replayed verbatim on warm build,
	//    and replayed verbatim on warm `oak run`!
	code, coldLog, hits, compiles := runCountedOak(t, "build", "-o", filepath.Join(outDir, "rec1"), recorded)
	if code != 0 || hits != 0 || compiles != 1 || strings.Count(coldLog, tailCycleRecord) != 1 {
		t.Fatalf("cold recorded build: code=%d hits=%d compiles=%d\n%s", code, hits, compiles, coldLog)
	}
	wantRecord := recordedTailCycle(coldLog)

	code, warmLog, hits, compiles := runCountedOak(t, "build", "-o", filepath.Join(outDir, "rec2"), recorded)
	if code != 0 || hits != 1 || compiles != 0 || !strings.Contains(warmLog, "(cached)") {
		t.Fatalf("warm recorded build must hit: code=%d hits=%d compiles=%d\n%s", code, hits, compiles, warmLog)
	}
	if strings.Count(warmLog, tailCycleRecord) != 1 || recordedTailCycle(warmLog) != wantRecord {
		t.Fatalf("warm build dropped or altered OAK-D0102 warning:\ngot:\n%s\nwant:\n%s", recordedTailCycle(warmLog), wantRecord)
	}

	code, runLog, hits, compiles := runCountedOak(t, "run", recorded)
	if code != 42 || hits != 1 || compiles != 0 {
		t.Fatalf("warm recorded run must hit: code=%d hits=%d compiles=%d\n%s", code, hits, compiles, runLog)
	}
	if strings.Count(runLog, tailCycleRecord) != 1 || recordedTailCycle(runLog) != wantRecord {
		t.Fatalf("warm run dropped or altered OAK-D0102 warning:\ngot:\n%s\nwant:\n%s", recordedTailCycle(runLog), wantRecord)
	}

	// 2. An unsafe assumption accepted under default profile is NEVER served to --profile strict!
	code, out, hits, compiles := runCountedOak(t, "build", "-o", filepath.Join(outDir, "u1"), unsafeProg)
	if code != 0 || hits != 0 || compiles != 1 {
		t.Fatalf("default unsafe build: code=%d hits=%d compiles=%d\n%s", code, hits, compiles, out)
	}
	code, out, hits, compiles = runCountedOak(t, "build", "--profile", "strict", "-o", filepath.Join(outDir, "u2"), unsafeProg)
	if code != 1 || hits != 0 || compiles != 1 {
		t.Fatalf("strict profile must miss and reject unsafe assumption: code=%d hits=%d compiles=%d\n%s", code, hits, compiles, out)
	}
}

func TestFrontendCacheDefaultOutputAndAncestorManifest(t *testing.T) {
	requireCC(t)
	t.Setenv("OAKCACHE", t.TempDir())

	// Single file with import("host") and no oak.mod initially.
	parent := t.TempDir()
	sub := filepath.Join(parent, "sub")
	if err := os.MkdirAll(sub, 0o755); err != nil {
		t.Fatal(err)
	}
	src := filepath.Join(sub, "hello.oak")
	if err := os.WriteFile(src, []byte("import(\"host\")\n\nmain: (): i32 {\n  _ := host.host_stdout()\n  42\n}\n"), 0o644); err != nil {
		t.Fatal(err)
	}

	// Test default output filename (no -o) from a temp working directory.
	wd, err := os.Getwd()
	if err != nil {
		t.Fatal(err)
	}
	work := t.TempDir()
	if err := os.Chdir(work); err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { _ = os.Chdir(wd) })

	code, out, hits, compiles := runCountedOak(t, "build", src)
	if code != 0 || hits != 0 || compiles != 1 || !strings.Contains(out, "-> hello") {
		t.Fatalf("cold default-output build: code=%d hits=%d compiles=%d\n%s", code, hits, compiles, out)
	}
	wantProgram(t, filepath.Join(work, "hello"), "cold default-output")

	if err := os.Remove(filepath.Join(work, "hello")); err != nil {
		t.Fatal(err)
	}
	code, out, hits, compiles = runCountedOak(t, "build", src)
	if code != 0 || hits != 1 || compiles != 0 || !strings.Contains(out, "-> hello (cached)") {
		t.Fatalf("warm default-output build: code=%d hits=%d compiles=%d\n%s", code, hits, compiles, out)
	}
	wantProgram(t, filepath.Join(work, "hello"), "warm default-output")

	// Creating an ancestor oak.mod with profile strict must invalidate!
	if err := os.WriteFile(filepath.Join(parent, "oak.mod"), []byte("module example.com/parent\nprofile strict\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	code, out, hits, compiles = runCountedOak(t, "build", src)
	if code != 0 || hits != 0 || compiles != 1 {
		t.Fatalf("creating ancestor oak.mod must invalidate: code=%d hits=%d compiles=%d\n%s", code, hits, compiles, out)
	}
}

func TestFrontendCacheOakModCacheTamperingInvalidates(t *testing.T) {
	requireCC(t)
	t.Setenv("OAKCACHE", t.TempDir())
	modCache := t.TempDir()
	t.Setenv("OAKMODCACHE", modCache)

	cachedDep := filepath.Join(modCache, "example.com", "cachedlib@v1.0.0")
	if err := os.MkdirAll(filepath.Join(cachedDep, "num"), 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(cachedDep, "oak.mod"), []byte("module example.com/cachedlib\nversion 1.0.0\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(cachedDep, "num", "num.oak"), []byte("package num\n\npub answer: (): i32 = 42\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := modules.WriteRecord(cachedDep, "sha256:0000000000000000000000000000000000000000000000000000000000000000"); err != nil {
		t.Fatal(err)
	}

	app := writeTree(t, map[string]string{
		"oak.mod":  "module example.com/consumer\nrequire example.com/cachedlib 1.0.0\n",
		"main.oak": "package main\n\nimport(\"example.com/cachedlib/num\")\n\nmain: (): i32 = num.answer()\n",
	})
	outBin := filepath.Join(t.TempDir(), "consumer")

	// Cold build -> warm hit.
	code, out, hits, compiles := runCountedOak(t, "build", "-o", outBin, app)
	if code != 0 || hits != 0 || compiles != 1 {
		t.Fatalf("cold cached-mod build: code=%d hits=%d compiles=%d\n%s", code, hits, compiles, out)
	}
	wantProgram(t, outBin, "cold cached-mod build")

	code, out, hits, compiles = runCountedOak(t, "build", "-o", outBin, app)
	if code != 0 || hits != 1 || compiles != 0 || !strings.Contains(out, "(cached)") {
		t.Fatalf("warm cached-mod build: code=%d hits=%d compiles=%d\n%s", code, hits, compiles, out)
	}

	// Tampering with an unimported file inside $OAKMODCACHE must invalidate and fail verification!
	if err := os.WriteFile(filepath.Join(cachedDep, "tampered.txt"), []byte("bad\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	code, out, hits, compiles = runCountedOak(t, "build", "-o", outBin, app)
	if code == 0 || hits != 0 || compiles != 1 {
		t.Fatalf("tampered $OAKMODCACHE entry must invalidate and fail: code=%d hits=%d compiles=%d\n%s", code, hits, compiles, out)
	}
}

func TestFrontendCacheAsmUnitInvalidationAndVerdicts(t *testing.T) {
	requireCC(t)
	if runtime.GOARCH != "arm64" {
		t.Skip("arm64 .oakasm test")
	}
	t.Setenv("OAKCACHE", t.TempDir())

	pkg := writeTree(t, map[string]string{
		"main.oak": `package main

max32: (a, b: u32) -> u32 = a < b ? b | a

main: (): i32 {
  i32_bits_u32(max32(u32(7), u32(42)))
}
`,
		"kernels.arm64.oakasm": `max32: (a, b: u32) -> u32 = {
  bind w0 = a
  bind w1 = b
  cmp w0, w1
  csel w0, w1, w0, lo
  ret
}
`,
	})
	outBin := filepath.Join(t.TempDir(), "asmapp")

	// Cold build verifies asm unit and prints its verdict.
	code, coldOut, hits, compiles := runCountedOak(t, "build", "-o", outBin, pkg)
	if code != 0 || hits != 0 || compiles != 1 || !strings.Contains(coldOut, "asm:") {
		t.Fatalf("cold asm build: code=%d hits=%d compiles=%d\n%s", code, hits, compiles, coldOut)
	}
	wantProgram(t, outBin, "cold asm build")

	// Warm build hits front-end cache and still replays the asm verdict.
	code, warmOut, hits, compiles := runCountedOak(t, "build", "-o", outBin, pkg)
	if code != 0 || hits != 1 || compiles != 0 || !strings.Contains(warmOut, "(cached)") || !strings.Contains(warmOut, "asm:") {
		t.Fatalf("warm asm build: code=%d hits=%d compiles=%d\n%s", code, hits, compiles, warmOut)
	}

	// Editing the .oakasm file invalidates immediately (and breaking it is caught!).
	if err := os.WriteFile(filepath.Join(pkg, "kernels.arm64.oakasm"), []byte(`max32: (a, b: u32) -> u32 = {
  bind w0 = a
  bind w1 = b
  mov w0, #0
  ret
}
`), 0o644); err != nil {
		t.Fatal(err)
	}
	code, badOut, hits, compiles := runCountedOak(t, "build", "-o", outBin, pkg)
	if code == 0 || hits != 0 || compiles != 1 {
		t.Fatalf("edited mismatched .oakasm must miss and fail: code=%d hits=%d compiles=%d\n%s", code, hits, compiles, badOut)
	}
}
