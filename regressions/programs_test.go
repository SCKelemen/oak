//go:build unix

package regressions

import (
	"context"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/SCKelemen/oak/target"
	"github.com/SCKelemen/oak/toolchain"
)

// ProgramsDir holds the nine programs the reviewers wrote against the
// language from outside (programs/README.md), relative to this package's
// directory.
const ProgramsDir = "programs"

// The time limits of the steps of a program. They stop a command that
// hangs; none is close to what a step takes (programs/README.md).
const (
	programBuildLimit    = 5 * time.Minute
	programVerifiedLimit = 10 * time.Minute
	programNativeLimit   = 15 * time.Minute
	programTestLimit     = 10 * time.Minute
	programRunLimit      = time.Minute
)

// TestPrograms builds, tests and runs the nine programs of ProgramsDir with
// the compiler under test, as section 9 of each of the two reports says
// they are built (docs/notes/v1-review-2026-11/dogfood-hosted-apps.md,
// dogfood-systems.md): `oak build`, `oak test` where the program has tests
// and the number of tests that pass, and the program itself where the
// report states its exit status. Every program is copied to a directory of
// its own first, since a build and a run write beside the sources, and
// every command has a time limit and private caches.
//
// A step that needs what the host lacks is skipped with the reason: a
// board to run a freestanding program on, a C compiler for a freestanding
// target, an AArch64 host for the native backend. Only the host's own C
// compiler is required where OAK_REQUIRE_REGRESSION_LANES=1 requires the
// corpus's lanes; that is the tool the corpus fails without.
func TestPrograms(t *testing.T) {
	h := newHarness(t)
	h.isolateModules(t)
	s := &suite{h: h, cc: need{reason: h.noCC, required: true}}
	started := time.Now()
	// Cleanup runs after the parallel programs have finished.
	t.Cleanup(func() { s.summarize(t, time.Since(started)) })

	// The native backend lowers bodies on an AArch64 host; elsewhere the
	// two builds of 05-verified would be C builds under another name. The
	// comparison is in this function, where tools/hosttests looks for one.
	native := need{}
	if runtime.GOARCH != "arm64" {
		native.reason = fmt.Sprintf("the native backend lowers bodies on an AArch64 host, and this one is %s/%s", runtime.GOOS, runtime.GOARCH)
	}
	cortexM3 := s.crossCompiler(target.Target{OS: target.OSFreestanding, Arch: target.ArchArm}, "cortex_m3")
	bareArm64 := s.crossCompiler(target.Target{OS: target.OSFreestanding, Arch: target.ArchArm64}, "")

	// The four hosted applications.
	s.program(t, "dogfood-hosted-apps/wc", func(p *program) {
		if p.oak("build", s.cc, programBuildLimit, "build", "-o", p.bin("wc"), ".") {
			p.run("run", 0, "", p.bin("wc"), "a.txt")
		}
		p.tests("test", 3, ".")
	})
	s.program(t, "dogfood-hosted-apps/jsonq", func(p *program) {
		if p.oak("build", s.cc, programBuildLimit, "build", "-o", p.bin("jsonq"), ".") {
			p.run("run", 0, "doc.json", p.bin("jsonq"), "nested.ok")
		}
		p.tests("test", 7, ".")
	})
	s.program(t, "dogfood-hosted-apps/todo", func(p *program) {
		// The reports state no exit status for todo: it writes todo.db.
		p.oak("build", s.cc, programBuildLimit, "build", "-o", p.bin("todo"), ".")
		p.tests("test", 5, ".")
	})
	s.program(t, "dogfood-hosted-apps/calc", func(p *program) {
		if p.oak("build", s.cc, programBuildLimit, "build", "-o", p.bin("calc"), "./app") {
			p.run("run", 0, "", p.bin("calc"))
		}
		p.tests("test", 5, "./mathlib")
	})

	// The five systems programs.
	s.program(t, "dogfood-systems/01-wire", func(p *program) {
		if p.oak("build", s.cc, programBuildLimit, "build", "-o", p.bin("wire"), ".") {
			p.run("run", 0, "", p.bin("wire"))
		}
		p.tests("test", 8, "./dns")
	})
	s.program(t, "dogfood-systems/02-structures", func(p *program) {
		// Three library packages and no main: `oak vet` is their build.
		p.oak("vet", need{}, programBuildLimit, "vet", "./ring", "./pool", "./ilist")
		p.tests("test", 12, "./ring", "./pool", "./ilist")
	})
	s.program(t, "dogfood-systems/03-cinterop", func(p *program) {
		// oak.mod links native/cdns.o, which the C compiler makes from the
		// reviewer's native/cdns.c. No package of the module loads
		// without it.
		if !p.cc("native/cdns.o", "-std=c11", "-O1", "-c", "-o", "native/cdns.o", "native/cdns.c") {
			return
		}
		// Oak calls C.
		if p.oak("oak-calls-c/build", s.cc, programBuildLimit, "build", "-o", p.bin("oak_calls_c"), ".") {
			p.run("oak-calls-c/run", 0, "", p.bin("oak_calls_c"))
		}
		// C calls Oak: the emitted C and its header, compiled with the
		// reviewer's native/cmain.c.
		p.mkdir("out")
		if p.oak("c-calls-oak/emit-c", need{}, programBuildLimit, "build", "--emit-c", "-o", "out/dnsapi.c", "--header", "out/dnsapi.h", "./dnsapi") &&
			p.cc("c-calls-oak/cc", "-std=c11", "-O1", "-Iout", "-o", p.bin("c_calls_oak"), "out/dnsapi.c", "native/cmain.c") {
			p.run("c-calls-oak/run", 0, "", p.bin("c_calls_oak"))
		}
	})
	s.program(t, "dogfood-systems/04-freestanding", func(p *program) {
		if p.oak("host/build", s.cc, programBuildLimit, "build", "-o", p.bin("fw-host"), ".") {
			p.run("host/run", 0, "", p.bin("fw-host"))
		}
		// Three parts are built and not run: no emulator is part of the
		// suite. The reviewer's startup code and linker scripts are in
		// board/.
		if p.oak("cortex-m3/build", cortexM3, programBuildLimit, "build", "--target", "freestanding/arm", "--cpu", "cortex_m3", "-o", p.bin("fw-m3.o"), ".") {
			p.board("cortex-m3/run", "QEMU mps2-an385, with board/startup.c and board/mps2.ld")
		}
		if p.oak("image-core/build", need{}, programBuildLimit, "build", "--target", "freestanding/arm64", "--link", "oak-image", "-o", p.bin("image-core.img"), "./image-core") {
			p.board("image-core/run", "QEMU virt; the image exits with 42 through semihosting")
		}
		if p.oak("mmio-uart/build", bareArm64, programBuildLimit, "build", "--target", "freestanding/arm64", "-o", p.bin("mmio-uart.o"), "./mmio-uart") {
			p.board("mmio-uart/run", "QEMU virt, with board/start-arm64.S and board/virt-arm64.ld")
		}
	})
	s.program(t, "dogfood-systems/05-verified", func(p *program) {
		// The two builds the review got through the native backend: the
		// closed core of the codec under --verified (the image-core
		// package of 04-freestanding) and the structures program under
		// --native. Each exits with 42.
		core := p.with("dogfood-systems/04-freestanding")
		if core.oak("core/build", native, programVerifiedLimit, "build", "--verified", "-o", p.bin("core-verified"), "./image-core") {
			p.run("core/run", 42, "", p.bin("core-verified"))
		}
		structs := p.module("structs")
		if structs.oak("structs/build", native.and(s.cc), programNativeLimit, "build", "--native", "-o", p.bin("structs-native"), "./app") {
			p.run("structs/run", 42, "", p.bin("structs-native"))
		}
	})
}

// isolateModules gives the commands the two directories a single file does
// not use and a module may: where `oak install` writes and where fetched
// modules are kept. With them nothing a suite does reaches the caller's.
func (h *harness) isolateModules(t *testing.T) {
	t.Helper()
	for name, dir := range map[string]string{"OAKBIN": "oakbin", "OAKMODCACHE": "modcache"} {
		path := filepath.Join(h.root, dir)
		if err := os.MkdirAll(path, 0o755); err != nil {
			t.Fatal(err)
		}
		h.env = append(h.env, name+"="+path)
	}
}

// need is something a step cannot run without. reason says what is
// missing here, and is empty when nothing is.
type need struct {
	reason string
	// required: with OAK_REQUIRE_REGRESSION_LANES=1 its absence is a
	// failure, not a skip.
	required bool
}

// and is the first of two needs that is not met.
func (n need) and(other need) need {
	if n.reason != "" {
		return n
	}
	return other
}

// suite is one run of TestPrograms.
type suite struct {
	h  *harness
	cc need // the host's C compiler

	mu                      sync.Mutex
	passed, failed, skipped int
}

// crossCompiler is the need for a C compiler that targets tgt, as the
// `oak` command resolves one from the environment the suite gives it
// (toolchain.Resolve).
func (s *suite) crossCompiler(tgt target.Target, cpu string) need {
	getenv := func(name string) string {
		for i := len(s.h.env) - 1; i >= 0; i-- {
			if value, ok := strings.CutPrefix(s.h.env[i], name+"="); ok {
				return value
			}
		}
		return ""
	}
	if _, err := toolchain.Resolve(tgt, toolchain.Options{CPU: cpu}, nil, getenv); err != nil {
		return need{reason: err.Error()}
	}
	return need{}
}

// program is one of the nine, or a module of one: a private copy of its
// directory and the directory its executables go to.
type program struct {
	s    *suite
	t    *testing.T
	name string
	dir  string
	out  string
}

// program copies the named directory of ProgramsDir and runs its steps as
// subtests of a subtest of that name.
func (s *suite) program(t *testing.T, name string, steps func(*program)) {
	t.Run(name, func(t *testing.T) {
		t.Parallel()
		p := &program{s: s, t: t, name: name, out: filepath.Join(s.h.root, "programs.out", filepath.FromSlash(name))}
		if err := os.MkdirAll(p.out, 0o755); err != nil {
			t.Fatal(err)
		}
		p.dir = p.copy(name, name)
		steps(p)
	})
}

// with is a copy of another of the nine for this program's steps:
// 05-verified builds a package of 04-freestanding.
func (p *program) with(name string) *program {
	other := *p
	other.dir = p.copy(name, p.name+".with/"+name)
	return &other
}

// module is a module in a directory of the program.
func (p *program) module(dir string) *program {
	inner := *p
	inner.dir = filepath.Join(p.dir, filepath.FromSlash(dir))
	return &inner
}

// copy copies a directory of ProgramsDir to a new directory under the
// harness's root and returns it.
func (p *program) copy(name, as string) string {
	p.t.Helper()
	dir := filepath.Join(p.s.h.root, "programs", filepath.FromSlash(as))
	// OAK_REGRESSIONS_KEEP names a directory that outlives the run.
	if err := os.RemoveAll(dir); err != nil {
		p.t.Fatal(err)
	}
	if err := os.CopyFS(dir, os.DirFS(filepath.Join(ProgramsDir, filepath.FromSlash(name)))); err != nil {
		p.t.Fatal(err)
	}
	return dir
}

// mkdir makes a directory of the program for a step to write to.
func (p *program) mkdir(dir string) {
	p.t.Helper()
	if err := os.MkdirAll(filepath.Join(p.dir, filepath.FromSlash(dir)), 0o755); err != nil {
		p.t.Fatal(err)
	}
}

// bin is the path of an executable or an object the program's steps write.
func (p *program) bin(name string) string { return filepath.Join(p.out, name) }

// step runs one step as a subtest and reports whether it ran and passed.
func (p *program) step(name string, needs need, body func(t *testing.T) error) bool {
	done := false
	p.t.Run(name, func(t *testing.T) {
		switch {
		case needs.reason != "" && needs.required && p.s.h.mode.RequireLanes:
			p.s.count(&p.s.failed)
			t.Fatalf("%s=1, and this step cannot run: %s", envRequireLanes, needs.reason)
		case needs.reason != "":
			p.s.count(&p.s.skipped)
			t.Skipf("not run: %s", needs.reason)
		}
		if err := body(t); err != nil {
			p.s.count(&p.s.failed)
			t.Fatal(err)
		}
		p.s.count(&p.s.passed)
		done = true
	})
	return done
}

func (s *suite) count(n *int) {
	s.mu.Lock()
	*n++
	s.mu.Unlock()
}

// command runs one command of a step in the program's directory, with a
// time limit, and returns an error that shows what it printed unless it
// exited with the status wanted.
func (p *program) command(t *testing.T, limit time.Duration, want int, input string, name string, args ...string) (ran, error) {
	ctx, cancel := context.WithTimeout(t.Context(), limit)
	defer cancel()
	var prepare func(*exec.Cmd)
	if input != "" {
		file, err := os.Open(filepath.Join(p.dir, input))
		if err != nil {
			return ran{}, err
		}
		defer file.Close()
		prepare = func(cmd *exec.Cmd) { cmd.Stdin = file }
	}
	run := p.s.h.prepared(ctx, p.dir, prepare, name, args...)
	shown := strings.Join(append([]string{filepath.Base(name)}, args...), " ")
	switch {
	case run.timedOut:
		return run, fmt.Errorf("`%s` did not finish in %s\n%s", shown, limit, indent(lastLines(run.output(), 40)))
	case run.err != nil || run.signal != 0 || run.exit != want:
		return run, fmt.Errorf("`%s`: %s, want exit status %d\n%s", shown, describe(run), want, indent(lastLines(run.output(), 40)))
	}
	return run, nil
}

// oak runs the compiler under test: a build, or `oak vet`.
func (p *program) oak(name string, needs need, limit time.Duration, args ...string) bool {
	return p.step(name, needs, func(t *testing.T) error {
		_, err := p.command(t, limit, 0, "", p.s.h.oak, args...)
		return err
	})
}

// cc runs the host's C compiler on a C file of the program.
func (p *program) cc(name string, args ...string) bool {
	return p.step(name, p.s.cc, func(t *testing.T) error {
		_, err := p.command(t, programBuildLimit, 0, "", "cc", args...)
		return err
	})
}

var testPassed = regexp.MustCompile(`(?m)^PASS `)

// tests runs `oak test` on packages of the program and holds the number of
// tests that pass: a test that is no longer found is a failure too.
func (p *program) tests(name string, want int, packages ...string) bool {
	return p.step(name, p.s.cc, func(t *testing.T) error {
		run, err := p.command(t, programTestLimit, 0, "", p.s.h.oak, append([]string{"test"}, packages...)...)
		if err != nil {
			return err
		}
		if got := len(testPassed.FindAllString(run.output(), -1)); got != want {
			return fmt.Errorf("`oak test %s` passed %d tests, want %d\n%s", strings.Join(packages, " "), got, want, indent(lastLines(run.output(), 40)))
		}
		return nil
	})
}

// run runs a built program in the program's directory, with a file of the
// program on its standard input when one is named, and holds its exit
// status.
func (p *program) run(name string, want int, input, binary string, args ...string) bool {
	return p.step(name, need{}, func(t *testing.T) error {
		_, err := p.command(t, programRunLimit, want, input, binary, args...)
		return err
	})
}

// board reports a built program that the suite cannot run.
func (p *program) board(name, what string) {
	p.step(name, need{reason: "it needs a board: " + what}, func(*testing.T) error { return nil })
}

// summarize logs the totals.
func (s *suite) summarize(t *testing.T, wall time.Duration) {
	s.mu.Lock()
	defer s.mu.Unlock()
	t.Logf("%d steps: %d pass, %d fail, %d skipped; %s wall, %s CPU in the commands run",
		s.passed+s.failed+s.skipped, s.passed, s.failed, s.skipped,
		wall.Round(100*time.Millisecond), time.Duration(s.h.cpu.Load()).Round(100*time.Millisecond))
}
