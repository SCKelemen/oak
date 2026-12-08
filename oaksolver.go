package main

import (
	"bufio"
	"bytes"
	"context"
	"crypto/sha256"
	_ "embed"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"math"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"
	"sync"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/buildcache"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/internal/childproc"
	"github.com/SCKelemen/oak/prove"
	oaktarget "github.com/SCKelemen/oak/target"
	"github.com/SCKelemen/oak/toolchain"
)

// The bit-level solver written in Oak (docs/spec/125-verification.md
// section 7): the twin of asm/blast.go the prover runs beside it under
// `oak prove --solver oak`.
//
//go:embed prove/solver/bdd.oak
var oakSolverSource string

// The theorem lowering written in Oak (asm/syntax.go serializes for it).
//
//go:embed prove/solver/lower.oak
var oakLoweringSource string

// oakSyntaxSource is the syntax serializer written in Oak
// (prove/solver/syntax.oak): the raw parse tree (asm/rawsyntax.go) to the
// syntax table the lowering reads.
//
//go:embed prove/solver/syntax.oak
var oakSyntaxSource string

// oakTreeSource is the lexer and parser written in Oak
// (prove/solver/tree.oak): a law file's bytes to the raw parse tree the
// serializer reads.
//
//go:embed prove/solver/tree.oak
var oakTreeSource string

// oakProtocolSource is the protocol lowering written in Oak
// (prove/solver/protocol.oak): a protocol declaration to the state and
// step types and the projected functions, as compiler/protocols.go builds.
//
//go:embed prove/solver/protocol.oak
var oakProtocolSource string

// oakShellSource is the prover's shell written in Oak
// (prove/solver/shell.oak): `oak prove` on a law file, file to rows.
//
//go:embed prove/solver/shell.oak
var oakShellSource string

// oakLeanSource is the Lean projection written in Oak
// (prove/solver/lean.oak): the theorems and what they reach, rendered to
// the text codegen/lean writes.
//
//go:embed prove/solver/lean.oak
var oakLeanSource string

// oakExploreSource is the protocol invariant and liveness exploration
// written in Oak (prove/solver/explore.oak).
//
//go:embed prove/solver/explore.oak
var oakExploreSource string

// oakWitnessSource is the compiled-program witness written in Oak
// (prove/solver/witness.oak).
//
//go:embed prove/solver/witness.oak
var oakWitnessSource string

// oakDriverHelpersSource holds the driver's shared helpers
// (prove/solver/driver.oak): externs, reports, stream reading, and the
// buffer-owning entry points around the Oak lowering.
//
//go:embed prove/solver/driver.oak
var oakDriverHelpersSource string

// The LRAT certificate checker (prove/solver/lrat.oak): the twin of
// internal/lrat/lrat.go for the certificate rung, reached through
// OAK_SOLVER_MODE=lrat with the encoded formula and certificate on stdin.
//
//go:embed prove/solver/lrat.oak
var oakLRATSource string

// Verified scalar guards; foreign targets retain the Oak definitions.
//
//go:embed prove/solver/lrat.arm64.oakasm
var oakLRATArm64Source string

//go:embed prove/solver/lrat.rv64.oakasm
var oakLRATRV64Source string

// The SAT solver written in Oak (prove/solver/sat.oak): conflict-driven
// clause learning emitting LRAT, reached through OAK_SOLVER_MODE=sat with
// the encoded formula on stdin; the default solver of the certificate rung.
//
//go:embed prove/solver/sat.oak
var oakSATSource string

//go:embed prove/solver/sat_entry.oak
var oakSATEntrySource string

//go:embed prove/solver/lrat_entry.oak
var oakLRATEntrySource string

// Independent admission of a SAT model against the original formula.
//
//go:embed prove/solver/model.oak
var oakModelSource string

// The clause engine written in Oak (prove/solver/cnf.oak): the diagram
// engine's term walk emitting Tseitin clauses, reached through
// OAK_SOLVER_MODE=cnf with the problem table on stdin.
//
//go:embed prove/solver/cnf.oak
var oakCNFSource string

// The certificate rung inside the prover written in Oak
// (prove/solver/certify.oak): clauses, solver, and checker in one process
// for `--solver self`.
//
//go:embed prove/solver/certify.oak
var oakCertifySource string

// The word-level rung (prove/solver/word.oak): the forms of
// asm/wordlevel.go, ahead of the diagrams in the --solver self shell.
//
//go:embed prove/solver/word.oak
var oakWordSource string

// oakSolverDriverSource is the driver around the solver: it reads its
// order slot from OAK_SOLVER_VARIANT and the problems from its standard
// input (a header of count, largest term count, budget, and word total,
// then per theorem the variant count and per variant the word count and
// the words), solves each theorem's problem in its slot,
// and prints `index status nodes count vars...`, the vars those set on a
// failing path when the theorem is refuted. The program is the same for
// every run, so its binary is built once and kept.
//
//go:embed prove/solver/hosted/main.oak
var oakSolverDriverSource string

// oakSolverBinary caches the host solver by the contents of its inputs.
// This is a development cache, not signed release provenance: system headers,
// libraries, and the C compiler's own subordinate tools remain build inputs.
//
// The cache is the solver/ directory of the proof-cache directory
// (docs/spec/115-tooling.md §3.2), one directory per key: under the cache
// root $OAKCACHE unless $OAKPROOFCACHE names another place, created for the
// current user alone. With the proof caches off, or when the cache cannot
// be used — a directory that someone else owns or may write, a directory
// that cannot be created — the solver is built into a directory private to
// this process (oakSolverPrivateDir), which the command removes when it
// ends.
func oakSolverBinary() (string, error) {
	compilerIdentity, err := buildcache.ExecutableDigest()
	if err != nil {
		return "", fmt.Errorf("oak solver compiler identity: %w", err)
	}
	host := oaktarget.Host()
	drv, err := toolchain.Resolve(host, toolchain.Options{}, nil, nil)
	if err != nil {
		return "", err
	}
	ccIdentity, err := oakSolverCCIdentity(drv.Path)
	if err != nil {
		return "", fmt.Errorf("oak solver C compiler identity: %w", err)
	}
	native := os.Getenv("OAK_SOLVER_NATIVE") != ""
	sources := map[string]string{"oak.mod": "module oak.prove.solver\noak 0.1.0\n", "bdd.oak": oakSolverSource, "lower.oak": oakLoweringSource, "syntax.oak": oakSyntaxSource, "tree.oak": oakTreeSource, "protocol.oak": oakProtocolSource, "shell.oak": oakShellSource, "lean.oak": oakLeanSource, "explore.oak": oakExploreSource, "witness.oak": oakWitnessSource, "driver.oak": oakDriverHelpersSource, "lrat.oak": oakLRATSource, "lrat.arm64.oakasm": oakLRATArm64Source, "lrat.rv64.oakasm": oakLRATRV64Source, "sat.oak": oakSATSource, "sat_entry.oak": oakSATEntrySource, "lrat_entry.oak": oakLRATEntrySource, "model.oak": oakModelSource, "cnf.oak": oakCNFSource, "certify.oak": oakCertifySource, "word.oak": oakWordSource, "main.oak": oakSolverDriverSource}
	key, err := oakSolverCacheKey(compilerIdentity, ccIdentity, host, drv, native, sources)
	if err != nil {
		return "", err
	}
	return oakSolverCached(key, func(work, binary string) error {
		for name, text := range sources {
			if err := os.WriteFile(filepath.Join(work, name), []byte(text), 0o600); err != nil {
				return err
			}
		}
		comp := compiler.New().WithPackageDir(work)
		if native {
			comp = comp.WithNativeBodies()
		}
		if err := compileBinary(comp, binary, defaultAsmMode(host), host, ""); err != nil {
			return fmt.Errorf("oak solver: %w", err)
		}
		return nil
	})
}

// oakSolverCached returns the solver for the key from the solver cache,
// building it there on a miss, or from this process's private directory
// when the cache is off or cannot be used. A failed build is the command's
// failure; any other failure of the cache is a miss, said once on standard
// error.
func oakSolverCached(key string, build func(work, binary string) error) (string, error) {
	var buildErr error
	tracked := func(work, binary string) error {
		buildErr = build(work, binary)
		return buildErr
	}
	var cache string
	var err error
	if os.Getenv("OAK_SOLVER_CACHE") == "0" {
		err = buildcache.ErrDisabled
	} else {
		cache, err = buildcache.ProofCacheDir(buildcache.ProofSolver)
	}
	if err == nil {
		var binary string
		if binary, err = oakSolverCachedBinary(filepath.Join(cache, key), key, tracked); err == nil || buildErr != nil {
			return binary, err
		}
	}
	if !errors.Is(err, buildcache.ErrDisabled) {
		buildcache.Notice("solver cache", err.Error(), err, "the solver is built in a private directory for this run")
	}
	private, err := oakSolverPrivateDir()
	if err != nil {
		return "", err
	}
	return oakSolverCachedBinary(filepath.Join(private, key), key, tracked)
}

// oakSolverPrivate is where solvers are built when the solver cache is off
// or unusable: a directory under the system temporary directory that
// os.MkdirTemp makes for this process alone, once, and that
// removeOakSolverPrivateDir removes when the command ends. A process asks
// for the solver many times (once per certificate obligation), so the
// directory is kept for the run and holds one entry per key, laid out as
// the cache's.
//
// The directory outlives every function that uses it, and compiling a
// solver into it takes seconds of the command's own code, so it is
// recorded as scratch when it is made, once: a signal or a time limit
// that ends the process there removes it (internal/childproc). remove is
// the function that the record gave back, which removes the directory and
// forgets it.
var oakSolverPrivate struct {
	sync.Mutex
	dir    string
	remove func()
}

func oakSolverPrivateDir() (string, error) {
	oakSolverPrivate.Lock()
	defer oakSolverPrivate.Unlock()
	if oakSolverPrivate.dir == "" {
		dir, remove, err := childproc.MkdirScratch("", "oak-solver-")
		if err != nil {
			return "", err
		}
		oakSolverPrivate.dir, oakSolverPrivate.remove = dir, remove
	}
	return oakSolverPrivate.dir, nil
}

// removeOakSolverPrivateDir removes the solvers built for this process
// alone, when the command that built them ends.
func removeOakSolverPrivateDir() {
	oakSolverPrivate.Lock()
	defer oakSolverPrivate.Unlock()
	if oakSolverPrivate.dir != "" {
		oakSolverPrivate.remove()
		oakSolverPrivate.dir, oakSolverPrivate.remove = "", nil
	}
}

// oakSolverCCIdentity identifies the C compiler a solver build runs: the
// contents of the driver's executable, and for a driver that only launches
// a compiler installed elsewhere, what that compiler reports about itself.
// On macOS the compilers under /usr/bin are such launchers: one small stub
// under many names, which starts the tool of the active developer
// directory, so its contents are the same before and after a toolchain
// update.
func oakSolverCCIdentity(driver string) (string, error) {
	digest, err := buildcache.FileDigest(driver)
	if err != nil {
		return "", err
	}
	if !oakSolverCCLauncher(driver) {
		return digest, nil
	}
	report, err := oakSolverCCReport(driver)
	if err != nil {
		return "", err
	}
	return digest + "\n" + report, nil
}

// oakSolverCCLauncher reports whether the driver is one of macOS's
// /usr/bin stubs.
func oakSolverCCLauncher(driver string) bool {
	if runtime.GOOS != "darwin" {
		return false
	}
	resolved, err := filepath.EvalSymlinks(driver)
	return err == nil && filepath.Dir(resolved) == "/usr/bin"
}

// oakSolverCCReports keeps each launcher's report for the process: the
// solver's key is computed once per obligation, the compiler is asked
// once. The developer directory and toolchain the stub selects by are part
// of the question.
var oakSolverCCReports sync.Map

// oakSolverCCReport is the selected compiler's `--version` report (its
// version, target, and installation directory), asked through the
// launcher with a fixed argument list.
func oakSolverCCReport(driver string) (string, error) {
	question := strings.Join([]string{driver, os.Getenv("DEVELOPER_DIR"), os.Getenv("TOOLCHAINS"), os.Getenv("SDKROOT")}, "\x00")
	if report, ok := oakSolverCCReports.Load(question); ok {
		return report.(string), nil
	}
	// The driver is a child of the command while it answers, as it is
	// while it compiles: it ends with the command (internal/childproc).
	out, err := childproc.Output(exec.Command(driver, "--version"))
	if err != nil {
		return "", fmt.Errorf("%s --version: %w", driver, err)
	}
	report := string(out)
	oakSolverCCReports.Store(question, report)
	return report, nil
}

func oakSolverCacheKey(compilerIdentity, ccIdentity string, host oaktarget.Target, drv toolchain.Driver, native bool, sources map[string]string) (string, error) {
	// Handwritten asm units go through verification even when the solver's
	// Oak bodies use the C backend. Native-body selection and optimizer
	// settings additionally affect which machine code a native build emits.
	settings := map[string]string{
		"OAK_VERIFY_ONLY":   os.Getenv("OAK_VERIFY_ONLY"),
		"OAK_VERIFY_OFF":    os.Getenv("OAK_VERIFY_OFF"),
		"OAK_VERIFY_BUDGET": os.Getenv("OAK_VERIFY_BUDGET"),
	}
	if native {
		for _, name := range []string{"OAK_NATIVE_ONLY", "OAK_NATIVE_LOOP_RESULT_HOMES", "OAK_NATIVE_UNROLL_SMALL", "OAK_OPT_BEAM", "OAK_OPT_SKIP"} {
			settings[name] = os.Getenv(name)
		}
	}
	// JSON gives unambiguous field boundaries and sorts source-map keys.
	// The solver is compiled by the same driver as a build, so the
	// environment that changes that compiler's output is part of its key
	// (toolchain.EnvironmentIdentity, including OAK_CC_ENV's names).
	inputs, err := json.Marshal(struct {
		Version                          string
		Compiler, CCompiler, Target, Asm string
		Driver                           toolchain.Driver
		Flags                            []string
		Native                           bool
		Settings                         map[string]string
		Environment                      string
		Sources                          map[string]string
	}{"oak-solver-cache-v4", compilerIdentity, ccIdentity, host.String(), defaultAsmMode(host), drv, ccArgs(), native, settings, toolchain.EnvironmentIdentity(drv.Kind, os.Environ()), sources})
	if err != nil {
		return "", err
	}
	sum := sha256.Sum256(inputs)
	return hex.EncodeToString(sum[:]), nil
}

type oakSolverCacheManifest struct {
	Key    string `json:"key"`
	Digest string `json:"sha256"`
}

// Serializes callers in one process; other processes build in unique private
// directories and publish content-named binaries before the manifest. A crash
// or a competing publication can therefore never expose a partial binary.
var oakSolverCacheMu sync.Mutex

// oakSolverCacheEntry returns the executable the entry directory's
// manifest names for the key, when the manifest and the executable are
// the current user's alone and the executable has the recorded digest.
func oakSolverCacheEntry(dir, key string) (string, bool) {
	refused := func(err error) bool {
		var untrusted *buildcache.UntrustedError
		if errors.As(err, &untrusted) {
			buildcache.Notice("cached solver", dir, err, "the solver is rebuilt")
		}
		return err != nil
	}
	data, err := buildcache.ReadPrivateFile(filepath.Join(dir, "manifest.json"))
	if refused(err) {
		return "", false
	}
	var manifest oakSolverCacheManifest
	decoder := json.NewDecoder(bytes.NewReader(data))
	decoder.DisallowUnknownFields()
	if err := decoder.Decode(&manifest); err != nil || manifest.Key != key {
		return "", false
	}
	if err := decoder.Decode(&struct{}{}); err != io.EOF {
		return "", false
	}
	digest, err := hex.DecodeString(manifest.Digest)
	if err != nil || len(digest) != sha256.Size || hex.EncodeToString(digest) != manifest.Digest {
		return "", false
	}
	binary := filepath.Join(dir, "solver-"+manifest.Digest)
	if refused(buildcache.CheckPrivateFile(binary)) {
		return "", false
	}
	if info, err := os.Lstat(binary); err != nil || info.Mode().Perm()&0o111 == 0 {
		return "", false
	}
	if actual, err := buildcache.FileDigest(binary); err != nil || actual != manifest.Digest {
		return "", false
	}
	return binary, true
}

// oakSolverCachedBinary returns the solver executable of the entry
// directory dir, building and publishing it on a miss. The solver is run
// as found, so an entry is taken only from a directory, a manifest, and an
// executable that the current user owns and that neither group nor others
// may write (buildcache.CheckPrivateDir, CheckPrivateFile): a directory
// that fails is an *buildcache.UntrustedError and nothing in it is read,
// executed, or written; a file that fails is a miss, reported once, and
// the rebuilt solver replaces it.
func oakSolverCachedBinary(dir, key string, build func(string, string) error) (string, error) {
	oakSolverCacheMu.Lock()
	defer oakSolverCacheMu.Unlock()
	// The entry's directory is made in a parent that exists, or the
	// request fails: the solver cache's, which was made for this request,
	// or the directory of this run alone. That one is scratch, and once
	// the process has removed it as it ends it is not made again, as
	// os.MkdirAll would make it (internal/childproc).
	if err := os.Mkdir(dir, 0o700); err != nil && !errors.Is(err, fs.ErrExist) {
		return "", err
	}
	if err := buildcache.CheckPrivateDir(dir); err != nil {
		return "", err
	}
	if binary, ok := oakSolverCacheEntry(dir, key); ok {
		return binary, nil
	}
	manifestPath := filepath.Join(dir, "manifest.json")
	work, removeWork, err := childproc.MkdirScratch(dir, "build-")
	if err != nil {
		return "", err
	}
	defer removeWork()
	staging := filepath.Join(work, "solver")
	if err := build(work, staging); err != nil {
		return "", err
	}
	info, err := os.Lstat(staging)
	if err != nil {
		return "", err
	}
	if !info.Mode().IsRegular() || info.Mode().Perm()&0o111 == 0 {
		return "", fmt.Errorf("oak solver: build did not produce an executable file")
	}
	// The C compiler created the file under the user's umask; the entry is
	// the current user's alone, whatever that is.
	if err := os.Chmod(staging, 0o700); err != nil {
		return "", err
	}
	digest, err := buildcache.FileDigest(staging)
	if err != nil {
		return "", err
	}
	binary := filepath.Join(dir, "solver-"+digest)
	if err := os.Rename(staging, binary); err != nil {
		return "", err
	}
	data, err := json.Marshal(oakSolverCacheManifest{Key: key, Digest: digest})
	if err != nil {
		return "", err
	}
	stagedManifest := filepath.Join(work, "manifest.json")
	if err := os.WriteFile(stagedManifest, data, 0o600); err != nil {
		return "", err
	}
	if err := os.Rename(stagedManifest, manifestPath); err != nil {
		return "", err
	}
	return binary, nil
}

// encodeProblems writes the problems file the driver reads.
func encodeProblems(theorems []oakTheorem, sources [][]byte, cases, budget int) []byte {
	packed := func(b []byte) []uint32 {
		out := make([]uint32, (len(b)+3)/4)
		for i, c := range b {
			out[i/4] |= uint32(c) << (8 * uint(i%4))
		}
		return out
	}
	maxTerms, total := 1, 2
	for _, src := range sources {
		total += 1 + (len(src)+3)/4
	}
	for _, th := range theorems {
		total += 2 + (len(th.Name)+3)/4
		for _, p := range th.Problems {
			total += 1 + len(p.Words)
			if p.Terms > maxTerms {
				maxTerms = p.Terms
			}
		}
	}
	words := make([]uint32, 0, 4+total)
	words = append(words, uint32(len(theorems)), uint32(maxTerms), uint32(budget), uint32(total))
	// The cases bound of the exhaustive rung, then the files: the count,
	// then per file its byte count and bytes.
	words = append(words, uint32(cases), uint32(len(sources)))
	for _, src := range sources {
		words = append(words, uint32(len(src)))
		words = append(words, packed(src)...)
	}
	for _, th := range theorems {
		words = append(words, uint32(len(th.Problems)))
		for _, p := range th.Problems {
			words = append(words, uint32(len(p.Words)))
			words = append(words, p.Words...)
		}
		words = append(words, uint32(len(th.Name)))
		words = append(words, packed([]byte(th.Name))...)
	}
	buf := make([]byte, 4*len(words))
	for i, w := range words {
		binary.LittleEndian.PutUint32(buf[4*i:], w)
	}
	return buf
}

// runOakSolver solves every theorem's problems with the Oak solver: the
// problems go to a file, and one process per order slot (chosen by
// OAK_SOLVER_VARIANT) works through them, each theorem taking the first
// verdict within budget among its own slots — the race the Go decider
// runs across goroutines, run across processes, so a theorem that is
// small under one order is decided in that order's time and the others
// are stopped.
// oakTheorem is one pending theorem: its name (the parser written in Oak
// finds it in the streamed source files) and its Go-lowered problems, one
// per variable order.
type oakTheorem struct {
	Name     string
	Problems []asm.Problem
}

// oakOrders is the number of variable orders the Oak lowering races when
// a theorem has a syntax table (interleaved, blocks, control), in slots
// 0 to 2, the Go-lowered variants following.
const oakOrders = 3

// slots is the number of solver processes the theorem's verdict can come
// from: its Go-lowered variants, plus the Oak lowering's orders when it
// applies.
// slots is the number of solver slots a theorem occupies: the Oak
// lowering's three orders when source files are streamed, then the
// Go-lowered variants.
func (th oakTheorem) slots(withSources bool) int {
	if withSources {
		return len(th.Problems) + oakOrders
	}
	return len(th.Problems)
}

func runOakSolver(theorems []oakTheorem, sources [][]byte, cases, budget int) ([]prove.SolverVerdict, error) {
	return runOakSolverContext(context.Background(), theorems, sources, cases, budget)
}

func runOakSolverContext(ctx context.Context, theorems []oakTheorem, sources [][]byte, cases, budget int) ([]prove.SolverVerdict, error) {
	if len(theorems) == 0 {
		return nil, nil
	}
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	solver, err := oakSolverBinary()
	if err != nil {
		return nil, err
	}
	return runOakSolverProcess(ctx, solver, theorems, sources, cases, budget)
}

func runOakSolverProcess(ctx context.Context, solver string, theorems []oakTheorem, sources [][]byte, cases, budget int) ([]prove.SolverVerdict, error) {
	return runOakSolverWorkers(ctx, solver, "", theorems, sources, cases, budget)
}

//go:embed tools/solver-wasi/run.mjs
var oakWASIRunner string

func runOakWASISolver(module string, theorems []oakTheorem, sources [][]byte, cases, budget int) ([]prove.SolverVerdict, error) {
	if module == "" {
		executable, err := os.Executable()
		if err != nil {
			return nil, err
		}
		module = filepath.Join(filepath.Dir(executable), "solver.wasm")
	}
	if info, err := os.Stat(module); err != nil || !info.Mode().IsRegular() {
		return nil, fmt.Errorf("WASI solver module %q is unavailable (use --solver-module to select one)", module)
	}
	node, err := exec.LookPath("node")
	if err != nil {
		return nil, fmt.Errorf("WASI solver requires Node with WASI Preview 1: %w", err)
	}
	return runOakSolverWorkers(context.Background(), node, module, theorems, sources, cases, budget)
}

// Native and WASI workers race the same orders and use the same admission,
// cancellation bitmap and verdict reconciliation.
func runOakSolverWorkers(ctx context.Context, executable, module string, theorems []oakTheorem, sources [][]byte, cases, budget int) ([]prove.SolverVerdict, error) {
	withSources := len(sources) > 0
	if len(theorems) == 0 {
		return nil, nil
	}
	ctx, cancel := context.WithCancel(ctx)
	defer cancel()
	cancellation, removeCancellation, err := childproc.CreateScratch("", "oak-cancel-*")
	if err != nil {
		return nil, err
	}
	defer removeCancellation()
	defer cancellation.Close()
	if err := cancellation.Truncate(int64(len(theorems))); err != nil {
		return nil, err
	}
	readCancellation, err := os.Open(cancellation.Name())
	if err != nil {
		return nil, err
	}
	defer readCancellation.Close()
	encoded := encodeProblems(theorems, sources, cases, budget)
	if os.Getenv("OAK_SOLVER_KEEP") != "" {
		// A debugging aid. The file is new, under a name of its own: a name
		// others can predict could already be theirs to write through.
		if kept, err := os.CreateTemp("", "oak-problems-*.bin"); err == nil {
			_, _ = kept.Write(encoded)
			_ = kept.Close()
			fmt.Fprintf(os.Stderr, "oak solver: keeping %s (binary %s)\n", kept.Name(), executable)
		}
	}
	slots := 1
	for _, th := range theorems {
		if th.slots(withSources) > slots {
			slots = th.slots(withSources)
		}
	}
	type line struct {
		slot int
		text string
	}
	lines := make(chan line, 64)
	var processes []*exec.Cmd
	var readers sync.WaitGroup
	// Also runs on partial startup failure. Readers cannot remain blocked on
	// a full output channel after cancellation, and every child is reaped.
	defer func() {
		cancel()
		for _, run := range processes {
			_ = run.Process.Kill()
		}
		readers.Wait()
		for _, run := range processes {
			_ = childproc.Wait(run)
		}
	}()
	for slot := 0; slot < slots; slot++ {
		var run *exec.Cmd
		if module == "" {
			run = exec.CommandContext(ctx, executable)
			run.Env = append(os.Environ(), fmt.Sprintf("OAK_SOLVER_VARIANT=%d", slot), "OAK_SOLVER_CANCEL_FD=3")
		} else {
			run = exec.CommandContext(ctx, executable, "--no-warnings", "--input-type=module", "--eval",
				oakWASIRunner, "--", "oak-solver", module, "bdd", "--worker", strconv.Itoa(slot))
		}
		run.ExtraFiles = []*os.File{readCancellation}
		run.Stdin = bytes.NewReader(encoded)
		run.Stderr = os.Stderr
		out, err := run.StdoutPipe()
		if err != nil {
			return nil, err
		}
		if err := childproc.Start(run); err != nil {
			return nil, fmt.Errorf("oak solver: %v", err)
		}
		processes = append(processes, run)
		readers.Add(1)
		go func(slot int, out io.Reader) {
			defer readers.Done()
			scanner := bufio.NewScanner(out)
			scanner.Buffer(make([]byte, 0, 1<<16), 1<<24)
			for scanner.Scan() {
				select {
				case lines <- line{slot, scanner.Text()}:
				case <-ctx.Done():
					return
				}
			}
		}(slot, out)
	}
	go func() {
		readers.Wait()
		close(lines)
	}()
	verdicts := make([]prove.SolverVerdict, len(theorems))
	settled := make([]bool, len(theorems))
	races := make([]*raceWinner, len(theorems))
	remaining := len(theorems)
	var firstErr error
	for l := range lines {
		if strings.HasPrefix(l.text, "D ") || strings.HasPrefix(l.text, "S ") {
			if dump := os.Getenv("OAK_SOLVER_DUMP"); dump != "" {
				f, _ := os.OpenFile(dump, os.O_APPEND|os.O_CREATE|os.O_WRONLY, 0o644)
				if f != nil {
					fmt.Fprintf(f, "slot %d %s\n", l.slot, l.text)
					f.Close()
				}
			}
			continue
		}
		if os.Getenv("OAK_SOLVER_TRACE") != "" {
			fmt.Fprintf(os.Stderr, "oak solver slot %d: %s\n", l.slot, l.text)
		}
		v, index, err := parseOakVerdict(l.text)
		if err != nil {
			if firstErr == nil {
				firstErr = err
			}
			continue
		}
		// A slot the theorem has no variant for reports the budget exceeded
		// as a placeholder; only its own slots count.
		if index < 0 || index >= len(theorems) || settled[index] || l.slot >= theorems[index].slots(withSources) {
			continue
		}
		hasSyntax := withSources
		v.Winner = l.slot
		if hasSyntax {
			// Slots 0 to 2 are the Oak lowering's orders; the Go-lowered
			// variants follow.
			v.Winner = l.slot - oakOrders
			if l.slot < oakOrders {
				v.Winner = l.slot // the order
			}
		}
		// 4: a witness input, or an input of the exhaustive rung, fired a
		// trap obligation (refuted there); 5 and 7: the exhaustive rung
		// decided or refuted; 6: the exhaustive rung's evaluation failed
		// (the Go interpreter's to explain, a decided verdict for the race);
		// prove.OakSkeletonProven: the problem's control skeleton proved it.
		decided := v.Status == 0 || v.Status == 1 || v.Status == 4 || v.Status == 5 || v.Status == 6 || v.Status == 7 || v.Status == prove.OakSkeletonProven
		if races[index] == nil {
			races[index] = newRaceWinner(theorems[index].slots(withSources))
		}
		if verdict, done := races[index].answer(l.slot, v, decided); done {
			verdicts[index] = verdict
			settled[index] = true
			remaining--
		}
		if settled[index] {
			// This selects a race result, not proof admission. All existing Go
			// replay, certificate and model checks still run at their call sites.
			if _, err := cancellation.WriteAt([]byte{1}, int64(index)); err != nil {
				return nil, err
			}
		}
		if remaining == 0 {
			break
		}
	}
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	// Every process has exited: a theorem one of whose slots never
	// answered takes the lowest slot that decided it.
	for index, race := range races {
		if settled[index] || race == nil {
			continue
		}
		if verdict, ok := race.ended(); ok {
			verdicts[index] = verdict
			settled[index] = true
			remaining--
		}
	}
	if remaining != 0 {
		if firstErr != nil {
			return nil, firstErr
		}
		return nil, fmt.Errorf("oak solver: %d theorems without a verdict", remaining)
	}
	return verdicts, nil
}

// raceWinner picks one theorem's verdict among the slots that answer for
// it: the lowest slot that decides, so the Oak lowering's orders before
// the Go-lowered variants and each in its order, which makes the verdict
// and its node count independent of which process finishes first. A
// decided slot stands once every slot below it has answered without
// deciding. With none decided, the theorem settles when every slot has
// answered, unsupported outranking exceeded (the Go decider is then
// asked).
type raceWinner struct {
	seen     []bool
	answered int
	best     int // the lowest slot that decided, or -1
	verdict  prove.SolverVerdict
	failing  int // 2 exceeded or 3 unsupported, among the slots that did not decide
}

func newRaceWinner(slots int) *raceWinner {
	return &raceWinner{seen: make([]bool, slots), best: -1}
}

// answer records a slot's verdict, the first it gives for the theorem, and
// returns the theorem's verdict once no slot yet to answer can change it.
func (r *raceWinner) answer(slot int, v prove.SolverVerdict, decided bool) (prove.SolverVerdict, bool) {
	if slot < 0 || slot >= len(r.seen) || r.seen[slot] {
		return prove.SolverVerdict{}, false
	}
	r.seen[slot] = true
	r.answered++
	switch {
	case decided && (r.best < 0 || slot < r.best):
		r.best, r.verdict = slot, v
	case !decided && (v.Status == 3 || r.failing == 0):
		r.failing = v.Status
	}
	if r.best >= 0 {
		for below := 0; below < r.best; below++ {
			if !r.seen[below] {
				return prove.SolverVerdict{}, false
			}
		}
		return r.verdict, true
	}
	if r.answered == len(r.seen) {
		return prove.SolverVerdict{Status: r.failing, Winner: -1}, true
	}
	return prove.SolverVerdict{}, false
}

// ended is the verdict once no slot will answer again: the lowest slot
// that decided, past any slot below it that never answered.
func (r *raceWinner) ended() (prove.SolverVerdict, bool) {
	return r.verdict, r.best >= 0
}

// parseOakVerdict reads one `index status nodes lowered count vars...` line.
func parseOakVerdict(text string) (prove.SolverVerdict, int, error) {
	// index status nodes lowered count vars... names...: the names are the
	// leaves of a theorem lowered in Oak, as its serializer sorted them.
	fields := strings.Fields(text)
	if len(fields) < 5 {
		return prove.SolverVerdict{}, -1, fmt.Errorf("oak solver: unreadable verdict %q", text)
	}
	var numbers []int
	for _, f := range fields[:5] {
		n, err := strconv.Atoi(f)
		if err != nil {
			return prove.SolverVerdict{}, -1, fmt.Errorf("oak solver: unreadable verdict %q", text)
		}
		numbers = append(numbers, n)
	}
	index, status, nodes, lowered, listed := numbers[0], numbers[1], numbers[2], numbers[3], numbers[4]
	if index < 0 || status < 0 || (status > 7 && status != prove.OakSkeletonProven) || nodes < 0 || (lowered != 0 && lowered != 1) || listed < 0 || listed > len(fields)-5 {
		return prove.SolverVerdict{}, -1, fmt.Errorf("oak solver: unreadable verdict %q", text)
	}
	v := prove.SolverVerdict{Status: status, Nodes: nodes, Lowered: lowered != 0}
	for _, f := range fields[5 : 5+listed] {
		x, err := strconv.ParseUint(f, 10, 32)
		if err != nil {
			return prove.SolverVerdict{}, -1, fmt.Errorf("oak solver: unreadable verdict %q", text)
		}
		v.Vars = append(v.Vars, uint32(x))
	}
	v.LeafNames = append(v.LeafNames, fields[5+listed:]...)
	return v, index, nil
}

// OakLRATVerdict is what the checker written in Oak reported: its status
// (0 accepted; the codes are lrat.oak's) and the steps it counted.
type OakLRATVerdict struct {
	Status               int
	Additions, Deletions int
}

func checkOakLRATAllocationBounds(words []uint32) error {
	if len(words) < 8 {
		return fmt.Errorf("oak lrat checker: record has no complete header")
	}
	if uint64(words[1]) > uint64(len(words)) {
		return fmt.Errorf("oak lrat checker: %d declared variables are disproportionate to %d encoded words", words[1], len(words))
	}
	return nil
}

// runOakLRAT checks a certificate with the checker written in Oak
// (prove/solver/lrat.oak) inside the compiled solver binary, the encoded
// words on its standard input.
func runOakLRAT(formula, certificate string) (OakLRATVerdict, error) {
	words, err := prove.EncodeLRATWords(formula, certificate)
	if err != nil {
		return OakLRATVerdict{}, err
	}
	if err := checkOakLRATAllocationBounds(words); err != nil {
		return OakLRATVerdict{}, err
	}
	solver, err := oakSolverBinary()
	if err != nil {
		return OakLRATVerdict{}, err
	}
	encoded := make([]byte, 4*len(words))
	for i, w := range words {
		binary.LittleEndian.PutUint32(encoded[4*i:], w)
	}
	run := exec.Command(solver)
	run.Env = append(os.Environ(), "OAK_SOLVER_MODE=lrat")
	run.Stdin = bytes.NewReader(encoded)
	run.Stderr = os.Stderr
	out, err := childproc.Output(run)
	if err != nil {
		return OakLRATVerdict{}, fmt.Errorf("oak lrat checker: %v", err)
	}
	var verdict OakLRATVerdict
	if _, err := fmt.Sscanf(strings.TrimSpace(string(out)), "lrat %d %d %d", &verdict.Status, &verdict.Additions, &verdict.Deletions); err != nil {
		return OakLRATVerdict{}, fmt.Errorf("oak lrat checker: unreadable verdict %q", strings.TrimSpace(string(out)))
	}
	return verdict, nil
}

// OakSATBudget is the conflict budget passed by default: zero, which the
// solver scales with the obligation (sat_conflicts in prove/solver/sat.oak:
// 200,000 or 100 per clause, whichever is larger); `oak prove --conflicts N`
// sets a flat budget instead.
const OakSATBudget = 0

// runOakSAT solves the obligation with the SAT solver written in Oak
// (prove/solver/sat.oak) inside the compiled solver binary: the clauses go
// in as words, the certificate lines, verdict, and model come back as text
// parsed like an external solver's (prove.ParseSolverOutput).
func runOakSAT(cnf asm.CNF) (prove.SATOutcome, error) {
	return runOakSATWithin(cnf, OakSATBudget)
}

// runOakSATWithin is runOakSAT under a conflict budget of the caller's
// (`oak prove --conflicts N`).
func runOakSATWithin(cnf asm.CNF, budget int) (prove.SATOutcome, error) {
	encoded, err := encodeOakSATInput(cnf, budget)
	if err != nil {
		return prove.SATOutcome{}, err
	}
	solver, err := oakSolverBinary()
	if err != nil {
		return prove.SATOutcome{}, err
	}
	run := exec.Command(solver)
	run.Env = append(os.Environ(), "OAK_SOLVER_MODE=sat")
	run.Stdin = bytes.NewReader(encoded)
	run.Stderr = os.Stderr
	out, err := childproc.Output(run)
	if err != nil {
		return prove.SATOutcome{}, fmt.Errorf("oak sat solver: %v", err)
	}
	return prove.ParseSolverOutput(string(out), true)
}

func encodeOakSATInput(cnf asm.CNF, budget int) ([]byte, error) {
	words, err := prove.EncodeLRATWords(cnf.Text, "")
	if err != nil {
		return nil, err
	}
	// The reader adds one slot to each capacity before laying out the arena.
	clauses := 8*uint64(words[2]) + 65536
	store := 64*uint64(words[6]) + 1<<20
	if clauses >= math.MaxUint32 || store >= math.MaxUint32 || budget < 0 || uint64(budget) > math.MaxUint32 ||
		uint64(len(words)) > math.MaxUint32/4 || len(words) > math.MaxInt/4 {
		return nil, fmt.Errorf("Oak SAT frame exceeds the supported capacity")
	}
	words[5], words[6], words[7] = uint32(clauses), uint32(store), uint32(budget)
	encoded := make([]byte, 4*len(words))
	for i, w := range words {
		binary.LittleEndian.PutUint32(encoded[4*i:], w)
	}
	return encoded, nil
}

// OakClauseRun is what the clause engine written in Oak and the solver
// behind it reported for one problem: the formula as DIMACS, the input
// variables mapped back to the blaster's, a constant fold of the
// obligation (1 proven, 2 refuted, 0 neither), and the solver's outcome.
type OakClauseRun struct {
	Formula   string
	Variables int
	Clauses   int
	Inputs    map[int]uint32
	Constant  int
	Outcome   prove.SATOutcome
	// Record is the certificate as the solver recorded it (the checkers'
	// word protocol), read from the file the run named; OakCheck is the
	// verdict of the checker written in Oak over that record, in the
	// solver's process.
	Record   []uint32
	OakCheck OakLRATVerdict
	Checked  bool
}

// runOakClauses lowers a problem to clauses in Oak (prove/solver/cnf.oak)
// and solves them in the same process (prove/solver/sat.oak), reading back
// the formula, the certificate, and the verdict.
func runOakClauses(problem asm.Problem) (OakClauseRun, error) {
	return runOakClausesWithin(problem, OakSATBudget)
}

// runOakClausesWithin is runOakClauses under a conflict budget of the
// caller's.
func runOakClausesWithin(problem asm.Problem, budget int) (OakClauseRun, error) {
	solver, err := oakSolverBinary()
	if err != nil {
		return OakClauseRun{}, err
	}
	encoded := encodeOakClauseProblem(problem, budget)
	recordFile, removeRecord, err := childproc.CreateScratch("", "oak-record-")
	if err != nil {
		return OakClauseRun{}, err
	}
	defer removeRecord()
	recordPath := recordFile.Name()
	recordFile.Close()
	run := exec.Command(solver)
	run.Env = append(os.Environ(), "OAK_SOLVER_MODE=cnf", "OAK_RECORD_FILE="+recordPath)
	run.Stdin = bytes.NewReader(encoded)
	run.Stderr = os.Stderr
	out, err := childproc.Output(run)
	if err != nil {
		return OakClauseRun{}, fmt.Errorf("oak clause engine: %v", err)
	}
	return parseOakClauseOutput(out, recordPath)
}

func encodeOakClauseProblem(problem asm.Problem, budget int) []byte {
	clauseWords := uint32(problem.Terms)*6144 + 65536
	words := append([]uint32{uint32(len(problem.Words)), uint32(asm.NodeBudget), clauseWords, uint32(budget)}, problem.Words...)
	encoded := make([]byte, 4*len(words))
	for i, w := range words {
		binary.LittleEndian.PutUint32(encoded[4*i:], w)
	}
	return encoded
}

func parseOakClauseOutput(out []byte, recordPath string) (OakClauseRun, error) {
	result := OakClauseRun{Inputs: map[int]uint32{}}
	var formula, rest strings.Builder
	scanner := bufio.NewScanner(bytes.NewReader(out))
	scanner.Buffer(make([]byte, 0, 1<<16), 1<<26)
	for scanner.Scan() {
		line := scanner.Text()
		switch {
		case strings.HasPrefix(line, "p cnf "):
			formula.WriteString(line)
			formula.WriteByte('\n')
			fmt.Sscanf(line, "p cnf %d %d", &result.Variables, &result.Clauses)
		case strings.HasPrefix(line, "f "):
			formula.WriteString(line[2:])
			formula.WriteByte('\n')
		case strings.HasPrefix(line, "i "):
			var node int
			var variable uint32
			if _, err := fmt.Sscanf(line, "i %d %d", &node, &variable); err == nil {
				result.Inputs[node] = variable
			}
		case strings.HasPrefix(line, "s CONSTANT "):
			fmt.Sscanf(line, "s CONSTANT %d", &result.Constant)
		case strings.HasPrefix(line, "lrat "):
			if _, err := fmt.Sscanf(line, "lrat %d %d %d", &result.OakCheck.Status, &result.OakCheck.Additions, &result.OakCheck.Deletions); err == nil {
				result.Checked = true
			}
		default:
			rest.WriteString(line)
			rest.WriteByte('\n')
		}
	}
	result.Formula = formula.String()
	if result.Constant != 0 {
		return result, nil
	}
	outcome, err := prove.ParseSolverOutput(rest.String(), true)
	if err != nil {
		return result, err
	}
	result.Outcome = outcome
	if outcome.Unsatisfiable {
		if encoded, err := os.ReadFile(recordPath); err == nil && len(encoded) >= 32 && len(encoded)%4 == 0 {
			result.Record = make([]uint32, len(encoded)/4)
			for i := range result.Record {
				result.Record[i] = binary.LittleEndian.Uint32(encoded[4*i:])
			}
		}
	}
	return result, nil
}
