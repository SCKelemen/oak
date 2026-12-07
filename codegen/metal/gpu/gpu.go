// Package gpu runs Oak's emitted Metal kernels on this machine's GPU
// device (docs/spec/56-kernels.md section 9). The Metal framework ships
// with macOS and compiles shader source at run time, so no Xcode toolchain
// is needed: a small Objective-C runner (runner.m.txt, an .m the go tool would otherwise refuse), built once with the
// system C compiler, compiles the source on the device, binds buffers by
// the kernel's launch descriptor, dispatches, and writes the spans and the
// fault word back. Where the runner cannot be built or there is no device,
// Available says why and callers skip.
package gpu

import (
	"context"
	"crypto/sha256"
	_ "embed"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"
	"sync"

	"github.com/SCKelemen/oak/buildcache"
	"github.com/SCKelemen/oak/codegen/metal"
	"github.com/SCKelemen/oak/internal/childproc"
)

//go:embed runner.m.txt
var runnerSource string

var (
	once        sync.Once
	runnerPath  string
	unavailable string
	// language is the language version the runner's probe said its
	// framework compiles at.
	language string
)

// Available reports why kernels cannot run on this machine's device, or ""
// when they can: macOS, a C compiler, the Metal framework, and a device.
func Available() string {
	once.Do(build)
	return unavailable
}

// Runner is the path of the built runner, for tools that invoke it.
func Runner() (string, error) {
	if reason := Available(); reason != "" {
		return "", fmt.Errorf("%s", reason)
	}
	return runnerPath, nil
}

func prepareRunnerDir(userCacheDir func() (string, error), sum [32]byte) (string, error) {
	if base, err := userCacheDir(); err == nil && base != "" {
		oakDir := filepath.Join(base, "oak")
		if err := os.MkdirAll(oakDir, 0o700); err != nil {
			return "", fmt.Errorf("cannot create %s: %w", oakDir, err)
		}
		if err := buildcache.CheckPrivateDir(oakDir); err != nil {
			return "", fmt.Errorf("untrusted cache directory %s: %w", oakDir, err)
		}
		dir := filepath.Join(oakDir, "metal-runner-"+hex.EncodeToString(sum[:8]))
		if err := os.Mkdir(dir, 0o700); err != nil && !errors.Is(err, os.ErrExist) {
			return "", fmt.Errorf("cannot create %s: %w", dir, err)
		}
		if err := buildcache.CheckPrivateDir(dir); err != nil {
			return "", fmt.Errorf("untrusted Metal runner directory %s: %w", dir, err)
		}
		return dir, nil
	}
	dir, err := os.MkdirTemp("", "oak-metal-*")
	if err != nil {
		return "", fmt.Errorf("cannot create private Metal runner directory: %w", err)
	}
	if err := buildcache.CheckPrivateDir(dir); err != nil {
		return "", fmt.Errorf("untrusted Metal runner directory %s: %w", dir, err)
	}
	return dir, nil
}

func ensureRunnerBinary(dir, cc string) (string, error) {
	if err := buildcache.CheckPrivateDir(dir); err != nil {
		return "", fmt.Errorf("untrusted Metal runner directory %s: %w", dir, err)
	}
	binary := filepath.Join(dir, "oak_metal_run")
	if err := buildcache.CheckPrivateFile(binary); err == nil {
		info, statErr := os.Lstat(binary)
		if statErr == nil && info.Mode().IsRegular() && info.Mode().Perm()&0o111 != 0 {
			return binary, nil
		}
		return "", fmt.Errorf("untrusted Metal runner binary %s: not executable", binary)
	} else if !errors.Is(err, os.ErrNotExist) {
		return "", fmt.Errorf("untrusted Metal runner binary %s: %w", binary, err)
	}

	// Scratch, recorded where it is made: a signal or a limit that ends
	// the command here removes it (internal/childproc).
	work, removeWork, err := childproc.MkdirScratch(dir, ".build-")
	if err != nil {
		return "", fmt.Errorf("cannot create runner build dir: %w", err)
	}
	defer removeWork()
	source := filepath.Join(work, "runner.m")
	if err := os.WriteFile(source, []byte(runnerSource), 0o600); err != nil {
		return "", fmt.Errorf("cannot write the runner source: %w", err)
	}
	staged := filepath.Join(work, "oak_metal_run")
	// The compiler and the runner below are children of the command that
	// asks for them, started through internal/childproc: they end with it
	// (docs/spec/115-tooling.md section 1, "Signals").
	cmd := exec.Command(cc, "-fobjc-arc", "-framework", "Metal", "-framework", "Foundation", "-O1", "-o", staged, source)
	if out, err := childproc.CombinedOutput(cmd); err != nil {
		return "", fmt.Errorf("the Metal runner does not build (%v):\n%s", err, strings.TrimSpace(string(out)))
	}
	if err := os.Chmod(staged, 0o700); err != nil {
		return "", fmt.Errorf("cannot set Metal runner permissions: %w", err)
	}
	if err := os.Rename(staged, binary); err != nil {
		return "", fmt.Errorf("cannot install Metal runner: %w", err)
	}
	if err := buildcache.CheckPrivateFile(binary); err != nil {
		return "", fmt.Errorf("untrusted Metal runner binary %s: %w", binary, err)
	}
	return binary, nil
}

func build() {
	if runtime.GOOS != "darwin" {
		unavailable = "Metal kernels run on macOS only"
		return
	}
	cc, err := exec.LookPath("cc")
	if err != nil {
		unavailable = "no C compiler on the path"
		return
	}
	sum := sha256.Sum256([]byte(runnerSource))
	dir, err := prepareRunnerDir(os.UserCacheDir, sum)
	if err != nil {
		unavailable = err.Error()
		return
	}
	binary, err := ensureRunnerBinary(dir, cc)
	if err != nil {
		unavailable = err.Error()
		return
	}
	out, err := childproc.CombinedOutput(exec.Command(binary, "--probe"))
	if err != nil {
		unavailable = fmt.Sprintf("no Metal device: %s", strings.TrimSpace(string(out)))
		return
	}
	// The runner says at its probe which language version its framework
	// compiles at (runner.m.txt). One that says none is refused, as one
	// whose version is too old is. The directory is named by the runner's
	// source, so the program in it is the runner of this source, which
	// says a version at every probe, or another program in its place, and
	// nothing says what that one compiles.
	version, reason := languageOf(string(out))
	if reason != "" {
		unavailable = reason
		return
	}
	language = version
	runnerPath = binary
}

// place is where the runner of this source is kept under the cache
// directory base: a directory named by the source, so that a runner built
// from another source is never taken for this one, and the runner in it.
func place(base string) (dir, binary string) {
	sum := sha256.Sum256([]byte(runnerSource))
	dir = filepath.Join(base, "oak", "metal-runner-"+hex.EncodeToString(sum[:8]))
	return dir, filepath.Join(dir, "oak_metal_run")
}

// languageOf reads the lines of a probe: the language version the runner
// says its framework compiles at, or why a runner that says these lines
// is refused. It is refused where it says no version, where it says one
// that nobody can read, and where it says one older than the emitted
// kernels need (LanguageReason).
func languageOf(probe string) (version, reason string) {
	version, said := probedLanguage(probe)
	if !said {
		need := metal.LanguageVersion
		return "", fmt.Sprintf("the Metal runner says no language version at its probe, and the emitted kernels need %d.%d or later (docs/spec/56-kernels.md section 5)", need[0], need[1])
	}
	if reason := LanguageReason(version); reason != "" {
		return "", reason
	}
	return version, ""
}

// probedLanguage is the language version among the lines of a probe, and
// whether the probe said one: the runner writes the device's name to
// standard output and `oak_metal_run: language major.minor` to standard
// error.
func probedLanguage(output string) (string, bool) {
	for _, line := range strings.Split(output, "\n") {
		if version, said := strings.CutPrefix(strings.TrimSpace(line), "oak_metal_run: language"); said {
			return strings.TrimSpace(version), true
		}
	}
	return "", false
}

// LanguageReason says why a system whose Metal framework compiles at the
// reported language version (major.minor, as the runner's probe prints it)
// cannot take the emitted kernels, or "" when it can. The emitted text
// needs metal.LanguageVersion: the runner compiles with the framework's
// default options, and a framework older than that is refused here, by
// name, and not left to its compiler's message about an attribute.
func LanguageReason(reported string) string {
	need := metal.LanguageVersion
	majorText, minorText, ok := strings.Cut(strings.TrimSpace(reported), ".")
	major, majorErr := strconv.Atoi(majorText)
	minor, minorErr := strconv.Atoi(minorText)
	if !ok || majorErr != nil || minorErr != nil {
		return fmt.Sprintf("the Metal runner does not say which language version it compiles at (%q), and the emitted kernels need %d.%d or later (docs/spec/56-kernels.md section 5)", reported, need[0], need[1])
	}
	if major < need[0] || major == need[0] && minor < need[1] {
		return fmt.Sprintf("this system's Metal compiles language version %d.%d, and the emitted kernels need %d.%d or later (docs/spec/56-kernels.md section 5)", major, minor, need[0], need[1])
	}
	return ""
}

// Device names the GPU the runner uses.
func Device() (string, error) {
	runner, err := Runner()
	if err != nil {
		return "", err
	}
	out, err := childproc.Output(exec.Command(runner, "--probe"))
	return strings.TrimSpace(string(out)), err
}

// Check compiles the emitted Metal source on the device and returns the
// driver's errors, if any.
func Check(ctx context.Context, source string) error {
	runner, err := Runner()
	if err != nil {
		return err
	}
	// Scratch, recorded where it is made: a signal or a limit that ends
	// the command here removes it (internal/childproc).
	dir, remove, err := childproc.MkdirScratch("", "oak-metal-check-")
	if err != nil {
		return err
	}
	defer remove()
	path := filepath.Join(dir, "kernels.metal")
	if err := os.WriteFile(path, []byte(source), 0o644); err != nil {
		return err
	}
	out, err := childproc.CombinedOutput(exec.CommandContext(ctx, runner, "--check", path))
	if err != nil {
		return fmt.Errorf("%s", strings.TrimSpace(string(out)))
	}
	return nil
}

// Arg is one kernel argument by parameter name: the bytes of a view or a
// span (element count = len / element size), or of one scalar.
type Arg []byte

// Result is what a launch returns: every span's bytes after the run, and
// the fault word (docs/spec/56-kernels.md section 3; 0 is no fault).
type Result struct {
	Spans map[string][]byte
	Fault uint32
}

// ElementSize is the byte size of a kernel element or scalar type in the
// host's memory, which is what a launch hands the device: the layout
// model's (metal.ElementSize). The emitted Metal reads an element at the
// same size.
func ElementSize(element string) (int, bool) {
	return metal.ElementSize(element)
}

type bufferSpec struct {
	Index  int    `json:"index"`
	Kind   string `json:"kind"`
	Path   string `json:"path,omitempty"`
	Out    string `json:"out,omitempty"`
	Count  uint32 `json:"count,omitempty"`
	Length int    `json:"length,omitempty"`
}

type manifest struct {
	Source      string       `json:"source"`
	Kernel      string       `json:"kernel"`
	Threads     uint64       `json:"threads"`
	Threadgroup int64        `json:"threadgroup"`
	Buffers     []bufferSpec `json:"buffers"`
}

// Run launches kernel k of source on the device over grid positions with
// the given arguments — one per view, span, and scalar parameter, by name
// — and returns the spans and the fault word. A group kernel dispatches
// grid * Threadgroup threads in threadgroups of Threadgroup, as the launch
// descriptor states.
func Run(ctx context.Context, source string, k metal.Kernel, grid uint32, args map[string]Arg) (Result, error) {
	runner, err := Runner()
	if err != nil {
		return Result{}, err
	}
	// Scratch, recorded where it is made, as Check's.
	dir, remove, err := childproc.MkdirScratch("", "oak-metal-run-")
	if err != nil {
		return Result{}, err
	}
	defer remove()
	m := manifest{Source: filepath.Join(dir, "kernels.metal"), Kernel: k.Entry(), Threads: uint64(grid), Threadgroup: k.Threadgroup}
	if k.Threadgroup > 0 {
		m.Threads = uint64(grid) * uint64(k.Threadgroup)
	}
	if err := os.WriteFile(m.Source, []byte(source), 0o644); err != nil {
		return Result{}, err
	}
	outputs := map[string]string{}
	handed := map[string]int{}
	for i, p := range k.Params {
		switch p.Kind {
		case "grid", "group":
			continue
		}
		arg, given := args[p.Name]
		if !given {
			return Result{}, fmt.Errorf("kernel %s: no argument for parameter %s", k.Name, p.Name)
		}
		size, known := ElementSize(p.Element)
		if !known {
			return Result{}, fmt.Errorf("kernel %s: parameter %s has element %s, which the runner does not size", k.Name, p.Name, p.Element)
		}
		path := filepath.Join(dir, fmt.Sprintf("arg%d.bin", i))
		if err := os.WriteFile(path, []byte(arg), 0o644); err != nil {
			return Result{}, err
		}
		switch p.Kind {
		case "view", "span":
			if len(arg)%size != 0 {
				return Result{}, fmt.Errorf("kernel %s: parameter %s: %d bytes is not a whole number of %s", k.Name, p.Name, len(arg), p.Element)
			}
			spec := bufferSpec{Index: p.Buffers[0], Kind: "data", Path: path, Length: len(arg)}
			if p.Kind == "span" {
				spec.Out = filepath.Join(dir, fmt.Sprintf("out%d.bin", i))
				outputs[p.Name] = spec.Out
				handed[p.Name] = len(arg)
			}
			m.Buffers = append(m.Buffers, spec, bufferSpec{Index: p.Buffers[1], Kind: "len", Count: uint32(len(arg) / size)})
		case "scalar":
			if len(arg) != size {
				return Result{}, fmt.Errorf("kernel %s: scalar %s takes %d bytes, got %d", k.Name, p.Name, size, len(arg))
			}
			m.Buffers = append(m.Buffers, bufferSpec{Index: p.Buffers[0], Kind: "scalar", Path: path})
		default:
			return Result{}, fmt.Errorf("kernel %s: parameter %s has kind %s", k.Name, p.Name, p.Kind)
		}
	}
	faultOut := filepath.Join(dir, "fault.bin")
	m.Buffers = append(m.Buffers, bufferSpec{Index: k.Fault, Kind: "fault", Out: faultOut, Length: 4})
	encoded, err := json.Marshal(m)
	if err != nil {
		return Result{}, err
	}
	manifestPath := filepath.Join(dir, "launch.json")
	if err := os.WriteFile(manifestPath, encoded, 0o644); err != nil {
		return Result{}, err
	}
	if out, err := childproc.CombinedOutput(exec.CommandContext(ctx, runner, manifestPath)); err != nil {
		return Result{}, fmt.Errorf("metal runner: %v: %s", err, strings.TrimSpace(string(out)))
	}
	result := Result{Spans: map[string][]byte{}}
	for name, path := range outputs {
		data, err := os.ReadFile(path)
		if err != nil {
			return Result{}, err
		}
		// A span comes back at the length it was handed. The device must
		// be given a buffer, so the runner binds a few bytes for a span
		// of no elements, and writes the whole of them back.
		if n := handed[name]; len(data) > n {
			data = data[:n]
		}
		result.Spans[name] = data
	}
	fault, err := os.ReadFile(faultOut)
	if err != nil {
		return Result{}, err
	}
	if len(fault) >= 4 {
		result.Fault = binary.LittleEndian.Uint32(fault)
	}
	return result, nil
}
