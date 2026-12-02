// Command lanes builds a corpus of Oak programs through every backend lane
// and checks that each lane that runs a program agrees on both exit status
// and captured standard output bytes: "our backends" (Oak's native AArch64
// lowering, the Oak linker, the verified profile, and the direct core/wasm32
// emitter) against "other backends" (the C backend through the host C
// compiler — including selectable --opt 0, --opt 2, and --sanitize lanes —
// and the same C compiled for wasm32-wasi by Zig).
//
// A lane's cell is one of:
//
//	N         the program ran and exited with status N
//	ok        built, not run (a target this host cannot execute)
//	refuse    the build refused (the reason is in the lane's log)
//	timeout   the program did not finish (a diverging program)
//	trap      the program trapped (SIGTRAP/SIGILL/SIGABRT on native, Wasm trap)
//	crash     the program crashed with another signal or failed to start
//	sanitize  a sanitizer runtime (ASan/UBSan) reported an error
//	-         the lane is unavailable here (no Zig, no Wasm engine)
//
// The reference status is the NN of a `.exitNN.oak` file name, else the C
// lane's (or the first comparable lane when C is not selected). A lane that
// ran and disagrees on exit status, trap behavior, or standard output bytes
// is a failure: the command prints DISAGREE with a diagnostic and exits 1.
// Admission counts are information, not a gate: they measure how much of the
// corpus each lane reaches.
//
// Usage:
//
//	go run ./tools/lanes [--oak build/oak] [--lanes ...] [--require ...] [--require-execution] [--jobs 4] [--json] [--keep dir] [files...]
//
// Without files it runs the default corpus: golden/*_0_source.oak,
// compiler/testdata/syntax/**/*.oak programs with main, and examples/*.oak.
package main

import (
	"bytes"
	"context"
	"crypto/sha256"
	_ "embed"
	"encoding/base64"
	"encoding/hex"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"sort"
	"strconv"
	"strings"
	"sync"
	"time"

	"github.com/SCKelemen/oak/target"
	"github.com/SCKelemen/oak/toolchain"
)

//go:embed run.mjs
var runScript []byte

const (
	// maxStdoutBytes bounds guest standard output captured per lane run.
	maxStdoutBytes = 1 << 20 // 1 MiB
	// maxStderrBytes bounds stderr captured from native runs (e.g. for sanitizer reports).
	maxStderrBytes = 64 << 10 // 64 KiB
)

// outcome is the normalized result of building and optionally running a
// program on one lane.
type outcome struct {
	// Status is a numeric exit code ("0".."255") or one of the symbolic cells:
	// "ok", "refuse", "timeout", "trap", "crash", "sanitize", "engine error",
	// "nomain", or "-".
	Status string `json:"status"`
	// CapturesStdout reports whether this lane captured guest standard output.
	CapturesStdout bool `json:"captures_stdout,omitempty"`
	// StdoutSHA256 is the hex SHA-256 of the captured stdout bytes.
	StdoutSHA256 string `json:"stdout_sha256,omitempty"`
	// StdoutBytes is the length of the captured stdout bytes (up to maxStdoutBytes).
	StdoutBytes int `json:"stdout_bytes,omitempty"`
	// StdoutTruncated is true if the program wrote more than maxStdoutBytes to stdout.
	StdoutTruncated bool `json:"stdout_truncated,omitempty"`
	// Detail carries extra diagnostic information (signal name, sanitizer runtime, etc.).
	Detail string `json:"detail,omitempty"`

	stdout []byte
	stderr string
}

func makeExecutedOutcome(status string, stdout []byte, truncated, capturesStdout bool) outcome {
	o := outcome{Status: status}
	if capturesStdout {
		copied := make([]byte, len(stdout))
		copy(copied, stdout)
		sum := sha256.Sum256(copied)
		o.CapturesStdout = true
		o.StdoutBytes = len(copied)
		o.StdoutTruncated = truncated
		o.StdoutSHA256 = hex.EncodeToString(sum[:])
		o.stdout = copied
	}
	return o
}

// limitedBuffer captures up to limit bytes while draining any excess so a
// child process writing more than limit never blocks on a full pipe or gets EPIPE.
type limitedBuffer struct {
	buf       bytes.Buffer
	limit     int
	truncated bool
}

func (b *limitedBuffer) Write(p []byte) (int, error) {
	if remaining := b.limit - b.buf.Len(); remaining > 0 {
		if len(p) <= remaining {
			b.buf.Write(p)
		} else {
			b.buf.Write(p[:remaining])
			b.truncated = true
		}
	} else if len(p) > 0 {
		b.truncated = true
	}
	return len(p), nil
}

// lane is one way to build (and maybe run) a program.
type lane struct {
	name  string
	optIn bool // excluded from the default matrix unless named in --lanes
	build func(env *env, src, out string) (artifact string, err error)
	run   func(env *env, artifact string) outcome // nil: build only
}

type env struct {
	oak     string
	work    string
	zig     string
	engine  []string // command prefix that runs run.mjs on a module
	timeout time.Duration
}

func (e *env) oakBuild(out string, args ...string) (string, error) {
	return out, e.command(nil, e.oak, append([]string{"build"}, args...)...)
}

// command runs a build step under the timeout, writing its combined output
// beside the artifact for the log.
func (e *env) command(log *bytes.Buffer, name string, args ...string) error {
	ctx, cancel := context.WithTimeout(context.Background(), 10*e.timeout)
	defer cancel()
	cmd := exec.CommandContext(ctx, name, args...)
	var out bytes.Buffer
	cmd.Stdout, cmd.Stderr = &out, &out
	err := cmd.Run()
	if log != nil {
		log.Write(out.Bytes())
	}
	if err != nil {
		return fmt.Errorf("%s: %w\n%s", name, err, lastLines(out.String(), 6))
	}
	return nil
}

func lastLines(s string, n int) string {
	lines := strings.Split(strings.TrimRight(s, "\n"), "\n")
	if len(lines) > n {
		lines = lines[len(lines)-n:]
	}
	return strings.Join(lines, "\n")
}

// findSanitizerReport scans stderr lines for an ASan/UBSan/TSan/MSan/LSan report.
func findSanitizerReport(stderr string) (string, bool) {
	for _, line := range strings.Split(stderr, "\n") {
		if name, reported := toolchain.ReportedBy(line); reported {
			return name, true
		}
	}
	return "", false
}

// runNative executes a host binary, capturing bounded stdout bytes and
// classifying its exit status or terminating signal.
func (e *env) runNative(binary string) outcome {
	return e.runNativeWithOptions(binary, nil, false)
}

// runNativeSanitized executes a sanitizer-instrumented host binary with Oak's
// default sanitizer runtime options and fails on any sanitizer report.
func (e *env) runNativeSanitized(binary string) outcome {
	environ := toolchain.DefaultSanitizers.Environment(target.Host(), os.Environ())
	return e.runNativeWithOptions(binary, environ, true)
}

func (e *env) runNativeWithOptions(binary string, environ []string, checkSanitizer bool) outcome {
	ctx, cancel := context.WithTimeout(context.Background(), e.timeout)
	defer cancel()
	cmd := exec.CommandContext(ctx, binary)
	if len(environ) > 0 {
		cmd.Env = environ
	}
	stdout := &limitedBuffer{limit: maxStdoutBytes}
	stderr := &limitedBuffer{limit: maxStderrBytes}
	cmd.Stdout = stdout
	cmd.Stderr = stderr
	err := cmd.Run()

	o := makeExecutedOutcome("", stdout.buf.Bytes(), stdout.truncated, true)
	o.stderr = stderr.buf.String()

	if ctx.Err() != nil {
		o.Status = "timeout"
		return o
	}
	if checkSanitizer {
		if runtimeName, reported := findSanitizerReport(o.stderr); reported {
			o.Status = "sanitize"
			o.Detail = runtimeName
			return o
		}
	}
	var exit *exec.ExitError
	switch {
	case err == nil:
		o.Status = "0"
	case errors.As(err, &exit):
		if status, detail, signaled := exitSignal(exit); signaled {
			o.Status = status
			o.Detail = detail
		} else if code := exit.ExitCode(); code >= 0 {
			o.Status = strconv.Itoa(code)
		} else {
			o.Status = "crash"
		}
	default:
		return outcome{Status: "crash", Detail: err.Error()}
	}
	return o
}

type wasmRunOutput struct {
	Status          string `json:"status"`
	CapturesStdout  bool   `json:"captures_stdout"`
	StdoutBase64    string `json:"stdout_base64"`
	StdoutTruncated bool   `json:"stdout_truncated"`
}

func (e *env) runWasm(module string) outcome {
	if e.engine == nil {
		return outcome{Status: "-"}
	}
	ctx, cancel := context.WithTimeout(context.Background(), e.timeout)
	defer cancel()
	args := append(append([]string{}, e.engine[1:]...), module)
	cmd := exec.CommandContext(ctx, e.engine[0], args...)
	out, err := cmd.Output()
	if ctx.Err() != nil {
		return outcome{Status: "timeout"}
	}
	if err != nil {
		return outcome{Status: "engine error"}
	}
	trimmed := strings.TrimSpace(string(out))
	if strings.HasPrefix(trimmed, "{") {
		var parsed wasmRunOutput
		if jsonErr := json.Unmarshal([]byte(trimmed), &parsed); jsonErr != nil || parsed.Status == "" {
			return outcome{Status: "engine error"}
		}
		var rawOut []byte
		if parsed.StdoutBase64 != "" {
			var decodeErr error
			rawOut, decodeErr = base64.StdEncoding.DecodeString(parsed.StdoutBase64)
			if decodeErr != nil {
				return outcome{Status: "engine error"}
			}
		}
		return makeExecutedOutcome(parsed.Status, rawOut, parsed.StdoutTruncated, parsed.CapturesStdout)
	}
	return outcome{Status: trimmed}
}

func lanes(e *env) []lane {
	host := func(args ...string) func(*env, string, string) (string, error) {
		return func(e *env, src, out string) (string, error) {
			return e.oakBuild(out, append(append(append([]string{}, args...), "-o", out), src)...)
		}
	}
	run := func(e *env, artifact string) outcome { return e.runNative(artifact) }
	runSanitized := func(e *env, artifact string) outcome { return e.runNativeSanitized(artifact) }
	var linuxRun func(*env, string) outcome
	if runtime.GOOS == "linux" && runtime.GOARCH == "arm64" {
		linuxRun = run
	}
	return []lane{
		{name: "c", build: host(), run: run},
		{name: "c-opt0", optIn: true, build: host("--opt", "0"), run: run},
		{name: "c-opt2", optIn: true, build: host("--opt", "2"), run: run},
		{name: "c-sanitize", optIn: true, build: host("--sanitize"), run: runSanitized},
		{name: "native", build: host("--native"), run: run},
		{name: "oak-link", build: host("--link", "oak"), run: run},
		{name: "verified", build: host("--verified"), run: run},
		{name: "oak-link-linux", build: host("--link", "oak", "--target", "linux/arm64"), run: linuxRun},
		{name: "verified-linux", build: host("--verified", "--target", "linux/arm64"), run: linuxRun},
		{name: "wasm", build: func(e *env, src, out string) (string, error) {
			out += ".wasm"
			return e.oakBuild(out, "--target", "core/wasm32", "-o", out, src)
		}, run: func(e *env, artifact string) outcome { return e.runWasm(artifact) }},
		// The wasip1/wasm32 target: Oak's C compiled against wasi-libc by
		// the toolchain oak resolves (zig cc --target=wasm32-wasi).
		{name: "wasip1", build: func(e *env, src, out string) (string, error) {
			if e.zig == "" {
				return "", errUnavailable
			}
			out += ".wasm"
			return e.oakBuild(out, "--target", "wasip1/wasm32", "-o", out, src)
		}, run: func(e *env, artifact string) outcome { return e.runWasm(artifact) }},
	}
}

var errUnavailable = errors.New("lane unavailable on this host")

// selectLanes keeps the named lanes, in their table order. When names is
// empty it returns the default lane matrix (excluding opt-in lanes such as
// c-opt0, c-opt2, and c-sanitize).
func selectLanes(all []lane, names string) ([]lane, error) {
	if names == "" {
		var out []lane
		for _, l := range all {
			if !l.optIn {
				out = append(out, l)
			}
		}
		return out, nil
	}
	want := map[string]bool{}
	for _, name := range strings.Split(names, ",") {
		want[strings.TrimSpace(name)] = true
	}
	var out []lane
	for _, l := range all {
		if want[l.name] {
			out = append(out, l)
			delete(want, l.name)
		}
	}
	if len(want) != 0 {
		var unknown []string
		for name := range want {
			unknown = append(unknown, name)
		}
		sort.Strings(unknown)
		return nil, fmt.Errorf("unknown lanes: %s", strings.Join(unknown, ", "))
	}
	return out, nil
}

// unmetRequirements names each required lane that ran no program: a lane
// unavailable on this host ("-" everywhere: no Zig, no Wasm engine) or one
// that refused or failed to build every program. CI names the lanes a host
// must run, so a missing tool cannot pass as a lane that agreed by running
// nothing (docs/notes/production-arm64-wasm-2026-11.md, gate G1).
func unmetRequirements(required []string, results []result) []string {
	var unmet []string
	for _, name := range required {
		ran := false
		for _, r := range results {
			if isNumericStatus(r.Cells[name]) {
				ran = true
				break
			}
		}
		if !ran {
			unmet = append(unmet, name)
		}
	}
	return unmet
}

// disagreement describes why one lane (or missing reference) failed agreement.
type disagreement struct {
	Lane     string `json:"lane"`
	Kind     string `json:"kind"` // "exit", "stdout", "trap", "sanitize", "reference", "execution"
	Expected string `json:"expected,omitempty"`
	Got      string `json:"got,omitempty"`
	Message  string `json:"message"`
}

type result struct {
	File          string             `json:"file"`
	Reference     string             `json:"reference"`
	Cells         map[string]string  `json:"cells"`
	Outcomes      map[string]outcome `json:"outcomes,omitempty"`
	StdoutSHA256  map[string]string  `json:"stdout_sha256,omitempty"`
	Disagree      []string           `json:"disagree,omitempty"`
	Disagreements []disagreement     `json:"disagreements,omitempty"`
}

func (r *result) addDisagreement(d disagreement) {
	r.Disagree = append(r.Disagree, d.Lane)
	r.Disagreements = append(r.Disagreements, d)
}

var (
	expectedExit = regexp.MustCompile(`\.exit(\d+)\.oak$`)
	declaresMain = regexp.MustCompile(`(?m)^main:`)
)

func isNumericStatus(status string) bool {
	_, err := strconv.Atoi(status)
	return err == nil
}

func isComparableStatus(status string) bool {
	return isNumericStatus(status) || status == "trap" || status == "timeout"
}

func isNonExecutableCell(cell string) bool {
	return cell == "" || cell == "refuse" || cell == "-" || cell == "ok"
}

func evaluate(e *env, ls []lane, src string, requireExecution bool) result {
	dir, err := os.MkdirTemp(e.work, "prog-")
	if err != nil {
		r := result{File: src, Reference: "error: " + err.Error(), Cells: map[string]string{}}
		r.addDisagreement(disagreement{
			Lane:    "reference",
			Kind:    "reference",
			Got:     r.Reference,
			Message: "failed to create scratch directory: " + err.Error(),
		})
		return r
	}
	outcomes := make(map[string]outcome, len(ls))
	for _, l := range ls {
		out := filepath.Join(dir, l.name)
		artifact, buildErr := l.build(e, src, out)
		var o outcome
		switch {
		case errors.Is(buildErr, errUnavailable):
			o = outcome{Status: "-"}
		case buildErr != nil:
			o = outcome{Status: "refuse"}
			_ = os.WriteFile(out+".log", []byte(buildErr.Error()), 0o644)
		case l.run == nil:
			o = outcome{Status: "ok"}
		default:
			o = l.run(e, artifact)
			if o.Status == "sanitize" && o.stderr != "" {
				_ = os.WriteFile(out+".stderr.log", []byte(o.stderr), 0o644)
			}
		}
		outcomes[l.name] = o
	}
	return classifyResult(ls, src, outcomes, requireExecution)
}

// classifyResult compares normalized lane outcomes for src and records any
// exit status, trap, sanitizer, execution, or standard output disagreements.
func classifyResult(ls []lane, src string, outcomes map[string]outcome, requireExecution bool) result {
	r := result{
		File:     src,
		Cells:    make(map[string]string, len(ls)),
		Outcomes: make(map[string]outcome, len(ls)),
	}
	hasC := false
	for _, l := range ls {
		if l.name == "c" {
			hasC = true
		}
		o := outcomes[l.name]
		r.Cells[l.name] = o.Status
		r.Outcomes[l.name] = o
		if o.CapturesStdout && o.StdoutSHA256 != "" {
			if r.StdoutSHA256 == nil {
				r.StdoutSHA256 = make(map[string]string, len(ls))
			}
			r.StdoutSHA256[l.name] = o.StdoutSHA256
		}
	}

	var refLane string
	if m := expectedExit.FindStringSubmatch(src); m != nil {
		r.Reference = m[1]
	} else if hasC {
		r.Reference = r.Cells["c"]
		refLane = "c"
	} else {
		for _, l := range ls {
			if isComparableStatus(r.Cells[l.name]) {
				r.Reference = r.Cells[l.name]
				refLane = l.name
				break
			}
		}
		if r.Reference == "" {
			for _, l := range ls {
				if !isNonExecutableCell(r.Cells[l.name]) {
					r.Reference = r.Cells[l.name]
					refLane = l.name
					break
				}
			}
		}
	}

	if !isComparableStatus(r.Reference) {
		if requireExecution {
			r.addDisagreement(disagreement{
				Lane:    "reference",
				Kind:    "reference",
				Got:     r.Reference,
				Message: fmt.Sprintf("missing executable reference (%s)", nonEmpty(r.Reference, "none")),
			})
			return r
		}
		// Even without a valid primary reference, catch disagreements among
		// lanes that did execute, and always fail on sanitizer reports.
		var peerLane string
		for _, l := range ls {
			if isComparableStatus(r.Cells[l.name]) {
				peerLane = l.name
				break
			}
		}
		if peerLane != "" {
			compareAgainstReference(&r, ls, r.Cells[peerLane], peerLane, false)
			return r
		}
		for _, l := range ls {
			if o := r.Outcomes[l.name]; o.Status == "sanitize" {
				r.addDisagreement(disagreement{
					Lane:    l.name,
					Kind:    "sanitize",
					Got:     o.Status,
					Message: fmt.Sprintf("%s reported %s", l.name, nonEmpty(o.Detail, "sanitizer error")),
				})
			}
		}
		return r
	}

	compareAgainstReference(&r, ls, r.Reference, refLane, requireExecution)
	return r
}

func compareAgainstReference(r *result, ls []lane, refStatus, refLane string, requireExecution bool) {
	stdoutRefLane := pickStdoutReferenceLane(ls, r.Outcomes, refStatus, refLane)
	for _, l := range ls {
		o := r.Outcomes[l.name]
		if !requireExecution && (l.run == nil || o.Status == "refuse" || o.Status == "-") {
			continue
		}
		if !agrees(refStatus, o.Status) {
			r.addDisagreement(statusDisagreement(l, o, refStatus, requireExecution))
			continue
		}
		if stdoutRefLane != "" && l.name != stdoutRefLane && isNumericStatus(o.Status) && o.CapturesStdout {
			refOut := r.Outcomes[stdoutRefLane]
			if msg, mismatch := compareStdout(stdoutRefLane, refOut, l.name, o); mismatch {
				r.addDisagreement(disagreement{
					Lane:     l.name,
					Kind:     "stdout",
					Expected: refOut.StdoutSHA256,
					Got:      o.StdoutSHA256,
					Message:  msg,
				})
			}
		}
	}
}

func pickStdoutReferenceLane(ls []lane, outcomes map[string]outcome, refStatus, refLane string) string {
	if !isNumericStatus(refStatus) {
		return ""
	}
	usable := func(name string) bool {
		if name == "" {
			return false
		}
		o, ok := outcomes[name]
		return ok && isNumericStatus(o.Status) && o.CapturesStdout && agrees(refStatus, o.Status)
	}
	if usable(refLane) {
		return refLane
	}
	if usable("c") {
		return "c"
	}
	for _, l := range ls {
		if usable(l.name) {
			return l.name
		}
	}
	return ""
}

func statusDisagreement(l lane, o outcome, refStatus string, requireExecution bool) disagreement {
	if requireExecution && (l.run == nil || o.Status == "refuse" || o.Status == "-") {
		return disagreement{
			Lane:     l.name,
			Kind:     "execution",
			Expected: refStatus,
			Got:      o.Status,
			Message:  fmt.Sprintf("%s did not execute (%s; expected %s)", l.name, o.Status, refStatus),
		}
	}
	if o.Status == "sanitize" {
		return disagreement{
			Lane:     l.name,
			Kind:     "sanitize",
			Expected: refStatus,
			Got:      o.Status,
			Message:  fmt.Sprintf("%s reported %s (expected %s)", l.name, nonEmpty(o.Detail, "sanitizer error"), refStatus),
		}
	}
	if o.Status == "trap" || refStatus == "trap" {
		return disagreement{
			Lane:     l.name,
			Kind:     "trap",
			Expected: refStatus,
			Got:      o.Status,
			Message:  fmt.Sprintf("%s status %s != expected %s%s", l.name, o.Status, refStatus, detailSuffix(o.Detail)),
		}
	}
	return disagreement{
		Lane:     l.name,
		Kind:     "exit",
		Expected: refStatus,
		Got:      o.Status,
		Message:  fmt.Sprintf("%s exit %s != expected %s%s", l.name, o.Status, refStatus, detailSuffix(o.Detail)),
	}
}

func compareStdout(refLane string, refOut outcome, laneName string, gotOut outcome) (string, bool) {
	if bytes.Equal(refOut.stdout, gotOut.stdout) && refOut.StdoutTruncated == gotOut.StdoutTruncated {
		return "", false
	}
	if bytes.Equal(refOut.stdout, gotOut.stdout) && refOut.StdoutTruncated != gotOut.StdoutTruncated {
		return fmt.Sprintf("%s stdout truncation mismatch vs %s (%s=%dB truncated=%v, %s=%dB truncated=%v)",
			laneName, refLane,
			laneName, len(gotOut.stdout), gotOut.StdoutTruncated,
			refLane, len(refOut.stdout), refOut.StdoutTruncated), true
	}
	n := min(len(refOut.stdout), len(gotOut.stdout))
	diffAt := n
	for i := 0; i < n; i++ {
		if refOut.stdout[i] != gotOut.stdout[i] {
			diffAt = i
			break
		}
	}
	return fmt.Sprintf("%s stdout differs from %s at byte %d (got %dB %s sha256=%s, want %dB %s sha256=%s)",
		laneName, refLane, diffAt,
		len(gotOut.stdout), previewBytes(gotOut.stdout, diffAt), shortHash(gotOut.StdoutSHA256),
		len(refOut.stdout), previewBytes(refOut.stdout, diffAt), shortHash(refOut.StdoutSHA256)), true
}

func previewBytes(b []byte, around int) string {
	const maxPreview = 32
	if len(b) <= maxPreview {
		return strconv.Quote(string(b))
	}
	start := max(0, around-8)
	if start+maxPreview > len(b) {
		start = len(b) - maxPreview
	}
	end := min(len(b), start+maxPreview)
	prefix, suffix := "", ""
	if start > 0 {
		prefix = "..."
	}
	if end < len(b) {
		suffix = "..."
	}
	return prefix + strconv.Quote(string(b[start:end])) + suffix
}

func shortHash(h string) string {
	if len(h) > 12 {
		return h[:12]
	}
	return h
}

func nonEmpty(s, fallback string) string {
	if s == "" {
		return fallback
	}
	return s
}

func detailSuffix(detail string) string {
	if detail == "" {
		return ""
	}
	return " (" + detail + ")"
}

// agrees says whether a lane's cell matches the reference. A diverging
// reference produces no value, so a lane that also produces none — it runs
// out of time, or exhausts a resource (a Wasm engine's call stack traps; a
// native stack overflow crashes) — agrees; a lane that returns a value
// where the reference diverges, traps where the reference exits normally (or
// vice versa), hits a sanitizer error, or returns another value, does not.
func agrees(reference, cell string) bool {
	if cell == "sanitize" || reference == "sanitize" {
		return false
	}
	if reference == "timeout" {
		return cell == "timeout" || cell == "trap" || cell == "crash"
	}
	return cell == reference
}

// corpus is the default program set: every file with a `main`.
func corpus(root string) ([]string, error) {
	var files []string
	add := func(pattern string) {
		matches, _ := filepath.Glob(filepath.Join(root, pattern))
		files = append(files, matches...)
	}
	add("golden/*_0_source.oak")
	add("examples/*.oak")
	err := filepath.WalkDir(filepath.Join(root, "compiler/testdata/syntax"), func(path string, d fs.DirEntry, err error) error {
		if err == nil && !d.IsDir() && strings.HasSuffix(path, ".oak") {
			files = append(files, path)
		}
		return err
	})
	var withMain []string
	for _, f := range files {
		text, readErr := os.ReadFile(f)
		if readErr == nil && declaresMain.Match(text) {
			withMain = append(withMain, f)
		}
	}
	sort.Strings(withMain)
	return withMain, err
}

func findEngine() []string {
	selected := os.Getenv("OAK_WASM_TEST_ENGINE")
	for _, name := range []string{"deno", "node"} {
		if selected != "" && selected != name {
			continue
		}
		path, err := exec.LookPath(name)
		if err != nil {
			continue
		}
		if name == "deno" {
			return []string{path, "run", "--allow-read"}
		}
		// A Node that cannot start (a broken install) is no engine.
		if exec.Command(path, "--version").Run() != nil {
			continue
		}
		return []string{path}
	}
	return nil
}

type config struct {
	oak              string
	jobs             int
	asJSON           bool
	keep             string
	timeout          time.Duration
	only             string
	require          string
	requireExecution bool
	files            []string
}

func runLanes(cfg config, stdout, stderr io.Writer) int {
	if cfg.jobs < 1 || cfg.timeout <= 0 {
		fmt.Fprintln(stderr, "--jobs and --timeout must be positive")
		return 2
	}

	work := cfg.keep
	if work == "" {
		dir, err := os.MkdirTemp("", "oak-lanes-")
		if err != nil {
			fmt.Fprintln(stderr, err)
			return 2
		}
		defer os.RemoveAll(dir)
		work = dir
	} else if err := os.MkdirAll(work, 0o755); err != nil {
		fmt.Fprintln(stderr, err)
		return 2
	}
	oakPath, err := filepath.Abs(cfg.oak)
	if err != nil {
		fmt.Fprintln(stderr, err)
		return 2
	}
	e := &env{oak: oakPath, work: work, timeout: cfg.timeout}
	if zig, err := exec.LookPath("zig"); err == nil {
		e.zig = zig
	}
	if engine := findEngine(); engine != nil {
		script := filepath.Join(work, "run.mjs")
		if err := os.WriteFile(script, runScript, 0o644); err == nil {
			e.engine = append(engine, script, "--json")
		}
	}
	files := cfg.files
	defaultCorpus := len(files) == 0
	if defaultCorpus {
		if files, err = corpus("."); err != nil {
			fmt.Fprintln(stderr, err)
			return 2
		}
	}

	if len(files) == 0 {
		fmt.Fprintln(stderr, "no programs in the lane corpus")
		return 2
	}
	ls, err := selectLanes(lanes(e), cfg.only)
	if err != nil {
		fmt.Fprintln(stderr, err)
		return 2
	}
	var required []string
	if cfg.require != "" {
		requiredLanes, err := selectLanes(ls, cfg.require)
		if err != nil {
			fmt.Fprintf(stderr, "--require: %v (among the selected lanes)\n", err)
			return 2
		}
		for _, l := range requiredLanes {
			required = append(required, l.name)
		}
	}
	results := make([]result, len(files))
	var wg sync.WaitGroup
	sem := make(chan struct{}, cfg.jobs)
	for i, f := range files {
		wg.Add(1)
		go func() {
			defer wg.Done()
			sem <- struct{}{}
			defer func() { <-sem }()
			// Parser and checker fixtures in the default syntax corpus promise
			// front-end admission only. Compare them when they run.
			frontendOnly := defaultCorpus && (strings.HasSuffix(f, ".parse.oak") || strings.HasSuffix(f, ".check.oak"))
			results[i] = evaluate(e, ls, f, cfg.requireExecution && !frontendOnly)
		}()
	}
	wg.Wait()

	disagreements := 0
	for _, r := range results {
		disagreements += len(r.Disagree)
	}
	if cfg.asJSON {
		enc := json.NewEncoder(stdout)
		enc.SetIndent("", "  ")
		_ = enc.Encode(results)
	} else {
		printTable(stdout, ls, results)
	}
	if disagreements > 0 {
		return 1
	}
	if unmet := unmetRequirements(required, results); len(unmet) != 0 {
		fmt.Fprintf(stderr, "required lanes ran no program here: %s (a missing Zig or Wasm engine, or every build refused)\n", strings.Join(unmet, ", "))
		return 2
	}
	return 0
}

func main() {
	oak := flag.String("oak", "build/oak", "the oak binary to test")
	jobs := flag.Int("jobs", max(1, runtime.NumCPU()/2), "programs evaluated at once")
	asJSON := flag.Bool("json", false, "print results as JSON")
	keep := flag.String("keep", "", "keep artifacts and logs under this directory")
	timeout := flag.Duration("timeout", 20*time.Second, "time limit for one program run")
	only := flag.String("lanes", "", "comma-separated lanes to run (default: standard matrix; optional: c-opt0, c-opt2, c-sanitize)")
	require := flag.String("require", "", "comma-separated lanes that must run at least one program here; a required lane that is unavailable or runs nothing fails the command")
	requireExecution := flag.Bool("require-execution", false, "require every selected lane to execute and match the reference for each executable fixture")
	flag.Parse()

	code := runLanes(config{
		oak:              *oak,
		jobs:             *jobs,
		asJSON:           *asJSON,
		keep:             *keep,
		timeout:          *timeout,
		only:             *only,
		require:          *require,
		requireExecution: *requireExecution,
		files:            flag.Args(),
	}, os.Stdout, os.Stderr)
	if code != 0 {
		os.Exit(code)
	}
}

func printTable(w io.Writer, ls []lane, results []result) {
	header := []string{"file", "ref"}
	for _, l := range ls {
		header = append(header, l.name)
	}
	fmt.Fprintln(w, strings.Join(header, "\t"))
	ran := map[string]int{}
	admitted := map[string]int{}
	var details []string
	for _, r := range results {
		row := []string{r.File, r.Reference}
		for _, l := range ls {
			cell := r.Cells[l.name]
			if cell != "refuse" && cell != "-" {
				admitted[l.name]++
			}
			if isNumericStatus(cell) {
				ran[l.name]++
			}
			row = append(row, cell)
		}
		if len(r.Disagree) > 0 {
			row = append(row, "DISAGREE:"+strings.Join(r.Disagree, ","))
			for _, d := range r.Disagreements {
				details = append(details, fmt.Sprintf("  %s: [%s] %s", r.File, d.Kind, d.Message))
			}
		}
		fmt.Fprintln(w, strings.Join(row, "\t"))
	}
	if len(details) > 0 {
		fmt.Fprintln(w, "\ndisagreements:")
		for _, line := range details {
			fmt.Fprintln(w, line)
		}
	}
	fmt.Fprintf(w, "\n%d programs\n", len(results))
	for _, l := range ls {
		fmt.Fprintf(w, "%-15s admitted %3d  ran %3d\n", l.name, admitted[l.name], ran[l.name])
	}
}
