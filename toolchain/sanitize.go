package toolchain

import (
	"fmt"
	"regexp"
	"slices"
	"strings"

	"github.com/SCKelemen/oak/target"
)

// Sanitizers (docs/spec/115-tooling.md section 1a): runtime checkers the C
// compiler instruments the emitted C with, from the LLVM compiler-rt
// runtimes. They are build flags in the sense of docs/spec/90-backend.md
// section 2b: they report what a program does wrong and change nothing a
// correct program means. docs/notes/sanitizers-2026-11.md records why Oak
// reuses these runtimes rather than writing its own.

// Sanitizer names one runtime checker, spelled as clang's -fsanitize= does.
type Sanitizer string

const (
	// Address finds out-of-bounds accesses, use after free, double free and
	// use of a returned frame (AddressSanitizer).
	Address Sanitizer = "address"
	// HWAddress is the tag-based AddressSanitizer of AArch64 Linux: the
	// pointer's top byte carries a tag (HWAddressSanitizer).
	HWAddress Sanitizer = "hwaddress"
	// Thread finds data races and lock-order inversions (ThreadSanitizer).
	Thread Sanitizer = "thread"
	// Memory finds reads of uninitialized memory (MemorySanitizer).
	Memory Sanitizer = "memory"
	// Leak finds memory never freed (LeakSanitizer).
	Leak Sanitizer = "leak"
	// Undefined finds C undefined behavior in the emitted C
	// (UndefinedBehaviorSanitizer): an emitter bug, or an unsafe
	// assumption a program broke.
	Undefined Sanitizer = "undefined"
	// Elision is Oak's own sanitizer, with no runtime: every element check
	// the checker proved unnecessary stays in the program, in every
	// backend (compiler.WithElisionAudit). A check that fails where the
	// plain build elided it is an unsound proof, a compiler bug.
	Elision Sanitizer = "elision"
)

// sanitizerOrder is the canonical order of a set: the flag spelling, the
// cache key and the diagnostics all use it.
var sanitizerOrder = []Sanitizer{Address, HWAddress, Thread, Memory, Leak, Undefined, Elision}

// exclusive are the sanitizers that each own the program's memory layout;
// at most one of them may instrument a program.
var exclusive = []Sanitizer{Address, HWAddress, Thread, Memory}

// DefaultSanitizers is the set a bare --sanitize selects.
var DefaultSanitizers = Sanitizers{Address, Undefined}

// Sanitizers is a set in canonical order, without repeats.
type Sanitizers []Sanitizer

// runtimeName is the name a report uses for each sanitizer.
var runtimeName = map[Sanitizer]string{
	Address:   "AddressSanitizer",
	HWAddress: "HWAddressSanitizer",
	Thread:    "ThreadSanitizer",
	Memory:    "MemorySanitizer",
	Leak:      "LeakSanitizer",
	Undefined: "UndefinedBehaviorSanitizer",
	Elision:   "the elision audit",
}

// ParseSanitizers reads a comma-separated list. The empty string is the
// bare flag: DefaultSanitizers.
func ParseSanitizers(text string) (Sanitizers, error) {
	text = strings.TrimSpace(text)
	if text == "" {
		return slices.Clone(DefaultSanitizers), nil
	}
	seen := map[Sanitizer]bool{}
	for _, part := range strings.Split(text, ",") {
		name := Sanitizer(strings.TrimSpace(part))
		if _, known := runtimeName[name]; !known {
			return nil, fmt.Errorf("unknown sanitizer %q (known: %s)", name, strings.Join(names(sanitizerOrder), ", "))
		}
		seen[name] = true
	}
	var set Sanitizers
	for _, name := range sanitizerOrder {
		if seen[name] {
			set = append(set, name)
		}
	}
	var owners []string
	for _, name := range exclusive {
		if seen[name] {
			owners = append(owners, string(name))
		}
	}
	if len(owners) > 1 {
		return nil, fmt.Errorf("%s cannot instrument one program together: each owns its memory layout; build once per sanitizer", strings.Join(owners, " and "))
	}
	if seen[Leak] && (seen[HWAddress] || seen[Thread] || seen[Memory]) {
		return nil, fmt.Errorf("leak combines only with address and undefined")
	}
	return set, nil
}

func names(list []Sanitizer) []string {
	out := make([]string, len(list))
	for i, name := range list {
		out[i] = string(name)
	}
	return out
}

// String is the canonical comma-separated spelling.
func (s Sanitizers) String() string { return strings.Join(names(s), ",") }

// Has reports whether the set contains name.
func (s Sanitizers) Has(name Sanitizer) bool { return slices.Contains(s, name) }

// Runtime is the set without Oak's own elision audit: the sanitizers the C
// compiler instruments the emitted C with, from compiler-rt.
func (s Sanitizers) Runtime() Sanitizers {
	var runtime Sanitizers
	for _, name := range s {
		if name != Elision {
			runtime = append(runtime, name)
		}
	}
	return runtime
}

// Instruments reports whether a sanitizer needs every body of the program
// instrumented to give true results: ThreadSanitizer misses the races of
// code it does not see, and MemorySanitizer reports the writes of such code
// as uninitialized reads. AddressSanitizer and UndefinedBehaviorSanitizer
// tolerate uninstrumented code (they only see less).
func (s Sanitizers) Instruments() bool { return s.Has(Thread) || s.Has(Memory) }

// hostSupport lists the sanitizers each host's C compiler runtime offers.
// Apple's toolchain ships no LeakSanitizer and no MemorySanitizer, and
// HWAddressSanitizer needs AArch64 Linux's tagged-address ABI.
func hostSupport(t target.Target) []Sanitizer {
	switch t.OS {
	case target.OSDarwin:
		return []Sanitizer{Address, Thread, Undefined}
	case target.OSLinux:
		switch t.Arch {
		case target.ArchArm64:
			return []Sanitizer{Address, HWAddress, Thread, Memory, Leak, Undefined}
		case target.ArchAmd64:
			return []Sanitizer{Address, Thread, Memory, Leak, Undefined}
		}
		return []Sanitizer{Address, Undefined}
	}
	return nil
}

// Trapping reports whether the set builds for t without a runtime:
// UndefinedBehaviorSanitizer in trap mode, the one sanitizer a foreign
// target, a freestanding image or a WASI module can carry.
func (s Sanitizers) Trapping(t target.Target) bool { return s.trappingFor(t, target.Host()) }

func (s Sanitizers) trappingFor(t, host target.Target) bool {
	return len(s.Runtime()) > 0 && t != host
}

// Check reports whether every sanitizer of the set is available for t,
// naming the ones that are when one is not.
func (s Sanitizers) Check(t target.Target) error { return s.checkFor(t, target.Host()) }

func (s Sanitizers) checkFor(t, host target.Target) error {
	// The elision audit is compiled in, so every target can carry it.
	s = s.Runtime()
	if len(s) == 0 {
		return nil
	}
	if t.CoreWasm() {
		return fmt.Errorf("%s emits Wasm directly, with no C for a sanitizer to instrument", t)
	}
	if t != host {
		for _, name := range s {
			if name != Undefined {
				return fmt.Errorf("%s needs the host target: its runtime is the host C compiler's; %s offers undefined, which traps without a runtime", name, t)
			}
		}
		return nil
	}
	offered := hostSupport(t)
	for _, name := range s {
		if !slices.Contains(offered, name) {
			return fmt.Errorf("%s (%s) is not available on %s; it offers %s", name, runtimeName[name], t, strings.Join(names(offered), ", "))
		}
	}
	return nil
}

// CompileFlags are the C compiler flags of the set for t, after the
// dialect's (SemanticFlags). Every report stops the program
// (-fno-sanitize-recover=all), frames stay walkable for the stack traces,
// and -fstrict-flex-arrays=3 makes UndefinedBehaviorSanitizer check an
// array that is a struct's last member, which is how the emitter writes
// owned arrays (the review's recipe, docs/notes/v1-review-2026-11/
// verify-redteam.md). Debug information comes from the caller, which also
// writes Oak line directives so reports name Oak lines.
func (s Sanitizers) CompileFlags(t target.Target) []string {
	return s.compileFlags(t, target.Host())
}

func (s Sanitizers) compileFlags(t, host target.Target) []string {
	s = s.Runtime()
	if len(s) == 0 {
		return nil
	}
	flags := []string{"-fsanitize=" + s.String(), "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"}
	if !s.trappingFor(t, host) {
		// A report names each Oak function and its line: no inlining, no
		// sibling calls, and OAK_INLINE (the emitter's forced-inline marker
		// for private leaf helpers) without always_inline.
		flags = append(flags, "-fno-inline", "-fno-optimize-sibling-calls", "-DOAK_INLINE=extern inline")
	}
	if s.Has(Undefined) {
		flags = append(flags, "-fstrict-flex-arrays=3")
	}
	if s.trappingFor(t, host) {
		flags = append(flags, "-fsanitize-trap=undefined")
	}
	if s.Has(Memory) {
		flags = append(flags, "-fsanitize-memory-track-origins=2")
	}
	return flags
}

// runtimeOptions are the defaults of each runtime's options variable: stop
// at the first report and exit (abort_on_error=0 keeps Apple's crash
// reporter out of it, so a report exits with the runtime's status on every
// host), and the checks that cost little and find the most. Leak detection
// is off unless leak is selected: a leak is not undefined behavior, and
// only some hosts can detect one.
func (s Sanitizers) runtimeOptions(t, host target.Target) [][2]string {
	var out [][2]string
	if s.Has(Address) {
		leaks := "0"
		if s.Has(Leak) {
			leaks = "1"
		}
		out = append(out, [2]string{"ASAN_OPTIONS", "abort_on_error=0:halt_on_error=1:detect_stack_use_after_return=1:strict_string_checks=1:check_initialization_order=1:detect_leaks=" + leaks})
	} else if s.Has(Leak) {
		out = append(out, [2]string{"LSAN_OPTIONS", "abort_on_error=0"})
	}
	if s.Has(HWAddress) {
		out = append(out, [2]string{"HWASAN_OPTIONS", "abort_on_error=0:halt_on_error=1"})
	}
	if s.Has(Thread) {
		out = append(out, [2]string{"TSAN_OPTIONS", "abort_on_error=0:halt_on_error=1:second_deadlock_stack=1"})
	}
	if s.Has(Memory) {
		out = append(out, [2]string{"MSAN_OPTIONS", "abort_on_error=0:halt_on_error=1:poison_in_dtor=1"})
	}
	if s.Has(Undefined) && !s.trappingFor(t, host) {
		out = append(out, [2]string{"UBSAN_OPTIONS", "abort_on_error=0:halt_on_error=1:print_stacktrace=1"})
	}
	return out
}

// Environment returns environ with the runtime option defaults added for
// every variable environ does not already set: the user's own options
// always win.
func (s Sanitizers) Environment(t target.Target, environ []string) []string {
	return s.environment(t, target.Host(), environ)
}

func (s Sanitizers) environment(t, host target.Target, environ []string) []string {
	out := slices.Clone(environ)
	if s.trappingFor(t, host) {
		return out // trap mode has no runtime to configure
	}
	for _, option := range s.runtimeOptions(t, host) {
		set := false
		for _, entry := range environ {
			if strings.HasPrefix(entry, option[0]+"=") {
				set = true
				break
			}
		}
		if !set {
			out = append(out, option[0]+"="+option[1])
		}
	}
	return out
}

// sanitizerReport matches the first line of a report from any of the
// runtimes: AddressSanitizer, LeakSanitizer and HWAddressSanitizer print
// "ERROR: <name>:", ThreadSanitizer and MemorySanitizer "WARNING: <name>:",
// UndefinedBehaviorSanitizer "runtime error:", and every runtime ends with
// "SUMMARY: <name>:".
var sanitizerReport = regexp.MustCompile(`(?:ERROR|WARNING|SUMMARY): (\w+Sanitizer)\b|runtime error:`)

// ReportedBy reports whether line belongs to a sanitizer report, and which
// runtime wrote it ("UndefinedBehaviorSanitizer" for a bare "runtime
// error:" line).
func ReportedBy(line string) (string, bool) {
	match := sanitizerReport.FindStringSubmatch(line)
	if match == nil {
		return "", false
	}
	if match[1] == "" {
		return runtimeName[Undefined], true
	}
	return match[1], true
}
