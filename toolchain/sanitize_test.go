package toolchain

import (
	"slices"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/target"
)

func TestParseSanitizers(t *testing.T) {
	for _, tc := range []struct {
		text, want, err string
	}{
		{text: "", want: "address,undefined"},
		{text: "undefined,address", want: "address,undefined"},
		{text: "thread", want: "thread"},
		{text: " thread , undefined ", want: "thread,undefined"},
		{text: "address,leak", want: "address,leak"},
		{text: "address,address", want: "address"},
		{text: "memory,undefined", want: "memory,undefined"},
		{text: "hwaddress", want: "hwaddress"},
		{text: "adress", err: `unknown sanitizer "adress"`},
		{text: "address,thread", err: "address and thread cannot instrument one program together"},
		{text: "thread,memory", err: "thread and memory cannot"},
		{text: "hwaddress,address", err: "address and hwaddress cannot"},
		{text: "thread,leak", err: "leak combines only with address and undefined"},
		{text: "address,", err: `unknown sanitizer ""`},
	} {
		got, err := ParseSanitizers(tc.text)
		if tc.err != "" {
			if err == nil || !strings.Contains(err.Error(), tc.err) {
				t.Errorf("%q: got %v, %v; want error containing %q", tc.text, got, err, tc.err)
			}
			continue
		}
		if err != nil || got.String() != tc.want {
			t.Errorf("%q: got %q, %v; want %q", tc.text, got, err, tc.want)
		}
	}
}

func TestSanitizerAvailability(t *testing.T) {
	darwin := target.Target{OS: target.OSDarwin, Arch: target.ArchArm64}
	linuxArm := target.Target{OS: target.OSLinux, Arch: target.ArchArm64}
	linuxAmd := target.Target{OS: target.OSLinux, Arch: target.ArchAmd64}
	for _, tc := range []struct {
		host target.Target
		set  string
		err  string
	}{
		{darwin, "address,undefined", ""},
		{darwin, "thread", ""},
		{darwin, "memory", "memory (MemorySanitizer) is not available on darwin/arm64; it offers address, thread, undefined"},
		{darwin, "leak", "leak (LeakSanitizer) is not available on darwin/arm64"},
		{darwin, "hwaddress", "hwaddress (HWAddressSanitizer) is not available on darwin/arm64"},
		{linuxArm, "memory,undefined", ""},
		{linuxArm, "hwaddress,undefined", ""},
		{linuxArm, "address,leak", ""},
		{linuxAmd, "memory", ""},
		{linuxAmd, "hwaddress", "not available on linux/amd64"},
	} {
		set, err := ParseSanitizers(tc.set)
		if err != nil {
			t.Fatalf("%s: %v", tc.set, err)
		}
		got := set.checkFor(tc.host, tc.host)
		if tc.err == "" && got != nil || tc.err != "" && (got == nil || !strings.Contains(got.Error(), tc.err)) {
			t.Errorf("%s on %s: got %v, want %q", tc.set, tc.host, got, tc.err)
		}
	}
}

func TestForeignTargetsTrapUndefinedOnly(t *testing.T) {
	host := target.Target{OS: target.OSDarwin, Arch: target.ArchArm64}
	for _, foreign := range []target.Target{
		{OS: target.OSLinux, Arch: target.ArchRiscv64},
		{OS: target.OSFreestanding, Arch: target.ArchArm64},
		{OS: target.OSWasip1, Arch: target.ArchWasm32},
	} {
		undefined := Sanitizers{Undefined}
		if err := undefined.checkFor(foreign, host); err != nil {
			t.Errorf("undefined for %s: %v", foreign, err)
		}
		flags := undefined.compileFlags(foreign, host)
		if !slices.Contains(flags, "-fsanitize-trap=undefined") {
			t.Errorf("undefined for %s does not trap: %q", foreign, flags)
		}
		if env := undefined.environment(foreign, host, nil); len(env) != 0 {
			t.Errorf("trap mode sets runtime options for %s: %q", foreign, env)
		}
		address := Sanitizers{Address}
		if err := address.checkFor(foreign, host); err == nil || !strings.Contains(err.Error(), "needs the host target") {
			t.Errorf("address for %s: got %v", foreign, err)
		}
	}
	wasm := target.Target{OS: target.OSCore, Arch: target.ArchWasm32}
	if err := (Sanitizers{Undefined}).checkFor(wasm, host); err == nil || !strings.Contains(err.Error(), "no C for a sanitizer") {
		t.Errorf("core/wasm32: got %v", err)
	}
}

func TestSanitizerCompileFlags(t *testing.T) {
	host := target.Target{OS: target.OSLinux, Arch: target.ArchArm64}
	for _, tc := range []struct {
		set  string
		want []string
	}{
		{"", []string{"-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer", "-fno-inline", "-fno-optimize-sibling-calls", "-DOAK_INLINE=extern inline", "-fstrict-flex-arrays=3"}},
		{"thread", []string{"-fsanitize=thread", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer", "-fno-inline", "-fno-optimize-sibling-calls", "-DOAK_INLINE=extern inline"}},
		{"memory", []string{"-fsanitize=memory", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer", "-fno-inline", "-fno-optimize-sibling-calls", "-DOAK_INLINE=extern inline", "-fsanitize-memory-track-origins=2"}},
	} {
		set, _ := ParseSanitizers(tc.set)
		if got := set.compileFlags(host, host); !slices.Equal(got, tc.want) {
			t.Errorf("%q: got %q, want %q", tc.set, got, tc.want)
		}
	}
	if got := Sanitizers(nil).compileFlags(host, host); got != nil {
		t.Errorf("no sanitizers: got %q", got)
	}
}

func TestSanitizerEnvironmentKeepsTheUsersOptions(t *testing.T) {
	host := target.Target{OS: target.OSDarwin, Arch: target.ArchArm64}
	set, _ := ParseSanitizers("address,undefined")
	env := set.environment(host, host, []string{"PATH=/bin", "UBSAN_OPTIONS=print_stacktrace=0"})
	var asan string
	for _, entry := range env {
		if value, ok := strings.CutPrefix(entry, "ASAN_OPTIONS="); ok {
			asan = value
		}
	}
	if !strings.Contains(asan, "halt_on_error=1") || !strings.Contains(asan, "detect_leaks=0") || !strings.Contains(asan, "abort_on_error=0") {
		t.Errorf("ASAN_OPTIONS default %q", asan)
	}
	if n := slices.IndexFunc(env, func(e string) bool { return strings.HasPrefix(e, "UBSAN_OPTIONS=") }); env[n] != "UBSAN_OPTIONS=print_stacktrace=0" || slices.ContainsFunc(env[n+1:], func(e string) bool { return strings.HasPrefix(e, "UBSAN_OPTIONS=") }) {
		t.Errorf("the user's UBSAN_OPTIONS was not kept alone: %q", env)
	}
	leaks, _ := ParseSanitizers("address,leak")
	for _, entry := range leaks.environment(host, host, nil) {
		if strings.HasPrefix(entry, "ASAN_OPTIONS=") && !strings.Contains(entry, "detect_leaks=1") {
			t.Errorf("leak did not turn leak detection on: %q", entry)
		}
	}
}

func TestReportedBy(t *testing.T) {
	for line, want := range map[string]string{
		"==4242==ERROR: AddressSanitizer: heap-buffer-overflow on address 0x6020":  "AddressSanitizer",
		"WARNING: ThreadSanitizer: data race (pid=7)":                              "ThreadSanitizer",
		"==9==WARNING: MemorySanitizer: use-of-uninitialized-value":                "MemorySanitizer",
		"program.c:339:10: runtime error: load of address 0x6020000000f6":          "UndefinedBehaviorSanitizer",
		"SUMMARY: UndefinedBehaviorSanitizer: undefined-behavior program.c:339:10": "UndefinedBehaviorSanitizer",
		"==1==ERROR: LeakSanitizer: detected memory leaks":                         "LeakSanitizer",
	} {
		if got, ok := ReportedBy(line); !ok || got != want {
			t.Errorf("%q: got %q, %v; want %q", line, got, ok, want)
		}
	}
	for _, line := range []string{"hello", "oak: assertion failed at main.oak:3", "the sanitizer is off"} {
		if got, ok := ReportedBy(line); ok {
			t.Errorf("%q reported by %q", line, got)
		}
	}
}

// The elision audit is Oak's own sanitizer: compiled in, so it combines
// with every runtime sanitizer, needs no C flag, and every target carries
// it, core/wasm32 and foreign targets included.
func TestElisionAudit(t *testing.T) {
	set, err := ParseSanitizers("elision,address")
	if err != nil || set.String() != "address,elision" {
		t.Fatalf("got %q, %v", set, err)
	}
	if got := set.Runtime().String(); got != "address" {
		t.Errorf("runtime subset %q", got)
	}
	host := target.Target{OS: target.OSDarwin, Arch: target.ArchArm64}
	flags := set.compileFlags(host, host)
	if !slices.Contains(flags, "-fsanitize=address") || slices.ContainsFunc(flags, func(f string) bool { return strings.Contains(f, "elision") }) {
		t.Errorf("flags %q", flags)
	}
	alone := Sanitizers{Elision}
	if flags := alone.compileFlags(host, host); flags != nil {
		t.Errorf("the audit alone passes C flags: %q", flags)
	}
	for _, other := range []target.Target{
		{OS: target.OSCore, Arch: target.ArchWasm32},
		{OS: target.OSFreestanding, Arch: target.ArchRiscv64},
		{OS: target.OSLinux, Arch: target.ArchAmd64},
	} {
		if err := alone.checkFor(other, host); err != nil {
			t.Errorf("elision for %s: %v", other, err)
		}
		if alone.trappingFor(other, host) {
			t.Errorf("elision alone traps for %s", other)
		}
	}
	if env := alone.environment(host, host, nil); len(env) != 0 {
		t.Errorf("the audit sets runtime options: %q", env)
	}
}
