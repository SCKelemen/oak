package gpu

import (
	"context"
	"strings"
	"testing"
)

// The runner builds from the system C compiler and the Metal framework and
// finds a device; a source that does not compile is reported with the
// driver's message.
func TestRunnerProbeAndCheck(t *testing.T) {
	if reason := Available(); reason != "" {
		t.Skip(reason)
	}
	name, err := Device()
	if err != nil || name == "" {
		t.Fatalf("device: %q %v", name, err)
	}
	// The probe says the language version on standard error; its standard
	// output is the name and nothing else.
	if strings.ContainsAny(name, "\r\n") || strings.Contains(name, "language") {
		t.Fatalf("the device's name holds more than the name: %q", name)
	}
	// The tree's own runner says which language its framework compiles
	// at, and the runner is available only where that is enough.
	if language == "" || LanguageReason(language) != "" {
		t.Fatalf("the runner's probe said the language version %q", language)
	}
	ctx := context.Background()
	good := "#include <metal_stdlib>\nusing namespace metal;\nkernel void k(device float* y [[buffer(0)]], uint gid [[thread_position_in_grid]]) { y[gid] = 1.0f; }\n"
	if err := Check(ctx, good); err != nil {
		t.Fatalf("a valid kernel must compile on the device: %v", err)
	}
	bad := "#include <metal_stdlib>\nkernel void k(device float* y [[buffer(0)]]) { y[0] = undefined_symbol; }\n"
	if err := Check(ctx, bad); err == nil {
		t.Fatal("an invalid kernel must be reported")
	}
}

// The emitted kernels need a language version (metal.LanguageVersion), and
// a system whose framework compiles at an older one is refused by name,
// with no device asked.
func TestLanguageVersionIsHeldWithoutADevice(t *testing.T) {
	for _, reported := range []string{"2.2", "2.3", "2.10", "3.0", "4.0", "4.1", "10.0", " 4.0\n"} {
		if reason := LanguageReason(reported); reason != "" {
			t.Errorf("language version %q is refused: %s", reported, reason)
		}
	}
	for _, reported := range []string{"1.0", "1.2", "2.0", "2.1", "0.0", "", "4", "four.zero", "2.x"} {
		if reason := LanguageReason(reported); reason == "" {
			t.Errorf("language version %q is taken, and the emitted kernels need 2.2", reported)
		}
	}
	// The version is read from the probe's lines in either order. A probe
	// that says none is told apart from one that says a version no one
	// can read: the first is no runner of this source and is taken as it
	// is, the second is refused.
	for output, want := range map[string]string{
		"A Device\noak_metal_run: language 4.0\n": "4.0",
		"oak_metal_run: language 2.1\nA Device\n": "2.1",
		"A Device\noak_metal_run: language \n":    "",
	} {
		if got, said := probedLanguage(output); !said || got != want {
			t.Errorf("the probe %q is read as language %q (said: %v), want %q", output, got, said, want)
		}
	}
	for _, output := range []string{"A Device\n", "language 4.0\n", ""} {
		if got, said := probedLanguage(output); said {
			t.Errorf("the probe %q is read as saying the language version %q", output, got)
		}
	}
	// The runner of this tree says its language version at every probe.
	if !strings.Contains(runnerSource, `"oak_metal_run: language %lu.%lu\n"`) {
		t.Error("the runner's source does not print its language version where it is probed")
	}
}
