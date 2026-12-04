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
	// The probe prints the language version on a line after the name;
	// the name is the first line alone.
	if strings.ContainsAny(name, "\r\n") {
		t.Fatalf("the device's name holds more than its line: %q", name)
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
}
