package testrunner

import (
	"crypto/sha256"
	"fmt"
	"os"
	"strings"
)

// EmitFuzzHarness exports the checked C translation unit with a libFuzzer
// entry point. Clang instruments the production implementation itself.
// Test code must reset all state on every invocation: libFuzzer is persistent.
func EmitFuzzHarness(pkg Package, test Test, maxBytes int) (string, error) {
	return emitFuzzHarness(pkg, test, maxBytes, nil)
}

func emitFuzzHarness(pkg Package, test Test, maxBytes int, adapter *nativeAdapter) (string, error) {
	if test.Kind != "fuzz" || !cIdentifier.MatchString(test.Name) || maxBytes < 0 || maxBytes > 1<<20 {
		return "", fmt.Errorf("invalid fuzz harness target")
	}
	// The harness and the program share one C file, and the harness calls
	// the host by name (longjmp, abort). An export may not define a
	// function the harness calls, so the compilation is handed the file's
	// text without the unit (compiler.WithHarness; docs/spec/92-ffi.md
	// section 2.9.3). harness writes the file around the unit it is given.
	var links strings.Builder
	if inputs, err := packageCompilation(pkg, adapter).LinkInputs(); err == nil {
		for _, input := range inputs {
			fmt.Fprintf(&links, "/* oak.mod %s: %s %s; link it explicitly when compiling this export. */\n", input.Module, input.Kind, input.Path)
		}
	}
	harness := func(generated string) string {
		var out strings.Builder
		fmt.Fprintf(&out, "#define OAK_COMMAND_LIMIT %d\n", min(commandLimit, maxBytes/commandWidth))
		out.WriteString(links.String())
		if adapter != nil {
			fmt.Fprintf(&out, "/* Trusted adapter manifest identity SHA-256: %x; link its pinned objects explicitly. */\n", sha256.Sum256([]byte(adapter.identity)))
		}
		out.WriteString(`#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <stdio.h>
#include <setjmp.h>
static jmp_buf oak_fuzz_discard;
void oak_test_host_fail(uint32_t id) {
 fprintf(stderr, "Oak invariant %u failed\n", (unsigned)id);
 abort();
}
void oak_test_host_fail_values(uint32_t id, uint64_t got, uint64_t want, uint32_t kind) {
 if (kind & 4u) fprintf(stderr, "Oak invariant %u failed: got %s, want %s%s\n", (unsigned)id, got ? "true" : "false", (kind & 1u) ? "anything but " : "", want ? "true" : "false");
 else if (kind & 2u) fprintf(stderr, "Oak invariant %u failed: got %lld, want %s%lld\n", (unsigned)id, (long long)got, (kind & 1u) ? "anything but " : "", (long long)want);
 else fprintf(stderr, "Oak invariant %u failed: got %llu, want %s%llu\n", (unsigned)id, (unsigned long long)got, (kind & 1u) ? "anything but " : "", (unsigned long long)want);
 abort();
}
void oak_test_host_liveness(uint32_t id) {
 fprintf(stderr, "Oak liveness check %u failed\n", (unsigned)id);
 abort();
}
void oak_test_host_discard(void) { longjmp(oak_fuzz_discard, 1); }
void oak_test_host_classify(uint32_t id) { (void)id; }
void oak_test_host_trace(uint32_t id, uint64_t a, uint64_t b) { (void)id; (void)a; (void)b; }
uint32_t oak_test_host_command_limit(void) { return OAK_COMMAND_LIMIT; }
void oak_test_host_command(uint32_t kind, uint32_t target, uint32_t value) { (void)kind; (void)target; (void)value; abort(); }
#define main oak_fuzz_application_entry
`)
		out.WriteString(generated)
		out.WriteString("\n#undef main\n")
		fmt.Fprintf(&out, `int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
 if (size > %d) return 0;
 if (setjmp(oak_fuzz_discard)) return 0;
 %s((oak_view_u8){data, (u32)size});
 return 0;
}
`, maxBytes, pkg.symbol(test.Name))
		return out.String()
	}
	generated, err := packageCompilation(pkg, adapter).WithHarness(harness("")).EmitC().Get()
	if err != nil {
		return "", err
	}
	return harness(generated), nil
}

func writeHarness(path, content string) error {
	// O_EXCL prevents an export from destroying an existing source file.
	f, err := os.OpenFile(path, os.O_WRONLY|os.O_CREATE|os.O_EXCL, 0644)
	if err != nil {
		return err
	}
	if _, err := f.WriteString(content); err != nil {
		f.Close()
		os.Remove(path)
		return err
	}
	return f.Close()
}
