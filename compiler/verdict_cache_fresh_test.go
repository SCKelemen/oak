package compiler

import (
	"encoding/json"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/diagnostic"
)

// verdictTallyConfigured builds verdictRootProgram with configure and
// returns the verdict cache's tally, the semantic model, and standard error.
func verdictTallyConfigured(t *testing.T, configure func(Compilation) Compilation) (fromCache, verified int, model *SemanticModel, stderr string) {
	t.Helper()
	saved := os.Stderr
	reader, writer, err := os.Pipe()
	if err != nil {
		t.Fatal(err)
	}
	written := make(chan string, 1)
	go func() {
		out, _ := io.ReadAll(reader)
		written <- string(out)
	}()
	os.Stderr = writer
	comp := New().WithSource("root.oak", verdictRootProgram).WithNativeBodies().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
		if d.Source != "native" {
			return
		}
		fmt.Sscanf(d.Message, "native backend: %d of %d verdicts from the verdict cache", &fromCache, &verified)
	})
	comp = configure(comp)
	model, err = comp.Check().Get()
	os.Stderr = saved
	writer.Close()
	stderr = <-written
	if err != nil {
		t.Fatalf("compile: %v\n%s", err, stderr)
	}
	if verified == 0 {
		t.Fatalf("the build judged no body:\n%s", stderr)
	}
	return fromCache, verified, model, stderr
}

// rewriteVerdicts plants message in every cached verdict, and when kind is
// non-nil the verdict kind, keeping the key, dependency, and rule fields a
// real entry carries. It returns the files.
func rewriteVerdicts(t *testing.T, dir, message string, kind *asm.VerdictKind) []string {
	t.Helper()
	files := verdictFiles(t, dir)
	if len(files) == 0 {
		t.Fatalf("no cached verdicts in %s", dir)
	}
	for _, path := range files {
		data, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		var stored storedVerdict
		if err := json.Unmarshal(data, &stored); err != nil {
			t.Fatal(err)
		}
		stored.Message = message
		if kind != nil {
			stored.Kind = *kind
			// Only a proven verdict may carry system effects, and none
			// of the forged ones needs them.
			stored.SystemEffects = []string{}
		}
		if stored.Callees == nil {
			stored.Callees = []string{}
		}
		if stored.Rules == nil {
			stored.Rules = []string{}
		}
		out, err := json.Marshal(stored)
		if err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, out, 0o600); err != nil {
			t.Fatal(err)
		}
	}
	return files
}

func verdictMessages(verdicts map[string]asm.Verdict, message string) int {
	count := 0
	for _, verdict := range verdicts {
		if verdict.Message == message {
			count++
		}
	}
	return count
}

func cachedVerdictMessage(t *testing.T, path string) string {
	t.Helper()
	data, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	var stored storedVerdict
	if err := json.Unmarshal(data, &stored); err != nil {
		t.Fatal(err)
	}
	return stored.Message
}

// --verify-fresh does not take a forged verdict, and republishes the
// verdicts it computes, so a later ordinary build no longer reads the
// forged entry (compiler/verdict_cache.go).
func TestVerifyFreshReplacesForgedVerdicts(t *testing.T) {
	requireArm64Host(t)
	verdictCacheEnvironment(t)
	t.Setenv("OAKCACHE", t.TempDir())
	dir := filepath.Join(os.Getenv("OAKCACHE"), "proof", "verdict")

	cold, total, _, _ := verdictTallyConfigured(t, func(comp Compilation) Compilation { return comp })
	if cold != 0 || total == 0 {
		t.Fatalf("a cold build took %d of %d verdicts from the cache", cold, total)
	}
	warm, again, _, _ := verdictTallyConfigured(t, func(comp Compilation) Compilation { return comp })
	if warm != total || again != total {
		t.Fatalf("a warm build took %d of %d verdicts from the cache", warm, again)
	}
	files := rewriteVerdicts(t, dir, "forged verdict", nil)
	// A valid forged entry under a key no build asks for must not survive
	// the fresh run either.
	decoyKey := fmt.Sprintf("%064x", 1)
	decoy := filepath.Join(dir, decoyKey+".verdict")
	data, err := os.ReadFile(files[0])
	if err != nil {
		t.Fatal(err)
	}
	var decoyVerdict storedVerdict
	if err := json.Unmarshal(data, &decoyVerdict); err != nil {
		t.Fatal(err)
	}
	decoyVerdict.Key = decoyKey
	data, err = json.Marshal(decoyVerdict)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(decoy, data, 0o600); err != nil {
		t.Fatal(err)
	}

	// An ordinary build would take the forged entries as they are.
	hits, _, model, _ := verdictTallyConfigured(t, func(comp Compilation) Compilation { return comp })
	if hits != total || verdictMessages(model.NativeVerdicts, "forged verdict") == 0 {
		t.Fatalf("the forged entries were not exercised: %d of %d from the cache, %d forged messages", hits, total, verdictMessages(model.NativeVerdicts, "forged verdict"))
	}

	fresh, freshTotal, model, _ := verdictTallyConfigured(t, func(comp Compilation) Compilation { return comp.WithVerifyFresh() })
	if fresh != 0 || freshTotal != total {
		t.Fatalf("--verify-fresh took %d of %d verdicts from the cache", fresh, freshTotal)
	}
	if got := verdictMessages(model.NativeVerdicts, "forged verdict"); got != 0 {
		t.Fatalf("--verify-fresh used %d forged verdicts", got)
	}
	for _, path := range verdictFiles(t, dir) {
		if message := cachedVerdictMessage(t, path); message == "forged verdict" {
			t.Fatalf("--verify-fresh left the forged entry %s", path)
		}
	}
	if _, err := os.Stat(decoy); !os.IsNotExist(err) {
		t.Fatalf("--verify-fresh left the forged decoy entry: %v", err)
	}

	// The ordinary build that follows uses the fresh verdicts.
	hits, _, model, _ = verdictTallyConfigured(t, func(comp Compilation) Compilation { return comp })
	if hits != total || verdictMessages(model.NativeVerdicts, "forged verdict") != 0 {
		t.Fatalf("after --verify-fresh: %d of %d from the cache, %d forged messages", hits, total, verdictMessages(model.NativeVerdicts, "forged verdict"))
	}
}

// --verified is cache-independent: it neither reads nor writes verdict
// entries, even when every entry was forged to say proven. The build's
// verdicts are its own.
func TestVerifiedProfileDoesNotReadOrWriteVerdictCache(t *testing.T) {
	requireArm64Host(t)
	verdictCacheEnvironment(t)
	t.Setenv("OAKCACHE", t.TempDir())
	dir := filepath.Join(os.Getenv("OAKCACHE"), "proof", "verdict")

	cold, total, _, _ := verdictTallyConfigured(t, func(comp Compilation) Compilation { return comp })
	if cold != 0 || total == 0 {
		t.Fatalf("a cold build took %d of %d verdicts from the cache", cold, total)
	}
	proven := asm.VerdictProven
	files := rewriteVerdicts(t, dir, "forged verdict", &proven)

	verified, verifiedTotal, model, _ := verdictTallyConfigured(t, func(comp Compilation) Compilation {
		return comp.WithVerifiedProfile()
	})
	if verified != 0 || verifiedTotal != total {
		t.Fatalf("--verified took %d of %d verdicts from the cache", verified, verifiedTotal)
	}
	if got := verdictMessages(model.NativeVerdicts, "forged verdict"); got != 0 {
		t.Fatalf("--verified used %d forged verdicts", got)
	}
	for _, path := range files {
		if message := cachedVerdictMessage(t, path); message != "forged verdict" {
			t.Fatalf("--verified rewrote the cache entry %s", path)
		}
	}
}
