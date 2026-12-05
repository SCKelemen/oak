package main

import (
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/internal/invariantplaces"
)

// The commands that read a protocol's invariants read the ones the
// prover reads, in both of its modes (library request D105).
//
// A theorem over a protocol's state and data is the protocol's invariant
// wherever it stands (docs/spec/125-verification.md section 2a). The rows
// place it in every place a program can state it
// (internal/invariantplaces): beside the protocol, in another file or a
// test file of its package, in the package that encloses or imports its
// own, in a module beside it, in another package, each for a protocol of
// the root, of a nested module and of a package in a directory. For each
// row's program, given to each command as one argument:
//
//   - `oak prove`, with the solver written in Oak and with `--solver go`,
//     decides the theorem as the invariant: refuted at a reachable state
//     in the half whose program breaks it, decided by its base and step in
//     the half that keeps it;
//   - `oak prove --explore` says the same of it on the reachable states;
//   - `oak protocol --tla --cfg` states it in the module and lists it in
//     the configuration.
//
// The command that writes the module read the parsed file alone, and in
// eleven of the rows wrote a module without the invariant or refused the
// file, where the prover and the explorer, which read the elaborated
// program, decided it. The module, its conformance and a model checker's
// verdict on it are held row by row in internal/protocolcmd, and the
// language server's lens in lsp/server; this test holds the commands to
// one another, the explorer among them, whose own reader of a protocol's
// theorems is not the compiler's.
//
// The explorer builds a program for each run: it is asked of every row in
// the half whose program breaks the invariant, where a reader that missed
// the theorem would say the protocol's states were explored and nothing
// was refuted, and of one row for each place of the protocol in the half
// that keeps it.
func TestTheCommandsReadTheInvariantsTheProverReads(t *testing.T) {
	row := regexp.MustCompile(`(?m)^(\w+)\s+(?:\S+__)?` + invariantplaces.Theorem + `: (.*)$`)
	exploredKept := map[string]bool{"R-file": true, "N-root": true, "D-root-sel": true}
	for _, half := range []struct {
		name   string
		broken bool
	}{{"broken", true}, {"kept", false}} {
		for _, placed := range invariantplaces.Rows(half.broken) {
			if !placed.Checks {
				// No program: the prover reads nothing of it.
				continue
			}
			t.Run(placed.Name+"/"+half.name, func(t *testing.T) {
				dir := t.TempDir()
				for name, text := range placed.Files {
					path := filepath.Join(dir, filepath.FromSlash(name))
					if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
						t.Fatal(err)
					}
					if err := os.WriteFile(path, []byte(text), 0o644); err != nil {
						t.Fatal(err)
					}
				}
				target := filepath.Join(dir, filepath.FromSlash(placed.Target))
				status, exit := "decided", 0
				if half.broken {
					status, exit = "refuted", 1
				}
				for _, mode := range [][]string{{"prove"}, {"prove", "--solver", "go"}} {
					code, text := oak(t, append(mode, target)...)
					said := row.FindStringSubmatch(text)
					if code != exit || said == nil || said[1] != status || !strings.HasPrefix(said[2], "invariant") {
						t.Errorf("oak %s: exit %d, want %d and the theorem %s as the invariant:\n%s", strings.Join(mode, " "), code, exit, status, text)
					}
				}
				if half.broken || exploredKept[placed.Name] {
					code, text := oak(t, "prove", "--explore", target)
					said := row.FindStringSubmatch(text)
					want := "holds on all "
					if half.broken {
						want = "invariant "
					}
					if code != exit || said == nil || said[1] != status || !strings.HasPrefix(said[2], want) {
						t.Errorf("oak prove --explore: exit %d, want %d and the theorem %s on the reachable states:\n%s", code, exit, status, text)
					}
				}
				module, config := filepath.Join(dir, "Gate.tla"), filepath.Join(dir, "Gate.cfg")
				if code, text := oak(t, "protocol", "--tla", placed.Protocol, "-o", module, "--cfg", config, target); code != 0 || text != "" {
					t.Fatalf("oak protocol --tla %s: exit %d, %q", placed.Protocol, code, text)
				}
				for file, line := range map[string]string{module: "Invariant_" + invariantplaces.Theorem + " ==\n", config: "INVARIANT Invariant_" + invariantplaces.Theorem + "\n"} {
					written, err := os.ReadFile(file)
					if err != nil {
						t.Fatal(err)
					}
					if !strings.Contains(string(written), line) {
						t.Errorf("%s does not state the invariant the prover decides:\n%s", filepath.Base(file), written)
					}
				}
			})
		}
	}
}
