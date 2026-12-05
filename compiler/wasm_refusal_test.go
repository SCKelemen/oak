package compiler

import (
	"errors"
	"os"
	"regexp"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/regressions"
	"github.com/SCKelemen/oak/target"
)

// wasmRefusalOf builds the file for core/wasm32 and returns the one
// diagnostic of the lane's refusal, or nil when the module is built or the
// checker refuses the program.
func wasmRefusalOf(t *testing.T, file, source string) *diagnostic.Diagnostic {
	t.Helper()
	_, err := New().WithFile(file, source).WithTarget(target.Target{OS: target.OSCore, Arch: target.ArchWasm32}).EmitWasm().Get()
	var rejected *DiagnosticError
	if err == nil || !errors.As(err, &rejected) {
		if err != nil {
			t.Errorf("%s: the lane's refusal is no diagnostic: %v", file, err)
		}
		return nil
	}
	if rejected.Phase != "wasm" {
		return nil
	}
	if len(rejected.Diagnostics) != 1 || rejected.Diagnostics[0].Code != CodeWasmNotLowered {
		t.Errorf("%s: the lane's refusal is not one diagnostic under %s: %v", file, CodeWasmNotLowered, err)
		return nil
	}
	return rejected.Diagnostics[0]
}

// wasmRefusalsWithoutAPlace are the refusals of the lane that name the
// file alone, by their words, each with the reason. Every other refusal
// names a line and a column.
var wasmRefusalsWithoutAPlace = []struct {
	words  *regexp.Regexp
	reason string
}{
	{regexp.MustCompile(`^wasm: need 1\.\.128 functions$`), "about the module as a whole: the number of its functions"},
	{regexp.MustCompile(`^wasm: [A-Za-z0-9_]+ requires concrete, non-extern, non-dispatched functions$`), "the callee is no function of the program but a builtin's name (size_of): there is no declaration to stand at"},
	{regexp.MustCompile(`^wasm: [A-Za-z0-9_]+ needs 1\.\.256 blocks and 1\.\.16 results$`), "the emitter's limit on a function's shape, which it knows by its name and not by its declaration"},
	{regexp.MustCompile(`^wasm: structured control depth exceeds scalar profile$`), "the emitter's limit, met in the body of a function it does not name"},
	{regexp.MustCompile(`^wasm: unsupported type [A-Za-z0-9_]+ in oak\.wasm\.scalar\.v2$`), "the emitter's, of a signature it holds as the module's types"},
}

// TestWasmRefusalIsADiagnosticAtItsPlace holds the four places a refusal of
// the lane stands at (wasmRefusal): the token of the form, the clause of a
// call in generated code, the declaration of the function the lane was
// lowering, and the file alone. The programs are ones `oak vet` accepts and
// the C backend builds, but for the last, which `oak vet` refuses
// (OAK-C0302) and the build for this target, which is not held to the
// compiled lanes' checks, takes as far as its emitter.
func TestWasmRefusalIsADiagnosticAtItsPlace(t *testing.T) {
	for _, tc := range []struct {
		file, src, want string
		placed          bool
	}{
		{"payload.oak", "Maybe: type = | Some: () | None\nnote: (k: u32): () effects { } { }\npick: (k: u32): Maybe = k > 1 ? .Some(note(k)) | .None\nmain: (): i32 = pick(2) ? | .Some(u) => 42 | .None => 7\n",
			"error[OAK-C0305]: payload.oak:3:33: wasm: pick: variant Some payload does not match its declaration", true},
		{"derived.oak", "Inner: type = struct { a: u32, b: u32 }\nOuter: type = struct { x: Inner, y: u32 }\nouter_equal: (a: Outer, b: Outer): Bool = derive.equal\n\nmain: (): i32 {\n  p: Outer = Outer { x: Inner { a: 1, b: 2 }, y: 3 }\n  q: Outer = Outer { x: Inner { a: 1, b: 2 }, y: 3 }\n  outer_equal(p, q) ? 42 | 7\n}\n",
			"error[OAK-C0305]: derived.oak:3:43: wasm: a call in the code generated for derive.equal of Outer that reads or writes memory is outside the OptIR profile: a checked memory call is recorded at a place in the source, and generated code has none of its own\n  = note: in the code the compiler generated for derive.equal of Outer", true},
		{"body.oak", "main: (): i32 {\n  add5: (i: u32): u32 = i + u32(5)\n  i32_bits_u32(add5(u32(37)))\n}\n",
			"error[OAK-C0305]: body.oak:1:1: wasm: main: statement *ast.FunctionStatement is outside the first OptIR subset", true},
		{"unit.oak", "note: (k: u32): () effects { } { }\ng: (u: (), k: u32): u32 = k\nmain: (): i32 = i32(u8_trunc_u32(g(note(1), 42)))\n",
			"error[OAK-C0305]: unit.oak:1:1: wasm: Unit parameters are not supported", false},
	} {
		d := wasmRefusalOf(t, tc.file, tc.src)
		if d == nil {
			t.Errorf("%s: the lane built the program, or the checker refused it", tc.file)
			continue
		}
		if rendered := d.Rendered(modules.DemangleText); rendered != tc.want || d.HasPosition() != tc.placed {
			t.Errorf("%s (a line and a column: %v):\n%s\nwant (%v):\n%s", tc.file, d.HasPosition(), rendered, tc.placed, tc.want)
		}
	}
}

// TestWasmRefusalsOfTheCorpusCarryACodeAndAPlace builds every case of the
// regression corpus that the front end accepts for core/wasm32. A case the
// lane does not lower is refused with one diagnostic under OAK-C0305, in
// the lane's words, at a line and a column, apart from the refusals listed
// above with their reason (docs/spec/91-wasm.md section 2,
// docs/spec/15-diagnostics.md sections 2 and 10). Found after the review
// (D98): the lane refused 396 of the 684 programs of the corpus in words of
// its own, with no code, no file and no line.
func TestWasmRefusalsOfTheCorpusCarryACodeAndAPlace(t *testing.T) {
	cases, err := regressions.LoadCases(libraryMarkCorpus)
	if err != nil {
		t.Fatal(err)
	}
	built, refused, placed := 0, 0, 0
	unplaced := map[string]int{}
	used := make([]int, len(wasmRefusalsWithoutAPlace))
	for _, c := range cases {
		if !c.Frontend.Accept {
			continue
		}
		source, err := os.ReadFile(c.Path)
		if err != nil {
			t.Fatal(err)
		}
		d := wasmRefusalOf(t, c.Path, string(source))
		if d == nil {
			built++
			continue
		}
		refused++
		rendered := d.Rendered(modules.DemangleText)
		// The file is the case's, or the library's for a function of the
		// library that the program reaches.
		if d.File == "" || !strings.HasPrefix(rendered, "error[OAK-C0305]: "+d.File+":") || !strings.Contains(rendered, ": wasm: ") {
			t.Errorf("%s: the refusal does not name a file and speak the lane's words: %s", c.Name, rendered)
		}
		if strings.Contains(rendered, "opt: artifact") {
			t.Errorf("%s: the refusal names an artifact of the optimizer: %s", c.Name, rendered)
		}
		if d.HasPosition() {
			placed++
			continue
		}
		listed := false
		for i, exception := range wasmRefusalsWithoutAPlace {
			if exception.words.MatchString(d.Title) {
				listed = true
				used[i]++
				break
			}
		}
		if !listed {
			unplaced[regexp.MustCompile(`^wasm: [A-Za-z0-9_]+: `).ReplaceAllString(d.Title, "wasm: <function>: ")]++
		}
	}
	if refused < 300 {
		t.Fatalf("the lane refused %d cases of the corpus and built %d: the corpus was not read", refused, built)
	}
	kinds := make([]string, 0, len(unplaced))
	for kind := range unplaced {
		kinds = append(kinds, kind)
	}
	sort.Strings(kinds)
	for _, kind := range kinds {
		t.Errorf("%d refusals name no line and column, and are not listed: %s", unplaced[kind], kind)
	}
	for i, exception := range wasmRefusalsWithoutAPlace {
		if exception.reason == "" || used[i] == 0 {
			t.Errorf("the exception %s has no reason, or no refusal of the corpus is one: take it off the list", exception.words)
		}
	}
	t.Logf("%d cases built or refused by the checker, %d refused under %s: %d at a line and a column, %d at the file alone", built, refused, CodeWasmNotLowered, placed, refused-placed)
}
