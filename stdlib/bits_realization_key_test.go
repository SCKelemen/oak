package stdlib_test

import (
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/codegen"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/stdlib"
)

// The C backend's builtin forms of the `bits` package are keyed to the
// bodies their theorems describe (codegen/bits_realization.go,
// docs/spec/74-bits.md section 3.1): a function gets its builtin form only
// while the embedded source of its declaration, and of every `bits`
// function it is defined through, has the pinned fingerprint. These tests
// replace the embedded source for one compilation; nothing in this test
// binary runs in parallel.

func bitsKeyCompilation(t *testing.T) compiler.Compilation {
	t.Helper()
	root := t.TempDir()
	for name, text := range map[string]string{
		"oak.mod":  "module example.com/bits-key\noak 0.1.0\n",
		"main.oak": "package main\n\nimport(\"bits\")\n\nmain: (): i32 = bits.count_ones_u32(u32(255)) == u32(8) ? 0 | 1\n",
	} {
		if err := os.WriteFile(filepath.Join(root, name), []byte(text), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	return compiler.New().WithPackageDir(root)
}

// bitsBuiltinFunctions returns the operations emitted with a builtin form.
func bitsBuiltinFunctions(t *testing.T) map[string]bool {
	t.Helper()
	code, err := bitsKeyCompilation(t).EmitC().Get()
	if err != nil {
		t.Fatalf("compilation failed: %v", err)
	}
	realized := map[string]bool{}
	for _, match := range regexp.MustCompile(`(?m)^\S[^\n]* oak_bits__(\w+)\( [^\n]*\) \{\n#if defined\(OAK_BITS_`).FindAllStringSubmatch(code, -1) {
		realized[strings.ReplaceAll(match[1], "_u", "_")] = true
	}
	return realized
}

func withBitsSource(t *testing.T, edit func(string) string) {
	t.Helper()
	original := stdlib.Packages["bits"]
	edited := edit(original)
	if edited == original {
		t.Fatal("the edit did not change the source")
	}
	stdlib.Packages["bits"] = edited
	t.Cleanup(func() { stdlib.Packages["bits"] = original })
}

// The committed source carries the pinned bodies: all 21 operations are
// realized. A failure here means `stdlib/bits.oak` changed under a realized
// operation; the lines printed are the new pins, to be installed only after
// BitsExtracted.lean is regenerated and Oak.Stdlib.BitsRealization builds.
func TestBitsRealizationPinsMatchEmbeddedSource(t *testing.T) {
	model, err := bitsKeyCompilation(t).Check().Get()
	if err != nil {
		t.Fatalf("check failed: %v", err)
	}
	if mismatches := codegen.BitsRealizationPinMismatches(model.Tree.Root); len(mismatches) != 0 {
		t.Fatalf("the embedded bits source does not have the pinned bodies; after re-establishing the proofs, bitsRealizationPins takes:\n%s", strings.Join(mismatches, "\n"))
	}
	if realized := bitsBuiltinFunctions(t); len(realized) != 21 {
		t.Fatalf("%d operations are emitted with a builtin form, want 21: %v", len(realized), realized)
	}
}

// Editing one realized body withdraws the builtin form from that operation
// and from every operation defined through it, and from nothing else: the
// backend never emits a builtin for a body the theorem does not describe.
func TestBitsRealizationFallsBackWhenABodyChanges(t *testing.T) {
	through := []string{
		"count_ones_u32", "count_ones_u8", "count_ones_u16",
		"trailing_zeros_u32", "trailing_zeros_u8", "trailing_zeros_u16",
		"leading_zeros_u32", "leading_zeros_u8", "leading_zeros_u16",
		"bit_len_u8", "bit_len_u16", "bit_len_u32",
	}
	for _, edit := range []struct {
		name     string
		old, new string
		lost     []string
	}{
		// A different value: the body no longer counts.
		{"changed constant", "(octets * 0x01010101) >> 24", "(octets * 0x01010101) >> 25", through},
		// The same value written differently is still not the pinned body.
		{"equivalent rewrite", "(octets * 0x01010101) >> 24", "((octets * 0x01010101) >> 24)", through},
		// A leaf nothing else is defined through.
		{"carry", "sum: u64 = partial + incoming", "sum: u64 = incoming + partial", []string{"add_carry_u64"}},
		// The selection's arms exchanged, which the printed tree alone
		// would not show.
		{"exchanged arms", "incoming: u64 = borrow ? u64(1) | u64(0)", "incoming: u64 = borrow ? u64(0) | u64(1)", []string{"sub_borrow_u64"}},
		// An unrealized function a realized one is defined through.
		{"callee", "pub reverse_bits_u64: (x: u64): u64 {\n  ones: u64 = ((x >> 1)", "pub reverse_bits_u64: (x: u64): u64 {\n  ones: u64 = ((x >> 1) ", []string{}},
		{"callee body", "  reverse_bytes_u64(nibbles)\n", "  reverse_bytes_u64(nibbles | 0)\n", []string{"leading_zeros_u64", "bit_len_u64"}},
	} {
		t.Run(edit.name, func(t *testing.T) {
			withBitsSource(t, func(source string) string {
				if strings.Count(source, edit.old) != 1 {
					t.Fatalf("%q occurs %d times in bits.oak", edit.old, strings.Count(source, edit.old))
				}
				return strings.Replace(source, edit.old, edit.new, 1)
			})
			realized := bitsBuiltinFunctions(t)
			for _, name := range edit.lost {
				if realized[name] {
					t.Errorf("%s keeps its builtin form although its definition changed", name)
				}
			}
			if want := 21 - len(edit.lost); len(realized) != want {
				t.Errorf("%d operations keep a builtin form, want %d: %v", len(realized), want, realized)
			}
		})
	}
}

// A comment or a blank line is not part of a body: the pins survive it.
func TestBitsRealizationSurvivesCommentEdits(t *testing.T) {
	withBitsSource(t, func(source string) string {
		return strings.Replace(source, "pub count_ones_u32: (x: u32): u32 {\n", "// A comment.\n\npub count_ones_u32: (x: u32): u32 {\n  // and one inside\n", 1)
	})
	if realized := bitsBuiltinFunctions(t); len(realized) != 21 {
		t.Fatalf("%d operations keep a builtin form after a comment edit, want 21", len(realized))
	}
}
