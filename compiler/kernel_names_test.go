package compiler

import (
	"context"
	"encoding/binary"
	"fmt"
	"os"
	"strings"
	"testing"
	"time"

	"github.com/SCKelemen/oak/codegen/metal"
	"github.com/SCKelemen/oak/codegen/metal/gpu"
)

// The names of a program in a kernel's Metal (docs/spec/56-kernels.md
// section 5, codegen/metal/names.go). Every name the program chose is
// written under a prefix of the emitter's own, so a word of the device's
// language is a name like any other, and two names of one kernel are two
// names on the device.
//
// Found on 2026-12-04 (docs/notes/library-language-requests-2026-11.md,
// D68): a name was written as the program spelled it, with an underscore
// after a word of a list. Locals `class_` and `class` were both `class_`
// and the device read the inner one for both; a local named `signed` or
// `INT_MAX`, a field named `class`, a kernel named `uint2` and a record
// named `sampler` were rejected by the device.

// kernelNamePlace is one place a name of the program stands in a
// kernel's Metal: the kernel that has a word there, the arguments of its
// launch, and the value the launch stores.
type kernelNamePlace struct {
	place string
	// refused are the words the place does not take in Oak itself.
	refused string
	kernel  func(n int, word string) (text, name string)
	// call is what main does to run the kernel once into the span out.
	call func(n int, word, name, out string) string
	args func(n int, word string) map[string]gpu.Arg
	want uint32
}

// oakKeywords are the words of the device's list that are words of Oak
// too, and no names in it.
const oakKeywords = "break false return struct true try while"

func u32s(values ...uint32) gpu.Arg {
	out := make([]byte, 4*len(values))
	for i, v := range values {
		binary.LittleEndian.PutUint32(out[4*i:], v)
	}
	return out
}

var kernelNamePlaces = []kernelNamePlace{
	{
		place: "a local", refused: oakKeywords + " main",
		kernel: func(n int, w string) (string, string) {
			name := fmt.Sprintf("k%d", n)
			return fmt.Sprintf("%s: (zq_g: u32, zq_x: []u32, zq_y: [*]u32): () (kernel) = {\n  zq_g < len(zq_y) ? {\n    %s: u32 = zq_x[zq_g] + 1\n    zq_y[zq_g] = %s * 3 + %s\n  }\n}\n", name, w, w, w), name
		},
		call: func(n int, w, name, out string) string { return name + "(0, view(&zq_x), span(&" + out + "))" },
		args: func(n int, w string) map[string]gpu.Arg {
			return map[string]gpu.Arg{"zq_x": u32s(5, 9, 12), "zq_y": u32s(0)}
		},
		want: 24,
	},
	{
		place: "a scalar parameter", refused: oakKeywords + " main",
		kernel: func(n int, w string) (string, string) {
			name := fmt.Sprintf("k%d", n)
			return fmt.Sprintf("%s: (zq_g: u32, %s: u32, zq_x: []u32, zq_y: [*]u32): () (kernel) = {\n  zq_g < len(zq_y) ? { zq_y[zq_g] = %s * 3 + zq_x[zq_g] }\n}\n", name, w, w), name
		},
		call: func(n int, w, name, out string) string { return name + "(0, 6, view(&zq_x), span(&" + out + "))" },
		args: func(n int, w string) map[string]gpu.Arg {
			return map[string]gpu.Arg{w: u32s(6), "zq_x": u32s(5, 9, 12), "zq_y": u32s(0)}
		},
		want: 23,
	},
	{
		place: "a buffer parameter", refused: oakKeywords + " main",
		kernel: func(n int, w string) (string, string) {
			name := fmt.Sprintf("k%d", n)
			return fmt.Sprintf("%s: (zq_g: u32, %s: []u32, zq_y: [*]u32): () (kernel) = {\n  zq_g < len(zq_y) ? {\n    zq_w: []u32 = subslice(%s, 1, 2)\n    zq_y[zq_g] = %s[zq_g] + %s[1] + len(%s) + zq_w[0] + len(zq_w)\n  }\n}\n", name, w, w, w, w, w), name
		},
		call: func(n int, w, name, out string) string { return name + "(0, view(&zq_x), span(&" + out + "))" },
		args: func(n int, w string) map[string]gpu.Arg {
			return map[string]gpu.Arg{w: u32s(5, 9, 12), "zq_y": u32s(0)}
		},
		want: 28,
	},
	{
		place: "a helper's parameter", refused: oakKeywords + " main",
		kernel: func(n int, w string) (string, string) {
			name := fmt.Sprintf("k%d", n)
			return fmt.Sprintf("zq_h%d: (%s: u32, zq_b: []u32): u32 = %s * 2 + zq_b[1] + len(zq_b)\n%s: (zq_g: u32, zq_x: []u32, zq_y: [*]u32): () (kernel) = {\n  zq_g < len(zq_y) ? { zq_y[zq_g] = zq_h%d(zq_x[zq_g], zq_x) + 3 }\n}\n", n, w, w, name, n), name
		},
		call: func(n int, w, name, out string) string { return name + "(0, view(&zq_x), span(&" + out + "))" },
		args: func(n int, w string) map[string]gpu.Arg {
			return map[string]gpu.Arg{"zq_x": u32s(5, 9, 12), "zq_y": u32s(0)}
		},
		want: 25,
	},
	{
		// The float intrinsics are among the words: `min`, `sqrt` and the
		// rest are functions of the program here, and are called as such
		// (kernel_callee_test.go).
		place: "a helper", refused: oakKeywords + " main int uint",
		kernel: func(n int, w string) (string, string) {
			name := fmt.Sprintf("k%d", n)
			return fmt.Sprintf("%s: (zq_a: u32, zq_b: []u32): u32 = zq_a * 2 + zq_b[1] + len(zq_b)\n%s: (zq_g: u32, zq_x: []u32, zq_y: [*]u32): () (kernel) = {\n  zq_g < len(zq_y) ? { zq_y[zq_g] = %s(zq_x[zq_g], zq_x) + 3 }\n}\n", w, name, w), name
		},
		call: func(n int, w, name, out string) string { return name + "(0, view(&zq_x), span(&" + out + "))" },
		args: func(n int, w string) map[string]gpu.Arg {
			return map[string]gpu.Arg{"zq_x": u32s(5, 9, 12), "zq_y": u32s(0)}
		},
		want: 25,
	},
	{
		place: "a record's field", refused: oakKeywords,
		kernel: func(n int, w string) (string, string) {
			name := fmt.Sprintf("k%d", n)
			return fmt.Sprintf("ZqR%d: type = struct {\n  %s: u32\n  zq_b: u32\n}\n%s: (zq_g: u32, zq_r: ZqR%d, zq_y: [*]u32): () (kernel) = {\n  zq_g < len(zq_y) ? { zq_y[zq_g] = zq_r.%s * 3 + zq_r.zq_b }\n}\n", n, w, name, n, w), name
		},
		call: func(n int, w, name, out string) string {
			return fmt.Sprintf("zq_r%d: ZqR%d = ZqR%d { %s: 7, zq_b: 2 }\n  %s(0, zq_r%d, span(&%s))", n, n, n, w, name, n, out)
		},
		args: func(n int, w string) map[string]gpu.Arg {
			return map[string]gpu.Arg{"zq_r." + w: u32s(7), "zq_r.zq_b": u32s(2), "zq_y": u32s(0)}
		},
		want: 23,
	},
	{
		place: "a kernel", refused: oakKeywords + " main int uint",
		kernel: func(n int, w string) (string, string) {
			return fmt.Sprintf("%s: (zq_g: u32, zq_x: []u32, zq_y: [*]u32): () (kernel) = {\n  zq_g < len(zq_y) ? { zq_y[zq_g] = zq_x[zq_g] + 1 }\n}\n", w), w
		},
		call: func(n int, w, name, out string) string { return name + "(0, view(&zq_x), span(&" + out + "))" },
		args: func(n int, w string) map[string]gpu.Arg {
			return map[string]gpu.Arg{"zq_x": u32s(5, 9, 12), "zq_y": u32s(0)}
		},
		want: 6,
	},
	{
		place: "a record type", refused: oakKeywords + " main int uint any",
		kernel: func(n int, w string) (string, string) {
			name := fmt.Sprintf("k%d", n)
			return fmt.Sprintf("%s: type = struct {\n  zq_a: u32\n}\n%s: (zq_g: u32, zq_r: %s, zq_y: [*]u32): () (kernel) = {\n  zq_g < len(zq_y) ? { zq_y[zq_g] = zq_r.zq_a + 1 }\n}\n", w, name, w), name
		},
		call: func(n int, w, name, out string) string {
			return fmt.Sprintf("zq_r%d: %s = %s { zq_a: 7 }\n  %s(0, zq_r%d, span(&%s))", n, w, w, name, n, out)
		},
		args: func(n int, w string) map[string]gpu.Arg {
			return map[string]gpu.Arg{"zq_r.zq_a": u32s(7), "zq_y": u32s(0)}
		},
		want: 8,
	},
}

// deviceWordList reads the words the device's compiler knows
// (codegen/metal/testdata/msl_words.tsv), in the file's order.
func deviceWordList(t *testing.T) []string {
	t.Helper()
	text, err := os.ReadFile("../codegen/metal/testdata/msl_words.tsv")
	if err != nil {
		t.Fatal(err)
	}
	var list []string
	for _, line := range strings.Split(string(text), "\n") {
		if line == "" || strings.HasPrefix(line, "#") {
			continue
		}
		word, _, _ := strings.Cut(line, "\t")
		list = append(list, word)
	}
	if len(list) < 700 {
		t.Fatalf("the list of the device's words holds %d", len(list))
	}
	return list
}

// program is the place's kernels for the words. Where it is run, its main
// runs each kernel on the host and answers 42, or the number of the first
// word whose kernel stores another value than the place's.
func (p kernelNamePlace) program(list []string, run bool) (source string, names []string) {
	var kernels, calls strings.Builder
	tail := "42"
	for n := len(list) - 1; n >= 0; n-- {
		tail = fmt.Sprintf("(zq_y%d[0] == %d ? %s | %d)", n, p.want, tail, n+1)
	}
	for n, w := range list {
		text, name := p.kernel(n, w)
		kernels.WriteString(text)
		names = append(names, name)
		out := fmt.Sprintf("zq_y%d", n)
		fmt.Fprintf(&calls, "  %s: [1]u32 = [0]\n  %s\n", out, p.call(n, w, name, out))
	}
	if !run {
		return kernels.String() + "main: (): i32 = 0\n", names
	}
	return kernels.String() + "main: (): i32 {\n  zq_x: [3]u32 = [5, 9, 12]\n" + calls.String() + "  " + tail + "\n}\n", names
}

// accepted are the words of the list the place takes as a name in Oak.
func (p kernelNamePlace) accepted(list []string) []string {
	refused := map[string]bool{}
	for _, word := range strings.Fields(p.refused) {
		refused[word] = true
	}
	var kept []string
	for _, word := range list {
		if !refused[word] {
			kept = append(kept, word)
		}
	}
	return kept
}

// sampleOf is every step-th word and a few by name: keywords, a macro, a
// type, a function of the library and a name of the library that the
// specification does not hold.
func sampleOf(list []string, step int) []string {
	named := map[string]bool{}
	for _, word := range strings.Fields("class float double register signed goto NAN INT_MAX uint2 sampler min dot ullong enable_if kernel device") {
		named[word] = true
	}
	var sample []string
	for i, word := range list {
		if i%step == 0 || named[word] {
			sample = append(sample, word)
		}
	}
	return sample
}

// TestEveryWordOfTheDeviceIsANameUnderThePrefix emits a kernel for every
// word the device's compiler knows, in every place a name stands, with no
// device: the emitter takes each, which it does only for a text in which
// no name stands bare (codegen/metal.BareNames), the kernel's function is
// the emitter's, and the host asks for it by its own name.
func TestEveryWordOfTheDeviceIsANameUnderThePrefix(t *testing.T) {
	list := deviceWordList(t)
	for _, p := range kernelNamePlaces {
		t.Run(strings.ReplaceAll(p.place, " ", "-"), func(t *testing.T) {
			words := p.accepted(list)
			source, names := p.program(words, false)
			result, err := New().WithSource("names.oak", source).EmitMetal().Get()
			if err != nil {
				t.Fatalf("%d words of the device as %s: %v", len(words), p.place, err)
			}
			if len(result.Kernels) != len(words) {
				t.Fatalf("%d kernels for %d words", len(result.Kernels), len(words))
			}
			for n, name := range names {
				if !strings.Contains(result.Source, kernelLine(name)) {
					t.Fatalf("%s as %s: the Metal does not hold the kernel's function %q", words[n], p.place, kernelLine(name))
				}
			}
			t.Logf("%d words of the device as %s", len(words), p.place)
		})
	}
}

// TestE2EWordsOfTheDeviceAreNamesOnTheHost runs a sample of the words in
// every place through the C realization and the interpreter: each kernel
// stores the place's value.
func TestE2EWordsOfTheDeviceAreNamesOnTheHost(t *testing.T) {
	skipInShort(t)
	list := deviceWordList(t)
	for _, p := range kernelNamePlaces {
		t.Run(strings.ReplaceAll(p.place, " ", "-"), func(t *testing.T) {
			words := sampleOf(p.accepted(list), 40)
			source, _ := p.program(words, true)
			if got := interpretChecked(t, source); got != 42 {
				t.Errorf("as %s, interpreted %d, want 42 (the number of a word is the first whose kernel has another value: %s)", p.place, got, wordAt(words, got))
			}
			if code, abnormal := buildAndRun(t, "kernel_names", source); abnormal || code != 42 {
				t.Errorf("as %s, compiled exit=(%d, abnormal=%v), want 42 (%s)", p.place, code, abnormal, wordAt(words, int64(code)))
			}
		})
	}
}

func wordAt(words []string, number int64) string {
	if number >= 1 && int(number) <= len(words) {
		return words[number-1]
	}
	return "no word"
}

// TestE2EEveryWordOfTheDeviceIsANameOnDevice gives the device the kernels
// of every word in every place: its compiler takes the text, and a sample
// of the kernels, launched, stores the value the host has.
func TestE2EEveryWordOfTheDeviceIsANameOnDevice(t *testing.T) {
	skipInShort(t)
	if reason := gpu.Available(); reason != "" {
		t.Skip(reason)
	}
	ctx, cancel := context.WithTimeout(context.Background(), 15*time.Minute)
	defer cancel()
	list := deviceWordList(t)
	for _, p := range kernelNamePlaces {
		t.Run(strings.ReplaceAll(p.place, " ", "-"), func(t *testing.T) {
			words := p.accepted(list)
			source, _ := p.program(words, false)
			result, err := New().WithSource("names.oak", source).EmitMetal().Get()
			if err != nil {
				t.Fatalf("as %s: %v", p.place, err)
			}
			if err := gpu.Check(ctx, result.Source); err != nil {
				t.Fatalf("the device rejects the kernels of its own words as %s:\n%.2000s", p.place, err)
			}
			sample := sampleOf(words, 40)
			source, names := p.program(sample, false)
			result, err = New().WithSource("names.oak", source).EmitMetal().Get()
			if err != nil {
				t.Fatalf("as %s: %v", p.place, err)
			}
			for n, w := range sample {
				out, err := gpu.Run(ctx, result.Source, kernelNamed(t, result, names[n]), 1, p.args(n, w))
				if err != nil {
					t.Errorf("%s as %s: %v", w, p.place, err)
					continue
				}
				if got := binary.LittleEndian.Uint32(out.Spans["zq_y"]); out.Fault != 0 || got != p.want {
					t.Errorf("%s as %s: the device has fault %d and %d, and the host has %d", w, p.place, out.Fault, got, p.want)
				}
			}
			t.Logf("as %s the device compiles %d kernels and has the host's value for %d launched", p.place, len(words), len(sample))
		})
	}
}

// kernelNamePairs are pairs of names that one kernel declares in nested
// blocks. Each pair was one name in Metal under a rule that added to a
// name or escaped it: a word and the word with the old rule's underscore,
// a name ending in `_len` and that name with the underscore, a name and
// its spelling under the emitter's prefix, a name and the name of its
// own length, a character outside ASCII and its escape.
var kernelNamePairs = [][2]string{
	{"class_", "class"}, {"class", "class_"}, {"n_len_", "n_len"}, {"n_len", "n_len_"},
	{"min_", "min"}, {"uint_", "uint"}, {"kernel_", "kernel"},
	{"oak_id_x", "x"}, {"x", "oak_id_x"}, {"oak_id_class", "class"},
	{"zq_x_len", "zq_y_len"}, {"oak_id_zq_x", "oak_id_zq_y"},
	{"é", "_U0000e9"}, {"_U0000e9", "é"}, {"x_", "x"}, {"_x", "x"},
}

// kernelNamePairsProgram holds one kernel a pair: the outer name is the
// buffer's element, the inner one is 7, and the kernel stores their sum.
// Its main answers 42, or the number of the first pair with another sum.
func kernelNamePairsProgram() string {
	var kernels, calls strings.Builder
	tail := "42"
	for n := len(kernelNamePairs) - 1; n >= 0; n-- {
		tail = fmt.Sprintf("(zq_y%d[0] == 107 ? %s | %d)", n, tail, n+1)
	}
	for n, pair := range kernelNamePairs {
		fmt.Fprintf(&kernels, "pair%d: (zq_g: u32, zq_x: []u32, zq_y: [*]u32): () (kernel) = {\n  zq_g < len(zq_y) ? {\n    %s: u32 = zq_x[zq_g]\n    zq_x[zq_g] > 0 ? {\n      %s: u32 = 7\n      zq_y[zq_g] = %s + %s\n    }\n  }\n}\n", n, pair[0], pair[1], pair[0], pair[1])
		fmt.Fprintf(&calls, "  zq_y%d: [1]u32 = [0]\n  pair%d(0, view(&zq_x), span(&zq_y%d))\n", n, n, n)
	}
	return kernels.String() + "main: (): i32 {\n  zq_x: [2]u32 = [100, 200]\n" + calls.String() + "  " + tail + "\n}\n"
}

// TestTwoNamesOfAKernelAreTwoInItsMetal reads the text: the two names of
// each pair are declared under two spellings, and the store reads both.
func TestTwoNamesOfAKernelAreTwoInItsMetal(t *testing.T) {
	result, err := New().WithSource("pairs.oak", kernelNamePairsProgram()).EmitMetal().Get()
	if err != nil {
		t.Fatalf("the Metal emitter refuses the pairs: %v", err)
	}
	for n, pair := range kernelNamePairs {
		body := metalBody(t, result.Source, fmt.Sprintf("pair%d", n))
		outer, inner := metal.Value(pair[0]), metal.Value(pair[1])
		if outer == inner {
			t.Errorf("%s and %s are both written %s", pair[0], pair[1], outer)
		}
		for _, want := range []string{
			"uint " + outer + " = ",
			"uint " + inner + " = 7u;",
			fmt.Sprintf("%s[%s] = (%s + %s);", metal.Value("zq_y"), metal.Value("zq_g"), outer, inner),
		} {
			if !strings.Contains(body, want) {
				t.Errorf("%s and %s: the Metal does not hold %q:\n%s", pair[0], pair[1], want, body)
			}
		}
	}
}

// TestE2ETwoNamesOfAKernelAreTwoOnTheHostAndOnDevice runs the pairs: the
// interpreter, the C realization and the device store 107, the outer
// name's 100 and the inner one's 7. Until 2026-12-04 the device stored 14
// for the first seven pairs: the four of `class` and `n_len`, and `min`,
// `uint` and `kernel` with their underscore.
func TestE2ETwoNamesOfAKernelAreTwoOnTheHostAndOnDevice(t *testing.T) {
	skipInShort(t)
	source := kernelNamePairsProgram()
	if got := interpretChecked(t, source); got != 42 {
		t.Errorf("interpreted %d, want 42 (the number of a pair is the first with another sum)", got)
	}
	if code, abnormal := buildAndRun(t, "kernel_pairs", source); abnormal || code != 42 {
		t.Errorf("compiled exit=(%d, abnormal=%v), want 42 (the number of a pair is the first with another sum)", code, abnormal)
	}
	if reason := gpu.Available(); reason != "" {
		t.Skip(reason)
	}
	ctx, cancel := context.WithTimeout(context.Background(), 5*time.Minute)
	defer cancel()
	result, err := New().WithSource("pairs.oak", source).EmitMetal().Get()
	if err != nil {
		t.Fatal(err)
	}
	for n, pair := range kernelNamePairs {
		out, err := gpu.Run(ctx, result.Source, kernelNamed(t, result, fmt.Sprintf("pair%d", n)), 1, map[string]gpu.Arg{"zq_x": u32s(100, 200), "zq_y": u32s(0)})
		if err != nil {
			t.Errorf("%s and %s: %v", pair[0], pair[1], err)
			continue
		}
		if got := binary.LittleEndian.Uint32(out.Spans["zq_y"]); out.Fault != 0 || got != 107 {
			t.Errorf("%s and %s: the device has fault %d and %d, and the host has 107", pair[0], pair[1], out.Fault, got)
		}
	}
}

// kernelHostPrograms are two programs of one kernel a name. The names are
// words of the device's language (`float`, `class`, `double`, `min`), a
// builtin of Oak, under which a function is compiled with an internal
// spelling (`assert`, ast.BuiltinShadowName), two names outside ASCII,
// one of which is spelled with two underscores together, and in a
// program of its own `main`, which a file may give a kernel where it
// declares no entry point.
func kernelHostPrograms() (sources []string, names [][]string) {
	body := ": (zq_g: u32, zq_x: []u32, zq_y: [*]u32): () (kernel) = {\n  zq_g < len(zq_y) ? { zq_y[zq_g] = zq_x[zq_g] + 1 }\n}\n"
	names = [][]string{{"float", "class", "double", "min", "relu", "assert", "größe", "a_é"}, {"main"}}
	for i, list := range names {
		var source strings.Builder
		for _, name := range list {
			source.WriteString(name + body)
		}
		if i == 0 {
			source.WriteString("main: (): i32 = 0\n")
		}
		sources = append(sources, source.String())
	}
	return sources, names
}

// TestAKernelIsAskedForByItsOwnName holds the descriptor to the host's
// side of a launch: a kernel whose name is a word of the device is asked
// for by that name, with no `entry` in its descriptor, and one outside
// ASCII by its C spelling, which the descriptor states. A kernel declared
// under the name of a builtin of Oak is named and asked for as the
// program names it all the same.
func TestAKernelIsAskedForByItsOwnName(t *testing.T) {
	sources, lists := kernelHostPrograms()
	for i, source := range sources {
		result, err := New().WithSource("hosts.oak", source).EmitMetal().Get()
		if err != nil {
			t.Fatal(err)
		}
		for _, name := range lists[i] {
			k := kernelNamed(t, result, name)
			want := name
			if spelled, outside := map[string]string{"größe": "gr_U0000f6_U0000dfe", "a_é": "a__U0000e9"}[name]; outside {
				want = spelled
			}
			if k.Entry() != want {
				t.Errorf("the kernel %s is asked for as %q, want %q", name, k.Entry(), want)
			}
			if !strings.Contains(result.Source, `[[host_name("`+want+`")]] kernel void `+metal.Function(name)+"(") {
				t.Errorf("the Metal does not give the kernel %s the host name %q", name, want)
			}
			line := "// oak-kernel " + name + ": "
			at := strings.Index(result.Source, line)
			if at < 0 {
				t.Fatalf("no descriptor for %s", name)
			}
			descriptor, _, _ := strings.Cut(result.Source[at:], "\n")
			if hasEntry := strings.Contains(descriptor, "; entry "); hasEntry != (want != name) {
				t.Errorf("the descriptor of %s: %s", name, descriptor)
			}
		}
		if !strings.Contains(result.Source, fmt.Sprintf("// The text needs Metal language version %d.%d or later.", metal.LanguageVersion[0], metal.LanguageVersion[1])) {
			t.Error("the emitted file does not state the language version it needs")
		}
	}
}

// TestE2EAKernelIsAskedForByItsOwnNameOnDevice launches them: the device
// knows each kernel by the name the descriptor gives the host.
func TestE2EAKernelIsAskedForByItsOwnNameOnDevice(t *testing.T) {
	if reason := gpu.Available(); reason != "" {
		t.Skip(reason)
	}
	ctx, cancel := context.WithTimeout(context.Background(), 2*time.Minute)
	defer cancel()
	sources, lists := kernelHostPrograms()
	for i, source := range sources {
		result, err := New().WithSource("hosts.oak", source).EmitMetal().Get()
		if err != nil {
			t.Fatal(err)
		}
		for _, name := range lists[i] {
			out, err := gpu.Run(ctx, result.Source, kernelNamed(t, result, name), 1, map[string]gpu.Arg{"zq_x": u32s(5), "zq_y": u32s(0)})
			if err != nil {
				t.Errorf("the kernel %s: %v", name, err)
				continue
			}
			if got := binary.LittleEndian.Uint32(out.Spans["zq_y"]); out.Fault != 0 || got != 6 {
				t.Errorf("the kernel %s: the device has fault %d and %d, want 6", name, out.Fault, got)
			}
		}
	}
}

// TestE2EKernelsOfTwoPackagesAreAskedForApart builds a program whose root
// and whose imported package each declare a kernel named `class`, the
// package one named `main` beside it, and the root one that fuses its
// own. The four are one file of Metal. A kernel of a package has the name
// its package gives it (docs/spec/83-modules.md section 7), which no
// kernel of another package has, and a kernel as it is fused is a helper
// with no host name: so every host name of the file is one kernel's, the
// device compiles the file, and it knows each kernel by the name its
// descriptor gives.
func TestE2EKernelsOfTwoPackagesAreAskedForApart(t *testing.T) {
	module := writeModule(t, map[string]string{
		"oak.mod": "module example.com/two\noak 0.1.0\n",
		"kern/kern.oak": `package kern

pub main: (gid: u32, x: []u32, y: [*]u32): () (kernel) = {
  gid < len(y) ? { y[gid] = x[gid] + 1 }
}

pub class: (gid: u32, x: []u32, y: [*]u32): () (kernel) = {
  gid < len(y) ? { y[gid] = x[gid] + 2 }
}
`,
		"main.oak": `package main

import("example.com/two/kern")

class: (gid: u32, x: []u32, y: [*]u32): () (kernel) = {
  gid < len(y) ? { y[gid] = x[gid] + 3 }
}

both: (gid: u32, x: []u32, y: [*]u32): () (kernel) = {
  class(gid, x, y)
}

main: (): i32 {
  x: [1]u32 = [5]
  y: [1]u32 = [0]
  kern.main(0, view(&x), span(&y))
  a: u32 = y[0]
  kern.class(0, view(&x), span(&y))
  b: u32 = y[0]
  class(0, view(&x), span(&y))
  c: u32 = y[0]
  both(0, view(&x), span(&y))
  a == 6 && b == 7 && c == 8 && y[0] == 8 ? 42 | 1
}
`,
	})
	result, err := New().WithPackageDir(module).EmitMetal().Get()
	if err != nil {
		t.Fatal(err)
	}
	if len(result.Kernels) != 4 {
		t.Fatalf("the program has %d kernels, want four: %+v", len(result.Kernels), result.Kernels)
	}
	hosts := map[string]string{}
	wants := map[string]uint32{}
	for _, k := range result.Kernels {
		if earlier, taken := hosts[k.Entry()]; taken {
			t.Errorf("the kernels %s and %s are both asked for as %s", earlier, k.Name, k.Entry())
		}
		hosts[k.Entry()] = k.Name
		if !strings.Contains(result.Source, `[[host_name("`+k.Entry()+`")]] kernel void `+metal.Function(k.Name)+"(") {
			t.Errorf("the Metal does not give the kernel %s the host name %q", k.Name, k.Entry())
		}
		switch {
		case strings.HasSuffix(k.Name, "__main"):
			wants[k.Name] = 6
		case strings.HasSuffix(k.Name, "__class"):
			wants[k.Name] = 7
		case k.Name == "class" || k.Name == "both":
			wants[k.Name] = 8
		default:
			t.Errorf("a kernel named %s", k.Name)
		}
	}
	if n := strings.Count(result.Source, "[[host_name("); n != len(result.Kernels) {
		t.Errorf("%d host names in a file of %d kernels: a helper, or a kernel as it is fused, carries one", n, len(result.Kernels))
	}
	skipInShort(t)
	if code, abnormal := buildPackageAndRun(t, New().WithPackageDir(module)); abnormal || code != 42 {
		t.Errorf("compiled exit=(%d, abnormal=%v), want 42", code, abnormal)
	}
	if reason := gpu.Available(); reason != "" {
		t.Skip(reason)
	}
	ctx, cancel := context.WithTimeout(context.Background(), 2*time.Minute)
	defer cancel()
	for _, k := range result.Kernels {
		out, err := gpu.Run(ctx, result.Source, k, 1, map[string]gpu.Arg{"x": u32s(5), "y": u32s(0)})
		if err != nil {
			t.Errorf("the kernel %s: %v", k.Name, err)
			continue
		}
		if got := binary.LittleEndian.Uint32(out.Spans["y"]); out.Fault != 0 || got != wants[k.Name] {
			t.Errorf("the kernel %s, asked for as %s: the device has fault %d and %d, want %d", k.Name, k.Entry(), out.Fault, got, wants[k.Name])
		}
	}
}
