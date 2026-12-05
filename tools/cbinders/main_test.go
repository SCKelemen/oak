package main

import (
	"bytes"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/compiler"
)

// The programs whose C the reader is tried on: each has binders the
// compiler declares, of generated text or of the host form of a kernel.
var programs = map[string]string{
	"a protocol with data": `Gate: protocol = {
  data { seen: Bool, held: [2]u32 }
  init { seen: false, held: [2]u32{ 7, 7 } }
  initial Idle
  set(to: u32): Idle -> Idle when to < 9 then { data.seen = to == 3; data.held[1] = to }
}
main: (): i32 {
  store: [1]GateData
  data: [*]GateData = span(&store)
  data[0] = gate_initial_data()
  s: GateState = gate_initial()
  s = gate_next(s, data, .Set(3))
  data[0].seen && data[0].held[1] == 3 ? 42 | 7
}
`,
	"the derives of a record": `Inner: type = struct { a: u8, flag: Bool }
Outer: type = struct { id: u32, inner: Inner, reserved: u8 }
outer_eq: (p: Outer, q: Outer): Bool = derive.equal
outer_hash: (p: Outer): u64 = derive.hash
outer_clean: (p: Outer): Bool = derive.reserved_zero
main: (): i32 = {
  x := Outer { id: 7, inner: Inner { a: 1, flag: true }, reserved: 0 }
  y := Outer { id: 7, inner: Inner { a: 2, flag: true }, reserved: 0 }
  outer_eq(x, x) && !outer_eq(x, y) && outer_hash(x) != outer_hash(y) && outer_clean(x) ? 42 | 1
}
`,
	"a kernel with lanes and a barrier": `reverse_blocks: (gid: u32, x: []f32, out: [*]f32): () (kernel) = {
  tile: [4]f32 (threadgroup)
  i: u32 = gid * 4 + lane(4)
  v: f32 = 0.0
  i < len(x) ? {
    tile[lane(4)] = x[i]
    v = x[i] * 10.0
  }
  barrier()
  i < len(out) ? { out[i] = tile[3 - lane(4)] + v }
}
main: (): i32 = {
  xs: [8]f32 = [1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0]
  ys: [8]f32 = [0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0]
  g: u32 = 0
  while g < 2 {
    reverse_blocks(g, view(&xs), span(&ys))
    g = g + 1
  }
  ys[0] == 14.0 && ys[7] == 85.0 ? 42 | 1
}
`,
	"the JSON reader of a record": `import(std)
Bench: type = struct { id: u64, active: Bool, samples: [4]i32 }
read_bench: (text: []u8): Result[Bench, JsonDecodeError] = decode[Bench, Json](text)
main: (): i32 {
  text: string = " { \"samples\":[1,2,3,4], \"active\":true, \"id\":5 } "
  read_bench(str_bytes(text)) ? | .Ok(value) => { value.id == u64(5) && value.active ? 42 | 1 } | .Err(_) => 2
}
`,
}

var binderInC = regexp.MustCompile(`\boak_0(gen|host)_\w+`)

// before writes the C a program would have had with its binders under the
// spellings a program can write: the text the reader is to hold the
// emitted one against. A binder of generated text takes the name its
// generator has for it, under the emitter's escape where that begins with
// `oak_`; a name of the host form was `oak_<name>`, under the escape.
func before(after string) string {
	return binderInC.ReplaceAllStringFunc(after, func(word string) string {
		if name, generated := strings.CutPrefix(word, "oak_0gen_"); generated {
			if strings.HasPrefix(name, "oak_") {
				return "oak_id_" + name
			}
			return name
		}
		return "oak_id_oak_" + strings.TrimPrefix(word, "oak_0host_")
	})
}

// body is the span of the first top-level brace group of text that holds
// every one of the words.
func body(t *testing.T, text string, words ...string) (start, end int) {
	t.Helper()
	depth, open := 0, -1
	for i := 0; i < len(text); i++ {
		switch text[i] {
		case '{':
			if depth == 0 {
				open = i
			}
			depth++
		case '}':
			depth--
			if depth == 0 && open >= 0 {
				all := true
				for _, word := range words {
					all = all && regexp.MustCompile(`\b`+regexp.QuoteMeta(word)+`\b`).MatchString(text[open:i])
				}
				if all {
					return open, i
				}
			}
		}
	}
	t.Fatalf("no function holds %v", words)
	return 0, 0
}

// The reader holds the C of a program against the same C with its binders
// under the old spellings, and says so of each way the text after can be
// something else than a respelling: the eight perturbations, and a change
// of the text before.
func TestTheReaderHoldsAPairAndSeesWhatIsNoRespelling(t *testing.T) {
	names := make([]string, 0, len(programs))
	for name := range programs {
		names = append(names, name)
	}
	sort.Strings(names)
	for _, name := range names {
		t.Run(name, func(t *testing.T) {
			after, err := compiler.New().WithSource("program.oak", programs[name]).EmitC().Get()
			if err != nil {
				t.Fatalf("no C is emitted: %v", err)
			}
			was := before(after)
			faults, changed := compare(was, after)
			if len(faults) != 0 {
				t.Fatalf("the pair is not held: %s", strings.Join(faults, "\n"))
			}
			if changed < 4 {
				t.Fatalf("only %d words differ: the program shows too few binders of the compiler's", changed)
			}
			// Two binders that one function holds.
			var one, other string
			for _, word := range binderInC.FindAllString(after, -1) {
				if one == "" {
					one = word
				}
			}
			start, end := body(t, after, one)
			for _, word := range binderInC.FindAllString(after[start:end], -1) {
				if word != one {
					other = word
					break
				}
			}
			if other == "" {
				t.Fatalf("the first function that holds %s holds no second binder", one)
			}
			old := before(one)
			in := func(change func(string) string) string {
				return after[:start] + change(after[start:end]) + after[end:]
			}
			word := func(w string) *regexp.Regexp { return regexp.MustCompile(`\b` + regexp.QuoteMeta(w) + `\b`) }
			first := func(re *regexp.Regexp, text, to string) string {
				at := re.FindStringIndex(text)
				if at == nil {
					return text
				}
				return text[:at[0]] + to + text[at[1]:]
			}
			perturbed := []struct{ what, text string }{
				{"an operator changed", strings.Replace(after, "==", "!=", 1)},
				{"a statement dropped", in(func(b string) string { return first(regexp.MustCompile(`\n[^\n]*;[ \t]*\n`), b, "\n") })},
				{"one use left under the old spelling", in(func(b string) string { return first(word(one), b, old) })},
				{"two binders of a function made one", in(func(b string) string { return word(other).ReplaceAllString(b, one) })},
				{"a binder under a spelling that is none of the compiler's", word(one).ReplaceAllString(after, "zz_"+strings.TrimPrefix(one, "oak_0"))},
				{"a name that is no binder changed", first(regexp.MustCompile(`\b(u64|u32|u8)\b`), after, "zzother")},
				{"a number changed", first(regexp.MustCompile(`\b(42|1|0)\b`), after, "7")},
				{"a binder made two", in(func(b string) string { return first(word(one), b, other) })},
			}
			if len(perturbed) != 8 {
				t.Fatal("the perturbations are eight")
			}
			for _, p := range perturbed {
				if p.text == after {
					t.Errorf("%s: the perturbation changed nothing", p.what)
					continue
				}
				if faults, _ := compare(was, p.text); len(faults) == 0 {
					t.Errorf("%s: the reader holds the pair", p.what)
				}
			}
			// The other way: a word of the text before changed.
			if changedBefore := first(word(old), was, old+"x"); changedBefore == was {
				t.Errorf("the text before holds no word %s", old)
			} else if faults, _ := compare(changedBefore, after); len(faults) == 0 {
				t.Errorf("a word of the text before changed: the reader holds the pair")
			}
		})
	}
}

// What a spelling of the compiler's may stand for.
func TestWhatASpellingStandsFor(t *testing.T) {
	for _, tc := range []struct {
		after, before string
		ok            bool
	}{
		{"oak_0gen_src", "src", true},
		{"oak_0gen_oak_done", "oak_id_oak_done", true},
		{"oak_0gen_int", "oak_id_int", true},
		{"0gen_src", "src", true},
		{"oak_0host_lane", "oak_id_oak_lane", true},
		{"oak_0host_priv_v", "oak_id_oak_priv_v", true},
		{"0host_sh1", "oak_sh1", true},
		{"oak_0gen_v", "__drv_v", true}, // the deriver's former repair
		{"oak_0gen_src", "dst", false},
		{"oak_0gen_src", "oak_src", false},
		{"oak_0host_lane", "lane", false},
		{"oak_0gen_", "", false},
		{"src", "src", false},
		{"oak_0g_src", "src", false},        // the label of an addressed global
		{"oak_0lit_3", "3", false},          // a lifted literal
		{"oak_0repl_value", "value", false}, // a session's binding is never emitted
		{"oak_id_src", "src", false},
	} {
		if _, ok := standsFor(tc.after, tc.before); ok != tc.ok {
			t.Errorf("standsFor(%q, %q) = %v, want %v", tc.after, tc.before, ok, tc.ok)
		}
	}
}

// Two directories are compared file by file, a file with no partner is a
// fault, and the status says whether every pair is held.
func TestDirectoriesArePairedByPath(t *testing.T) {
	was, now := t.TempDir(), t.TempDir()
	write := func(dir, name, text string) {
		t.Helper()
		path := filepath.Join(dir, name)
		if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	const plain = "u32 f( u32 src ) {\n  u32 n = src + 1;\n  return n;\n}\n"
	const spelled = "u32 f( u32 oak_0gen_src ) {\n  u32 oak_0gen_n = oak_0gen_src + 1;\n  return oak_0gen_n;\n}\n"
	write(was, "a/one.c", plain)
	write(now, "a/one.c", spelled)
	write(was, "same.c", plain)
	write(now, "same.c", plain)
	var out bytes.Buffer
	if status := run([]string{was, now}, &out); status != 0 {
		t.Fatalf("status %d for two held pairs:\n%s", status, out.String())
	}
	for _, want := range []string{"one text but for 4 words of the compiler's binders: a/one.c", "the same bytes: same.c", "2 pairs: 2 held (1 of them the same bytes, 4 words of the compiler's binders in the others), 0 not, 0 files without a partner"} {
		if !strings.Contains(out.String(), want) {
			t.Errorf("the report lacks %q:\n%s", want, out.String())
		}
	}
	// A use that did not follow its binder, and a file on one side only.
	write(now, "a/one.c", strings.Replace(spelled, "oak_0gen_src + 1", "src + 1", 1))
	write(now, "new.c", plain)
	out.Reset()
	if status := run([]string{was, now}, &out); status != 1 {
		t.Fatalf("status %d for a pair that is not one text and a file without a partner:\n%s", status, out.String())
	}
	for _, want := range []string{"NOT ONE TEXT: a/one.c", "a word of its old spelling was left: src", "NO PARTNER: new.c (after only)", "1 not, 1 files without a partner"} {
		if !strings.Contains(out.String(), want) {
			t.Errorf("the report lacks %q:\n%s", want, out.String())
		}
	}
	// The deriver's former repair: the binder in the code, and its name
	// in a comment; the name in the code is no respelling.
	const repaired = "// fn hash(__drv_v: P)\nu64 hash( P __drv_v ) {\n  return __drv_v.x;\n}\n"
	if faults, changed := compare(repaired, "// fn hash(v: P)\nu64 hash( P oak_0gen_v ) {\n  return oak_0gen_v.x;\n}\n"); len(faults) != 0 || changed != 3 {
		t.Errorf("the former repair is not held (%d words): %v", changed, faults)
	}
	if faults, _ := compare(repaired, "// fn hash(v: P)\nu64 hash( P v ) {\n  return v.x;\n}\n"); len(faults) == 0 {
		t.Errorf("a binder under the generator's name in the code is held as a respelling of the former repair")
	}
	// Two files.
	out.Reset()
	if status := run([]string{filepath.Join(was, "same.c"), filepath.Join(now, "same.c")}, &out); status != 0 || !strings.Contains(out.String(), "the same bytes") {
		t.Errorf("status %d for two files that are the same:\n%s", status, out.String())
	}
}
