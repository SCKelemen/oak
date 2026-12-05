package metal

import (
	"os"
	"sort"
	"strings"
	"testing"
)

// nameUniverse is a set of names an Oak program can declare, built from
// stems and not listed: every sequence of up to three stems joined by an
// underscore, with and without an underscore before and after. The stems
// are the shapes a spelling could be confused by: the emitter's prefixes
// and suffix as words, words of the device, a name that reads as an
// escape, a character outside ASCII. A name with `__` in it is no
// identifier of Oak (docs/spec/83-modules.md section 7) and is left out.
func nameUniverse() []string {
	stems := []string{"a", "x", "len", "id", "oak", "ty", "kernel", "helper", "in", "class", "min", "uint", "U0000e9", "é", "n1"}
	seen := map[string]bool{}
	var names []string
	add := func(name string) {
		if strings.Contains(name, "__") || seen[name] {
			return
		}
		seen[name] = true
		names = append(names, name)
	}
	var build func(prefix string, depth int)
	build = func(prefix string, depth int) {
		for _, stem := range stems {
			name := stem
			if prefix != "" {
				name = prefix + "_" + stem
			}
			add(name)
			add("_" + name)
			add(name + "_")
			add("_" + name + "_")
			if depth < 3 {
				build(name, depth+1)
			}
		}
	}
	build("", 1)
	sort.Strings(names)
	return names
}

// TestTwoNamesAreNeverWrittenAlike holds every spelling of names.go to be
// injective, and the families to be apart: over the universe, no two
// things a kernel can declare are written as one identifier. The value
// `class_` and the value `class` were, until 2026-12-04, and so were
// `n_len_` and `n_len`.
func TestTwoNamesAreNeverWrittenAlike(t *testing.T) {
	names := nameUniverse()
	if len(names) < 10000 {
		t.Fatalf("the universe has %d names, which is too few to say anything", len(names))
	}
	written := map[string]string{}
	write := func(spelling, what string) {
		if earlier, taken := written[spelling]; taken && earlier != what {
			t.Fatalf("%s and %s are both written %s", earlier, what, spelling)
		}
		written[spelling] = what
	}
	hosts := map[string]string{}
	for _, name := range names {
		write(Value(name), "the value "+name)
		write(Length(name), "the length of the buffer "+name)
		write(Crossed(name), "the scalar "+name+" as it crosses")
		write(Record(name), "the record "+name)
		write(Function(name), "the kernel "+name)
		write(Helper(name), "the helper "+name)
		host := HostName(name)
		if earlier, taken := hosts[host]; taken {
			t.Fatalf("the kernels %s and %s are both asked for as %s", earlier, name, host)
		}
		hosts[host] = name
		for i := 0; i < len(host); i++ {
			if c := host[i]; !isWordByte(c) || c >= 0x80 {
				t.Fatalf("the host name of %s is %q, which is not ASCII of an identifier", name, host)
			}
		}
	}
	// A record parameter's fields: every pair of a sample of the names.
	sample := names
	if len(sample) > 150 {
		step := len(sample) / 150
		var picked []string
		for i := 0; i < len(sample); i += step {
			picked = append(picked, sample[i])
		}
		sample = append(picked, "a", "a_", "_a", "_a_", "len", "_len", "x_len", "x_len_")
	}
	for _, parameter := range sample {
		for _, field := range sample {
			write(Field(parameter, field), "the field "+field+" of the parameter "+parameter)
			write(FieldLength(parameter, field), "the length of the field "+field+" of the parameter "+parameter)
		}
	}
	// Every spelling is ASCII of an identifier, under one of the prefixes.
	for spelling, what := range written {
		if !strings.HasPrefix(spelling, "oak_") {
			t.Fatalf("%s is written %s, which is not under the emitter's prefix", what, spelling)
		}
		for i := 0; i < len(spelling); i++ {
			if c := spelling[i]; !isWordByte(c) || c >= 0x80 {
				t.Fatalf("%s is written %q, which the device's compiler does not read as an identifier", what, spelling)
			}
		}
	}
	t.Logf("%d names, %d spellings, no two alike", len(names), len(written))
}

// runtimeNames are the identifiers the emitter makes up itself, beside
// the ones of the runtime's text: the fault word, a group kernel's lane
// and scratch, the temporaries of the reductions.
var runtimeNames = []string{
	"oak_fault", "oak_lid", "oak_z", "oak_scratch1", "oak_gl1", "oak_gt1", "oak_lo1", "oak_m1", "oak_run1",
	"oak_b", "oak_r", "oak_s", "oak_off", "oak_pair1",
}

// TestTheRuntimeNamesNoFamilyOfTheProgram holds the emitter's own names
// apart from the families its spellings are in: a name of the runtime
// that began with one of their prefixes could be the spelling of a name
// of the program.
func TestTheRuntimeNamesNoFamilyOfTheProgram(t *testing.T) {
	var own []string
	own = append(own, runtimeNames...)
	for _, text := range []string{prelude, fitHelper} {
		for _, word := range strings.FieldsFunc(text, func(r rune) bool { return !isWordByte(byte(r)) || r >= 0x80 }) {
			if strings.HasPrefix(word, "oak_") {
				own = append(own, word)
			}
		}
	}
	if len(own) < 20 {
		t.Fatalf("only %d names of the runtime were read", len(own))
	}
	for _, name := range own {
		for _, family := range []string{valuePrefix, typePrefix, kernelPrefix, helperPrefix} {
			if strings.HasPrefix(name, family) {
				t.Errorf("the runtime's %s begins with %s, the prefix of a family of the program's names", name, family)
			}
		}
		if strings.HasSuffix(name, lengthSuffix) {
			t.Errorf("the runtime's %s ends as the name of a buffer's length does", name)
		}
	}
}

// deviceWords reads testdata/msl_words.tsv: each word the device's
// compiler knows, with where it is from.
func deviceWords(t *testing.T) map[string]string {
	t.Helper()
	text, err := os.ReadFile("testdata/msl_words.tsv")
	if err != nil {
		t.Fatal(err)
	}
	found := map[string]string{}
	for _, line := range strings.Split(string(text), "\n") {
		if line == "" || strings.HasPrefix(line, "#") {
			continue
		}
		fields := strings.Split(line, "\t")
		if len(fields) != 8 {
			t.Fatalf("testdata/msl_words.tsv: %q has %d fields, want 8", line, len(fields))
		}
		found[fields[0]] = fields[1]
	}
	if len(found) < 700 {
		t.Fatalf("testdata/msl_words.tsv holds %d words", len(found))
	}
	return found
}

// TestNoWordOfTheDeviceIsUnderThePrefix holds the prefix to be the
// emitter's own: no word the device's compiler knows begins with it, and
// no word it knows is the spelling of a word it knows. The list is the
// device's answers for the identifier-shaped words of its language's
// specification and for names of its library beyond it
// (testdata/msl_words.tsv says where each is from).
func TestNoWordOfTheDeviceIsUnderThePrefix(t *testing.T) {
	known := deviceWords(t)
	for word := range known {
		if strings.HasPrefix(word, "oak_") || strings.HasPrefix(word, "OAK_") {
			t.Errorf("the device knows %s, which stands under the emitter's prefix", word)
		}
		for _, spelling := range []string{Value(word), Length(word), Record(word), Function(word), Helper(word)} {
			if from, isWord := known[spelling]; isWord {
				t.Errorf("%s is written %s, which the device knows (%s)", word, spelling, from)
			}
		}
	}
	// What the emitter writes of the device's language is the device's:
	// a word of mslWords that the device does not know would be a place
	// where a name of the program could stand bare and not be seen. Two
	// kinds of word are no identifiers to the compiler where nothing
	// declares them, so its answers lack them: the names of attributes
	// (the specification's chapter 5), and an enumerator the emitter
	// writes after its scope, `mem_flags::mem_threadgroup` (section 6.10.1).
	scoped := words(`host_name buffer thread_position_in_grid threadgroup_position_in_grid thread_position_in_threadgroup mem_threadgroup`)
	for word := range mslWords {
		if _, isWord := known[word]; !isWord && !scoped[word] {
			t.Errorf("the emitter writes %s as a word of the device's language, and the device's answers do not have it", word)
		}
	}
}

// TestBareNamesReadsCodeAsTheDeviceDoes holds the reading of emitted
// text: an identifier is a name unless it is the emitter's or a word of
// mslWords, a comment and a string hold no names, and the suffix of a
// number is no identifier.
func TestBareNamesReadsCodeAsTheDeviceDoes(t *testing.T) {
	for text, want := range map[string]string{
		"uint oak_id_x = 1u + 2uL + 0x1.8p+3f + 1e-3f + .5f; // x y z":     "",
		`[[host_name("relu")]] kernel void oak_kernel__relu(uint oak_id_g`: "",
		"oak_id_r1.field = y;":              "field y",
		"float2 v = INT_MAX;":               "INT_MAX float2 v",
		"return (oak_id_a ? oak_id_b : c);": "c",
		"uint x1u = 3u*n;":                  "n x1u",
		"device const uint* oak_id_x = oak_id_y + oak_subslice(1u, oak_id_w__len, oak_id_y__len, oak_fault);": "",
		"if (!(i < w_len)) { oak_raise(oak_fault, 5u); return ; }":                                            "i w_len",
		"bool oak_id_on = (oak_id_on__in != (uint)0);\n  float oak_id_s = precise::sqrt(oak_id_e);":           "",
		"x = \"a \\\" b\" + y;": "x y",
	} {
		if got := strings.Join(BareNames(text), " "); got != want {
			t.Errorf("BareNames(%q) = %q, want %q", text, got, want)
		}
	}
}
