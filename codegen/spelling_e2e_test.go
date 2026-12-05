package codegen_test

import (
	"os/exec"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/codegen"
	"github.com/SCKelemen/oak/compiler"
)

// namesOutsideASCII are identifiers the scanner accepts and a C compiler
// does not, the ones beside them that a C compiler happens to accept, and
// ASCII names that read like the C spelling of one of them
// (docs/spec/90-backend.md, "C identifier mangling"). The first five are
// the programs of the finding (docs/notes/v1-roadmap-2026-12/language-types.md,
// A13 / X3): the C compiler refused the first four with "character
// <U+200D> not allowed in an identifier" and "unexpected character
// <U+FF41>".
//
// `café` is here twice, with the precomposed letter and with `e` and a
// combining accent: two names that differ by normal form only, which the
// language holds apart today and the backend must too. Which of these
// names the language keeps is not this test's question.
var namesOutsideASCII = []string{
	"a‍b",   // U+200D, zero width joiner
	"a‌b",   // U+200C, zero width non-joiner
	"café", // U+0301, a combining mark
	"ａ",     // U+FF41, a fullwidth letter
	"café",  // U+00E9, the precomposed letter
	"а",     // U+0430, Cyrillic
	"λ",     // U+03BB, Greek
	"größe_max",
	"x_é", // an underscore before the escape
	"é_x",
	"\U0001d4b3", // beyond the basic plane
	// A sum type's variant begins with a capital of ASCII.
	"Café", "Café", "A‍B", "Größe", "Zλ", "Xａ",
	// ASCII names that read like a spelling. `x__U0000e9` stood here until
	// a name that holds `__` was reserved in a file given alone as it is in
	// a package (docs/spec/83-modules.md section 7, OAK-M0108): the
	// language took it away, and no source declares it beside `x_é`.
	"caf_U0000e9", "cafe_U000301", "a_U00200db", "U0003bb", "_U0003bb", "x_U00005fU0000e9",
	"Caf_U0000e9", "Cafe_U000301",
}

// TestNamesOutsideASCIIBuildAndRun declares every name of namesOutsideASCII
// as a local, a top-level binding, a binder (alone and hiding a top-level
// binding), a parameter, a function, a record field, a type, a variant and
// a generic function, in the programs TestReservedNamesBuildAndRun
// builds. Each program must be written in ASCII outside its comments and
// string literals, compile as C99, and exit 42, which it does only when
// every name kept its own value: two names with one spelling would be one
// variable, or a redefinition.
//
// Before the spelling the local, global and parameter programs stopped in
// the C compiler at the first joiner.
func TestNamesOutsideASCIIBuildAndRun(t *testing.T) {
	cc, err := exec.LookPath("cc")
	if err != nil {
		cc = ""
	}
	dir := t.TempDir()
	helpers := map[string]bool{}
	for _, position := range namePositions {
		position := position
		if position.name == "instance" {
			// The instances of a generic are named in the generic program.
			continue
		}
		t.Run(position.name, func(t *testing.T) {
			var candidates []string
			for _, name := range namesOutsideASCII {
				// A binder that begins with a capital of ASCII is a variant
				// pattern, and no binder.
				capital := name[0] >= 'A' && name[0] <= 'Z'
				if capital && (position.name == "binder" || position.name == "shadowed") {
					continue
				}
				if position.admits == nil || position.admits(name) {
					candidates = append(candidates, name)
				}
			}
			accepted := frontEndAccepts(t, position, candidates, helpers)
			if len(accepted) != len(candidates) {
				t.Fatalf("the front end accepts %q of %q as %s; the test must be told which names the language took away",
					accepted, candidates, position.name)
			}
			source, _ := namesProgram(position, accepted, helpers)
			generated, err := compiler.New().WithSource("names_outside_ascii.oak", source).EmitC().Get()
			if err != nil {
				t.Fatalf("Oak compilation of %d names as %s: %v", len(accepted), position.name, err)
			}
			if strings.Contains(generated, "OAK_UNSUPPORTED") {
				t.Fatalf("unsupported C lowering in the %s program", position.name)
			}
			if lines := linesOutsideASCII(generated); len(lines) != 0 {
				t.Fatalf("the %s program holds characters outside ASCII in its C code:\n%s", position.name, strings.Join(lines, "\n"))
			}
			if cc == "" {
				t.Skip("no C compiler on PATH: the program was emitted and read, not built")
			}
			if status := buildAndRunC(t, cc, dir, "ascii_"+position.name, generated); status != 42 {
				t.Fatalf("%d names as %s: the program exits %d, want 42; the names that give a wrong result: %q",
					len(accepted), position.name, status, wrongAtRunTime(t, cc, dir, position, accepted, helpers))
			}
		})
	}
}

// linesOutsideASCII returns the lines of C source that hold a byte outside
// ASCII anywhere but in a comment, a string literal or a character
// constant, where the name of a source file and the Oak spelling of a
// declaration may stand as they are written.
func linesOutsideASCII(source string) []string {
	var lines []string
	line, flagged := 1, 0
	for i := 0; i < len(source); {
		c := source[i]
		switch {
		case strings.HasPrefix(source[i:], "/*"):
			end := strings.Index(source[i+2:], "*/")
			if end < 0 {
				end = len(source) - i - 4
			}
			line += strings.Count(source[i:i+end+4], "\n")
			i += end + 4
		case strings.HasPrefix(source[i:], "//"):
			end := strings.IndexByte(source[i:], '\n')
			if end < 0 {
				end = len(source) - i
			}
			i += end
		case c == '"' || c == '\'':
			i++
			for i < len(source) && source[i] != c && source[i] != '\n' {
				if source[i] == '\\' {
					i++
				}
				i++
			}
			i++
		case c == '\n':
			line++
			i++
		case c >= 0x80:
			if flagged != line {
				flagged = line
				start := strings.LastIndexByte(source[:i], '\n') + 1
				end := strings.IndexByte(source[i:], '\n')
				if end < 0 {
					end = len(source) - i
				}
				lines = append(lines, source[start:i+end])
			}
			i++
		default:
			i++
		}
	}
	return lines
}

// The reader of the test above must find what it looks for: a name left
// as it was written is reported, and one in a comment or a string is not.
func TestLinesOutsideASCII(t *testing.T) {
	source := "/* café */\n// café\nstatic const char *s = \"café\"; char c = 'é';\nstatic int café = 1;\nint x; /* é */ int λ;\n"
	lines := linesOutsideASCII(source)
	want := []string{"static int café = 1;", "int x; /* é */ int λ;"}
	if strings.Join(lines, "\n") != strings.Join(want, "\n") {
		t.Fatalf("linesOutsideASCII = %q, want %q", lines, want)
	}
}

// spellingProgram uses names outside ASCII in the constructs that name
// one thing after another: a method after its receiver, the
// instance of a generic type after its argument, a container after its
// element, a layout assertion after a record and its field, a
// trampoline after the functions it joins, a tag and a constructor after
// a variant, the payload member of a variant inside a nested pattern, and
// the table of an addressed global. It exits 42.
const spellingProgram = `
Größe: type = struct {
  breite: u32
  höhe: u32
}

Zähler[T]: type = struct { wert: T }

Farbe: type = Röt: u32 | Grün | Blau: Größe

Hülle: type = Voll: Farbe | Leer

Klein: type = u8 where value < u8(40)

fläche: (g: Größe): u32 = g.breite * g.höhe

höher: (g: Größe, um: u32): Größe = Größe { breite: g.breite, höhe: g.höhe + um }

fn (f: Farbe) stärke(): u32 = f ? | .Röt(s) => s | .Grün => u32(2) | .Blau(g) => fläche(g)

fn (f: Farbe) heller(um: u32): u32 = f.stärke() + um

summe: (größen: []Größe): u32 {
  gesamt: u32 = 0
  i: u32 = 0
  while i < len(größen) {
    gesamt = gesamt + fläche(größen[i])
    i = i + 1
  }
  gesamt
}

gerade: (n: u32): Bool {
  n == u32(0) ? { true } | { ungeräde(n - u32(1)) }
}

ungeräde: (n: u32): Bool {
  n == u32(0) ? { false } | { gerade(n - u32(1)) }
}

zählen: (n, bisher: u32): u32 = n ?
  | 0 -> bisher
  | _ -> zählen(n - u32(1), bisher + u32(2))

wähle[T]: (erstes: T, zweites: T): T = erstes

tiefe: (h: Hülle): u32 = h ?
  | .Voll(.Röt(7)) => u32(1)
  | .Voll(.Grün) => u32(2)
  | .Voll(wert) => u32(3)
  | .Leer => u32(4)

farbwert: (f: Farbe): u32 = f ?
  | .Röt(stärke) => stärke
  | .Grün => u32(2)
  | .Blau(g) => fläche(g)

zähler_stand: u32 = 0

main: (): i32 {
  g: Größe = Größe { breite: u32(3), höhe: u32(4) }
  assert(fläche(g) == u32(12))
  assert(höher(g, u32(1)).höhe == u32(5))
  assert(g == Größe { breite: u32(3), höhe: u32(4) })
  assert(size_of[Größe]() == u32(8))
  assert(offset_of[Größe](höhe) == u32(4))
  feld: [2]Größe = [g, höher(g, u32(2))]
  assert(summe(view(&feld)) == u32(30))
  z: Zähler[Größe]
  z.wert = g
  assert(z.wert.höhe == u32(4))
  k: Zähler[Klein]
  k.wert = Klein(u8(9))
  assert(u8(k.wert) == u8(9))
  rot: Farbe = .Röt(u32(5))
  assert(rot.stärke() == u32(5))
  assert(rot.heller(u32(2)) == u32(7))
  assert(gerade(u32(10)))
  assert(!ungeräde(u32(10)))
  assert(zählen(u32(5), u32(0)) == u32(10))
  assert(wähle[Größe](g, höher(g, u32(9))).höhe == u32(4))
  assert(wähle[u32](u32(1), u32(2)) == u32(1))
  assert(tiefe(.Voll(.Röt(u32(7)))) == u32(1))
  assert(tiefe(.Voll(.Röt(u32(8)))) == u32(3))
  assert(tiefe(.Voll(.Grün)) == u32(2))
  assert(tiefe(.Leer) == u32(4))
  assert(farbwert(.Röt(u32(5))) == u32(5))
  assert(farbwert(.Blau(g)) == u32(12))
  f: Farbe = .Blau(g)
  assert(f == .Blau(g))
  assert(forall (prüfung: u8) { prüfung & u8(0) == u8(0) })
  zähler_stand = zähler_stand + u32(1)
  zähler_stand == u32(1) ? 42 | 1
}
`

// The parts of a longer name are spelled like names: the program above
// is written in ASCII outside its comments, builds and runs, and its
// header declares the same names.
func TestComposedNamesOutsideASCII(t *testing.T) {
	generated, err := compiler.New().WithSource("composed_names.oak", spellingProgram).EmitC().Get()
	if err != nil {
		t.Fatalf("Oak compilation: %v", err)
	}
	if strings.Contains(generated, "OAK_UNSUPPORTED") {
		t.Fatalf("unsupported C lowering")
	}
	if lines := linesOutsideASCII(generated); len(lines) != 0 {
		t.Fatalf("the program holds characters outside ASCII in its C code:\n%s", strings.Join(lines, "\n"))
	}
	for _, want := range []string{
		"oak_Gr_U0000f6_U0000dfe",                        // the record
		"h_U0000f6he",                                    // its field
		"oak_fl_U0000e4che",                              // a function
		"oak_Farbe_R_U0000f6t(",                          // a constructor
		"oak_Farbe_tag_Gr_U0000fcn",                      // a tag
		"oak_Z_U0000e4hler_Gr_U0000f6_U0000dfe",          // an instance named after its argument
		"oak_view_oak_Gr_U0000f6_U0000dfe",               // a container named after its element
		"oak_layout_off_Gr_U0000f6_U0000dfe_h_U0000f6he", // a layout assertion
		"oak_5Farbe_st_U0000e4rke",                       // a method: the receiver's length, the receiver, the method
		"oak_tramp_gerade_unger_U0000e4de",               // a trampoline named after the functions it joins
		"// @identifier: fläche",                         // a comment names the declaration as the program does
	} {
		if !strings.Contains(generated, want) {
			t.Errorf("the generated C does not hold %q", want)
		}
	}
	header, err := compiler.New().WithSource("composed_names.oak", strings.Replace(spellingProgram, "\nfläche:", "\npub fläche:", 1)).EmitHeader().Get()
	if err != nil {
		t.Fatalf("header: %v", err)
	}
	if lines := linesOutsideASCII(header); len(lines) != 0 {
		t.Fatalf("the header holds characters outside ASCII in its C code:\n%s", strings.Join(lines, "\n"))
	}
	if want := "u32 (oak_fl_U0000e4che)( oak_Gr_U0000f6_U0000dfe oak_id_g );"; !strings.Contains(header, want) {
		t.Errorf("the header does not declare %q:\n%s", want, header)
	}
	if cc, err := exec.LookPath("cc"); err == nil {
		if status := buildAndRunC(t, cc, t.TempDir(), "composed", generated); status != 42 {
			t.Fatalf("the program exits %d, want 42", status)
		}
	}
	// The native lanes and the test runner name a function without
	// emitting the unit, by the same function.
	if got, want := codegen.CFunctionName("main", "fläche"), "oak_fl_U0000e4che"; got != want {
		t.Errorf("CFunctionName(fläche) = %q, want %q", got, want)
	}
	if !strings.Contains(generated, codegen.CFunctionName("main", "fläche")+"(") {
		t.Errorf("the generated C does not define the symbol CFunctionName gives fläche")
	}
}
