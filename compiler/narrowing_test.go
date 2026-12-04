package compiler

import (
	"strings"
	"testing"
)

// Inside a constructor arm the scrutinee is known to be that constructor
// (docs/spec/30-adts-patterns.md section 8). The checker narrows the name
// a match inspects for the body of the arm, and kept the narrowing
// whatever the body did to the name: after `o = .None` a match on `o`
// with the one arm `.Some(j)` was accepted as exhaustive and trapped
// when it ran, and an arm `.None` was reported as impossible
// (OAK-T0203) and was the one taken. An arm whose body may give the name
// another value does not narrow it.

// narrowedName is a function whose outer arm narrows a name to its first
// constructor and whose body then matches a name again where INNER
// stands: the name itself, or a binding that took the narrowing with its
// value.
type narrowedName struct {
	name string
	// source has INNER where the second match stands.
	source string
	// matched is the name the second match inspects; o where it is
	// empty.
	matched string
}

// with puts a match in a row's source, on the name the row matches.
func (row narrowedName) with(match string) string {
	if row.matched != "" {
		match = row.matched + strings.TrimPrefix(match, "o")
	}
	return strings.ReplaceAll(row.source, "INNER", match)
}

var namesThatChange = []narrowedName{
	{name: "an assignment before the match", source: `Opt: type = None | Some: u32
f: (seed: Opt): u32 {
  o: Opt = seed
  o ? .Some(k) => {
    o = .None
    INNER
  } | .None => u32(7)
}
main: (): i32 = i32(u8_trunc_u32(f(.Some(40))))
`},
	{name: "an assignment after the match, in a loop", source: `Opt: type = None | Some: u32
f: (seed: Opt): u32 {
  o: Opt = seed
  n: u32 = 0
  o ? .Some(k) => {
    i: u32 = 0
    while i < 2 {
      n = INNER
      o = .None
      i = i + 1
    }
  } | .None => { }
  n
}
main: (): i32 = i32(u8_trunc_u32(f(.Some(40))))
`},
	{name: "an assignment in a conditional", source: `Opt: type = None | Some: u32
f: (seed: Opt): u32 {
  o: Opt = seed
  o ? .Some(k) => {
    k > 1 ? { o = .None } | { }
    INNER
  } | .None => u32(7)
}
main: (): i32 = i32(u8_trunc_u32(f(.Some(40))))
`},
	{name: "the function's parameter", source: `Opt: type = None | Some: u32
f: (o: Opt): u32 = o ? .Some(k) => { o = .None; INNER } | .None => u32(7)
main: (): i32 = i32(u8_trunc_u32(f(.Some(40))))
`},
	{name: "a binding of the package that a call assigns", source: `Opt: type = None | Some: u32
o: Opt
reset: (): () { o = .None }
f: (): u32 {
  o = .Some(40)
  o ? .Some(k) => { reset(); INNER } | .None => u32(7)
}
main: (): i32 = i32(u8_trunc_u32(f()))
`},
	{name: "a binding of the package that the arm assigns", source: `Opt: type = None | Some: u32
o: Opt
f: (): u32 {
  o = .Some(40)
  o ? .Some(k) => { o = .None; INNER } | .None => u32(7)
}
main: (): i32 = i32(u8_trunc_u32(f()))
`},
	{name: "an instance of a generic sum type", source: `Opt[T]: type = | Some: T | None
f: (seed: Opt[u32]): u32 {
  o: Opt[u32] = seed
  o ? .Some(k) => {
    o = .None
    INNER
  } | .None => u32(7)
}
main: (): i32 = i32(u8_trunc_u32(f(.Some(40))))
`},
	// A binding takes the narrowing with the value, and is held to the
	// rule in its own scope.
	{name: "a copy of the name, assigned", matched: "p", source: `Opt: type = None | Some: u32
f: (o: Opt): u32 = o ? .Some(k) => {
    p := o
    p = .None
    INNER
  } | .None => u32(7)
main: (): i32 = i32(u8_trunc_u32(f(.Some(40))))
`},
	{name: "a copy of a copy, assigned", matched: "q", source: `Opt: type = None | Some: u32
f: (o: Opt): u32 = o ? .Some(k) => {
    p := o
    q := p
    q = .None
    INNER
  } | .None => u32(7)
main: (): i32 = i32(u8_trunc_u32(f(.Some(40))))
`},
	{name: "a copy through a conditional, assigned", matched: "p", source: `Opt: type = None | Some: u32
f: (o: Opt): u32 = o ? .Some(k) => {
    p := k > 1 ? o | o
    p = .None
    INNER
  } | .None => u32(7)
main: (): i32 = i32(u8_trunc_u32(f(.Some(40))))
`},
	{name: "a copy assigned after the match, in a loop", matched: "p", source: `Opt: type = None | Some: u32
f: (o: Opt): u32 {
  n: u32 = 0
  o ? .Some(k) => {
    p := o
    i: u32 = 0
    while i < 2 {
      n = INNER
      p = .None
      i = i + 1
    }
  } | .None => { }
  n
}
main: (): i32 = i32(u8_trunc_u32(f(.Some(40))))
`},
	{name: "a binder of the whole name, assigned", matched: "q", source: `Opt: type = None | Some: u32
f: (o: Opt): u32 = o ? .Some(k) => (o ? q => {
    q = .None
    INNER
  }) | .None => u32(7)
main: (): i32 = i32(u8_trunc_u32(f(.Some(40))))
`},
}

const (
	// oneArm is exhaustive only where the name is narrowed to Some.
	oneArm = "o ? .Some(j) => j + 2"
	// bothArms has the arm the narrowing would rule out.
	bothArms = "o ? .Some(j) => j + 2 | .None => u32(140)"
)

// TestANameTheArmChangesIsNotNarrowed holds each way the body of an arm
// can give the narrowed name another value. A match on the name after it
// needs every arm: with one it is refused as not exhaustive (OAK-T0201),
// and with both it is accepted, no arm of it is reported, and the program
// takes the arm for the constructor that was assigned.
func TestANameTheArmChangesIsNotNarrowed(t *testing.T) {
	for _, row := range namesThatChange {
		t.Run(row.name, func(t *testing.T) {
			one := New().WithSource("narrowed.oak", row.with(oneArm))
			said := refusedWith(t, one)
			if said == nil {
				t.Fatalf("a match with the one arm .Some is accepted after the name is given another value\n%s", row.with(oneArm))
			}
			for _, line := range said {
				if !strings.HasPrefix(line, "OAK-T0201 ") {
					t.Errorf("refused with %q, want OAK-T0201 alone", line)
				}
			}
			both := New().WithSource("narrowed.oak", row.with(bothArms))
			model, err := both.WithCodegenChecks().Check().Get()
			if err != nil {
				t.Fatalf("the match with both arms is refused: %v", err)
			}
			for _, d := range model.Diagnostics {
				if d.Code == "OAK-T0203" || d.Code == "OAK-T0202" {
					t.Errorf("an arm is reported as one that cannot run: %s %s", d.Code, d.Message)
				}
			}
			if testing.Short() {
				return
			}
			if _, code, abnormal := buildAndRunFrom(t, "narrowed", both); abnormal || code != 140 {
				t.Fatalf("the program exits %d (abnormally: %t), want 140: the arm for the constructor that was assigned", code, abnormal)
			}
		})
	}
}

// TestANameTheArmLeavesIsNarrowed holds the narrowing where it is a fact:
// a body that does not assign the name reads it as the constructor, a
// match on it needs the one arm, and an arm for another constructor is
// reported. A comparison of the name, a call that takes it and an
// assignment to another name change nothing.
func TestANameTheArmLeavesIsNarrowed(t *testing.T) {
	for _, row := range []narrowedName{
		{name: "nothing is assigned", source: `Opt: type = None | Some: u32
f: (o: Opt): u32 = o ? .Some(k) => (INNER) | .None => u32(7)
main: (): i32 = i32(u8_trunc_u32(f(.Some(40))))
`},
		{name: "another name is assigned, and the name is read", source: `Opt: type = None | Some: u32
same: (x: Opt): Opt = x
f: (seed: Opt): u32 {
  o: Opt = seed
  other: Opt = .None
  o ? .Some(k) => {
    other = same(o)
    o == .None ? u32(1) | (INNER)
  } | .None => u32(7)
}
main: (): i32 = i32(u8_trunc_u32(f(.Some(40))))
`},
		{name: "a binding of the package, and no call", source: `Opt: type = None | Some: u32
o: Opt
f: (): u32 {
  o = .Some(40)
  o ? .Some(k) => (INNER) | .None => u32(7)
}
main: (): i32 = i32(u8_trunc_u32(f()))
`},
		{name: "a copy of the name that nothing assigns", matched: "p", source: `Opt: type = None | Some: u32
f: (o: Opt): u32 = o ? .Some(k) => {
    p := o
    INNER
  } | .None => u32(7)
main: (): i32 = i32(u8_trunc_u32(f(.Some(40))))
`},
	} {
		t.Run(row.name, func(t *testing.T) {
			one := New().WithSource("narrowed.oak", row.with(oneArm))
			if said := refusedWith(t, one); said != nil {
				t.Fatalf("the match with the one arm is refused: %s", strings.Join(said, "; "))
			}
			both := New().WithSource("narrowed.oak", row.with(bothArms))
			model, err := both.WithCodegenChecks().Check().Get()
			if err != nil {
				t.Fatalf("the match with both arms is refused: %v", err)
			}
			reported := false
			for _, d := range model.Diagnostics {
				reported = reported || d.Code == "OAK-T0203"
			}
			if !reported {
				t.Errorf("the arm for another constructor is not reported (OAK-T0203)")
			}
			if testing.Short() {
				return
			}
			if _, code, abnormal := buildAndRunFrom(t, "narrowed", one); abnormal || code != 42 {
				t.Fatalf("the program exits %d (abnormally: %t), want 42", code, abnormal)
			}
		})
	}
}

// TestANameAFunctionOfTheBodyAssignsIsNotNarrowed holds the one way a
// local changes without the arm writing it: a function declared in the
// body captures the local and assigns it, and the arm calls a function.
// The compiled lanes refuse the capture (OAK-T0401), and a literal that
// captures a local is refused by every command. A command that generates
// no code runs the declared function in the environment it was declared
// in, and there the match with one arm was accepted and its evaluation
// failed, so a theorem about it was left open. The match is refused as
// not exhaustive for those commands too.
func TestANameAFunctionOfTheBodyAssignsIsNotNarrowed(t *testing.T) {
	for _, row := range []narrowedName{
		{name: "a function declared before the match", source: `Opt: type = None | Some: u32
f: (seed: Opt): u32 {
  o: Opt = seed
  clear: (): () { o = .None }
  o ? .Some(k) => { clear(); INNER } | .None => u32(7)
}
main: (): i32 = i32(u8_trunc_u32(f(.Some(40))))
`},
	} {
		t.Run(row.name, func(t *testing.T) {
			// As a command that generates no code checks the program.
			_, err := New().WithSource("narrowed.oak", row.with(oneArm)).Check().Get()
			if err == nil {
				t.Fatalf("a match with the one arm .Some is accepted after a call that assigns the name\n%s", row.with(oneArm))
			}
			refusal, coded := err.(*DiagnosticError)
			if !coded {
				t.Fatalf("the check stopped without a diagnostic: %v", err)
			}
			for _, line := range saidBy(refusal.Diagnostics) {
				if !strings.HasPrefix(line, "OAK-T0201 ") {
					t.Errorf("refused with %q, want OAK-T0201 alone", line)
				}
			}
			if _, err := New().WithSource("narrowed.oak", row.with(bothArms)).Check().Get(); err != nil {
				t.Fatalf("the match with both arms is refused: %v", err)
			}
		})
	}
}

// TestARefusedMatchSaysWhereTheNarrowingEnded holds what the diagnostic
// tells an author who wrote the one arm for the constructor the arm
// around matched. "uncovered case: .None" is true by the rule and reads
// as a mistake of the compiler's; the diagnostic says that the name was
// matched as .Some, that it is not read as that constructor, and where
// it is given another value, with a label at that place. A name that a
// call may assign has no such place and is told of the call.
func TestARefusedMatchSaysWhereTheNarrowingEnded(t *testing.T) {
	for _, row := range []struct {
		name, source string
		// says are pieces of the note, and line the line the label
		// stands at; 0 for a narrowing a call ends.
		says []string
		line int
	}{
		{name: "the name is assigned the constructor it had", line: 5,
			says: []string{"o was matched as .Some by the arm around this match", "assigned at line 5, column 5", "section 8"},
			source: `Opt: type = None | Some: u32
f: (seed: Opt): u32 {
  o: Opt = seed
  o ? .Some(k) => {
    o = .Some(k + 2)
    o ? .Some(j) => j
  } | .None => u32(7)
}
main: (): i32 = i32(u8_trunc_u32(f(.Some(40))))
`},
		{name: "a copy is assigned", line: 4,
			says: []string{"p took the value of a name that an arm had matched as .Some", "assigned at line 4, column 5"},
			source: `Opt: type = None | Some: u32
f: (o: Opt): u32 = o ? .Some(k) => {
    p := o
    p = .None
    p ? .Some(j) => j + 2
  } | .None => u32(7)
main: (): i32 = i32(u8_trunc_u32(f(.Some(40))))
`},
		{name: "a binding of the package and a call",
			says: []string{"o was matched as .Some by the arm around this match", "a call in its scope may assign it"},
			source: `Opt: type = None | Some: u32
o: Opt
reset: (): () { o = .None }
f: (): u32 {
  o = .Some(40)
  o ? .Some(k) => { reset(); o ? .Some(j) => j + 2 } | .None => u32(7)
}
main: (): i32 = i32(u8_trunc_u32(f()))
`},
	} {
		t.Run(row.name, func(t *testing.T) {
			_, err := New().WithSource("narrowed.oak", row.source).WithCodegenChecks().Check().Get()
			refusal, coded := err.(*DiagnosticError)
			if !coded || len(refusal.Diagnostics) != 1 || refusal.Diagnostics[0].Code != "OAK-T0201" {
				t.Fatalf("want one OAK-T0201, got %v", err)
			}
			d := refusal.Diagnostics[0]
			var notes []string
			for _, advice := range d.Advice {
				notes = append(notes, advice.Message)
			}
			told := strings.Join(notes, "\n")
			for _, piece := range row.says {
				if !strings.Contains(told, piece) {
					t.Errorf("the diagnostic does not say %q:\n%s", piece, told)
				}
			}
			labelled := 0
			for _, label := range d.Labels {
				if strings.Contains(label.Message, "is given another value here") {
					labelled = int(label.Range.Start.Line) + 1
				}
			}
			if labelled != row.line {
				t.Errorf("the place the name changes is labelled at line %d, want %d", labelled, row.line)
			}
		})
	}
}
