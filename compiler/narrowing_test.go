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

// narrowedName is a function whose outer arm narrows NAME to its first
// constructor and whose body then matches NAME again with INNER.
type narrowedName struct {
	name string
	// source has INNER where the second match stands.
	source string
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
			one := New().WithSource("narrowed.oak", strings.ReplaceAll(row.source, "INNER", oneArm))
			said := refusedWith(t, one)
			if said == nil {
				t.Fatalf("a match with the one arm .Some is accepted after the name is given another value\n%s", strings.ReplaceAll(row.source, "INNER", oneArm))
			}
			for _, line := range said {
				if !strings.HasPrefix(line, "OAK-T0201 ") {
					t.Errorf("refused with %q, want OAK-T0201 alone", line)
				}
			}
			both := New().WithSource("narrowed.oak", strings.ReplaceAll(row.source, "INNER", bothArms))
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
	for _, row := range []struct{ name, source string }{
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
	} {
		t.Run(row.name, func(t *testing.T) {
			one := New().WithSource("narrowed.oak", strings.ReplaceAll(row.source, "INNER", oneArm))
			if said := refusedWith(t, one); said != nil {
				t.Fatalf("the match with the one arm is refused: %s", strings.Join(said, "; "))
			}
			both := New().WithSource("narrowed.oak", strings.ReplaceAll(row.source, "INNER", bothArms))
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
