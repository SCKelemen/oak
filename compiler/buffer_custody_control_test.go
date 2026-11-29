package compiler

import (
	"fmt"
	"slices"
	"strings"
	"testing"
)

// These are static ownership judgments. The only consuming operation is a
// value move into a record, with an abstract zero-length incoming buffer.
func TestBufferCustodyControlFlow(t *testing.T) {
	const prefix = `Holder: type = struct { data: Buffer[u8] }
check: (raw: c.Ptr, flag: Bool): u32 {
  n: u32 = 0
  unsafe {
    b: Buffer[u8] = c.own[u8](raw, u32(0))
`
	const suffix = "\n  }\n  n\n}\n"
	const move = "item: Holder = Holder { data: b }; n = len(item.data)"
	for _, test := range []struct {
		name, body string
		accepted   bool
	}{
		{"exclusive moves", "flag ? { " + move + " } | { " + move + " }", true},
		{"moved on one arm", "flag ? { " + move + " } | {}; n = len(b)", false},
		{"independent read in alternative", "flag ? { " + move + " } | { n = len(b) }", true},
		{"backedge", "while flag { " + move + " }", false},
		{"move then break", "while flag { " + move + "; break }", true},
		{"move on exit only", "while flag { flag ? { " + move + "; break } | {}; n = len(b) }", true},
		{"use after possible break", "while flag { " + move + "; break }; n = len(b)", false},
		{"nested loop exits inner only", "while flag { while flag { " + move + "; break } }", false},
		{"fresh each iteration", "while flag { fresh: Buffer[u8] = c.own[u8](raw, u32(0)); item: Holder = Holder { data: fresh }; n = len(item.data) }", true},
	} {
		t.Run(test.name, func(t *testing.T) {
			_, err := New().WithSource("custody.oak", prefix+test.body+suffix).Check().Get()
			if test.accepted && err != nil {
				t.Fatalf("valid custody path rejected: %v", err)
			}
			if !test.accepted && (err == nil || !strings.Contains(err.Error(), "OAK-B0111")) {
				t.Fatalf("expected OAK-B0111, got %v", err)
			}
		})
	}
}

// Compare the checker to finite reachability over the concrete states alive
// and moved. Loops explore states until the two-element head set stabilizes.
func TestBufferCustodyAgainstReachablePaths(t *testing.T) {
	const live = 1
	const moved = 2
	type cmd struct {
		kind     string
		children []*cmd
	}
	type paths struct {
		next, breaks int
		fault        bool
	}
	var run func(*cmd, int) paths
	run = func(c *cmd, states int) paths {
		if states == 0 {
			return paths{}
		}
		switch c.kind {
		case "skip":
			return paths{next: states}
		case "use":
			return paths{next: states & live, fault: states&moved != 0}
		case "move":
			p := paths{fault: states&moved != 0}
			if states&live != 0 {
				p.next = moved
			}
			return p
		case "break":
			return paths{breaks: states}
		case "seq":
			a := run(c.children[0], states)
			b := run(c.children[1], a.next)
			return paths{b.next, a.breaks | b.breaks, a.fault || b.fault}
		case "choice":
			a, b := run(c.children[0], states), run(c.children[1], states)
			return paths{a.next | b.next, a.breaks | b.breaks, a.fault || b.fault}
		default:
			result := paths{next: states}
			seen := 0
			for head := states; head != 0; {
				seen |= head
				body := run(c.children[0], head)
				result.next |= body.next | body.breaks
				result.fault = result.fault || body.fault
				head = body.next &^ seen
			}
			return result
		}
	}
	var render func(*cmd, *int) string
	render = func(c *cmd, serial *int) string {
		switch c.kind {
		case "skip":
			return "n = n + 1\n"
		case "use":
			return "n = len(b)\n"
		case "move":
			*serial++
			return fmt.Sprintf("item%d: Holder = Holder { data: b }\n", *serial)
		case "break":
			return "break\n"
		case "seq":
			return render(c.children[0], serial) + render(c.children[1], serial)
		case "choice":
			return "flag ? {\n" + render(c.children[0], serial) + "} | {\n" + render(c.children[1], serial) + "}\n"
		default:
			return "while flag {\n" + render(c.children[0], serial) + "}\n"
		}
	}
	makeCmd := func(kind string, children ...*cmd) *cmd { return &cmd{kind, children} }
	atoms := []*cmd{makeCmd("skip"), makeCmd("use"), makeCmd("move"), makeCmd("break")}
	bodies := slices.Clone(atoms)
	for _, x := range atoms {
		for _, y := range atoms {
			bodies = append(bodies, makeCmd("seq", x, y), makeCmd("choice", x, y))
		}
	}
	const prefix = `Holder: type = struct { data: Buffer[u8] }
check: (raw: c.Ptr, flag: Bool): u32 {
  n: u32 = 0
  unsafe {
    b: Buffer[u8] = c.own[u8](raw, u32(0))
`
	for i, b := range bodies {
		for j, a := range atoms {
			programs := []*cmd{
				makeCmd("loop", makeCmd("seq", b, a)),
				makeCmd("seq", makeCmd("loop", makeCmd("choice", b, a)), makeCmd("use")),
				makeCmd("loop", makeCmd("seq", makeCmd("loop", b), a)),
			}
			for k, program := range programs {
				serial := 0
				src := prefix + render(program, &serial) + "  }\n  n\n}\n"
				_, err := New().WithSource("paths.oak", src).Check().Get()
				fault := run(program, live).fault
				if (err != nil) != fault || (err != nil && !strings.Contains(err.Error(), "OAK-B0111")) {
					t.Fatalf("program %d/%d/%d, reachable custody fault %v, compiler %v\n%s", i, j, k, fault, err, src)
				}
			}
		}
	}
}
