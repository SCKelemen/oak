package compiler

import (
	"sort"
	"strings"
	"testing"
)

// The quantifier forms of a protocol's line are told where the lowering
// reads them (checkQuantifiers): the callee in a guard, in an effect and
// in a side of a liveness property that is no state's name, and the
// field the two-argument form names. The binder of the predicate form is
// a binder and is not told, and a call of such a name that has not the
// form's shape is told too, since the lowering reads it as the form and
// refuses it in the form's words.
func TestTheQuantifierFormsOfAProtocolAreTold(t *testing.T) {
	const source = `
Peer: type = struct { acked: Bool }
Gate: protocol = {
  data { acks: [3]Bool, peers: [3]Peer, n: u32 }
  init { acks: [3]Bool{ true, true, true }, peers: [3]Peer{ Peer { acked: true }, Peer { acked: true }, Peer { acked: true } }, n: u32(0) }
  initial Idle
  go: Idle -> Held when count(data.acks) >= u32(2) && !none(data.peers, acked) then { data.n = count(data.peers, p, p.acked) }
  back: Held -> Idle when all(data.acks) || any()
  fair go
  eventually Idle -> any(data.acks)
  eventually Held
}
main: (): i32 = 0
`
	tree, err := New().WithSource("gate.oak", source).Parse().Get()
	if err != nil {
		t.Fatal(err)
	}
	declared := Protocols(tree)
	if len(declared) != 1 {
		t.Fatalf("%d protocols, want 1", len(declared))
	}
	told := map[unscopedForm][]string{}
	for _, name := range unscopedNames(declared[0]) {
		told[name.form] = append(told[name.form], name.id.Value)
	}
	for form, want := range map[unscopedForm]string{
		protocolQuantifier:      "all any any count count none",
		protocolQuantifierField: "acked",
		protocolTransition:      "back go go",
		protocolState:           "Held Held Held Idle Idle Idle Idle",
		// The data of the protocol in the guards, in the effect and in
		// the side of the liveness property.
		protocolData: "data data data data data data",
	} {
		sort.Strings(told[form])
		if got := strings.Join(told[form], " "); got != want {
			t.Errorf("form %d: told %q, want %q", form, got, want)
		}
	}
	// What the forms hold is all that is told: the binder `p` and its
	// use and the fields of the data are names or labels of another
	// kind, and the data is told as the data.
	for form, names := range told {
		for _, name := range names {
			if name == "p" || name == "acks" || name == "peers" || (name == "data" && form != protocolData) {
				t.Errorf("form %d tells %s", form, name)
			}
		}
	}
	// The teller reads the declaration and changes nothing in it.
	if after := declared[0].Transitions[0].Guard.String(); !strings.Contains(after, "count(") || !strings.Contains(after, "none(") {
		t.Errorf("the guard after the reading: %s", after)
	}
}

// The word `receiver` in the clause of the function a transition goes
// `via` is told, in a mode and in a result identity; the name of a
// parameter there is a name and is not.
func TestTheReceiverOfAViaClauseIsTold(t *testing.T) {
	const source = `
Handle: type = Live: u32 | Dead
fn (h: Handle) peek(): u32 = h ? | .Live(id) => id | .Dead => u32(0)
fn (h: Handle) close(): () = {}
merge: (kept: Handle, other: Handle): Handle = kept
Lifecycle: protocol = {
  resource Handle
  initial Open
  look: Open -> Open via Handle.peek(borrowed receiver)
  join: Open -> Open via merge(borrowed kept, consumed other): alias kept
  shut: Open -> Closed via Handle.close(consumed receiver)
}
main: (): i32 = 0
`
	tree, err := New().WithSource("lifecycle.oak", source).Parse().Get()
	if err != nil {
		t.Fatal(err)
	}
	declared := Protocols(tree)
	if len(declared) != 1 {
		t.Fatalf("%d protocols, want 1", len(declared))
	}
	var told []string
	for _, name := range unscopedNames(declared[0]) {
		switch name.form {
		case protocolReceiver:
			told = append(told, name.id.Value)
		case protocolTransition, protocolState:
		default:
			t.Errorf("form %d tells %s", name.form, name.id.Value)
		}
	}
	if got := strings.Join(told, " "); got != "receiver receiver" {
		t.Errorf("told %q, want the word of the two modes", got)
	}
}
