package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/packageapi"
)

// borrowing-ownership F8: a borrowed or borrowed-mut resource parameter must
// not escape through assignment to a global binding, a global record field, a
// local record field, or an array/span element.
func TestBorrowedResourceParameterCannotBeRetainedByAssignment(t *testing.T) {
	prelude := `Handle: type = struct { fd: u32 }
Box: type = struct { h: Handle }
CLOSED: u32 = 0
Lifecycle: protocol = {
  resource Handle
  initial Open
  mk: Open -> Open via open(): fresh
  keep: Open -> Open via stash(borrowed h)
  shut: Open -> Closed via close(consumed h)
}
open: (): Handle = Handle { fd: u32(3) }
close: (h: Handle): () { CLOSED = CLOSED + u32(1) }
`

	cases := []struct {
		name string
		body string
		want string
	}{
		{
			name: "global binding",
			body: "STASH: Handle = Handle { fd: u32(0) }\nstash: (h: Handle): () { STASH = h }\nmain: (): i32 = 0\n",
			want: "OAK-B0114",
		},
		{
			name: "global record field",
			body: "STASH: Box = Box { h: Handle { fd: u32(0) } }\nstash: (h: Handle): () { STASH.h = h }\nmain: (): i32 = 0\n",
			want: "OAK-B0114",
		},
		{
			name: "local record field",
			body: "stash: (h: Handle): () { b: Box = Box { h: Handle { fd: u32(0) } }\n b.h = h }\nmain: (): i32 = 0\n",
			want: "OAK-B0114",
		},
		{
			name: "array element",
			body: "ARR: [2]Handle = [2]Handle{ Handle { fd: u32(0) }, Handle { fd: u32(0) } }\nstash: (h: Handle): () { ARR[0] = h }\nmain: (): i32 = 0\n",
			want: "OAK-B0114",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			_, err := New().WithSource("f8.oak", prelude+tc.body).Check().Get()
			if err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("expected %s error, got: %v", tc.want, err)
			}
		})
	}

	// Control: a consumed parameter transfers custody and may be stored globally.
	consumedOK := `Handle: type = struct { fd: u32 }
STASH: Handle = Handle { fd: u32(0) }
Lifecycle: protocol = {
  resource Handle
  initial Open
  mk: Open -> Open via open(): fresh
  park: Open -> Parked via stash(consumed h)
}
open: (): Handle = Handle { fd: u32(3) }
stash: (h: Handle): () { STASH = h }
main: (): i32 = { h: Handle = open(); stash(h); 0 }
`
	if _, err := New().WithSource("f8_consumed.oak", consumedOK).Check().Get(); err != nil {
		t.Fatalf("consumed parameter stored globally should be accepted, got: %v", err)
	}
}

// modules-packages F6(a): cross-package sum and generic types must be
// demangled to path.Name in API snapshots so sealed imports match cleanly and
// internal __ names never leak.
func TestCrossPackageSumAndGenericTypesDemangleInSnapshotAndCompat(t *testing.T) {
	dep := writeModule(t, map[string]string{
		"oak.mod": "module example.org/f6\noak 0.1.0\nversion 1.0.0\n",
		"shape/shape.oak": `package shape

pub Shape: type = Dot | Line: i32
pub Wrap[T]: type = Empty | Full: T

pub length: (s: Shape): i32 = s ? | .Dot => 0 | .Line(n) => n
`,
		"store/store.oak": `package store

import("example.org/f6/shape")

pub add: (s: shape.Shape): i32 = shape.length(s)
pub unwrap: (w: shape.Wrap[i32]): i32 = w ? | .Empty => 0 | .Full(n) => n
`,
	})
	snap, err := ModuleAPISnapshot(dep, "1.0.0")
	if err != nil {
		t.Fatalf("ModuleAPISnapshot failed: %v", err)
	}
	storeExports := snap.Packages["example.org/f6/store"].Exports
	if got := storeExports["add"].Type; got != "fn(example.org/f6/shape.Shape)->i32" {
		t.Fatalf("store.add type = %q, want demangled cross-package sum type", got)
	}
	if got := storeExports["unwrap"].Type; got != "fn(example.org/f6/shape.Wrap[i32])->i32" {
		t.Fatalf("store.unwrap type = %q, want demangled cross-package generic type", got)
	}

	// A sealed client referencing shape.Shape must be reported compatible.
	sealedClient := writeModule(t, map[string]string{
		"oak.mod": "module example.org/f6app\noak 0.1.0\nrequire example.org/f6 1.0.0\nreplace example.org/f6 => " + dep + "\n",
		"main.oak": `package main

import("example.org/f6/shape")
st: { add: (shape.Shape) -> i32 } = import("example.org/f6/store")

main: (): i32 = st.add(.Line(3)) - 3
`,
	})
	problems, err := CheckSealedCompatibility(sealedClient, snap)
	if err != nil || len(problems) != 0 {
		t.Fatalf("sealed client must be compatible with snapshot, got err=%v problems=%+v", err, problems)
	}

	// modules-packages F6(b): an unsealed client must never vacuously pass
	// CheckSealedCompatibility or HighestCompatible (especially against an
	// empty 9.0.0 snapshot).
	unsealedClient := writeModule(t, map[string]string{
		"oak.mod": "module example.org/f6plain\noak 0.1.0\nrequire example.org/f6 1.0.0\nreplace example.org/f6 => " + dep + "\n",
		"main.oak": `package main

import("example.org/f6/store")

main: (): i32 = store.add(.Line(3)) - 3
`,
	})
	emptyV9 := packageapi.ModuleSnapshot{
		Module:   "example.org/f6",
		Version:  "9.0.0",
		Packages: map[string]packageapi.Snapshot{},
	}
	problems, err = CheckSealedCompatibility(unsealedClient, emptyV9)
	if err != nil {
		t.Fatalf("CheckSealedCompatibility error: %v", err)
	}
	if len(problems) == 0 {
		t.Fatalf("unsealed client must not vacuously satisfy empty 9.0.0 snapshot")
	}
	best, _, err := HighestCompatible(unsealedClient, []packageapi.ModuleSnapshot{snap, emptyV9})
	if err != nil {
		t.Fatalf("HighestCompatible error: %v", err)
	}
	if best != nil {
		t.Fatalf("unsealed client must not receive a recommended upgrade, got %+v", best)
	}
}
