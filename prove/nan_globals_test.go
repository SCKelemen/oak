package prove

import (
	"errors"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// A package global whose initializer read which NaN an operation yielded
// holds an ordinary value — an integer, a Bool, an aggregate of them —
// with the interpreter's choice of that NaN in it (docs/spec/20-types.md
// section 11.3.3). The load marks such a global derived, and so every
// global an initializer computed from one; a tracked evaluation that
// reads one counts an observation in its own record; and the bit-level
// rungs do not get it as a constant (compiler.ProofConstantGlobals).

const derivedGlobals = `
W: type = struct { w: u64, n: u8 }
bits_of_nan: (): u64 = u64_bits_f64(f64(0.0) / f64(0.0))
GI: u64 = u64_bits_f64(f64(0.0) / f64(0.0))
GB: Bool = (u64_bits_f64(f64(0.0) / f64(0.0)) >> u64(63)) == u64(0)
G2: u64 = GI + u64(1)
GF: u64 = bits_of_nan()
read_gi: (): u64 = GI
GC: u64 = read_gi()
GW: W = W { w: u64_bits_f64(f64(0.0) / f64(0.0)), n: u8(1) }
GA: [2]u64 = [2]u64{u64_bits_f64(f64(0.0) / f64(0.0)), u64(1)}
GD: Bool = GI == u64(0x7ff8000000000000)
CI: u64 = u64(40) + u64(2)
CF: u64 = u64_bits_f64(1.5)
CN: Bool = is_nan(f64(0.0) / f64(0.0))
C2: u64 = CI + CF
main: (): i32 = 0
`

// TestLoadMarksGlobalsDerivedFromNaN: the marks are by evaluation — the
// initializer observed, or read a marked global, directly or in a
// function it called — and a global that only asks whether its NaN is one
// is not marked. After the load the root carries the set of derived
// globals and, because the load observed, the load's record.
func TestLoadMarksGlobalsDerivedFromNaN(t *testing.T) {
	model := check(t, derivedGlobals)
	env, err := proofEnvironment(model)
	if err != nil {
		t.Fatal(err)
	}
	for _, name := range []string{"GI", "GB", "G2", "GF", "GC", "GW", "GA", "GD"} {
		if !env.DerivedGlobal(name) {
			t.Errorf("%s is computed from which NaN an operation yielded, and is not marked derived", name)
		}
	}
	for _, name := range []string{"CI", "CF", "CN", "C2", "read_gi", "bits_of_nan"} {
		if env.DerivedGlobal(name) {
			t.Errorf("%s is marked derived, and reads no operation's NaN", name)
		}
	}
	if env.NaNs() == nil || !env.AnyDerivedGlobal() {
		t.Errorf("after a load that observed a NaN the root carries record %v and derived globals %v, want both", env.NaNs() != nil, env.AnyDerivedGlobal())
	}

	// A package that reads no NaN: the root carries the empty set and no
	// record, and its theorems are evaluated as before.
	plain, err := proofEnvironment(check(t, "CI: u64 = u64(40) + u64(2)\nCF: u64 = u64_bits_f64(1.5)\nmain: (): i32 = 0\n"))
	if err != nil {
		t.Fatal(err)
	}
	if plain.NaNs() != nil || plain.AnyDerivedGlobal() {
		t.Errorf("after a load that met no NaN the root carries record %v and derived globals %v, want neither", plain.NaNs() != nil, plain.AnyDerivedGlobal())
	}
}

// TestDerivedGlobalCountsInTheReadersRecord: a scope enclosed in the root
// that sets its own evaluation overrides what the root carries, and its
// read of a derived global counts in its own record — the reader's — not
// in the load's. A scope with no record counts nothing; a global that is
// not derived counts nothing; a local that shadows a derived global is
// not the global.
func TestDerivedGlobalCountsInTheReadersRecord(t *testing.T) {
	model := check(t, derivedGlobals)
	root, err := proofEnvironment(model)
	if err != nil {
		t.Fatal(err)
	}
	read := func(scope *object.Environment, source string) object.Object {
		t.Helper()
		result := evaluator.Eval(parser.New(layout.New(scanner.New(source))).ParseProgram(), scope)
		if failed, isErr := result.(*object.Error); isErr {
			t.Fatalf("%s: %s", source, failed.Message)
		}
		return result
	}
	loaded := root.NaNs()
	atLoad := loaded.Observed()

	child := object.NewEnclosedEnvironment(root)
	own := &object.NaNs{}
	child.SetEvaluation(object.Evaluation{NaNs: own})
	if child.NaNs() != own {
		t.Fatal("a scope's own evaluation does not override the root's")
	}
	for i, source := range []string{"GI", "GB", "G2", "GW", "GA", "read_gi()"} {
		read(child, source)
		if got := own.Observed(); got != uint64(i+1) {
			t.Errorf("reading %s from a scope with its own record: %d observations in that record, want %d", source, got, i+1)
		}
	}
	if loaded.Observed() != atLoad {
		t.Errorf("the reads counted in the load's record (%d, was %d), not only in the reader's", loaded.Observed(), atLoad)
	}
	before := own.Observed()
	for _, source := range []string{"CI", "CF", "CN", "C2"} {
		read(child, source)
	}
	if own.Observed() != before {
		t.Errorf("reading globals that are not derived counted %d observations", own.Observed()-before)
	}
	// A local of the same spelling.
	inner := object.NewEnclosedEnvironment(child)
	inner.Set("GI", &object.Integer{Value: 7})
	read(inner, "GI")
	if own.Observed() != before {
		t.Errorf("a local named GI was read as the derived global")
	}
	// A scope that tracks nothing reads the value, uncounted.
	untracked := object.NewEnclosedEnvironment(root)
	untracked.SetEvaluation(object.Evaluation{})
	if _, isInt := read(untracked, "GI").(*object.Integer); !isInt {
		t.Errorf("an untracked scope does not read GI as its integer")
	}
	if loaded.Observed() != atLoad || own.Observed() != before {
		t.Errorf("an untracked read counted")
	}
}

// TestTheoremsOverDerivedGlobals: no rung decides or refutes a claim that
// reads a derived global — the exhaustive rung (a u8 parameter) counts
// the read, and the bit-level and word-level rungs (a u64 parameter) do
// not get the global as a constant — and the controls decide as before.
func TestTheoremsOverDerivedGlobals(t *testing.T) {
	type probe struct {
		name, claim string
		status      Status
	}
	probes := []probe{
		{"bits", "(GI >> u64(63)) == u64(0)", Open},
		{"bits_set", "(GI >> u64(63)) == u64(1)", Open},
		{"bool", "GB", Open},
		{"bool_not", "!GB", Open},
		{"transitive", "(G2 >> u64(63)) == u64(0)", Open},
		{"initializer_call", "(GF >> u64(63)) == u64(0)", Open},
		{"initializer_call_reads", "(GC >> u64(63)) == u64(0)", Open},
		{"record", "(GW.w >> u64(63)) == u64(0)", Open},
		{"array", "(GA[0] >> u64(63)) == u64(0)", Open},
		{"compared", "GD", Open},
		{"through_function", "(read_gi() >> u64(63)) == u64(0)", Open},
		{"control_integer", "CI == u64(42)", Decided},
		{"control_float_bits", "CF == u64(0x3ff8000000000000)", Decided},
		{"control_sum", "C2 == u64(0x3ff8000000000000) + u64(42)", Decided},
		{"control_is_nan", "CN", Decided},
	}
	var src strings.Builder
	src.WriteString(strings.TrimSuffix(derivedGlobals, "main: (): i32 = 0\n"))
	want := map[string]Status{}
	for _, p := range probes {
		src.WriteString(p.name + "_narrow: theorem (k: u8) { " + p.claim + " }\n")
		src.WriteString(p.name + "_wide: theorem (x: u64) { " + p.claim + " || x == u64(5) }\n")
		want[p.name+"_narrow"], want[p.name+"_wide"] = p.status, p.status
	}
	// CN is a Bool the wide lowering does not take as a condition, with
	// or without this change.
	want["control_is_nan_wide"] = Open
	src.WriteString("main: (): i32 = 0\n")
	results, err := Theorems(check(t, src.String()), 0)
	if err != nil {
		t.Fatal(err)
	}
	if len(results) != len(want) {
		t.Fatalf("%d results for %d theorems", len(results), len(want))
	}
	for _, r := range results {
		if r.Status != want[r.Name] {
			t.Errorf("%s is %s, want %s: %s", r.Name, r.Status, want[r.Name], r.Detail)
		}
	}
}

// TestGuardRethrowsWhatIsNotARuntimeError: the guard recovers the stops
// the representation forces, which are runtime errors that name
// object.SomeNaN, and nothing else — not a panic whose text merely
// contains the name, and not a runtime error about something else.
func TestGuardRethrowsWhatIsNotARuntimeError(t *testing.T) {
	rethrown := func(name string, raise func()) {
		t.Helper()
		defer func() {
			if recover() == nil {
				t.Errorf("%s was swallowed as an observation", name)
			}
		}()
		nans := &object.NaNs{}
		applyTracked(&object.Builtin{Fn: func(args ...object.Object) object.Object { raise(); return nil }}, nil, nans)
	}
	rethrown("a string naming object.SomeNaN", func() { panic("comparing uncomparable type object.SomeNaN") })
	rethrown("an error naming object.SomeNaN", func() { panic(errors.New("interface conversion: object.Object is object.SomeNaN, not *object.Float")) })
	rethrown("a runtime error about something else", func() {
		var none []int
		_ = none[len(none)]
	})
}

// TestLoadGuardsUnclassifiedUse: the load evaluates each initializer under
// the same guard as a tracked case. An unclassified use of an operation's
// NaN in an initializer is an observation and a failed initializer — the
// global is marked derived, and proofEnvironment binds it to the failure,
// so a theorem that reads it fails its evaluation and is open while the
// package's other theorems are decided as ever — not a panic out of the
// command. No Oak initializer reaches such a use today (every float use
// of the interpreter is classified, TestFloatConsumersAreClassified), so
// the use is injected at the statement's evaluation.
func TestLoadGuardsUnclassifiedUse(t *testing.T) {
	env := object.NewEnvironment()
	env.TrackDerivedGlobals()
	loaded := &object.NaNs{}
	env.SetEvaluation(object.Evaluation{NaNs: loaded})
	nan := func() object.Object {
		zero := &object.Float{Value: 0, Bits: 64}
		return loaded.Some(&object.Float{Value: zero.Value / zero.Value, Bits: 64})
	}
	result, stopped := loadStatement(env, loaded, "BAD", func() object.Object {
		return evaluator.Bool(nan() == nan())
	})
	if _, failed := result.(*object.Error); !failed || !stopped {
		t.Fatalf("an unclassified use at load gave %v (stopped %v), want a failure", result, stopped)
	}
	env.Set("BAD", result)
	if !env.DerivedGlobal("BAD") || loaded.Observed() == 0 {
		t.Errorf("the stopped initializer's global is derived: %v, observations %d; want marked and counted", env.DerivedGlobal("BAD"), loaded.Observed())
	}
	// An initializer that reads nothing of a NaN is not marked, and a
	// statement that is not a global marks nothing.
	if _, stopped := loadStatement(env, loaded, "GOOD", func() object.Object { return evaluator.Bool(true) }); stopped || env.DerivedGlobal("GOOD") {
		t.Errorf("an initializer that observed nothing was stopped or marked")
	}
	// Anything else that goes wrong at load is not this guard's.
	defer func() {
		if recover() == nil {
			t.Errorf("a panic at load that is not about an operation's NaN was swallowed")
		}
	}()
	loadStatement(env, loaded, "WORSE", func() object.Object { panic("object.SomeNaN, said a string") })
}

// TestRefinementCannotNameAGlobal pins what keeps a derived global out of
// a refinement's members: the checker rejects a predicate that names a
// package global, so finiteDomains never evaluates one.
func TestRefinementCannotNameAGlobal(t *testing.T) {
	src := "GI: u64 = u64_bits_f64(f64(0.0) / f64(0.0))\nNeg: type = u8 where (GI >> u64(63)) == u64(1)\nneg_false: theorem (p: Neg) { false }\nmain: (): i32 = 0\n"
	if _, err := compiler.New().WithSyntaxRewrite(Obligations).WithSource("theorems.oak", src).Check().Get(); err == nil {
		t.Fatal("a refinement predicate naming a package global checked: a global derived from a NaN could then decide a domain's members")
	}
}
