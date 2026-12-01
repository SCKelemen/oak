package typechecker

import (
	"fmt"
	"runtime"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// Generalization quantifies the variables of a type that are not free in the
// environment (docs/spec/25-type-inference.md §13, obligation 5), by binder
// identity (§6). freeTypeVarBinders decides which those are. The tests below
// pin that decision for the cases the environment walk exists for, so that
// the walk can be made cheaper without generalizing a monomorphic binding;
// the last two tests hold its cost, and the cost of the capture analysis
// that decides the barriers, to the size of the program.

// genericBodyScopes builds the scope chain the checker holds while it checks
// a block in the body of `fn [T: ...] f(p: T)`: the package scope, the
// function scope that binds the type parameter and a parameter of that type,
// and the block.
func genericBodyScopes() (pkg, function, block *TypeEnvironment, parameter *TypeVar) {
	pkg = NewTypeEnvironment()
	pkg.SetType("limit", &PrimitiveType{Name: "u64"})
	function = NewEnclosedTypeEnvironment(pkg)
	bindConstrainedTypeVars(function, []string{"T"}, nil)
	bound, _ := function.GetType("T")
	parameter = bound.(*TypeVar)
	function.SetType("p", parameter)
	block = NewEnclosedTypeEnvironment(function)
	block.SetType("count", &PrimitiveType{Name: "u32"})
	return pkg, function, block, parameter
}

func sameBinders(got, want []*TypeVar) bool {
	if len(got) != len(want) {
		return false
	}
	for i := range got {
		if got[i] != want[i] {
			return false
		}
	}
	return true
}

// A closed type has nothing to quantify, whatever the scopes around it hold:
// its scheme is the type itself.
func TestGeneralizeClosedTypeQuantifiesNothing(t *testing.T) {
	_, function, block, _ := genericBodyScopes()
	closed := &FunctionType{Parameters: []Type{&PrimitiveType{Name: "u64"}}, ReturnType: &BoolType{}}
	for _, env := range []*TypeEnvironment{nil, function, block} {
		scheme := Generalize(closed, env)
		if scheme.Type != closed || len(scheme.TypeVars) != 0 || len(scheme.QuantifiedBinders) != 0 ||
			scheme.Monomorphic != nil || scheme.GeneralizationBarriers != 0 {
			t.Fatalf("scheme of a closed type: %#v", scheme)
		}
		if Instantiate(scheme, NewUnifier()) != closed {
			t.Fatal("a use of a closed binding does not see its type")
		}
	}
}

func TestGeneralizeDoesNotQuantifyEnclosingTypeParameter(t *testing.T) {
	_, _, block, parameter := genericBodyScopes()
	for _, local := range []struct {
		name string
		typ  Type
	}{
		{"the parameter type", parameter},
		{"a view of it", &ArrayType{ElementType: parameter, Length: -1, IsSlice: true}},
		{"a function over it", &FunctionType{Parameters: []Type{parameter}, ReturnType: parameter}},
	} {
		scheme := Generalize(local.typ, block)
		if len(scheme.TypeVars) != 0 || len(scheme.QuantifiedBinders) != 0 || scheme.Monomorphic != nil {
			t.Fatalf("%s: a local of a generic body was generalized over the enclosing type parameter: %#v", local.name, scheme)
		}
		if Instantiate(scheme, NewUnifier()) != local.typ {
			t.Fatalf("%s: a use of the local does not see the enclosing type parameter", local.name)
		}
	}

	// A variable of the binding's own is still quantified, and by identity:
	// it carries the same label as the enclosing parameter.
	own := NewUnifier().FreshTypeVar("T")
	scheme := Generalize(&FunctionType{Parameters: []Type{parameter, own}, ReturnType: own}, block)
	if !sameBinders(scheme.QuantifiedBinders, []*TypeVar{own}) {
		t.Fatalf("quantified %v, want only the binding's own variable", scheme.QuantifiedBinders)
	}
	if len(scheme.TypeVars) != 1 || scheme.TypeVars[0] != "T" {
		t.Fatalf("quantified names %v, want [T]", scheme.TypeVars)
	}
	use := Instantiate(scheme, NewUnifier()).(*FunctionType)
	if use.Parameters[0] != parameter {
		t.Fatal("a use freshened the enclosing type parameter")
	}
	if use.Parameters[1] == own || use.Parameters[1] != use.ReturnType {
		t.Fatal("a use did not freshen the binding's own variable")
	}
}

// The value restriction (docs/spec/25-type-inference.md §7): a binding whose
// facts forbid generalization keeps its own variables monomorphic behind one
// shared substitution, and leaves the variables of the environment alone.
func TestBlockedGeneralizationSparesEnclosingTypeParameter(t *testing.T) {
	_, _, block, parameter := genericBodyScopes()
	blocked := GeneralizationFacts{Barriers: GeneralizationMutableAuthority}

	own := NewUnifier().FreshTypeVar("T")
	scheme := GeneralizeWithFacts(&FunctionType{Parameters: []Type{parameter, own}, ReturnType: own}, block, blocked)
	if len(scheme.TypeVars) != 0 || len(scheme.QuantifiedBinders) != 0 {
		t.Fatalf("a blocked binding was generalized: %#v", scheme)
	}
	if scheme.GeneralizationBarriers != GeneralizationMutableAuthority {
		t.Fatalf("barriers = %v, want the one that blocked the binding", scheme.GeneralizationBarriers)
	}
	if scheme.Monomorphic == nil || own.Monomorphic == nil {
		t.Fatal("the blocked binding's own variable has no shared substitution")
	}
	if parameter.Monomorphic != nil {
		t.Fatal("a blocked local tagged the enclosing type parameter")
	}
	first := Instantiate(scheme, NewUnifier()).(*FunctionType)
	second := Instantiate(scheme, NewUnifier()).(*FunctionType)
	if first.Parameters[1] != own || second.Parameters[1] != own {
		t.Fatal("a use of a blocked binding freshened its variable")
	}

	// With no variable of its own the binding has nothing to hold: it keeps
	// the barrier and gains no substitution.
	for _, local := range []struct {
		name string
		typ  Type
	}{
		{"a closed type", &PrimitiveType{Name: "u64"}},
		{"the parameter type", parameter},
		{"a span of it", &ArrayType{ElementType: parameter, Length: -1, IsSpan: true}},
	} {
		scheme := GeneralizeWithFacts(local.typ, block, blocked)
		if len(scheme.TypeVars) != 0 || len(scheme.QuantifiedBinders) != 0 || scheme.Monomorphic != nil {
			t.Fatalf("%s: unexpected scheme for a blocked binding without a variable of its own: %#v", local.name, scheme)
		}
		if scheme.GeneralizationBarriers != GeneralizationMutableAuthority {
			t.Fatalf("%s: barriers = %v, want the one that blocked the binding", local.name, scheme.GeneralizationBarriers)
		}
	}
	if parameter.Monomorphic != nil {
		t.Fatal("a blocked local tagged the enclosing type parameter")
	}
}

// predeclareFunctionSignature stores a generic signature as a legacy explicit
// scheme: the quantified variables are named in TypeVars and no binder is
// listed. Those names identify that scheme's own variables only.
func TestGeneralizeReadsLegacySchemeQuantifiersByName(t *testing.T) {
	pkg, _, block, parameter := genericBodyScopes()
	declared, twin := &TypeVar{Name: "T"}, &TypeVar{Name: "T"}
	unlisted := &TypeVar{Name: "U"}
	signature := &FunctionType{Parameters: []Type{declared, twin}, ReturnType: unlisted}
	pkg.Set("generic", &TypeScheme{TypeVars: []string{"T"}, Type: signature})

	// Both variables labeled T are the scheme's own, so they are not free in
	// the environment; the unlisted one is.
	scheme := Generalize(signature, block)
	if !sameBinders(scheme.QuantifiedBinders, []*TypeVar{declared, twin}) {
		t.Fatalf("quantified %v, want the two variables the legacy scheme names", scheme.QuantifiedBinders)
	}

	// The label T of that scheme says nothing about the T another binding holds.
	if scheme := Generalize(parameter, block); len(scheme.QuantifiedBinders) != 0 {
		t.Fatal("a legacy scheme's label released a variable that another binding holds")
	}

	// A scheme that lists its binders is read by identity, whatever it names.
	inferred, sameLabel := &TypeVar{Name: "T"}, &TypeVar{Name: "T"}
	listed := &FunctionType{Parameters: []Type{inferred}, ReturnType: sameLabel}
	pkg.Set("inferred", &TypeScheme{TypeVars: []string{"T"}, QuantifiedBinders: []*TypeVar{inferred}, Type: listed})
	scheme = Generalize(listed, block)
	if !sameBinders(scheme.QuantifiedBinders, []*TypeVar{inferred}) {
		t.Fatalf("quantified %v, want only the binder the inferred scheme lists", scheme.QuantifiedBinders)
	}
}

func TestNestedFunctionOverMonomorphicLocalIsNotGeneralized(t *testing.T) {
	_, function, block, _ := genericBodyScopes()
	blocked := GeneralizationFacts{Barriers: GeneralizationMutableAuthority}
	i32 := &PrimitiveType{Name: "i32"}

	// A local whose type is still unsolved and that was bound without
	// quantifying it, and a function nested beside it or in a block below
	// it that returns the local.
	held := NewUnifier().FreshTypeVar("H")
	function.SetType("held", held)
	nested := &FunctionType{ReturnType: held}
	for _, scope := range []struct {
		name string
		env  *TypeEnvironment
	}{
		{"beside the local", function},
		{"in a block below it", block},
	} {
		scheme := Generalize(nested, scope.env)
		if len(scheme.TypeVars) != 0 || len(scheme.QuantifiedBinders) != 0 || scheme.Monomorphic != nil {
			t.Fatalf("%s: the nested function was generalized over the local it returns: %#v", scope.name, scheme)
		}
		scheme = GeneralizeWithFacts(nested, scope.env, blocked)
		if len(scheme.TypeVars) != 0 || scheme.Monomorphic != nil || held.Monomorphic != nil {
			t.Fatalf("%s: a capturing nested function took the local's variable for its own: %#v", scope.name, scheme)
		}
	}

	// The same over a local that generalization blocked: the nested function
	// shares the local's solution whether or not it is blocked itself.
	solved := NewUnifier().FreshTypeVar("B")
	local := GeneralizeWithFacts(solved, function, blocked)
	if local.Monomorphic == nil {
		t.Fatal("the blocked local has no shared substitution")
	}
	function.Set("local", local)
	signature := &FunctionType{ReturnType: solved}
	plain := Generalize(signature, block)
	capturing := GeneralizeWithFacts(signature, block, blocked)
	if len(plain.TypeVars) != 0 || len(plain.QuantifiedBinders) != 0 || len(capturing.TypeVars) != 0 || len(capturing.QuantifiedBinders) != 0 {
		t.Fatalf("a nested function was generalized over a blocked local: %#v, %#v", plain, capturing)
	}
	if capturing.Monomorphic != nil {
		t.Fatal("a capturing nested function took the blocked local's variable for its own")
	}
	local.Monomorphic.Commit(Substitution{solved: i32})
	for _, binding := range []struct {
		name   string
		scheme *TypeScheme
	}{
		{"plain", plain},
		{"capturing", capturing},
	} {
		use := make(Substitution).Apply(Instantiate(binding.scheme, NewUnifier())).(*FunctionType)
		if !use.ReturnType.Equals(i32) {
			t.Fatalf("%s nested function returns %s after the local was solved to i32", binding.name, use.ReturnType)
		}
	}
}

func TestGeneralizeConsultsEveryEnclosingScope(t *testing.T) {
	pkg, _, block, parameter := genericBodyScopes()
	outermost := &TypeVar{Name: "G"}
	pkg.SetType("global", outermost)
	own := &TypeVar{Name: "L"}
	for _, binding := range []struct {
		name string
		typ  Type
		want []*TypeVar
	}{
		{"free in the outermost scope only", outermost, nil},
		{"one variable per enclosing scope", &FunctionType{Parameters: []Type{parameter}, ReturnType: outermost}, nil},
		{"own variable last", &FunctionType{Parameters: []Type{parameter, outermost}, ReturnType: own}, []*TypeVar{own}},
		{"own variable first", &FunctionType{Parameters: []Type{own, parameter}, ReturnType: outermost}, []*TypeVar{own}},
	} {
		if got := Generalize(binding.typ, block).QuantifiedBinders; !sameBinders(got, binding.want) {
			t.Fatalf("%s: quantified %v, want %v", binding.name, got, binding.want)
		}
	}

	// A scheme that quantifies a variable does not hold it; an enclosing
	// scope that mentions the same variable monomorphically does.
	shared := &TypeVar{Name: "S"}
	block.Set("polymorphic", &TypeScheme{
		TypeVars:          []string{"S"},
		QuantifiedBinders: []*TypeVar{shared},
		Type:              &FunctionType{Parameters: []Type{shared}, ReturnType: shared},
	})
	if got := Generalize(shared, block).QuantifiedBinders; !sameBinders(got, []*TypeVar{shared}) {
		t.Fatalf("quantified %v, want the variable only a polymorphic scheme mentions", got)
	}
	pkg.SetType("monomorphic", shared)
	if got := Generalize(shared, block).QuantifiedBinders; len(got) != 0 {
		t.Fatalf("quantified %v, but the package scope holds that variable", got)
	}

	// Without an environment every variable is free.
	open := &FunctionType{Parameters: []Type{parameter}, ReturnType: outermost}
	if got := Generalize(open, nil).QuantifiedBinders; !sameBinders(got, []*TypeVar{parameter, outermost}) {
		t.Fatalf("quantified %v without an environment, want every variable", got)
	}
}

// The checker itself, over the scopes of a generic body: an annotated local
// and a nested function over the enclosing type parameter stay monomorphic,
// and an alias of a polymorphic function is generalized afresh.
func TestCheckerGeneralizesOnlyOwnVariablesInGenericBody(t *testing.T) {
	tc := New(nilObjectEnvironment())
	polymorphic := NewUnifier().FreshTypeVar("A")
	tc.env.Set("identity", Generalize(&FunctionType{Parameters: []Type{polymorphic}, ReturnType: polymorphic}, tc.env))
	function := NewEnclosedTypeEnvironment(tc.env)
	bindConstrainedTypeVars(function, []string{"T"}, nil)
	bound, _ := function.GetType("T")
	parameter := bound.(*TypeVar)
	function.SetType("p", parameter)
	tc.env = NewEnclosedTypeEnvironment(function)

	source := `
q: T = p
again: (v: T): T { v }
alias := identity
`
	p := parser.New(scanner.New(source))
	program := p.ParseProgram()
	if errs := p.Errors(); len(errs) != 0 {
		t.Fatalf("parse: %v", errs)
	}
	for _, statement := range program.Statements {
		tc.checkStatement(statement)
	}
	if errs := tc.Errors(); len(errs) != 0 {
		t.Fatalf("check: %v", errs)
	}

	q, _ := tc.env.Get("q")
	if q == nil || q.Type != parameter || len(q.TypeVars) != 0 || len(q.QuantifiedBinders) != 0 {
		t.Fatalf("local of the enclosing parameter type: %#v", q)
	}
	again, _ := tc.env.Get("again")
	if again == nil || len(again.TypeVars) != 0 || len(again.QuantifiedBinders) != 0 {
		t.Fatalf("nested function over the enclosing type parameter was generalized: %#v", again)
	}
	if signature, ok := again.Type.(*FunctionType); !ok || len(signature.Parameters) != 1 ||
		signature.Parameters[0] != parameter || signature.ReturnType != parameter {
		t.Fatalf("nested function type = %s, want it over the enclosing type parameter", again.Type)
	}
	alias, _ := tc.env.Get("alias")
	if alias == nil || len(alias.QuantifiedBinders) != 1 || alias.QuantifiedBinders[0] == polymorphic {
		t.Fatalf("alias of a polymorphic function was not generalized afresh: %#v", alias)
	}
}

// exhaustiveFreeTypeVarBinders is the definition freeTypeVarBinders must
// agree with: FV(type) minus FV(environment), read off every scheme of every
// enclosing scope with no shortcut.
func exhaustiveFreeTypeVarBinders(typ Type, env *TypeEnvironment) []*TypeVar {
	bound := make(map[*TypeVar]bool)
	for current := env; current != nil; current = current.outer {
		for _, scheme := range current.store {
			if scheme == nil {
				continue
			}
			quantified := make(map[*TypeVar]bool)
			if len(scheme.QuantifiedBinders) != 0 {
				for _, binder := range scheme.QuantifiedBinders {
					quantified[binder] = true
				}
			} else if len(scheme.TypeVars) != 0 {
				labels := make(map[string]bool, len(scheme.TypeVars))
				for _, label := range scheme.TypeVars {
					labels[label] = true
				}
				for _, binder := range typeVarsIn(scheme.Type) {
					if labels[binder.Name] {
						quantified[binder] = true
					}
				}
			}
			for _, binder := range typeVarsIn(scheme.Type) {
				if !quantified[binder] {
					bound[binder] = true
				}
			}
		}
	}
	var free []*TypeVar
	for _, binder := range typeVarsIn(typ) {
		if !bound[binder] {
			free = append(free, binder)
		}
	}
	return free
}

// Every chain of up to three scopes holding one binding each, and every pair
// of scopes holding two each, over each kind of binding generalization tells
// apart, against types that are closed, held, quantified and free.
func TestFreeTypeVarBindersAgreesWithExhaustiveWalk(t *testing.T) {
	a, b := &TypeVar{Name: "T"}, &TypeVar{Name: "T"}
	c, d := &TypeVar{Name: "U"}, &TypeVar{Name: "V"}
	u64 := &PrimitiveType{Name: "u64"}
	fn := func(parameter, result Type) Type {
		return &FunctionType{Parameters: []Type{parameter}, ReturnType: result}
	}
	bindings := []*TypeScheme{
		nil,
		{TypeVars: []string{}, Constraints: []Constraint{}, Type: u64},
		{TypeVars: []string{}, Type: &ArrayType{ElementType: a, Length: -1, IsSlice: true}},
		{Type: b},
		{TypeVars: []string{}, Type: fn(a, c), Monomorphic: Substitution{}},
		{TypeVars: []string{"T"}, QuantifiedBinders: []*TypeVar{a}, Type: fn(a, b)},
		{TypeVars: []string{"T", "U"}, QuantifiedBinders: []*TypeVar{b, c}, Type: fn(b, c)},
		{TypeVars: []string{"T"}, Type: fn(fn(a, b), c)},
		{TypeVars: []string{"U"}, Type: fn(a, c)},
	}
	types := []Type{
		u64,
		a, b, c, d,
		fn(a, b),
		fn(d, fn(c, fn(b, a))),
		&RecordType{Fields: map[string]Type{"left": b, "right": d}},
		&GenericType{Name: "Pair", TypeArgs: []Type{c, u64}},
	}
	compared := 0
	// Scopes are listed outermost first; each holds the bindings it names.
	check := func(scopes ...[]int) {
		var env *TypeEnvironment
		for _, held := range scopes {
			env = NewEnclosedTypeEnvironment(env)
			for slot, binding := range held {
				env.Set(fmt.Sprintf("binding%d", slot), bindings[binding])
			}
		}
		for _, typ := range types {
			got, want := freeTypeVarBinders(typ, env), exhaustiveFreeTypeVarBinders(typ, env)
			if !sameBinders(got, want) {
				t.Fatalf("scopes %v, type %s: free variables %v, want %v", scopes, typ, got, want)
			}
			compared++
		}
	}
	check()
	for i := range bindings {
		check([]int{i})
		for j := range bindings {
			check([]int{i}, []int{j})
			for k := range bindings {
				check([]int{i}, []int{j}, []int{k})
				for l := range bindings {
					check([]int{i, j}, []int{k, l})
				}
			}
		}
	}
	n := len(bindings)
	if want := (1 + n + n*n + n*n*n + n*n*n*n) * len(types); compared != want {
		t.Fatalf("compared %d cases, want %d", compared, want)
	}
}

// The three program shapes of the v1 readiness review's scaling probe
// (docs/notes/v1-review-2026-11/performance.md, finding F1): n functions and
// no imports. Every binding and signature in them is fully annotated.

// generalizationChainProgram: each function calls its predecessor.
func generalizationChainProgram(n int) string {
	var b strings.Builder
	b.WriteString("fx0: (x: u64): u64 = x * u64(3) + u64(1)\n")
	for i := 1; i < n; i++ {
		fmt.Fprintf(&b, `fx%d: (x: u64): u64 {
  acc: u64 = x
  i: u32 = u32(0)
  while i < u32(4) {
    acc = acc * u64(%d) + u64(i)
    i = i + u32(1)
  }
  acc > u64(%d) ? acc ^ fx%d(x) | acc + u64(%d)
}
`, i, uint64(6364136223846793005)+2*uint64(i), i, i-1, i)
	}
	fmt.Fprintf(&b, "main: (): i32 {\n  r: u64 = fx%d(u64(7))\n  (r & u64(1)) == u64(0) ? 0 | 1\n}\n", n-1)
	return b.String()
}

// generalizationFlatProgram: independent leaf functions.
func generalizationFlatProgram(n int) string {
	var b strings.Builder
	for i := 0; i < n; i++ {
		fmt.Fprintf(&b, `fx%d: (x: u64): u64 {
  acc: u64 = x
  i: u32 = u32(0)
  while i < u32(4) {
    acc = acc * u64(%d) + u64(i)
    i = i + u32(1)
  }
  acc > u64(%d) ? acc ^ x | acc + u64(%d)
}
`, i, uint64(6364136223846793005)+2*uint64(i), i, i)
	}
	fmt.Fprintf(&b, "main: (): i32 {\n  r: u64 = fx0(u64(7)) + fx%d(u64(9))\n  (r & u64(1)) == u64(0) ? 0 | 1\n}\n", n-1)
	return b.String()
}

// generalizationSpanProgram: functions over a view and a record parameter.
func generalizationSpanProgram(n int) string {
	var b strings.Builder
	b.WriteString("P: type = struct { a: u64, b: u32 }\n")
	for i := 0; i < n; i++ {
		fmt.Fprintf(&b, `g%d: (src: []u8, p: P): u64 {
  acc: u64 = p.a + u64(%d)
  at: u32 = u32(0)
  while at < len(src) {
    acc = (acc ^ u64(src[at])) * u64(1099511628211)
    at = at + u32(1)
  }
  acc + u64(p.b)
}
`, i, i)
	}
	b.WriteString("main: (): i32 {\n  data: [4]u8 = [u8(1), u8(2), u8(3), u8(4)]\n  src: []u8 = view(&data)\n  p: P = P { a: u64(1), b: u32(2) }\n")
	fmt.Fprintf(&b, "  r: u64 = g0(src, p) + g%d(src, p)\n  (r & u64(1)) == u64(0) ? 0 | 1\n}\n", n-1)
	return b.String()
}

// generalizationWalksFor type checks one generated program and returns the
// number of types generalization walked for it.
func generalizationWalksFor(t *testing.T, source string) uint64 {
	t.Helper()
	p := parser.New(scanner.New(source))
	program := p.ParseProgram()
	if errs := p.Errors(); len(errs) != 0 {
		t.Fatalf("parse: %d errors, first: %s", len(errs), errs[0])
	}
	tc := setupTypeChecker(source)
	before := generalizationWalks.Load()
	tc.CheckProgram(program)
	walks := generalizationWalks.Load() - before
	if errs := tc.Errors(); len(errs) != 0 {
		t.Fatalf("check: %d errors, first: %s", len(errs), errs[0])
	}
	return walks
}

// TestGeneralizationCostIsLinearInDeclarations holds finding F1 of the v1
// readiness review (docs/notes/v1-review-2026-11/performance.md, work item
// PERF-1). Each generalized binding used to walk every scheme of every
// enclosing scope, so checking n declarations cost n squared. The cost here
// is the number of types generalization walks, which depends on the program
// alone and not on the machine; a program four times the size may cost at
// most 4.4 times as much.
//
// The count is exact, so one fourfold step shows the growth: the walk this
// test was written against cost 15.9 times as much for 2,000 functions as
// for 500. The review's third size, 8,000 functions, is left out because
// checking it takes most of a gigabyte and, under the race detector, longer
// than every other test of the package together.
func TestGeneralizationCostIsLinearInDeclarations(t *testing.T) {
	for _, shape := range []struct {
		name    string
		program func(int) string
	}{
		{"chain", generalizationChainProgram},
		{"flat", generalizationFlatProgram},
		{"span", generalizationSpanProgram},
	} {
		t.Run(shape.name, func(t *testing.T) {
			small := generalizationWalksFor(t, shape.program(500))
			large := generalizationWalksFor(t, shape.program(2000))
			t.Logf("types walked: %d for 500 functions, %d for 2000 (%.2fx)", small, large, float64(large)/float64(small))
			if small == 0 {
				t.Fatal("generalization walked no type for 500 functions: the counter is not counting")
			}
			if 10*large > 44*small {
				t.Fatalf("cost(2000) = %d exceeds 4.4 x cost(500) = %d: generalization is not linear in the number of declarations", large, small)
			}
		})
	}
}

// generalizationConstsProgram: the chain shape with one package-level
// constant for each function, read by that function inside its loop. The
// program has n declarations: n/2 constants and n/2 functions.
func generalizationConstsProgram(n int) string {
	var b strings.Builder
	pairs := n / 2
	for i := 0; i < pairs; i++ {
		fmt.Fprintf(&b, "K%d: u64 = u64(%d)\n", i, uint64(6364136223846793005)+2*uint64(i))
	}
	b.WriteString("fx0: (x: u64): u64 = x * u64(3) + K0\n")
	for i := 1; i < pairs; i++ {
		fmt.Fprintf(&b, `fx%d: (x: u64): u64 {
  acc: u64 = x
  i: u32 = u32(0)
  while i < u32(4) {
    acc = acc * K%d + u64(i)
    i = i + u32(1)
  }
  acc > u64(%d) ? acc ^ fx%d(x) | acc + u64(%d)
}
`, i, i, i, i-1, i)
	}
	fmt.Fprintf(&b, "main: (): i32 {\n  r: u64 = fx%d(u64(7))\n  (r & u64(1)) == u64(0) ? 0 | 1\n}\n", pairs-1)
	return b.String()
}

// captureCostFor type checks one generated program and returns what capture
// analysis did for it: the names it entered into a set of bound names, and
// the bytes the whole check allocated.
func captureCostFor(t *testing.T, source string) (bindings, allocated uint64) {
	t.Helper()
	p := parser.New(scanner.New(source))
	program := p.ParseProgram()
	if errs := p.Errors(); len(errs) != 0 {
		t.Fatalf("parse: %d errors, first: %s", len(errs), errs[0])
	}
	tc := setupTypeChecker(source)
	var before, after runtime.MemStats
	runtime.ReadMemStats(&before)
	bindings = captureBindings.Load()
	tc.CheckProgram(program)
	bindings = captureBindings.Load() - bindings
	runtime.ReadMemStats(&after)
	if errs := tc.Errors(); len(errs) != 0 {
		t.Fatalf("check: %d errors, first: %s", len(errs), errs[0])
	}
	return bindings, after.TotalAlloc - before.TotalAlloc
}

// TestCaptureAnalysisCostIsLinearInDeclarations holds the cost of capture
// analysis (functionCaptureFactsWithBound) to the size of the package. The
// walk copied its set of bound names for every block and once more for every
// function, and the pass that resolves the barriers of templates starts each
// walk with every package-level binding bound (resolveTemplateBarriers): a
// package of n constants and n functions cost n squared.
//
// Two counts, and no clock. The first is the names the analysis enters into
// a set of bound names, which depends on the program alone. The walk this
// test was written against entered 770,488, 12,081,988 and 48,163,988 of
// them for 1,000, 4,000 and 8,000 declarations (15.7 and 4.0 times as many
// for 4 and 2 times the program); the walk that copies nothing enters 8,000,
// 32,000 and 64,000. A program k times the size may cost at most 1.1 k times
// as much.
//
// The second is the bytes the whole check allocates, for a copy that comes
// back by a road the first count is not on. It was 53 MB, 706 MB and 2,723
// MB (13.2 and 3.9 times), and is 13 MB, 51 MB and 103 MB (4.0 and 2.0
// times). The allocator rounds, so the bound is looser: 1.5 k times.
func TestCaptureAnalysisCostIsLinearInDeclarations(t *testing.T) {
	sizes := []uint64{1000, 4000, 8000}
	bindings := make([]uint64, len(sizes))
	allocated := make([]uint64, len(sizes))
	for i, n := range sizes {
		bindings[i], allocated[i] = captureCostFor(t, generalizationConstsProgram(int(n)))
		t.Logf("%d declarations: %d names bound, %d bytes allocated", n, bindings[i], allocated[i])
	}
	if bindings[0] == 0 {
		t.Fatalf("capture analysis bound no name for %d declarations: the counter is not counting", sizes[0])
	}
	for i := 1; i < len(sizes); i++ {
		small, large := sizes[i-1], sizes[i]
		if 10*small*bindings[i] > 11*large*bindings[i-1] {
			t.Errorf("%d names bound for %d declarations and %d for %d: more than 1.1 x %d/%d times as many, so capture analysis is not linear in the number of declarations",
				bindings[i], large, bindings[i-1], small, large, small)
		}
		if 10*small*allocated[i] > 15*large*allocated[i-1] {
			t.Errorf("%d bytes allocated for %d declarations and %d for %d: more than 1.5 x %d/%d times as many, so checking is not linear in the number of declarations",
				allocated[i], large, allocated[i-1], small, large, small)
		}
	}
}
