package compiler

import (
	"fmt"
	"strings"
	"testing"
)

// A function declared inside a body has a region as a function of the
// package has, written or elided (docs/spec/50-borrowing.md section 8c,
// docs/spec/10-syntax.md section 3): its body is held to the contract, and
// the result of a call is a reborrow of the argument. Each program here is
// written twice, with the function at package level and with it in the
// body that calls it, and the two must come to one thing: the value main
// returns, on the interpreter and in a build, or the code the program is
// refused with.
//
// Only the functions of the package had their regions erased, and the
// borrow checker read a function by its name alone. A region parameter of
// a function in a body stayed a type parameter that no argument determines
// ("cannot infer type parameter R", under the fallback code), and the same
// function without the parameter was refused where it is declared
// (OAK-B0109): the name gave the checker no signature.
func TestRegionContractOfAFunctionDeclaredInABody(t *testing.T) {
	const two = "rs: [2]Rec = [Rec { n: 40 }, Rec { n: 2 }]\nv: []Rec = view(&rs)"
	const each = "rs: [1]Rec = [Rec { n: 1 }]\nts: [1]Rec = [Rec { n: 42 }]\nv: []Rec = view(&rs)\nw: []Rec = view(&ts)"
	for _, program := range []struct {
		name string
		// function is the declaration, and body the statements of the
		// function that calls it, the last one its result.
		function, body string
		// want is the value main returns, or the code the program is
		// refused with; "refused" is a refusal whose code the function at
		// package level gives.
		want string
	}{
		{"a view, elided", "same: (w: []Rec): []Rec = w", two + "\nsame(v)[0].n + same(v)[1].n", "42"},
		{"a view, in a region", "same[R]: (w: View[Rec, R]): View[Rec, R] = w", two + "\nsame(v)[0].n + same(v)[1].n", "42"},
		{"a view, of two regions", "second[R, S]: (a: View[Rec, R], b: View[Rec, S]): View[Rec, S] = b", each + "\nsecond(v, w)[0].n", "42"},
		{"a result that is bound", "same: (w: []Rec): []Rec = w", two + "\nkept: []Rec = same(v)\nkept[0].n + kept[1].n", "42"},
		{"a part of the view", "tail: (w: []Rec): []Rec = w[1:2]", two + "\ntail(v)[0].n + u32(40)", "42"},
		{"a span", "whole: (s: [*]Rec): [*]Rec = s", "rs: [1]Rec = [Rec { n: 1 }]\ns: [*]Rec = span(&rs)\nt: [*]Rec = whole(s)\nt[0] = Rec { n: 42 }\nt[0].n", "42"},
		{"a region that takes no borrow", "count[R]: (w: View[Rec, R]): u32 = len(w) + u32(40)", two + "\ncount(v)", "42"},
		{"a span taken beside the result", "same: (w: []Rec): []Rec = w", two + "\nkept: []Rec = same(v)\ns: [*]Rec = span(&rs)\ns[0] = Rec { n: 9 }\nkept[0].n", "refused"},
		{"the other parameter", "first[R, S]: (a: View[Rec, R], b: View[Rec, S]): View[Rec, S] = a", each + "\nfirst(v, w)[0].n", "OAK-B0113"},
		{"two parameters it could be", "either: (a: []Rec, b: []Rec): []Rec = a", each + "\neither(v, w)[0].n", "OAK-B0109"},
		{"named as a value", "same[R]: (w: View[Rec, R]): View[Rec, R] = w", two + "\ng: ([]Rec) -> []Rec = same\ng(v)[0].n", "refused"},
	} {
		t.Run(program.name, func(t *testing.T) {
			t.Parallel()
			name := "region_in_body_" + strings.NewReplacer(" ", "_", ",", "").Replace(program.name)
			indented := "  " + strings.ReplaceAll(program.body, "\n", "\n  ")
			const header = "Rec: type = struct { n: u32 }\n\n"
			const footer = "\n}\n\nmain: (): i32 = i32_bits_u32(run())\n"
			atPackageLevel := header + program.function + "\n\nrun: (): u32 {\n" + indented + footer
			inTheBody := header + "run: (): u32 {\n  " + program.function + "\n" + indented + footer

			oracle := regionProgramOutcome(t, name+"_package", atPackageLevel)
			switch {
			case program.want == "refused":
				if !strings.HasPrefix(oracle, "OAK-") {
					t.Fatalf("at package level the program comes to %s, want a refusal\n%s", oracle, atPackageLevel)
				}
			case oracle != program.want:
				t.Fatalf("at package level the program comes to %s, want %s\n%s", oracle, program.want, atPackageLevel)
			}
			if got := regionProgramOutcome(t, name, inTheBody); got != oracle {
				t.Errorf("in the body the program comes to %s, and at package level to %s\n%s", got, oracle, inTheBody)
			}
		})
	}
}

// regionProgramOutcome is what a program comes to: the code a build
// refuses it with, which a check must give as well, or the value main
// returns, which the interpreter and the build must agree on.
func regionProgramOutcome(t *testing.T, name, source string) string {
	t.Helper()
	comp := func() Compilation { return New().WithSource("main.oak", source) }
	if _, err := comp().EmitC().Get(); err != nil {
		code := declaredNameCode.FindString(err.Error())
		if code == "" {
			t.Fatalf("a build refuses the program with no code: %v\n%s", err, source)
		}
		if _, checked := comp().Check().Get(); checked == nil || !strings.Contains(checked.Error(), code) {
			t.Errorf("a build refuses the program with %s, and a check says %v\n%s", code, checked, source)
		}
		return code
	}
	interpreted := interpretCheckedCompilation(t, comp())
	if _, built, abnormal := buildAndRunFrom(t, name, comp()); abnormal || int64(built) != interpreted {
		t.Errorf("built to exit=(%d, abnormal=%v), and interpreted %d\n%s", built, abnormal, interpreted, source)
	}
	return fmt.Sprintf("%d", interpreted)
}
