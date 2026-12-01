package compiler

import (
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/internal/declorder"
)

// A name in the body of a function declared inside a body means the
// declaration in scope where the function is declared
// (docs/spec/10-syntax.md section 3): a declaration of the body that
// stands before it, and else the package's, and nothing where neither is.
// Each generated program has a function of a body name one declaration, a
// plain function, a generic function with a constraint or without, a
// binding or an extern binding, which the body declares before the
// function or after it, alone or beside a function of the package with
// the same name. Its oracle is the
// same program with the body's declaration under a name of its own, the
// function naming the one the rule gives it: the two are one program, and
// every lane must give them one result.
//
// A generic function declared inside a body was read when its instance
// was made, at package level: the instance of `use[T]` that calls `pick`
// called the package's `pick` where the body declares its own before
// `use`, and the body's generic `pick[T]` where it is declared after
// `use`. Every lane returned the other function's value, so no comparison
// of lanes showed it. The function that is not generic was read where it
// is declared by the checker and by the backends, and when it ran by the
// interpreter, which gave it the body's later declaration.
func TestNameInAFunctionDeclaredInABody(t *testing.T) {
	programs := declorder.NamesInBodies()
	for _, program := range programs {
		t.Run(program.Name, func(t *testing.T) {
			t.Parallel()
			name := "bodyname_" + strings.NewReplacer(" ", "_", "/", "_").Replace(program.Name)
			comp := func() Compilation { return New().WithSource("main.oak", program.Source) }
			oracle := func() Compilation { return New().WithSource("main.oak", program.Oracle) }

			if program.Refused != "" {
				for lane, check := range map[string]func() error{
					"a check":         func() error { _, err := comp().Check().Get(); return err },
					"a check for vet": func() error { _, err := comp().WithCodegenChecks().Check().Get(); return err },
					"a build":         func() error { _, err := comp().EmitC().Get(); return err },
				} {
					if err := check(); err == nil || !strings.Contains(err.Error(), program.Refused) {
						t.Errorf("%s: want %s, the name is not in scope in the function, got %v\n%s", lane, program.Refused, err, program.Source)
					}
				}
				return
			}
			want := int64(program.Value)

			if program.Captures != "" {
				// A function that reads a binding of the function around
				// it is refused where code is generated and run where
				// none is, generic or not
				// (docs/spec/60-effects-allocation.md section 11).
				t.Run("oracle", func(t *testing.T) {
					if got := interpretCheckedCompilation(t, oracle()); got != want {
						t.Errorf("the oracle interpreted %d, want %d\n%s", got, want, program.Oracle)
					}
					functionValueRefusedWhereCodeIsGenerated(t, oracle, "OAK-T0401", "function use captures ["+program.OracleCaptures+"]")
				})
				t.Run("interpreter", func(t *testing.T) {
					if got := interpretCheckedCompilation(t, comp()); got != want {
						t.Errorf("interpreted %d, and its oracle %d\n%s", got, want, program.Source)
					}
				})
				t.Run("where code is generated", func(t *testing.T) {
					functionValueRefusedWhereCodeIsGenerated(t, comp, "OAK-T0401", "function use captures ["+program.Captures+"]")
				})
				return
			}

			// The oracle says what the source says, on the interpreter
			// and in a build. Each lane is a subtest: one that refuses a
			// program stops there, and the others still say what they
			// give.
			t.Run("oracle", func(t *testing.T) {
				if !program.CompiledOnly {
					if got := interpretCheckedCompilation(t, oracle()); got != want {
						t.Errorf("the oracle interpreted %d, want %d\n%s", got, want, program.Oracle)
					}
				}
				if _, code, abnormal := buildAndRunFrom(t, name+"_oracle", oracle()); abnormal || int64(code) != want {
					t.Errorf("the oracle built to exit=(%d, abnormal=%v), want %d\n%s", code, abnormal, want, program.Oracle)
				}
			})

			if !program.CompiledOnly {
				t.Run("interpreter", func(t *testing.T) {
					if got := interpretCheckedCompilation(t, comp()); got != want {
						t.Errorf("interpreted %d, and its oracle %d\n%s", got, want, program.Source)
					}
				})
			}
			t.Run("vet", func(t *testing.T) {
				if _, err := comp().WithCodegenChecks().Check().Get(); err != nil {
					t.Errorf("a check for vet refuses what its oracle is accepted with: %v\n%s", err, program.Source)
				}
			})
			t.Run("c", func(t *testing.T) {
				if _, code, abnormal := buildAndRunFrom(t, name, comp()); abnormal || int64(code) != want {
					t.Errorf("built to exit=(%d, abnormal=%v), and its oracle to %d\n%s", code, abnormal, want, program.Source)
				}
			})
			t.Run("c at -O0", func(t *testing.T) {
				if _, code, abnormal := buildAndRunFrom(t, name+"_o0", comp(), "-O0"); abnormal || int64(code) != want {
					t.Errorf("built at -O0 to exit=(%d, abnormal=%v), and its oracle to %d\n%s", code, abnormal, want, program.Source)
				}
			})
			t.Run("native", func(t *testing.T) {
				if code, abnormal := buildNativeAndRun(t, name+"_native", comp()); abnormal || int64(code) != want {
					t.Errorf("built with native bodies to exit=(%d, abnormal=%v), and its oracle to %d\n%s", code, abnormal, want, program.Source)
				}
			})
		})
	}
	// Three kinds of function, by 25 programs: a function and a generic
	// function of the body, with a constraint and without, each before
	// and after and beside three kinds of package, a binding before,
	// after and of the package, an extern binding before and after and
	// beside two.
	if len(programs) != 75 {
		t.Errorf("%d programs, want 75", len(programs))
	}
}

// The discipline analysis reads a name in a function declared inside a
// body as the checker does: `use` stands above the body's `pick`, so it
// calls the package's, which calls the function around it, and that
// recursion consumes a frame at each turn (OAK-D0101,
// docs/spec/85-discipline.md). The analysis put every function of a block
// in scope in each of them, read the call as a call of the body's `pick`,
// and did not see the recursion: the program passed `oak vet` and built,
// and the same program with the body's declaration under a name of its
// own was refused.
func TestRecursionThroughANameTheBodyDeclaresLater(t *testing.T) {
	const program = `pick: (k: u32): u32 = run(k) + u32(1)

run: (k: u32): u32 {
  use: (a: u32): u32 = pick(a)
  %[1]s: (x: u32): u32 = x
  k == u32(0) ? %[1]s(u32(0)) | use(k - u32(1))
}

main: (): i32 = i32_bits_u32(run(u32(3)))
`
	for _, declared := range []string{"pick_2", "pick"} {
		source := fmt.Sprintf(program, declared)
		for lane, check := range map[string]func(Compilation) error{
			"a check":         func(c Compilation) error { _, err := c.Check().Get(); return err },
			"a check for vet": func(c Compilation) error { _, err := c.WithCodegenChecks().Check().Get(); return err },
			"a build":         func(c Compilation) error { _, err := c.EmitC().Get(); return err },
		} {
			if err := check(New().WithSource("main.oak", source)); err == nil || !strings.Contains(err.Error(), "OAK-D0101") {
				t.Errorf("%s, with the body's function named %s: want OAK-D0101, got %v\n%s", lane, declared, err, source)
			}
		}
	}
}
