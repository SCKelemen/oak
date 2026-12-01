package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/internal/localdecls"
)

// A function declared inside a body is its own function
// (docs/spec/10-syntax.md section 3, docs/spec/20-types.md section 11.2):
// its name stands for it in its scope and nowhere else, and its instances
// are its own. Each generated program declares a function of one name in
// more than one place; its oracle is the same program with every
// declaration under a name of its own, which no rule about names can
// change. The program must give what its oracle gives, on the interpreter
// and in every build.
//
// The generic functions of a unit were kept by name: one declared in a
// body replaced the package's for the calls checked after it, and two
// bodies shared the instance of the first. Every lane returned the same
// wrong value, so no comparison of lanes showed it; 20 of the 94 programs
// here returned another value than their oracle, each on every lane.
func TestDeclarationInABodyIsItsOwnFunction(t *testing.T) {
	programs := localdecls.Programs()
	for _, program := range programs {
		t.Run(program.Name, func(t *testing.T) {
			t.Parallel()
			name := "localdecl_" + strings.NewReplacer(" ", "_", "/", "_").Replace(program.Name)
			compilation := func(files map[string]string) func() Compilation {
				if !program.Module {
					return func() Compilation { return New().WithSource("main.oak", files["main.oak"]) }
				}
				root := writeModule(t, files)
				return func() Compilation { return New().WithPackageDir(root) }
			}
			want := int64(program.Value)

			// The oracle says what the source says, on the interpreter
			// and in a build.
			oracle := compilation(program.OracleFiles)
			if got := interpretCheckedCompilation(t, oracle()); got != want {
				t.Fatalf("the oracle interpreted %d, want %d\n%s", got, want, program.OracleFiles["main.oak"])
			}
			if _, code, abnormal := buildAndRunFrom(t, name+"_oracle", oracle()); abnormal || int64(code) != want {
				t.Fatalf("the oracle built to exit=(%d, abnormal=%v), want %d", code, abnormal, want)
			}

			comp := compilation(program.Files)
			source := program.Files["main.oak"]
			if got := interpretCheckedCompilation(t, comp()); got != want {
				t.Errorf("interpreted %d, and its oracle %d\n%s", got, want, source)
			}
			if _, code, abnormal := buildAndRunFrom(t, name, comp()); abnormal || int64(code) != want {
				t.Errorf("built to exit=(%d, abnormal=%v), and its oracle to %d\n%s", code, abnormal, want, source)
			}
			if _, code, abnormal := buildAndRunFrom(t, name+"_o0", comp(), "-O0"); abnormal || int64(code) != want {
				t.Errorf("built at -O0 to exit=(%d, abnormal=%v), and its oracle to %d\n%s", code, abnormal, want, source)
			}
			if code, abnormal := buildNativeAndRun(t, name+"_native", comp()); abnormal || int64(code) != want {
				t.Errorf("built with native bodies to exit=(%d, abnormal=%v), and its oracle to %d\n%s", code, abnormal, want, source)
			}
		})
	}
	// Two kinds of function, by 45 programs in bodies and two whose
	// declarations are members of packages and of module blocks.
	if len(programs) != 94 {
		t.Errorf("%d programs, want 94", len(programs))
	}
}
