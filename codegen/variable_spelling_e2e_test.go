package codegen_test

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/codegen"
)

// A unit is the same program whatever its variables are spelled
// (docs/spec/90-backend.md, "C identifier mangling"). A variable is
// declared under the spelling cVariable gives it, and every place of the
// emitter that names it must ask for that spelling too. Two places wrote
// the name by hand beside a declaration that asked: the guard of a
// refinement wrote its parameter `value`, and the lowered step function
// of a protocol its `state` and `step`. Both are right while the two
// spellings are one, which they are for those names today, so no program
// shows them; they are wrong the day a variable of that name is escaped.
//
// The test makes that day: with every variable written as oak_id_<name>
// (codegen.EscapeEveryVariable), each feature program builds, and runs as
// it does under the spelling it has. A place that writes a variable's name
// without asking fails here by being emitted, with the C compiler's word
// for a variable nobody declared.

// spellingProtocol is a byte machine, whose three projected functions are
// lowered to a transition table (docs/spec/90-backend.md section 14): the
// body of each is written by the emitter over the function's parameters.
const spellingProtocol = `
Bytes: protocol = {
  initial Start
  byte(b: u8): Start -> Small when b < u8(128)
  byte(b: u8): Start -> Big when b >= u8(128) && b != u8(255)
  byte(b: u8): Small -> Small when b % u8(2) == u8(0)
  byte(b: u8): Small -> Big when b % u8(2) == u8(1)
  byte(b: u8): Big -> Big
}

zq_code: (zq_s: BytesState): i32 = zq_s ? | .Big => 40 | .Small => 20 | .Start => 10

main: (): i32 {
  zq_state: BytesState = bytes_initial()
  zq_text: [3]u8 = [u8(4), u8(6), u8(9)]
  zq_legal: Bool = bytes_legal(zq_state, .Byte(u8(200)))
  zq_state = bytes_next(zq_state, .Byte(u8(4)))
  zq_state = bytes_run(zq_state, view(&zq_text))
  zq_legal ? zq_code(zq_state) + 2 | zq_code(zq_state)
}
`

func TestAUnitBuildsAndRunsWhateverItsVariablesAreSpelled(t *testing.T) {
	cc := hostCompiler(t)
	dir := t.TempDir()
	programs := stopLinePrograms()
	programs["a protocol"] = spellingProtocol
	type result struct {
		status int
		output string
	}
	asWritten := map[string]result{}
	for name, source := range programs {
		generated, err := emitProgram(dir, source)
		if err != nil {
			t.Fatalf("%s: the program does not compile: %v", name, err)
		}
		status, output, stopped := runC(t, cc, dir, "written", generated)
		if stopped != "" {
			// A program this host's C compiler does not take as it is
			// (an instruction set the host lacks) has nothing to compare.
			t.Logf("%s: left out, the C compiler stops at the unit as it is written:\n%s", name, firstLines(stopped, 4))
			delete(programs, name)
			continue
		}
		asWritten[name] = result{status, output}
	}
	if got, built := asWritten["a protocol"]; !built || got.status != 42 {
		t.Fatalf("the protocol's program: built %v, exits %d, want 42", built, got.status)
	}
	if len(asWritten) < 5 {
		t.Fatalf("only %d of the feature programs build on this host", len(asWritten))
	}

	codegen.EscapeEveryVariable(t)
	for name, source := range programs {
		generated, err := emitProgram(dir, source)
		if err != nil {
			t.Errorf("%s, every variable escaped: the program does not compile: %v", name, err)
			continue
		}
		// The switch took: a variable of the program stands under the
		// emitter's form, and the unit asks about no variable's name.
		if !strings.Contains(generated, "oak_id_zq_") {
			t.Errorf("%s: no variable of the unit is written as oak_id_<name>; the switch did nothing", name)
		}
		status, output, stopped := runC(t, cc, dir, "escaped", generated)
		if stopped != "" {
			t.Errorf("%s, every variable escaped: the C compiler stops; some place writes a variable's name without asking how it is spelled:\n%s", name, stopped)
			continue
		}
		if want := asWritten[name]; status != want.status || output != want.output {
			t.Errorf("%s, every variable escaped: status %d, output %q; as written: status %d, output %q", name, status, output, want.status, want.output)
		}
	}
}
