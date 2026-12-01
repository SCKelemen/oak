package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// A float intrinsic's argument narrower than the call is widened first
// (docs/spec/20-types.md section 11.3.4), and the widening is a conversion:
// which NaN it yields is the implementation's (section 11.3.3), so a claim
// that depends on it is open (docs/spec/125-verification.md section 3), as
// it is for the conversion written f64(x). The interpreter read the f32 as
// it was, so a signaling NaN kept its pattern and NaN tracking saw no
// operation: the exhaustive rung of the default mode and of --solver go
// decided `copysign` of an f32 signaling NaN beside an f64 to keep its
// signaling bit, and `total_order` over it, both false of the built
// program, which quiets the NaN (oak-0a's value differential, the family of
// mixed argument types). Now the interpreter widens the argument as the
// conversion does (evaluator/floats.go evalFloatIntrinsic): quieted, and an
// operation's NaN under tracking. No lane settles these claims.
func TestProveLeavesAWidenedNaNOpen(t *testing.T) {
	const source = `kept: theorem () { u64_bits_f64(copysign(f32_bits_u32(u32(0x7fa00001)), f64_bits_u64(u64(0x0)))) == u64(0x7ff4000020000000) }
quieted: theorem () { u64_bits_f64(copysign(f32_bits_u32(u32(0x7fa00001)), f64_bits_u64(u64(0x0)))) == u64(0x7ffc000020000000) }
written: theorem () { u64_bits_f64(copysign(f64(f32_bits_u32(u32(0x7fa00001))), f64_bits_u64(u64(0x0)))) == u64(0x7ff4000020000000) }
ordered: theorem () { total_order(f32_bits_u32(u32(0x7fa00001)), f64_bits_u64(u64(0x7ff8000000000000))) }
ordered_written: theorem () { total_order(f64(f32_bits_u32(u32(0x7fa00001))), f64_bits_u64(u64(0x7ff8000000000000))) }
quiet_payload: theorem () { u64_bits_f64(copysign(f32_bits_u32(u32(0x7fc55555)), f64_bits_u64(u64(0x0)))) == u64(0x7ff8aaaaa0000000) }
quiet_order: theorem () { !total_order(f32_bits_u32(u32(0x7fc00000)), f64_bits_u64(u64(0x3ff0000000000000))) }
sign_of_nan: theorem () { u64_bits_f64(copysign(f64_bits_u64(u64(0x3ff0000000000000)), f32_bits_u32(u32(0xffc00000)))) == u64(0xbff0000000000000) }
not_nan: theorem () { u64_bits_f64(copysign(f32_bits_u32(u32(0x3fc00000)), f64_bits_u64(u64(0x8000000000000000)))) == u64(0xbff8000000000000) }

main: (): i32 = 0
`
	file := filepath.Join(t.TempDir(), "widened.oak")
	if err := os.WriteFile(file, []byte(source), 0o644); err != nil {
		t.Fatal(err)
	}
	for _, mode := range [][]string{nil, {"--solver", "go"}, {"--solver", "self", "--cross", "none"}} {
		_, text := oak(t, append(append([]string{"prove"}, mode...), file)...)
		rows := map[string]string{}
		for _, line := range strings.Split(text, "\n") {
			if fields := strings.Fields(line); len(fields) >= 2 && strings.HasSuffix(fields[1], ":") && fields[0] != "oak" {
				rows[strings.TrimSuffix(fields[1], ":")] = fields[0]
			}
		}
		for _, name := range []string{"kept", "quieted", "written", "ordered", "ordered_written", "quiet_payload", "quiet_order", "sign_of_nan"} {
			if rows[name] != "open" {
				t.Errorf("%v: %s depends on which NaN a widening yields and must be open, got %q", mode, name, rows[name])
			}
		}
		// A widened number is exact: no NaN, nothing to leave open.
		if rows["not_nan"] != "decided" {
			t.Errorf("%v: want not_nan decided, got %q", mode, rows["not_nan"])
		}
		if t.Failed() {
			t.Fatalf("%v:\n%s", mode, text)
		}
	}
}
