package codegen

import (
	"strings"
	"testing"
)

// The left-to-right sequencing lowering (docs/spec/90-backend.md §15,
// codegen/sequence.go) has four shapes: temporaries before a statement,
// a conditional in statement form, a short-circuit operator in statement
// form, and a while condition inside `for ( ;; )`. Each is pinned here so
// the emitted text changes only on purpose; the semantics are held by
// compiler/e2e_evaluation_order_test.go.
func TestSequencingShapes(t *testing.T) {
	prelude := "package main\n\nnext: (c: [*]u32): u32 {\n  c[0] = c[0] + 1\n  c[0]\n}\n"
	for _, tt := range []struct {
		name string
		body string
		want []string
	}{
		{"two calls in one operator", "  next(span(&s)) * 10 + next(span(&s))", []string{
			"    u32 oak__seq_0 = oak_mul_u32( oak_next( (oak_span_u32){ s.v, 1 } ), 10 );\n",
			"    u32 oak__seq_1 = oak_next( (oak_span_u32){ s.v, 1 } );\n",
			"    return oak_add_u32( oak__seq_0, oak__seq_1 )  ;\n",
		}},
		{"conditional arm in statement form", "  r: u32 = s[0] == 0 ? | true => next(span(&s)) * 10 + next(span(&s)) | false => 0\n  r", []string{
			"    u32 oak__seq_0;\n",
			"    if ( s.v[ 0 ] == 0 ) {\n",
			"      u32 oak__seq_1 = oak_mul_u32( oak_next( (oak_span_u32){ s.v, 1 } ), 10 );\n",
			"      u32 oak__seq_2 = oak_next( (oak_span_u32){ s.v, 1 } );\n",
			"      oak__seq_0 = oak_add_u32( oak__seq_1, oak__seq_2 );\n",
			"    } else {\n",
			"      oak__seq_0 = 0;\n",
			"    }\n",
			"    u32 r   = oak__seq_0  ;\n",
		}},
		{"short-circuit in statement form", "  ok: Bool = next(span(&s)) > 0 && next(span(&s)) * 10 + next(span(&s)) == 23\n  ok ? | true => 1 | false => 0", []string{
			"    Bool oak__seq_0;\n",
			"    oak__seq_0 = ( oak_next( (oak_span_u32){ s.v, 1 } ) > 0 );\n",
			"    if ( oak__seq_0 ) {\n",
			"      u32 oak__seq_1 = oak_mul_u32( oak_next( (oak_span_u32){ s.v, 1 } ), 10 );\n",
			"      u32 oak__seq_2 = oak_next( (oak_span_u32){ s.v, 1 } );\n",
			"      oak__seq_0 = ( oak_add_u32( oak__seq_1, oak__seq_2 ) == 23 );\n",
			"    }\n",
			"    Bool ok   = oak__seq_0  ;\n",
		}},
		{"while condition re-sequenced per iteration", "  while next(span(&s)) * 100 + next(span(&s)) < 400 {\n    _ = 0\n  }\n  s[0]", []string{
			"    for ( ;; ) {\n",
			"      u32 oak__seq_0 = oak_mul_u32( oak_next( (oak_span_u32){ s.v, 1 } ), 100 );\n",
			"      u32 oak__seq_1 = oak_next( (oak_span_u32){ s.v, 1 } );\n",
			"      if ( !( ( oak_add_u32( oak__seq_0, oak__seq_1 ) < 400 ) ) ) { break; }\n",
		}},
		{"one effect stays inline", "  next(span(&s)) + 1", []string{
			"    return oak_add_u32( oak_next( (oak_span_u32){ s.v, 1 } ), 1 )  ;\n",
		}},
	} {
		t.Run(tt.name, func(t *testing.T) {
			output := generateC(t, prelude+"main: (): u32 {\n  s: [1]u32\n"+tt.body+"\n}\n")
			for _, want := range tt.want {
				if !strings.Contains(output, want) {
					t.Fatalf("emitted C lacks\n%s\n— output:\n%s", want, output)
				}
			}
			if tt.name == "one effect stays inline" && strings.Contains(output, "oak__seq_") {
				t.Fatalf("a single effect was hoisted:\n%s", output)
			}
		})
	}
}

func TestTrappingOperandsAreSequencedInSourceOrder(t *testing.T) {
	const prefix = "package main\n"
	for _, tt := range []struct{ name, source, first, second string }{
		{"division before shift", "probe: (x: u32, d: u32): u32 = (x / d) + (x << d)", "oak_div_u32", "oak_shl_u32"},
		{"shift before checked add", "probe: (x: u32, n: u32): u32 = (x >> n) + u32_trapping_add(x, n)", "oak_shr_u32", "oak_arith_u32_trapping_add"},
		{"bounds before division", "probe: (v: []u32, x: u32): u32 = v[x] + (u32(2) / x)", "oak_view_index_u32", "oak_div_u32"},
		{"checked add before bounds", "probe: (v: []u32, x: u32): u32 = u32_trapping_add(x, x) + v[x]", "oak_arith_u32_trapping_add", "oak_view_index_u32"},
		{"float trunc f32 before division", "probe: (x: f32, d: i32): i32 = i32_trunc_f32(x) + (i32(2) / d)", "oak_conv_i32_trunc_f32", "oak_div_i32"},
		{"float trunc f64 before bounds", "probe: (v: []u64, x: f64, i: u32): u64 = u64_trunc_f64(x) + v[i]", "oak_conv_u64_trunc_f64", "oak_view_index_u64"},
		{"constant divisor and shift", "probe: (x: u32): u32 = (x / 2) + (x << 1)", "", ""},
		{"integer trunc stays inline", "probe: (x: u32): u8 = u8_trunc_u32(x) + u8_trunc_u32(x)", "", ""},
	} {
		t.Run(tt.name, func(t *testing.T) {
			generated := generateC(t, prefix+tt.source+"\n")
			var lines []string
			for _, line := range strings.Split(generated, "\n") {
				if strings.Contains(line, " oak__seq_") && strings.Contains(line, " = ") {
					lines = append(lines, line)
				}
			}
			if tt.first == "" {
				if len(lines) != 0 {
					t.Fatalf("total reads required temporaries: %v", lines)
				}
				return
			}
			if len(lines) != 2 || !strings.Contains(lines[0], tt.first) || !strings.Contains(lines[1], tt.second) {
				t.Fatalf("operand captures %v, want %s then %s", lines, tt.first, tt.second)
			}
		})
	}
}
