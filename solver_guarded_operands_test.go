package main

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// guardedProofModes are the solver modes the false theorems run in. The
// Oak solver and the prover written in Oak answer alone (--cross none), so
// a verdict of theirs is not replaced by the Go ladder's.
var guardedProofModes = []struct {
	name string
	args []string
}{
	{"go", []string{"--solver", "go"}},
	{"oak", []string{"--solver", "oak", "--cross", "none"}},
	{"self", []string{"--solver", "self", "--cross", "none"}},
	{"sat", []string{"--solver", "sat"}},
}

// guardedProofRows proves file in every mode and holds each named theorem to
// its verdicts, one letter per mode in guardedProofModes order: D decided,
// R refuted, and - for a shape the mode does not lower today, where the
// row may be open or carry the true verdict. Whatever the letter, a
// theorem named false_* that is decided, or any other that is refuted, is
// a wrong verdict.
func guardedProofRows(t *testing.T, file string, want map[string]string) {
	t.Helper()
	// The certificate rung runs the solver written in Oak, whatever SAT
	// solver the host has.
	t.Setenv("OAK_SAT_SOLVER", "")
	for i, mode := range guardedProofModes {
		t.Run(mode.name, func(t *testing.T) {
			code, out := oak(t, append(append([]string{"prove"}, mode.args...), file)...)
			if code > 1 {
				t.Fatalf("exit %d:\n%s", code, out)
			}
			seen := map[string]string{}
			for _, row := range scalarProofRow.FindAllStringSubmatch(out, -1) {
				seen[row[2]] = row[1]
			}
			for name := range seen {
				if _, listed := want[name]; !listed {
					t.Errorf("%s has no expected verdict", name)
				}
			}
			for name, verdicts := range want {
				got, isFalse := seen[name], strings.HasPrefix(name, "false_")
				switch {
				case got == "":
					t.Errorf("%s: no row\n%s", name, out)
				case isFalse && got == "decided":
					t.Errorf("%s is false and was decided:\n%s", name, out)
				case !isFalse && got == "refuted":
					t.Errorf("%s is true and was refuted:\n%s", name, out)
				case verdicts[i] == 'D' && got != "decided", verdicts[i] == 'R' && got != "refuted":
					t.Errorf("%s: %s, want %c", name, got, verdicts[i])
				}
			}
		})
	}
}

// TestGuardedOperandShapes holds the lowering of a guarded operand
// (docs/spec/125-verification.md section 4) to the false theorems of
// prove/testdata/guarded-operand-shapes.oak, one for each shape the
// bit-level rung declined after #845 or decided wrongly before it. The
// compiled program is the oracle for which rows are false.
func TestGuardedOperandShapes(t *testing.T) {
	file := filepath.Join("prove", "testdata", "guarded-operand-shapes.oak")
	source, err := os.ReadFile(file)
	if err != nil {
		t.Fatal(err)
	}
	if code, out := oak(t, "run", file); code != 0 {
		t.Fatalf("compiled oracle: at pair %d the control is not true or the false row is not false:\n%s", code, out)
	}
	// A row that traps has no value to compare: the program must stop
	// without returning one.
	definitions, _, found := strings.Cut(string(source), "\nmain: (): i32 {")
	if !found {
		t.Fatal("no main to replace")
	}
	for name, call := range map[string]string{
		"false_reached_assert": "false_reached_assert(u32(0))",
		"false_reached_index":  "false_reached_index(List { field: [4]u8{ 0, 0, 0, 0 }, count: u8(5) })",
	} {
		path := filepath.Join(t.TempDir(), name+".oak")
		if err := os.WriteFile(path, []byte(definitions+"\nmain: (): i32 = "+call+" ? 0 | 1\n"), 0o600); err != nil {
			t.Fatal(err)
		}
		if code, out := oak(t, "run", path); code == 0 || code == 1 {
			t.Fatalf("compiled oracle: %s returned %d where it must trap:\n%s", name, code, out)
		}
	}
	guardedProofRows(t, file, map[string]string{
		// A guarded call that writes only its own locals.
		"scalar_loop": "DDDD", "false_scalar_loop_taken": "RRRR", "false_scalar_loop_skipped": "RRRR",
		"guarded_assignment": "DDDD", "false_guarded_assignment": "RRRR",
		"nested_loops": "DDDD", "false_nested_loops": "RRRR",
		"element_stores": "DDDD", "false_element_stores": "RRRR",
		"record_assignment": "DDDD", "false_record_assignment": "RRRR",
		"loop_conditional": "DDDD", "false_loop_conditional": "RRRR",
		"private_locals": "DDDD", "false_private_locals": "RRRR",
		// A trap in a guarded call.
		"skipped_assert": "DDDD", "false_reached_assert": "RRRR",
		"skipped_index": "DDDD", "false_reached_index": "RRRR",
		// A guarded write that outlives the operand. The prover written in
		// Oak declines a write through a span under a symbolic guard.
		"span_write": "DD-D", "false_span_write": "RR-R",
		"span_write_or": "DD-D", "false_span_write_or": "RR-R",
		"loop_span_write": "DD-D", "false_loop_span_write": "RR-R",
		"forwarded_span_write": "DD-D", "false_forwarded_span_write": "RR-R",
		"frame_assignment": "DD-D", "false_frame_assignment": "RR-R",
		"frame_loop": "DD-D", "false_frame_loop": "RR-R",
		"nested_guards": "DD-D", "false_nested_guards": "RR-R",
		"read_back": "DD-D", "false_read_back": "RR-R",
		// A loop whose test does not fold: refused.
		"loop_after_guard": "----", "false_loop_after_guard": "----",
		"symbolic_bound": "----", "false_symbolic_bound": "----",
		// A guarded store at an index the data picks: refused.
		"indexed_store": "----", "false_indexed_store": "----",
		"indexed_frame_store": "----", "false_indexed_frame_store": "----",
		"indexed_span_store": "----", "false_indexed_span_store": "----",
		// Writes and iteration under a quantifier: refused.
		"quantified_loop": "----", "false_quantified_loop": "----", "false_quantified_loop_exists": "----",
		"quantified_guard": "----", "false_quantified_guard": "----",
		"quantified_record": "----", "false_quantified_record": "----",
		"quantified_write": "----", "false_quantified_write": "----",
	})
}

// lawSuiteTwins are the 21 theorems of the law suite (spec/oak) that the
// bit-level rung declined after #845, each with the one replacement in its
// body that makes it false and an input where the law holds and its twin
// does not. Every one calls, under a symbolic guard, a function with a
// counted loop over its own locals; most take a record with an array field.
var lawSuiteTwins = []struct {
	file, law, old, new, at string
	// The Go decider's diagrams for the twin differ only under the
	// abstraction of an uninterpreted operation, so it leaves the row open.
	goOpen bool
}{
	{file: "adts.oak", law: "select_head_match", old: "select(arms, v).arm == u8(0)", new: "select(arms, v).arm == u8(1)",
		at: "Arms { tag: [4]u8{ 1, 0, 0, 0 }, handler: [4]u8{ 0, 0, 0, 0 }, count: u8(1) }, Value { tag: u8(1), payload: u8(0) }"},
	{file: "adts.oak", law: "select_head_skip", old: "select(tail(arms), v).arm + u8(1)", new: "select(tail(arms), v).arm",
		at: "Arms { tag: [4]u8{ 0, 1, 0, 0 }, handler: [4]u8{ 0, 0, 0, 0 }, count: u8(2) }, Value { tag: u8(1), payload: u8(0) }"},
	{file: "adts.oak", law: "select_result_from_selected_handler", old: "apply(arms.handler[u32(select(arms, v).arm)], v.payload)", new: "apply(arms.handler[u32(0)], v.payload)",
		at: "Arms { tag: [4]u8{ 0, 1, 0, 0 }, handler: [4]u8{ 0, 1, 0, 0 }, count: u8(2) }, Value { tag: u8(1), payload: u8(0) }"},
	{file: "adts.oak", law: "construct_then_dispatch", old: "apply(arms.handler[u32(0)], payload)", new: "apply(arms.handler[u32(1)], payload)",
		at: "Arms { tag: [4]u8{ 0, 0, 0, 0 }, handler: [4]u8{ 0, 1, 0, 0 }, count: u8(1) }, u8(0)"},
	{file: "adts.oak", law: "select_none_of_no_arm", old: "!no_arm_guards(arms, v.tag) ||", new: "no_arm_guards(arms, v.tag) ||",
		at: "Arms { tag: [4]u8{ 1, 0, 0, 0 }, handler: [4]u8{ 0, 0, 0, 0 }, count: u8(1) }, Value { tag: u8(1), payload: u8(0) }"},
	{file: "adts.oak", law: "select_some_of_arm", old: "{ no_arm_guards(arms, v.tag) ||", new: "{ !no_arm_guards(arms, v.tag) ||",
		at: "Arms { tag: [4]u8{ 0, 0, 0, 0 }, handler: [4]u8{ 0, 0, 0, 0 }, count: u8(0) }, Value { tag: u8(0), payload: u8(0) }"},
	{file: "effects.oak", law: "perform_subset_bound", old: "!(rows_admit(p, sigma, bounds) && subset_all(performed, bounds))", new: "!subset_all(performed, bounds)", goOpen: true,
		at: "Program { own: [3]u8{ 0, 0, 0 }, callees: [3]u8{ 0, 0, 0 }, slots: [3]u8{ 1, 0, 0 }, row: [2]u8{ 0, 0 } }, Install { s0: u8(1), s1: u8(0) }, Sets { of: [3]u8{ 0, 1, 0 } }, Sets { of: [3]u8{ 0, 1, 0 } }, u8(0)"},
	{file: "effects.oak", law: "forbids_sound", old: "!(rows_admit(p, sigma, bounds) && subset_all(performed, bounds))", new: "!rows_admit(p, sigma, bounds)",
		at: "Program { own: [3]u8{ 0, 0, 0 }, callees: [3]u8{ 1, 0, 0 }, slots: [3]u8{ 0, 0, 0 }, row: [2]u8{ 0, 0 } }, Install { s0: u8(0), s1: u8(0) }, Sets { of: [3]u8{ 1, 0, 0 } }, Sets { of: [3]u8{ 0, 0, 0 } }, u8(0), u8(0)"},
	{file: "effects.oak", law: "bound_step_monotone", old: "subset(set_of(bound_step(p, smaller), fn_index(f)), set_of(bound_step(p, larger), fn_index(f)))", new: "subset(set_of(bound_step(p, larger), fn_index(f)), set_of(bound_step(p, smaller), fn_index(f)))",
		at: "Program { own: [3]u8{ 0, 0, 0 }, callees: [3]u8{ 1, 0, 0 }, slots: [3]u8{ 0, 0, 0 }, row: [2]u8{ 0, 0 } }, Sets { of: [3]u8{ 0, 0, 0 } }, Sets { of: [3]u8{ 1, 0, 0 } }, u8(0)"},
	{file: "lattice.oak", law: "dnf_union_denotes", old: "(dnf_holds(d1, v) || dnf_holds(d2, v))", new: "(dnf_holds(d1, v) && dnf_holds(d2, v))",
		at: "u8(0), u8(1), u8(0)"},
	{file: "lattice.oak", law: "dnf_product_denotes", old: "(dnf_holds(d1, v) && dnf_holds(d2, v))", new: "(dnf_holds(d1, v) || dnf_holds(d2, v))",
		at: "u8(0), u8(1), u8(0)"},
	{file: "lattice.oak", law: "decide_sound", old: "!dnf_decide(d1, d2)", new: "!dnf_decide(d2, d1)",
		at: "u8(1), u8(0), u8(0)"},
	{file: "lattice.oak", law: "dnf_covered_exact", old: "u32(c & u8(7))", new: "u32((c ^ u8(1)) & u8(7))",
		at: "u8(2), u8(0)"},
	{file: "lattice.oak", law: "dnf_countermodel_first", old: "c >= dnf_countermodel(d1, d2)", new: "c > dnf_countermodel(d1, d2)",
		at: "u8(2), u8(0), u8(1)"},
	{file: "lattice.oak", law: "subtype_trans", old: "dnf_decide(b, c))", new: "dnf_decide(c, b))",
		at: "u8(1), u8(1), u8(0)"},
	{file: "lattice.oak", law: "join_least", old: "dnf_decide(dnf_union(a, b), c)", new: "dnf_decide(c, dnf_union(a, b))",
		at: "u8(0), u8(0), u8(1)"},
	{file: "lattice.oak", law: "meet_greatest", old: "!(dnf_decide(c, a) && dnf_decide(c, b))", new: "!dnf_decide(c, a)",
		at: "u8(1), u8(0), u8(1)"},
	{file: "lattice.oak", law: "is_subtype_sound", old: "!is_subtype(f, g)", new: "!is_subtype(g, f)",
		at: "Formula { op: [4]u8{ 0, 0, 0, 1 }, arg: [4]u8{ 0, 0, 0, 0 } }, Formula { op: [4]u8{ 0, 0, 0, 0 }, arg: [4]u8{ 0, 0, 0, 0 } }, u8(0)"},
	{file: "lattice.oak", law: "is_subtype_complete", old: "(denote(f, dnf_countermodel(dnf_of(f), dnf_of(g))) && !denote(g, dnf_countermodel(dnf_of(f), dnf_of(g))))", new: "(denote(g, dnf_countermodel(dnf_of(f), dnf_of(g))) && !denote(f, dnf_countermodel(dnf_of(f), dnf_of(g))))",
		at: "Formula { op: [4]u8{ 0, 0, 0, 1 }, arg: [4]u8{ 0, 0, 0, 0 } }, Formula { op: [4]u8{ 0, 0, 0, 0 }, arg: [4]u8{ 0, 0, 0, 0 } }"},
	{file: "mono.oak", law: "instantiate_injective_on_used", old: "template_payload_at(t, i) && template_is_param_at(t, i) &&", new: "template_payload_at(t, i) &&", goOpen: true,
		at: "Template { tag: [4]u8{ 0, 0, 0, 0 }, has_payload: [4]Bool{ true, false, false, false }, is_param: [4]Bool{ false, false, false, false }, ref: [4]u8{ 0, 0, 0, 0 }, count: u8(1) }, Args { a: [4]u8{ 1, 0, 0, 0 }, len: u8(1), fallback: u8(0) }, Args { a: [4]u8{ 2, 0, 0, 0 }, len: u8(1), fallback: u8(0) }, u8(0)"},
	{file: "patterns.oak", law: "exhaustive_or_counterexample", old: "{ exhaustive(cases, reachable, covered) ||", new: "{ !exhaustive(cases, reachable, covered) ||",
		at: "u8(0), u8(0), u8(0)"},
	{file: "shapes.oak", law: "required_reverse_iff", old: "required.count > u8(4)", new: "required.count > u8(8)",
		at: "u8(0), FieldList { field: [4]u8{ 0, 0, 0, 0 }, count: u8(8) }"},
	{file: "shapes.oak", law: "candidate_reverse_iff", old: "candidate.count > u8(4)", new: "candidate.count > u8(8)",
		at: "FieldList { field: [4]u8{ 1, 1, 1, 1 }, count: u8(8) }, u8(2)"},
}

// TestLawSuiteFalseTwins proves, for each law file of the regression, the
// file's definitions with the regressed laws and their false twins: every
// law is decided and no twin is. The compiled program is the oracle for
// each pair.
func TestLawSuiteFalseTwins(t *testing.T) {
	var files []string
	for _, twin := range lawSuiteTwins {
		if len(files) == 0 || files[len(files)-1] != twin.file {
			files = append(files, twin.file)
		}
	}
	for _, name := range files {
		t.Run(strings.TrimSuffix(name, ".oak"), func(t *testing.T) {
			source, err := os.ReadFile(filepath.Join("spec", "oak", name))
			if err != nil {
				t.Fatal(err)
			}
			// The definitions stay; the theorems and main are replaced.
			laws := map[string]string{}
			var out strings.Builder
			for _, line := range strings.SplitAfter(string(source), "\n") {
				if law, body, isTheorem := strings.Cut(line, ": theorem "); isTheorem && !strings.HasPrefix(line, "//") {
					laws[law] = body
					continue
				}
				if !strings.HasPrefix(line, "main:") {
					out.WriteString(line)
				}
			}
			want := map[string]string{}
			oracle := "main: (): i32 {\n  bad: i32 = 0\n"
			pair := 0
			for _, twin := range lawSuiteTwins {
				if twin.file != name {
					continue
				}
				body, stated := laws[twin.law]
				if !stated || strings.Count(body, twin.old) != 1 {
					t.Fatalf("%s: %q is not in the law's body exactly once", twin.law, twin.old)
				}
				pair++
				fmt.Fprintf(&out, "%s: theorem %sfalse_%s: theorem %s", twin.law, body, twin.law, strings.Replace(body, twin.old, twin.new, 1))
				oracle += fmt.Sprintf("  bad = (bad == 0 && !(%s(%s) && !false_%s(%s))) ? { %d } | { bad }\n", twin.law, twin.at, twin.law, twin.at, pair)
				want[twin.law], want["false_"+twin.law] = "DDDD", "RRRR"
				if twin.goOpen {
					want["false_"+twin.law] = "-RRR"
				}
			}
			file := filepath.Join(t.TempDir(), name)
			if err := os.WriteFile(file, []byte(out.String()+oracle+"  bad\n}\n"), 0o600); err != nil {
				t.Fatal(err)
			}
			if code, text := oak(t, "run", file); code != 0 {
				t.Fatalf("compiled oracle: at pair %d the law is not true or its twin is not false:\n%s", code, text)
			}
			guardedProofRows(t, file, want)
		})
	}
}
