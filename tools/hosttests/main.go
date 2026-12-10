// Command hosttests lists and runs the tests that execute only on an arm64
// host. CI's test shards run on x86-64, where these tests skip, so the arm64
// jobs in .github/workflows/arm64-hosts.yml run exactly this set on
// linux/arm64 and darwin/arm64 hardware.
//
// A test is host-gated when it needs an arm64 host, macOS or SME: it calls a
// gate helper (requireArm64Host, requireDarwinArm64Host, requireSME,
// skipWithoutObjC, or a package helper whose skip guard tests runtime.GOARCH
// or runtime.GOOS), directly or through other functions of the package; a
// skip guard in its own body skips off arm64 or off macOS; or it branches on
// runtime.GOARCH == "arm64" or runtime.GOOS == "darwin". A test that only
// skips on macOS (for an ELF toolchain, say) runs on the x86-64 shards and is
// not selected; on a macOS host its skip is expected.
//
// requireClang refines a host-gated test's requirements: the test also needs
// the C compiler to be clang (docs/spec/84-cmp.md section 7). Clang alone
// does not make a test host-gated, because the x86-64 shards run it too.
//
//	go run ./tools/hosttests          # list the gated tests and their gates
//	go run ./tools/hosttests --run    # run them on this host
//
// --run fails when a selected test fails, never reports a result, or is
// skipped as a whole on a host that satisfies every gate it declares: a
// gated test that skips on the hardware it exists for is not coverage.
package main

import (
	"bufio"
	"bytes"
	"encoding/json"
	"flag"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"hash/fnv"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"sort"
	"strconv"
	"strings"
	"time"
)

// gate is what a test needs from its host.
type gate uint8

const (
	gateArm64     gate = 1 << iota // an AArch64 host
	gateDarwin                     // macOS: Mach-O execution, Objective-C
	gateSME                        // the Scalable Matrix Extension
	gateClang                      // the C compiler is clang
	gateNotArm64                   // skips on AArch64
	gateNotDarwin                  // skips on macOS (an ELF toolchain, for example)

	// positiveGates are the needs that make a test host-gated; a test that
	// only skips on some host runs on the x86-64 shards already. Clang is a
	// toolchain requirement, not a host architecture: it refines a host gate
	// rather than making a test host-gated on its own.
	positiveGates = gateArm64 | gateDarwin | gateSME
)

func (g gate) String() string {
	var parts []string
	for _, p := range []struct {
		bit  gate
		name string
	}{{gateArm64, "arm64"}, {gateDarwin, "darwin"}, {gateSME, "sme"}, {gateClang, "clang"}, {gateNotArm64, "!arm64"}, {gateNotDarwin, "!darwin"}} {
		if g&p.bit != 0 {
			parts = append(parts, p.name)
		}
	}
	return strings.Join(parts, ",")
}

// gateHelpers are the helpers whose call states a gate outright.
var gateHelpers = map[string]gate{
	"requireArm64Host":       gateArm64,
	"requireDarwinArm64Host": gateArm64 | gateDarwin,
	"requireSME":             gateArm64 | gateSME,
	"skipWithoutObjC":        gateArm64 | gateDarwin,
	"requireClang":           gateClang,
}

// excluded holds gated tests the arm64 jobs do not run, each with its
// reason. Every entry is a known gap, not a pass.
var excluded = map[string]string{
	"TestOakShellAgreesNative": "the full native solver workflow precomputes verifier results across jobs and runs this corpus on each ARM64 host",
}

// knownFailures holds gated tests that run but currently fail on arm64
// hardware, each with its reason. Their failure is reported without failing
// the job; a pass is reported so the entry can be removed. Every entry is a
// known gap, not a pass.
var knownFailures = map[string]string{}

// knownSubtestSkips holds subtests that skip on arm64 hardware because the
// native backend lowers no body of their program, each with its reason.
// These are pre-existing coverage gaps, not passes: the skip stays visible
// in the report, but it does not fail the run the way an unknown subtest
// skip on its own host does.
var knownSubtestSkips = map[string]string{
	"TestInferredAliasBindingsTakeTheirCarrier/byte_argument_of_a_carrier_parameter/native":         "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredAliasBindingsTakeTheirCarrier/byte_assigned_again/native":                          "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredAliasBindingsTakeTheirCarrier/byte_bound/native":                                   "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredAliasBindingsTakeTheirCarrier/byte_computed_scrutinee_of_a_scalar_match/native":    "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredAliasBindingsTakeTheirCarrier/byte_copied_to_an_inferred_binding/native":           "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredAliasBindingsTakeTheirCarrier/byte_inside_a_while_body/native":                     "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredAliasBindingsTakeTheirCarrier/byte_top_level/native":                               "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredAliasBindingsTakeTheirCarrier/byte_value_of_a_conditional/native":                  "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredAliasBindingsTakeTheirCarrier/byte_value_of_a_match_on_a_sum_type/native":          "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredAliasBindingsTakeTheirCarrier/byte_value_of_a_match_with_a_block_arm/native":       "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredAliasBindingsTakeTheirCarrier/byte_widened/native":                                 "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredAliasBindingsTakeTheirCarrier/rune_argument_of_a_carrier_parameter/native":         "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredAliasBindingsTakeTheirCarrier/rune_assigned_again/native":                          "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredAliasBindingsTakeTheirCarrier/rune_bound/native":                                   "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredAliasBindingsTakeTheirCarrier/rune_computed_scrutinee_of_a_scalar_match/native":    "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredAliasBindingsTakeTheirCarrier/rune_copied_to_an_inferred_binding/native":           "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredAliasBindingsTakeTheirCarrier/rune_inside_a_while_body/native":                     "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredAliasBindingsTakeTheirCarrier/rune_top_level/native":                               "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredAliasBindingsTakeTheirCarrier/rune_value_of_a_conditional/native":                  "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredAliasBindingsTakeTheirCarrier/rune_value_of_a_match_on_a_sum_type/native":          "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredAliasBindingsTakeTheirCarrier/rune_value_of_a_match_with_a_block_arm/native":       "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredAliasBindingsTakeTheirCarrier/rune_widened/native":                                 "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredBindingsTakeTheirCheckedType/Option_copied_to_an_inferred_binding/native":          "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredBindingsTakeTheirCheckedType/Option_read_from_a_field/native":                      "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredBindingsTakeTheirCheckedType/Option_value_of_a_conditional_over_calls/native":      "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredBindingsTakeTheirCheckedType/Result_copied_to_an_inferred_binding/native":          "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredBindingsTakeTheirCheckedType/Result_of_a_checked_conversion/native":                "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredBindingsTakeTheirCheckedType/Result_read_from_an_array/native":                     "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredBindingsTakeTheirCheckedType/Result_value_of_a_conditional/native":                 "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredBindingsTakeTheirCheckedType/Result_value_of_a_match_on_a_sum_type/native":         "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredBindingsTakeTheirCheckedType/Result_value_of_a_match_with_a_block_arm/native":      "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredBindingsTakeTheirCheckedType/array_of_Option_copied_to_an_inferred_binding/native": "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredBindingsTakeTheirCheckedType/c.Double/native":                                      "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredBindingsTakeTheirCheckedType/c.Int64/native":                                       "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredBindingsTakeTheirCheckedType/c.Ptr_of_an_extern_binding/interpreter":               "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredBindingsTakeTheirCheckedType/c.Ptr_of_an_extern_binding/native":                    "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredBindingsTakeTheirCheckedType/generic_scrutinee_copied_inside_its_arm/native":       "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredBindingsTakeTheirCheckedType/generic_sum_copied_to_an_inferred_binding/native":     "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredBindingsTakeTheirCheckedType/scrutinee_copied_inside_its_arm/native":               "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredBindingsTakeTheirCheckedType/string_copied_to_an_inferred_binding/native":          "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredBindingsTakeTheirCheckedType/string_inside_a_while_body/native":                    "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredBindingsTakeTheirCheckedType/string_literal/native":                                "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredBindingsTakeTheirCheckedType/string_top_level/native":                              "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredBindingsTakeTheirCheckedType/string_value_of_a_conditional/native":                 "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredBindingsTakeTheirCheckedType/string_value_of_a_match_on_a_sum_type/native":         "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredBindingsTakeTheirCheckedType/vector/native":                                        "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredBindingsTakeTheirCheckedType/vector_value_of_a_conditional/native":                 "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredBindingsTakeTheirCheckedType/view_of_Option/native":                                "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredIntegerBindingsBuildOnEveryLane/argument_of_an_i32_parameter/native":               "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredIntegerBindingsBuildOnEveryLane/arithmetic_with_an_i32/native":                     "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredIntegerBindingsBuildOnEveryLane/assigned_in_a_loop/native":                         "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredIntegerBindingsBuildOnEveryLane/compared_with_a_literal/native":                    "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredIntegerBindingsBuildOnEveryLane/computed_scrutinee_of_a_scalar_match/native":       "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredIntegerBindingsBuildOnEveryLane/copied_to_an_inferred_binding/native":              "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredIntegerBindingsBuildOnEveryLane/inside_a_while_body/native":                        "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredIntegerBindingsBuildOnEveryLane/match_on_a_comparison/native":                      "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredIntegerBindingsBuildOnEveryLane/negative_literal/native":                           "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredIntegerBindingsBuildOnEveryLane/operands_that_can_trap/native":                     "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredIntegerBindingsBuildOnEveryLane/the_last_int/native":                               "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredIntegerBindingsBuildOnEveryLane/value_of_a_match_on_a_sum_type/native":             "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredIntegerBindingsBuildOnEveryLane/value_of_a_match_with_a_block_arm/native":          "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredListLiteralBindings/local/arrays/native":                                           "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredListLiteralBindings/local/c_library_type/native":                                   "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredListLiteralBindings/local/false_first/native":                                      "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredListLiteralBindings/local/integer_literals/native":                                 "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredListLiteralBindings/local/refinement/native":                                       "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredListLiteralBindings/top_level/64-bit_integers/native":                              "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredListLiteralBindings/top_level/alias/native":                                        "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredListLiteralBindings/top_level/arrays/native":                                       "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredListLiteralBindings/top_level/common_signed_type/native":                           "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredListLiteralBindings/top_level/common_unsigned_type/native":                         "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredListLiteralBindings/top_level/f32/native":                                          "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredListLiteralBindings/top_level/false_first/native":                                  "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredListLiteralBindings/top_level/float_literals/native":                               "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredListLiteralBindings/top_level/integer_literals/native":                             "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredListLiteralBindings/top_level/literal_beside_a_typed_element/native":               "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredListLiteralBindings/top_level/one_element/native":                                  "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredListLiteralBindings/top_level/one_zero/native":                                     "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredListLiteralBindings/top_level/records/native":                                      "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredListLiteralBindings/top_level/scalars/native":                                      "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredListLiteralBindings/top_level/unsigned_64-bit_integers/native":                     "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredListLiteralBindings/top_level/zero_first/native":                                   "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredListLiteralBindings/where_it_stands/64-bit_integers/native":                        "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredListLiteralBindings/where_it_stands/alias/native":                                  "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredListLiteralBindings/where_it_stands/arrays/native":                                 "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredListLiteralBindings/where_it_stands/bare_literals_as_elements/native":              "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredListLiteralBindings/where_it_stands/c_library_type/native":                         "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredListLiteralBindings/where_it_stands/calls/native":                                  "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredListLiteralBindings/where_it_stands/common_signed_type/native":                     "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredListLiteralBindings/where_it_stands/common_unsigned_type/native":                   "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredListLiteralBindings/where_it_stands/f32/native":                                    "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredListLiteralBindings/where_it_stands/false_first/native":                            "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredListLiteralBindings/where_it_stands/float_literals/native":                         "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredListLiteralBindings/where_it_stands/integer_literals/native":                       "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredListLiteralBindings/where_it_stands/literal_beside_a_typed_element/native":         "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredListLiteralBindings/where_it_stands/one_element/native":                            "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredListLiteralBindings/where_it_stands/one_zero/native":                               "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredListLiteralBindings/where_it_stands/records/native":                                "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredListLiteralBindings/where_it_stands/refinement/native":                             "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredListLiteralBindings/where_it_stands/scalars/native":                                "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredListLiteralBindings/where_it_stands/strings_as_elements/native":                    "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredListLiteralBindings/where_it_stands/unsigned_64-bit_integers/native":               "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredListLiteralBindings/where_it_stands/variables/native":                              "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestInferredListLiteralBindings/where_it_stands/zero_first/native":                             "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestListLiteralsInAContextKeepTheirShape/top-level_span/native":                                "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestListLiteralsInAContextKeepTheirShape/top-level_typed_view/native":                          "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestListLiteralsInAContextKeepTheirShape/top-level_view/native":                                "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestListLiteralsInAContextKeepTheirShape/top-level_view_of_no_elements/native":                 "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestListLiteralsInAContextKeepTheirShape/top-level_view_of_one_zero/native":                    "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestListLiteralsInAContextKeepTheirShape/typed_array_where_it_stands/native":                   "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestListLiteralsInAContextKeepTheirShape/typed_view_where_it_stands/native":                    "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
	"TestListLiteralsInAContextKeepTheirShape/view_of_a_c_library_type/native":                      "native backend lowers no body of this program on arm64 (pre-existing coverage gap)",
}

// defaultPackages are the directories whose tests carry host gates.
var defaultPackages = []string{".", "./asm", "./compiler", "./testrunner"}

func main() {
	run := flag.Bool("run", false, "run the gated tests instead of listing them")
	packages := flag.String("packages", strings.Join(defaultPackages, ","), "comma-separated package directories")
	timeout := flag.Duration("timeout", 90*time.Minute, "go test -timeout for each package")
	shard := flag.Uint("shard", 0, "zero-based host-test shard")
	shards := flag.Uint("shards", 1, "number of host-test shards")
	flag.Parse()
	dirs := strings.Split(*packages, ",")
	inventory, err := inventoryOf(dirs)
	if err == nil {
		inventory, err = shardInventory(inventory, *shard, *shards)
	}
	if err != nil {
		fmt.Fprintln(os.Stderr, "hosttests:", err)
		os.Exit(2)
	}
	if !*run {
		list(os.Stdout, inventory)
		return
	}
	host := hostGates()
	failed := false
	for _, dir := range dirs {
		tests := inventory[dir]
		if len(tests) == 0 {
			continue
		}
		ok, err := runPackage(os.Stdout, dir, tests, host, *timeout)
		if err != nil {
			fmt.Fprintf(os.Stdout, "hosttests: %s: %v\n", dir, err)
			ok = false
		}
		failed = failed || !ok
	}
	if failed {
		os.Exit(1)
	}
}

// Shard by test name so unrelated additions leave existing tests in place.
func shardInventory(inventory map[string]map[string]gate, index, count uint) (map[string]map[string]gate, error) {
	if index >= count {
		return nil, fmt.Errorf("shard %d outside %d shards", index, count)
	}
	if count == 1 {
		return inventory, nil
	}
	selected := make(map[string]map[string]gate)
	for dir, tests := range inventory {
		for name, gates := range tests {
			h := fnv.New32a()
			h.Write([]byte(name))
			if uint(h.Sum32())%count == index {
				if selected[dir] == nil {
					selected[dir] = make(map[string]gate)
				}
				selected[dir][name] = gates
			}
		}
	}
	if len(selected) == 0 {
		return nil, fmt.Errorf("no host tests in shard %d of %d", index, count)
	}
	return selected, nil
}

// inventoryOf maps each directory to its gated tests (name to gates),
// without the excluded ones. A directory with no gated test is an error:
// the inventory would otherwise shrink silently.
func inventoryOf(dirs []string) (map[string]map[string]gate, error) {
	out := map[string]map[string]gate{}
	for _, dir := range dirs {
		files, err := parseTestFiles(dir)
		if err != nil {
			return nil, err
		}
		tests := gatedTests(files)
		for name := range tests {
			if _, skip := excluded[name]; skip {
				delete(tests, name)
			}
		}
		if len(tests) == 0 {
			return nil, fmt.Errorf("%s: no host-gated tests found", dir)
		}
		out[dir] = tests
	}
	return out, nil
}

func parseTestFiles(dir string) ([]*ast.File, error) {
	paths, err := filepath.Glob(filepath.Join(dir, "*_test.go"))
	if err != nil {
		return nil, err
	}
	fset := token.NewFileSet()
	var files []*ast.File
	for _, path := range paths {
		f, err := parser.ParseFile(fset, path, nil, parser.SkipObjectResolution)
		if err != nil {
			return nil, err
		}
		// External test packages (package x_test) share the directory and
		// may share helper names; they are parsed alike.
		files = append(files, f)
	}
	return files, nil
}

// gatedTests returns each top-level Test function in files that needs a
// host gate, with the gates it needs.
func gatedTests(files []*ast.File) map[string]gate {
	funcs := map[string]*ast.FuncDecl{}
	for _, f := range files {
		for _, d := range f.Decls {
			if fn, ok := d.(*ast.FuncDecl); ok && fn.Recv == nil && fn.Body != nil {
				funcs[fn.Name.Name] = fn
			}
		}
	}
	memo := map[string]gate{}
	visiting := map[string]bool{}
	// helperGates is the gate a call to name implies: a declared gate
	// helper, a package helper that skips on the host's GOARCH or GOOS, or
	// a package function that calls one of those.
	var helperGates func(name string) gate
	helperGates = func(name string) gate {
		if g, ok := gateHelpers[name]; ok {
			return g
		}
		if g, ok := memo[name]; ok {
			return g
		}
		fn := funcs[name]
		if fn == nil || visiting[name] {
			return 0
		}
		visiting[name] = true
		// A helper's own host comparisons count only where they guard a
		// skip; a helper that merely branches on the host does not gate.
		guards, _ := hostComparisons(fn.Body)
		g := callGates(fn.Body, funcs, helperGates) | guards
		visiting[name] = false
		memo[name] = g
		return g
	}
	out := map[string]gate{}
	for name, fn := range funcs {
		if !isTest(fn) {
			continue
		}
		guards, branches := hostComparisons(fn.Body)
		if g := callGates(fn.Body, funcs, helperGates) | guards | branches; g&positiveGates != 0 {
			out[name] = g
		}
	}
	return out
}

// callGates is the union of the gates of every package function body
// calls, closures included.
func callGates(body *ast.BlockStmt, funcs map[string]*ast.FuncDecl, helperGates func(string) gate) gate {
	var g gate
	ast.Inspect(body, func(n ast.Node) bool {
		if call, ok := n.(*ast.CallExpr); ok {
			if id, ok := call.Fun.(*ast.Ident); ok {
				if _, local := funcs[id.Name]; local || gateHelpers[id.Name] != 0 {
					g |= helperGates(id.Name)
				}
			}
		}
		return true
	})
	return g
}

// hostComparisons reads runtime.GOARCH against "arm64" and runtime.GOOS
// against "darwin" in body, closures included. guards are the needs stated
// by skip guards, `if <condition> { ... t.Skip ... }`: a guard skips when
// its condition holds, so `GOOS != "darwin"` needs macOS and `GOOS ==
// "darwin"` needs another system. Either side of || skips on its own and
// states a need; a conjunction states none by itself. branches are the
// hosts whose code paths other comparisons select, which a test exercises
// only on that host.
func hostComparisons(body *ast.BlockStmt) (guards, branches gate) {
	inGuard := map[*ast.BinaryExpr]bool{}
	ast.Inspect(body, func(n ast.Node) bool {
		stmt, ok := n.(*ast.IfStmt)
		if !ok || !skips(stmt.Body) {
			return true
		}
		var need func(ast.Expr)
		need = func(e ast.Expr) {
			switch e := e.(type) {
			case *ast.ParenExpr:
				need(e.X)
			case *ast.BinaryExpr:
				switch e.Op {
				case token.LOR:
					need(e.X)
					need(e.Y)
				case token.EQL, token.NEQ:
					if g := comparisonGate(e); g != 0 {
						inGuard[e] = true
						if e.Op == token.NEQ {
							guards |= g
						} else {
							guards |= negated(g)
						}
					}
				}
			}
		}
		need(stmt.Cond)
		// Comparisons under a conjunction state no need, but they are part
		// of the guard, not a branch.
		ast.Inspect(stmt.Cond, func(n ast.Node) bool {
			if b, ok := n.(*ast.BinaryExpr); ok {
				inGuard[b] = true
			}
			return true
		})
		return true
	})
	ast.Inspect(body, func(n ast.Node) bool {
		if b, ok := n.(*ast.BinaryExpr); ok && !inGuard[b] && (b.Op == token.EQL || b.Op == token.NEQ) {
			branches |= comparisonGate(b)
		}
		return true
	})
	return guards, branches
}

// comparisonGate is the host b compares against: gateArm64 for
// runtime.GOARCH and "arm64", gateDarwin for runtime.GOOS and "darwin",
// in either order; zero otherwise.
func comparisonGate(b *ast.BinaryExpr) gate {
	for _, pair := range [][2]ast.Expr{{b.X, b.Y}, {b.Y, b.X}} {
		switch runtimeField(pair[0]) + "=" + stringLit(pair[1]) {
		case "GOARCH=arm64":
			return gateArm64
		case "GOOS=darwin":
			return gateDarwin
		}
	}
	return 0
}

func negated(g gate) gate {
	var out gate
	if g&gateArm64 != 0 {
		out |= gateNotArm64
	}
	if g&gateDarwin != 0 {
		out |= gateNotDarwin
	}
	return out
}

// skips reports whether body calls a Skip method (t.Skip, t.Skipf,
// t.SkipNow).
func skips(body *ast.BlockStmt) bool {
	found := false
	ast.Inspect(body, func(n ast.Node) bool {
		if call, ok := n.(*ast.CallExpr); ok {
			if sel, ok := call.Fun.(*ast.SelectorExpr); ok {
				switch sel.Sel.Name {
				case "Skip", "Skipf", "SkipNow":
					found = true
				}
			}
		}
		return !found
	})
	return found
}

func runtimeField(e ast.Expr) string {
	sel, ok := e.(*ast.SelectorExpr)
	if !ok {
		return ""
	}
	if pkg, ok := sel.X.(*ast.Ident); !ok || pkg.Name != "runtime" {
		return ""
	}
	return sel.Sel.Name
}

func stringLit(e ast.Expr) string {
	lit, ok := e.(*ast.BasicLit)
	if !ok || lit.Kind != token.STRING {
		return ""
	}
	s, err := strconv.Unquote(lit.Value)
	if err != nil {
		return ""
	}
	return s
}

// isTest reports whether fn is a top-level test: func TestXxx(t *testing.T).
func isTest(fn *ast.FuncDecl) bool {
	name := fn.Name.Name
	if !strings.HasPrefix(name, "Test") || name == "TestMain" {
		return false
	}
	if rest := name[len("Test"):]; rest != "" && rest[0] >= 'a' && rest[0] <= 'z' {
		return false
	}
	params := fn.Type.Params.List
	if len(params) != 1 || len(params[0].Names) > 1 {
		return false
	}
	star, ok := params[0].Type.(*ast.StarExpr)
	if !ok {
		return false
	}
	sel, ok := star.X.(*ast.SelectorExpr)
	return ok && sel.Sel.Name == "T"
}

func list(w io.Writer, inventory map[string]map[string]gate) {
	total := 0
	for _, dir := range sortedKeys(inventory) {
		tests := inventory[dir]
		for _, name := range sortedKeys(tests) {
			fmt.Fprintf(w, "%s\t%s\t%s\n", dir, name, tests[name])
		}
		total += len(tests)
	}
	fmt.Fprintf(w, "%d host-gated tests\n", total)
	for _, name := range sortedKeys(excluded) {
		fmt.Fprintf(w, "excluded: %s (%s)\n", name, excluded[name])
	}
	for _, name := range sortedKeys(knownFailures) {
		fmt.Fprintf(w, "known failure: %s (%s)\n", name, knownFailures[name])
	}
}

// hostGates is the set of gates this host satisfies.
func hostGates() gate {
	var g gate
	if runtime.GOARCH == "arm64" {
		g |= gateArm64
	} else {
		g |= gateNotArm64
	}
	if runtime.GOOS == "darwin" {
		g |= gateDarwin
		if out, err := exec.Command("sysctl", "-n", "hw.optional.arm.FEAT_SME").Output(); err == nil && strings.TrimSpace(string(out)) == "1" {
			g |= gateSME
		}
	} else {
		g |= gateNotDarwin
	}
	if ccIsClang() {
		g |= gateClang
	}
	return g
}

// ccIsClang reports whether the C compiler on PATH is clang, the compiler
// the clang-gated tests' assertions are stated for.
func ccIsClang() bool {
	cc, err := exec.LookPath("cc")
	if err != nil {
		return false
	}
	version, err := exec.Command(cc, "--version").CombinedOutput()
	return err == nil && strings.Contains(string(version), "clang")
}

// testEvent is one line of `go test -json` (cmd/test2json).
type testEvent struct {
	Action  string
	Package string
	Test    string
	Output  string
	Elapsed float64
}

type result struct {
	action  string
	elapsed float64
	output  strings.Builder
}

// runPackage runs dir's gated tests and reports whether every one of them
// passed, or skipped only for a gate this host does not satisfy.
func runPackage(w io.Writer, dir string, tests map[string]gate, host gate, timeout time.Duration) (bool, error) {
	names := sortedKeys(tests)
	pattern := "^(" + strings.Join(names, "|") + ")$"
	fmt.Fprintf(w, "== %s: %d tests, timeout %s\n", dir, len(names), timeout)
	cmd := exec.Command("go", "test", "-json", "-count=1", "-timeout", timeout.String(), "-run", pattern, dir)
	cmd.Stderr = os.Stderr
	stdout, err := cmd.StdoutPipe()
	if err != nil {
		return false, err
	}
	start := time.Now()
	if err := cmd.Start(); err != nil {
		return false, err
	}
	results := map[string]*result{}
	var stray bytes.Buffer
	scanner := bufio.NewScanner(stdout)
	scanner.Buffer(make([]byte, 1<<20), 64<<20)
	for scanner.Scan() {
		line := scanner.Bytes()
		var ev testEvent
		if json.Unmarshal(line, &ev) != nil || ev.Action == "" {
			stray.Write(line)
			stray.WriteByte('\n')
			continue
		}
		if ev.Test == "" {
			if ev.Action == "output" {
				stray.WriteString(ev.Output)
			}
			continue
		}
		r := results[ev.Test]
		if r == nil {
			r = &result{}
			results[ev.Test] = r
		}
		switch ev.Action {
		case "output":
			r.output.WriteString(ev.Output)
		case "pass", "fail", "skip":
			r.action, r.elapsed = ev.Action, ev.Elapsed
			if ev.Action == "pass" {
				r.output.Reset()
			}
		}
	}
	if err := scanner.Err(); err != nil {
		return false, err
	}
	waitErr := cmd.Wait()
	v := judge(w, names, tests, results, knownFailures, knownSubtestSkips, host, waitErr != nil)
	if v.unexplainedExit {
		fmt.Fprintf(w, "go test exited with %v\n%s", waitErr, indent(stray.String()))
	}
	passed, known, skipped, subSkips, knownSubSkips, ok := v.passed, v.known, v.skipped, v.subSkips, v.knownSubSkips, v.ok
	slowest := append([]string(nil), passed...)
	sort.Slice(slowest, func(i, j int) bool { return results[slowest[i]].elapsed > results[slowest[j]].elapsed })
	if len(slowest) > 10 {
		slowest = slowest[:10]
	}
	fmt.Fprintf(w, "%s: %d passed, %d known failures, %d skipped for a gate this host lacks, %d subtests skipped, %d known subtest skips, %s\n", dir, len(passed), len(known), len(skipped), len(subSkips), len(knownSubSkips), time.Since(start).Round(time.Second))
	for _, s := range known {
		fmt.Fprintf(w, "  known failure %s\n", s)
	}
	for _, s := range skipped {
		fmt.Fprintf(w, "  skip %s\n", s)
	}
	for _, s := range subSkips {
		fmt.Fprintf(w, "  subtest skip %s\n", s)
	}
	for _, name := range slowest {
		fmt.Fprintf(w, "  slow %6.1fs %s\n", results[name].elapsed, name)
	}
	return ok, nil
}

// verdict is judge's account of one package run.
type verdict struct {
	ok                     bool
	passed, known, skipped []string
	subSkips               []string
	knownSubSkips          []string
	unexplainedExit        bool
}

// judge decides a package run from its test results. A selected test fails
// the run when it fails (unless it is a known failure), never reports, or
// skips as a whole on a host that satisfies its gates. A subtest that skips
// on a host satisfying its selected parent's gates fails it too, unless it
// is in knownSubSkips. A non-zero go test exit that no failing test explains
// (a build error, a panic outside a test) fails it as well. Failures and
// unexpected skips are written to w.
func judge(w io.Writer, names []string, tests map[string]gate, results map[string]*result, known, knownSubSkips map[string]string, host gate, exited bool) verdict {
	v := verdict{ok: true}
	sawFailure := false // a failing test explains go test's exit status
	for _, name := range names {
		r := results[name]
		reason, isKnown := known[name]
		if r != nil && r.action == "fail" {
			sawFailure = true
		}
		switch {
		case r == nil:
			fmt.Fprintf(w, "NO RESULT %s: selected but never reported\n", name)
			v.ok = false
		case r.action == "":
			// Started and never finished: the package ran out of time (or
			// crashed) inside it. go test attributes the timeout panic,
			// which lists every running test and its time, to the test, so
			// the tail of its output says where the run stopped.
			fmt.Fprintf(w, "INTERRUPTED %s: started without a final result\n%s", name, indent(lastLines(r.output.String(), unfinishedTail)))
			v.ok = false
		case r.action == "fail" && isKnown:
			v.known = append(v.known, fmt.Sprintf("%s (%s)", name, reason))
		case r.action == "fail":
			fmt.Fprintf(w, "FAIL %s (%.1fs)\n%s", name, r.elapsed, indent(failureOutput(results, name)))
			v.ok = false
		case r.action == "skip":
			if missing := tests[name] &^ host; missing != 0 {
				v.skipped = append(v.skipped, fmt.Sprintf("%s (needs %s)", name, missing))
				continue
			}
			fmt.Fprintf(w, "SKIPPED ON ITS OWN HOST %s (gates %s satisfied)\n%s", name, tests[name], indent(r.output.String()))
			v.ok = false
		default:
			if isKnown {
				fmt.Fprintf(w, "NOW PASSES %s: remove it from knownFailures\n", name)
			}
			v.passed = append(v.passed, name)
		}
	}
	// Subtests that skip are reported. A subtest of a selected test whose
	// gates this host satisfies skipped on the hardware it exists for, so it
	// fails the run unless the skip is an inventoried coverage gap; when the
	// parent's gate is unavailable here, the subtest may skip for that gate and
	// the skip stays reporting-only.
	for name, r := range results {
		if !strings.Contains(name, "/") || r.action != "skip" {
			continue
		}
		parent, _, _ := strings.Cut(name, "/")
		g, selected := tests[parent]
		if !selected || g&^host != 0 {
			v.subSkips = append(v.subSkips, name)
			continue
		}
		if reason, ok := knownSubSkips[name]; ok {
			fmt.Fprintf(w, "known subtest skip %s (%s)\n", name, reason)
			v.knownSubSkips = append(v.knownSubSkips, fmt.Sprintf("%s (%s)", name, reason))
			continue
		}
		fmt.Fprintf(w, "SUBTEST SKIPPED ON ITS OWN HOST %s (parent gates %s satisfied)\n%s", name, g, indent(r.output.String()))
		v.ok = false
	}
	sort.Strings(v.subSkips)
	sort.Strings(v.knownSubSkips)
	if exited && !sawFailure {
		v.unexplainedExit = true
		v.ok = false
	}
	return v
}

// failureOutput includes the output of failed subtests. go test -json
// attributes a subtest's t.Errorf output to the subtest, so a top-level
// test's own output often contains only the summary lines. Without the
// failed descendants, CI reports the failure but not the assertion.
func failureOutput(results map[string]*result, name string) string {
	var b strings.Builder
	if r := results[name]; r != nil {
		b.WriteString(r.output.String())
	}
	for _, sub := range sortedKeys(results) {
		if !strings.HasPrefix(sub, name+"/") || results[sub].action != "fail" {
			continue
		}
		fmt.Fprintf(&b, "--- FAIL: %s\n%s", sub, results[sub].output.String())
	}
	return b.String()
}

// unfinishedTail is how much of an unfinished test's output the report
// shows: enough for a timeout panic's list of running tests.
const unfinishedTail = 40

// lastLines is the last n lines of s.
func lastLines(s string, n int) string {
	lines := strings.Split(strings.TrimRight(s, "\n"), "\n")
	if len(lines) > n {
		lines = lines[len(lines)-n:]
	}
	return strings.Join(lines, "\n")
}

func indent(s string) string {
	if s == "" {
		return ""
	}
	return "    " + strings.ReplaceAll(strings.TrimRight(s, "\n"), "\n", "\n    ") + "\n"
}

func sortedKeys[V any](m map[string]V) []string {
	keys := make([]string, 0, len(m))
	for k := range m {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	return keys
}
