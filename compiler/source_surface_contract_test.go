package compiler

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

type sourceSurfaceEvidenceRecord struct {
	Lane   string
	Files  []string
	Reason string
}

const (
	sourceSurfaceNative    = "native"
	sourceSurfaceStatic    = "static"
	sourceSurfaceTooling   = "tooling"
	sourceSurfaceDirection = "direction"
)

var sourceSurfaceEvidence = map[string]sourceSurfaceEvidenceRecord{
	"Declaration shape `name: (params): T = body`, block bodies, `pub`, `pub(opaque)`": {
		Lane: sourceSurfaceNative, Files: []string{"compiler/e2e_statement_ergonomics_test.go", "compiler/e2e_modules_test.go"},
	},
	"`?` conditionals and match expressions; no `if`/`else`": {
		Lane: sourceSurfaceNative, Files: []string{"compiler/e2e_test.go"},
	},
	"Fixed-width integers: total wrapping `+ - * / %`, explicit narrowing (`_trunc_`, `_saturating_`, `_checked_`, `_bits_`), one-signedness comparisons": {
		Lane: sourceSurfaceNative, Files: []string{"compiler/e2e_total_arithmetic_test.go", "compiler/e2e_checked_arithmetic_test.go"},
	},
	"Records and structs, layout introspection, `static_assert`": {
		Lane: sourceSurfaceNative, Files: []string{"compiler/e2e_layout_test.go", "compiler/e2e_shape_test.go"},
	},
	"Sum types, generic ADTs, monomorphized generic functions": {
		Lane: sourceSurfaceNative, Files: []string{"compiler/e2e_generic_functions_test.go", "compiler/e2e_qualified_generic_variant_test.go"},
	},
	"Views and spans, lexical v1 lifetimes, `view(&x)`/`span(&x)`, call-local exclusivity": {
		Lane: sourceSurfaceNative, Files: []string{"compiler/e2e_test.go"},
	},
	"Region-indexed borrowed returns": {
		Lane: sourceSurfaceNative, Files: []string{"compiler/e2e_region_returns_test.go"},
	},
	"Modules: `package`, `import`, `oak.mod`, semver at module granularity, per-module profiles": {
		Lane: sourceSurfaceNative, Files: []string{"compiler/e2e_modules_test.go"},
	},
	"Strings and UTF-8 validity": {
		Lane: sourceSurfaceNative, Files: []string{"compiler/e2e_stdlib_utf8_test.go", "compiler/e2e_string_equality_test.go"},
	},
	"Standard-library architecture: package layers, explicit storage/effects, public contract, proof-directed optimization": {
		Lane: sourceSurfaceNative, Files: []string{"compiler/e2e_stdlib_test.go"},
	},
	"Qualified `bits`: counting, rotation, reversal, powers of two, and multiword arithmetic at explicit `u8`..`u64` widths": {
		Lane: sourceSurfaceNative, Files: []string{"compiler/e2e_stdlib_bits_package_test.go"},
	},
	"Qualified `bytes`: ranges, copying/movement, equality, ordering, and search": {
		Lane: sourceSurfaceNative, Files: []string{"compiler/e2e_stdlib_bytes_package_test.go"},
	},
	"Qualified `bitset`: `storage_bytes`, `contains`, `set`, `count_ones`, `Error`": {
		Lane: sourceSurfaceNative, Files: []string{"compiler/e2e_stdlib_bitset_package_test.go"},
	},
	"Qualified `utf8`: scalar values, widths, counting, first ill-formed byte, and the vector validator": {
		Lane: sourceSurfaceNative, Files: []string{"compiler/e2e_stdlib_utf8_package_test.go", "compiler/e2e_stdlib_utf8_test.go"},
	},
	"Qualified `endian`: concrete `u16`/`u32`/`u64` reads and writes in both byte orders": {
		Lane: sourceSurfaceNative, Files: []string{"compiler/e2e_stdlib_endian_package_test.go"},
	},
	"Qualified `strconv`: explicit-width integer formatting, parsing, and scanning in decimal, hexadecimal, and binary": {
		Lane: sourceSurfaceNative, Files: []string{"compiler/e2e_stdlib_strconv_package_test.go"},
	},
	"Qualified `buffer`: contiguous byte queue cursor and value-state builder": {
		Lane: sourceSurfaceNative, Files: []string{"compiler/e2e_stdlib_buffer_package_test.go"},
	},
	"Qualified `stream`: byte-stream transfers, in-memory reader and writer, `read_limited`, `read_full`/`write_all`, progress and copy machines, `copy`/`copy_run`": {
		Lane: sourceSurfaceNative, Files: []string{
			"compiler/e2e_stdlib_stream_package_test.go",
			"compiler/e2e_stdlib_stream_limited_test.go",
			"compiler/e2e_stdlib_stream_copy_test.go",
		},
	},
	"Qualified `array_list`: bounded generic vectors over caller storage": {
		Lane: sourceSurfaceNative, Files: []string{"compiler/e2e_stdlib_array_list_package_test.go"},
	},
	"Core `Ordering` and qualified `cmp`: three-way comparison, `min`/`max`/`clamp`, the `Ordering` algebra, total and partial float orders": {
		Lane: sourceSurfaceNative, Files: []string{"compiler/e2e_stdlib_cmp_package_test.go"},
	},
	"Qualified `atomic`: the builtin namespace, `fetch_sub`/`fetch_and`/`fetch_or`/`fetch_xor`, and fetch-max/fetch-min compositions": {
		Lane: sourceSurfaceNative, Files: []string{"compiler/e2e_stdlib_atomic_package_test.go"},
	},
	"Derived declarations (`derive.equal/hash/compare/format`)": {
		Lane: sourceSurfaceNative, Files: []string{"compiler/e2e_derived_json_test.go", "compiler/e2e_modules_test.go"},
	},
	"Typed test commands (`derive.test_generate/encode/decode`), `oak test` flags, artifact and campaign formats": {
		Lane: sourceSurfaceTooling, Files: []string{"compiler/e2e_testing_samplers_test.go"},
		Reason: "this is a test-runner/tooling surface; its observable contract is generated campaigns/artifacts and runner behavior rather than the exit status of an ordinary Oak program",
	},
	"Simulated storage, crashes, scheduling adapters (`SimDisk`, `SimProcess`, `SimSched`)": {
		Lane: sourceSurfaceTooling, Files: []string{"compiler/e2e_iosim_read_flip_test.go", "compiler/e2e_testing_samplers_test.go"},
		Reason: "the simulator and choice samplers are test infrastructure: they execute through the interpreter and oak test host rather than an ordinary hosted Oak binary",
	},
	"Effect clauses `effects { }` / `forbids { }`, effect rows on function types and record fields": {
		Lane: sourceSurfaceStatic, Files: []string{"compiler/e2e_effect_rows_test.go", "compiler/e2e_effects_test.go"},
		Reason: "effect clauses are compile-time authority contracts; acceptance/rejection and inferred rows are the semantic observation, while the admitted program executes with ordinary runtime operations",
	},
	"Protocol declarations `Name: protocol = { ... }`, record payloads, array and record data, quantifier forms, `fair`/`eventually`, invariant theorems": {
		Lane: sourceSurfaceStatic, Files: []string{"compiler/e2e_protocol_test.go", "compiler/e2e_protocol_quantifier_predicate_test.go"},
		Reason: "the declaration surface primarily elaborates verification and monitor obligations; protocol-specific runtime projections have separate end-to-end tests",
	},
	"Discipline profiles (`default`/`strict`), safe recursion, bounded loops, located assertions": {
		Lane: sourceSurfaceStatic, Files: []string{"compiler/e2e_bounded_loops_test.go", "compiler/e2e_assert_source_file_test.go"},
		Reason: "the distinguishing contract is whether the compiler accepts, warns, or rejects a program under a profile; accepted loops and assertions are executed in adjacent end-to-end tests",
	},
	"C FFI: `c.extern`, scalar and span boundaries, generated headers": {
		Lane: sourceSurfaceNative, Files: []string{"compiler/e2e_ffi_spans_test.go", "compiler/e2e_c_exports_test.go"},
	},
	"Portable SIMD (`simd.*` 128-bit unsigned, `F32x4`/`F64x2`), `arm64` library": {
		Lane: sourceSurfaceNative, Files: []string{"compiler/e2e_simd_bytes_test.go", "compiler/e2e_float_simd_test.go"},
	},
	"Assembler units and the AArch64 surfaces": {
		Lane: sourceSurfaceNative, Files: []string{"compiler/e2e_asm_test.go", "compiler/e2e_asm_verify_test.go"},
	},
	"Attributes other than the clauses above (layout `struct(packed)`, section names)": {
		Lane: sourceSurfaceStatic, Files: []string{"compiler/e2e_layout_test.go", "compiler/e2e_asm_package_test.go"},
		Reason: "layout and section attributes primarily select representation and placement; the strongest direct observation is emitted layout/object metadata, with ordinary users executed separately",
	},
	"Typestate-indexed handles, `via` parameter modes, `Buffer[T, S]` custody and Buffer fields in records": {
		Lane: sourceSurfaceNative, Files: []string{"compiler/e2e_typestate_test.go", "compiler/e2e_protocol_via_modes_test.go"},
	},
	"Parameterized effects": {
		Lane:   sourceSurfaceDirection,
		Reason: "STABILITY marks this surface direction-only; it is not yet a complete implementation contract that can honestly claim end-to-end execution",
	},
	"Kernels (`kernel` declarations, launch descriptors, `reduce.group_tree`), the `tensor` and `reduce` packages": {
		Lane: sourceSurfaceNative, Files: []string{"compiler/e2e_kernels_test.go"},
	},
	"`order tree | left | bounded { }` blocks and `reduce.reduce`": {
		Lane: sourceSurfaceNative, Files: []string{"compiler/e2e_reduce_order_test.go"},
	},
	"Measured constants (`(measured: lo, hi)`)": {
		Lane: sourceSurfaceNative, Files: []string{"compiler/e2e_measured_test.go", "compiler/e2e_measured_imports_test.go"},
	},
	"`view_as[U]` / `span_as[U]` scalar views of record views": {
		Lane: sourceSurfaceNative, Files: []string{"compiler/e2e_scalar_view_test.go"},
	},
	"Standard test properties (`testing/laws`, `testing/consistency`)": {
		Lane: sourceSurfaceTooling, Files: []string{"testrunner/laws_example_test.go", "testrunner/consistency_example_test.go", "compiler/e2e_stdlib_testing_laws_package_test.go"},
		Reason: "the property packages report through the oak test host: they execute through the interpreter and the runner rather than an ordinary hosted Oak binary",
	},
	"`Launch` test targets and `test_launch`": {
		Lane: sourceSurfaceTooling, Files: []string{"testrunner/launches_test.go"},
		Reason: "Launch is a test-runner target surface; the strongest observation is runner launch expansion/execution rather than an ordinary compiled program",
	},
	"IO port: caller-owned completion rings, `open`/`close`/`pread`/`pwrite`/`fsync`/`fdatasync`/`fsyncdir`, `replace io => iosim|ionative`": {
		Lane: sourceSurfaceNative, Files: []string{"compiler/e2e_io_port_test.go"},
	},
	"IO surface beyond the port (io_uring realization, registered buffers, sockets)": {
		Lane:   sourceSurfaceDirection,
		Reason: "STABILITY explicitly says this increment is designed but has no realization yet; claiming native evidence would be false",
	},
	"Floating point beyond `f32`/`f64` arithmetic and the two float vectors": {
		Lane: sourceSurfaceNative, Files: []string{"compiler/e2e_floats_test.go", "compiler/e2e_float_simd_test.go"},
	},
	// The four rows below entered STABILITY.md with the specification index
	// (5358599ff). None of them is a program a build runs, so none can name
	// a hosted execution witness; each names the tests that drive the tool.
	"CLI (`oak build`, `run`, `test`, `vet`, `prove`, `fmt`, `mod`, caches, exit codes)": {
		Lane: sourceSurfaceTooling, Files: []string{"docs_cli_test.go", "app_test.go", "build_cache_cli_test.go"},
		Reason: "the command line is a tool surface; the strongest observation is the commands run as processes, with their exit statuses, their output and their caches, and the manual held to the registered commands",
	},
	"`import(testing)` testing library, assertions, and generator/simulation hooks": {
		Lane: sourceSurfaceTooling, Files: []string{"testrunner/runner_test.go", "testrunner/engine_test.go", "compiler/e2e_testing_samplers_test.go", "compiler/e2e_testing_simulation_test.go"},
		Reason: "the testing prelude is observed through `oak test`; the strongest observation is the runner building and running a package's tests and reporting their outcomes, rather than an ordinary compiled program",
	},
	"`oak lsp` language server and editor support (`editors/vscode`)": {
		Lane: sourceSurfaceTooling, Files: []string{"lsp/server/server_test.go", "lsp/server/lifecycle_test.go", "lsp/server/multifile_diagnostics_test.go"},
		Reason: "a language server is observed through its protocol; the strongest observation is the requests it answers and the diagnostics it publishes over its pipes. The editor extension itself has no test in this tree",
	},
	"Data model and emitted C dialect (LP64/ILP32 targets, C99/C11)": {
		Lane: sourceSurfaceStatic, Files: []string{"c_dialect_cli_test.go", "compiler/e2e_cross_test.go", "compiler/e2e_layout_test.go"},
		Reason: "the contract is the widths a target gives the machine-sized integers and the dialect the generated C is compiled as; the ILP32 half cannot run on a host, so the strongest observation is the arguments a build passes and the layouts and objects each target produces",
	},
}

func splitStabilityRow(line string) []string {
	if !strings.HasPrefix(line, "|") {
		return nil
	}
	var cells []string
	var cell strings.Builder
	inCode := false
	for i := 1; i < len(line); i++ {
		if line[i] == '\\' && i+1 < len(line) && line[i+1] == '|' {
			cell.WriteByte('|')
			i++
			continue
		}
		if line[i] == '`' {
			inCode = !inCode
			cell.WriteByte(line[i])
			continue
		}
		if line[i] == '|' && !inCode {
			cells = append(cells, strings.TrimSpace(cell.String()))
			cell.Reset()
			continue
		}
		cell.WriteByte(line[i])
	}
	return cells
}

func TestSourceSurfaceInventoryHasStrongestEvidenceLane(t *testing.T) {
	data, err := os.ReadFile(filepath.Join("..", "docs", "spec", "STABILITY.md"))
	if err != nil {
		t.Fatal(err)
	}
	text := string(data)
	start := strings.Index(text, "## Marks by surface")
	if start < 0 {
		t.Fatal("STABILITY.md has no Marks by surface section")
	}
	seen := make(map[string]bool)
	rows := 0
	for _, line := range strings.Split(text[start:], "\n") {
		if !strings.HasPrefix(line, "| ") || strings.HasPrefix(line, "| ---") || strings.HasPrefix(line, "| Surface ") {
			continue
		}
		cells := splitStabilityRow(line)
		if len(cells) < 4 {
			t.Errorf("malformed STABILITY surface row: %s", line)
			continue
		}
		surface, spec, mark := cells[0], cells[1], cells[2]
		if mark != "frozen" && mark != "stabilizing" && mark != "direction" {
			continue
		}
		rows++
		seen[surface] = true
		if spec == "" {
			t.Errorf("surface %q has no specification anchor", surface)
		}
		ev, ok := sourceSurfaceEvidence[surface]
		if !ok {
			t.Errorf("source surface %q (%s) has no verification disposition", surface, mark)
			continue
		}
		switch ev.Lane {
		case sourceSurfaceNative, sourceSurfaceStatic, sourceSurfaceTooling, sourceSurfaceDirection:
		default:
			t.Errorf("surface %q has invalid evidence lane %q", surface, ev.Lane)
		}
		if ev.Lane != sourceSurfaceNative && ev.Reason == "" {
			t.Errorf("non-native surface %q must explain why native execution is not the strongest meaningful lane", surface)
		}
		if mark != "direction" && ev.Lane == sourceSurfaceDirection {
			t.Errorf("%s surface %q cannot be classified direction-only", mark, surface)
		}
		if ev.Lane != sourceSurfaceDirection && len(ev.Files) == 0 {
			t.Errorf("surface %q has no concrete evidence files", surface)
		}
		hasHostedExecution := false
		for _, file := range ev.Files {
			path := filepath.Join("..", filepath.FromSlash(file))
			content, err := os.ReadFile(path)
			if err != nil {
				t.Errorf("surface %q evidence %s is missing: %v", surface, file, err)
				continue
			}
			if ev.Lane == sourceSurfaceNative {
				base := filepath.Base(file)
				if !strings.HasPrefix(base, "e2e_") {
					t.Errorf("native surface %q points at non-e2e evidence %s", surface, file)
				}
				body := string(content)
				if strings.Contains(body, "buildAndRun(") ||
					strings.Contains(body, "buildAndRunFrom(") ||
					strings.Contains(body, "buildPackageAndRun(") {
					hasHostedExecution = true
				}
			}
		}
		if ev.Lane == sourceSurfaceNative && !hasHostedExecution {
			t.Errorf("native surface %q has no hosted source-to-binary execution witness", surface)
		}
	}
	if rows == 0 {
		t.Fatal("no source-surface rows found in STABILITY.md")
	}
	for surface := range sourceSurfaceEvidence {
		if !seen[surface] {
			t.Errorf("stale source-surface evidence for %q: no matching STABILITY.md row", surface)
		}
	}
}
