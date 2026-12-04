package compiler

import (
	"encoding/json"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/packageapi"
	"github.com/SCKelemen/oak/token"
)

func mustPackageSnapshot(t *testing.T, source string) packageapi.Snapshot {
	t.Helper()
	snap, err := New().WithPackageName("example.org/test/p").WithPlatformSizes(32, 64).WithSource("p.oak", source).APISnapshot("1.0.0").Get()
	if err != nil {
		t.Fatalf("APISnapshot failed: %v\nsource:\n%s", err, source)
	}
	return snap
}

// modules-packages F2: declared effects, declared forbids, function-type effect
// rows, and inferred transitive effects are captured in API snapshots and any
// breaking change classifies as Major.
func TestAPISnapshotEffectsAndForbids(t *testing.T) {
	baseSrc := `
pub pure_step: (n: u32): u32 = n + u32(1)
pub declared_empty: (n: u32): u32 effects { } = n + u32(1)
pub declared_io: (n: u32): u32 effects { Os.Syscall } = n
pub multi_effects: (n: u32): u32 effects { Os.Syscall, Memory.Allocate } = n
pub quiet: (n: u32): u32 forbids { Memory.Allocate } = n + u32(1)
pub quiet_both: (n: u32): u32 forbids { Os.Syscall, Memory.Allocate } = n + u32(1)
pub apply_pure: (f: (u32) -> u32 effects { }, x: u32): u32 = f(x)
pub ignore_cb: (f: (u32) -> u32 effects { }, x: u32): u32 = x
pub apply_unbounded: (f: (u32) -> u32, x: u32): u32 = f(x)
pub raw_pure: (x: c.Int): c.Int effects { } = c.extern("oak_test_raw_pure")
pub Uart: type = struct { port: u32 }
pub fn (u: Uart) read() -> u32 forbids { Memory.Allocate } = u.port
pub fn (u: Uart) map(f: (u32) -> u32 effects { }) -> u32 = f(u.port)
`
	base := mustPackageSnapshot(t, baseSrc)

	if got := base.Exports["pure_step"]; got.Type != "fn(u32)->u32" || got.Effects != "" || got.Forbids != "" {
		t.Fatalf("pure_step export = %+v", got)
	}
	if got := base.Exports["declared_empty"]; got.Effects != "effects{}" {
		t.Fatalf("declared_empty effects = %q, want effects{}", got.Effects)
	}
	if got := base.Exports["declared_io"]; got.Effects != "effects{Os.Syscall}" {
		t.Fatalf("declared_io effects = %q, want effects{Os.Syscall}", got.Effects)
	}
	if got := base.Exports["multi_effects"]; got.Effects != "effects{Memory.Allocate,Os.Syscall}" {
		t.Fatalf("multi_effects effects = %q, want sorted effects{Memory.Allocate,Os.Syscall}", got.Effects)
	}
	if got := base.Exports["quiet"]; got.Effects != "" || got.Forbids != "forbids{Memory.Allocate}" {
		t.Fatalf("quiet export = %+v", got)
	}
	if got := base.Exports["quiet_both"]; got.Forbids != "forbids{Memory.Allocate,Os.Syscall}" {
		t.Fatalf("quiet_both forbids = %q, want sorted forbids{Memory.Allocate,Os.Syscall}", got.Forbids)
	}
	if got := base.Exports["apply_pure"]; got.Type != "fn(fn(u32)->u32 effects{},u32)->u32" || got.Effects != "" {
		t.Fatalf("apply_pure export = %+v", got)
	}
	if got := base.Exports["apply_unbounded"]; got.Type != "fn(fn(u32)->u32,u32)->u32" || got.Effects != "effects{?}" {
		t.Fatalf("apply_unbounded export = %+v", got)
	}
	if got := base.Exports["raw_pure"]; got.Effects != "effects{}" {
		t.Fatalf("raw_pure export = %+v", got)
	}
	if got := base.Exports["Uart::read"]; got.Kind != "method" || got.Forbids != "forbids{Memory.Allocate}" || got.Effects != "" {
		t.Fatalf("Uart::read export = %+v", got)
	}
	if got := base.Exports["Uart::map"]; got.Kind != "method" || got.Type != "receiver[Uart].fn(fn(u32)->u32 effects{})->u32" || got.Effects != "" {
		t.Fatalf("Uart::map export = %+v", got)
	}

	// Reordering effects or forbids clauses is a patch (order-independent).
	reordered := mustPackageSnapshot(t, strings.Replace(
		strings.Replace(baseSrc, "effects { Os.Syscall, Memory.Allocate }", "effects { Memory.Allocate, Os.Syscall }", 1),
		"forbids { Os.Syscall, Memory.Allocate }", "forbids { Memory.Allocate, Os.Syscall }", 1,
	))
	if report := packageapi.Compare(base, reordered); report.Required != packageapi.Patch {
		t.Fatalf("reordering effects/forbids must be patch, got %+v", report)
	}

	majorCases := []struct {
		name   string
		mutate func(string) string
		export string
	}{
		{
			name: "V1 inferred transitive effect via private helper",
			mutate: func(s string) string {
				return strings.Replace(s, "pub pure_step: (n: u32): u32 = n + u32(1)", "pub pure_step: (n: u32): u32 = noisy(n) + u32(1)\nnoisy: (n: u32): u32 effects { Os.Syscall } = n", 1)
			},
			export: "pure_step",
		},
		{
			name: "probe 05 widen declared empty effects",
			mutate: func(s string) string {
				return strings.Replace(s, "pub declared_empty: (n: u32): u32 effects { } = n + u32(1)", "pub declared_empty: (n: u32): u32 effects { Os.Syscall } = n + u32(1)", 1)
			},
			export: "declared_empty",
		},
		{
			name: "probe 05 widen declared non-empty effects",
			mutate: func(s string) string {
				return strings.Replace(s, "pub declared_io: (n: u32): u32 effects { Os.Syscall } = n", "pub declared_io: (n: u32): u32 effects { Os.Syscall, Memory.Allocate } = n", 1)
			},
			export: "declared_io",
		},
		{
			name: "probe 06 drop forbids promise",
			mutate: func(s string) string {
				return strings.Replace(s, "pub quiet: (n: u32): u32 forbids { Memory.Allocate } = n + u32(1)", "pub quiet: (n: u32): u32 = n + u32(1)", 1)
			},
			export: "quiet",
		},
		{
			name: "probe 06 weaken forbids promise",
			mutate: func(s string) string {
				return strings.Replace(s, "pub quiet_both: (n: u32): u32 forbids { Os.Syscall, Memory.Allocate } = n + u32(1)", "pub quiet_both: (n: u32): u32 forbids { Memory.Allocate } = n + u32(1)", 1)
			},
			export: "quiet_both",
		},
		{
			name: "probe 07 widen called parameter effect row",
			mutate: func(s string) string {
				return strings.Replace(s, "pub apply_pure: (f: (u32) -> u32 effects { }, x: u32): u32 = f(x)", "pub apply_pure: (f: (u32) -> u32 effects { Os.Syscall }, x: u32): u32 = f(x)", 1)
			},
			export: "apply_pure",
		},
		{
			name: "probe 07 widen uncalled parameter effect row",
			mutate: func(s string) string {
				return strings.Replace(s, "pub ignore_cb: (f: (u32) -> u32 effects { }, x: u32): u32 = x", "pub ignore_cb: (f: (u32) -> u32 effects { Os.Syscall }, x: u32): u32 = x", 1)
			},
			export: "ignore_cb",
		},
		{
			name: "probe 07 remove parameter effect row (unbounded)",
			mutate: func(s string) string {
				return strings.Replace(s, "pub ignore_cb: (f: (u32) -> u32 effects { }, x: u32): u32 = x", "pub ignore_cb: (f: (u32) -> u32, x: u32): u32 = x", 1)
			},
			export: "ignore_cb",
		},
		{
			name: "drop effects{} on extern makes effects unknown",
			mutate: func(s string) string {
				return strings.Replace(s, `pub raw_pure: (x: c.Int): c.Int effects { } = c.extern("oak_test_raw_pure")`, `pub raw_pure: (x: c.Int): c.Int = c.extern("oak_test_raw_pure")`, 1)
			},
			export: "raw_pure",
		},
		{
			name: "method drops forbids",
			mutate: func(s string) string {
				return strings.Replace(s, "pub fn (u: Uart) read() -> u32 forbids { Memory.Allocate } = u.port", "pub fn (u: Uart) read() -> u32 = u.port", 1)
			},
			export: "Uart::read",
		},
		{
			name: "method gains transitive effect",
			mutate: func(s string) string {
				return strings.Replace(s, "pub fn (u: Uart) map(f: (u32) -> u32 effects { }) -> u32 = f(u.port)", "pub fn (u: Uart) map(f: (u32) -> u32 effects { }) -> u32 = poke(f(u.port))\npoke: (p: u32): u32 effects { Os.Syscall } = p", 1)
			},
			export: "Uart::map",
		},
		{
			name: "method widens callback effect row",
			mutate: func(s string) string {
				return strings.Replace(s, "pub fn (u: Uart) map(f: (u32) -> u32 effects { }) -> u32 = f(u.port)", "pub fn (u: Uart) map(f: (u32) -> u32 effects { Os.Syscall }) -> u32 = f(u.port)", 1)
			},
			export: "Uart::map",
		},
	}

	for _, tc := range majorCases {
		t.Run(tc.name, func(t *testing.T) {
			next := mustPackageSnapshot(t, tc.mutate(baseSrc))
			report := packageapi.Compare(base, next)
			if report.Required != packageapi.Major {
				t.Fatalf("required = %s, want major (changes=%+v, base=%+v, next=%+v)", report.Required, report.Changes, base.Exports[tc.export], next.Exports[tc.export])
			}
			found := false
			for _, ch := range report.Changes {
				if ch.Name == tc.export && ch.Level == packageapi.Major {
					found = true
				}
			}
			if !found {
				t.Fatalf("expected major change on %q, got %+v", tc.export, report.Changes)
			}
		})
	}
}

// Cross-package transitive effects (modules-packages F2 reproduction):
// adding an internal syscall in a dependency or private helper is detected by
// ModuleAPISnapshot and EnforceModule as Major.
func TestModuleAPISnapshotTransitiveEffectsAndSealedRowCompat(t *testing.T) {
	v1Dir := writeModule(t, map[string]string{
		"oak.mod": "module example.org/f2\noak 0.1.0\nversion 1.0.0\n",
		"sys/sys.oak": `package sys

pub touch: (n: u32): u32 effects { Os.Syscall } = n
`,
		"api/api.oak": `package api

pub step: (n: u32): u32 = n + u32(1)
pub apply: (f: (u32) -> u32 effects { }, x: u32): u32 = f(x)
`,
	})
	v1, err := ModuleAPISnapshot(v1Dir, "1.0.0")
	if err != nil {
		t.Fatal(err)
	}
	if got := v1.Packages["example.org/f2/api"].Exports["step"].Effects; got != "" {
		t.Fatalf("v1 api.step effects = %q, want empty", got)
	}

	v2Dir := writeModule(t, map[string]string{
		"oak.mod": "module example.org/f2\noak 0.1.0\nversion 2.0.0\n",
		"sys/sys.oak": `package sys

pub touch: (n: u32): u32 effects { Os.Syscall } = n
`,
		"api/api.oak": `package api

import("example.org/f2/sys")

pub step: (n: u32): u32 = sys.touch(n) + u32(1)
pub apply: (f: (u32) -> u32 effects { }, x: u32): u32 = f(x)
`,
	})
	v2, err := ModuleAPISnapshot(v2Dir, "2.0.0")
	if err != nil {
		t.Fatal(err)
	}
	if got := v2.Packages["example.org/f2/api"].Exports["step"].Effects; got != "effects{Os.Syscall}" {
		t.Fatalf("v2 api.step effects = %q, want effects{Os.Syscall}", got)
	}
	report, err := packageapi.EnforceModule(v1, v2)
	if err != nil || report.Required != packageapi.Major {
		t.Fatalf("transitive cross-package syscall must require major bump: err=%v report=%+v", err, report)
	}

	// Sealed import matching a function parameter's effect row.
	client := writeModule(t, map[string]string{
		"oak.mod": "module example.org/f2app\noak 0.1.0\nrequire example.org/f2 1.0.0\nreplace example.org/f2 => " + v1Dir + "\n",
		"main.oak": `package main

a: { apply: ((u32) -> u32 effects { }, u32) -> u32 } = import("example.org/f2/api")

inc: (n: u32): u32 = n + u32(1)
main: (): i32 = a.apply(inc, u32(1)) == u32(2) ? 0 | 1
`,
	})
	problems, err := CheckSealedCompatibility(client, v1)
	if err != nil || len(problems) != 0 {
		t.Fatalf("sealed import with matching effect row must succeed: err=%v problems=%+v", err, problems)
	}
}

// modules-packages F1: public structs with any concrete Oak field type resolve
// their exact C ABI layout across LP64 and ILP32, while genuinely non-ABI
// fields still fail closed.
func TestAPISnapshotPublicStructABIFieldTypes(t *testing.T) {
	tests := []struct {
		name      string
		source    string
		wantLP64  string
		wantILP32 string
	}{
		{
			name:      "f64",
			source:    "pub S: type = struct { f: f64, n: u32 }",
			wantLP64:  "size=16;align=8;packed=false;declared-align=0;f@0:8;n@8:4",
			wantILP32: "size=16;align=8;packed=false;declared-align=0;f@0:8;n@8:4",
		},
		{
			name:      "view []u8",
			source:    "pub S: type = struct { f: []u8, n: u32 }",
			wantLP64:  "size=24;align=8;packed=false;declared-align=0;f@0:16;n@16:4",
			wantILP32: "size=12;align=4;packed=false;declared-align=0;f@0:8;n@8:4",
		},
		{
			name:      "span [*]u8",
			source:    "pub S: type = struct { f: [*]u8, n: u32 }",
			wantLP64:  "size=24;align=8;packed=false;declared-align=0;f@0:16;n@16:4",
			wantILP32: "size=12;align=4;packed=false;declared-align=0;f@0:8;n@8:4",
		},
		{
			name:      "Buffer[u8]",
			source:    "pub S: type = struct { c: Buffer[u8], n: u32 }",
			wantLP64:  "size=24;align=8;packed=false;declared-align=0;c@0:16;n@16:4",
			wantILP32: "size=12;align=4;packed=false;declared-align=0;c@0:8;n@8:4",
		},
		{
			name:      "function pointer",
			source:    "pub S: type = struct { f: (u32) -> u32, n: u32 }",
			wantLP64:  "size=16;align=8;packed=false;declared-align=0;f@0:8;n@8:4",
			wantILP32: "size=8;align=4;packed=false;declared-align=0;f@0:4;n@4:4",
		},
		{
			name:      "function pointer with effect row",
			source:    "pub S: type = struct { f: (u32) -> u32 effects { }, n: u32 }",
			wantLP64:  "size=16;align=8;packed=false;declared-align=0;f@0:8;n@8:4",
			wantILP32: "size=8;align=4;packed=false;declared-align=0;f@0:4;n@4:4",
		},
		{
			name:      "unit-only sum type",
			source:    "pub Color: type = Red | Green | Blue\npub S: type = struct { f: Color, n: u32 }",
			wantLP64:  "size=8;align=4;packed=false;declared-align=0;f@0:4;n@4:4",
			wantILP32: "size=8;align=4;packed=false;declared-align=0;f@0:4;n@4:4",
		},
		{
			name:      "payload sum type",
			source:    "pub Shape: type = Dot | Line: i32 | Wide: u64\npub S: type = struct { f: Shape, n: u32 }",
			wantLP64:  "size=24;align=8;packed=false;declared-align=0;f@0:16;n@16:4",
			wantILP32: "size=24;align=8;packed=false;declared-align=0;f@0:16;n@16:4",
		},
		{
			name:      "Option[u32]",
			source:    "import(std)\npub S: type = struct { f: Option[u32], n: u32 }",
			wantLP64:  "size=12;align=4;packed=false;declared-align=0;f@0:8;n@8:4",
			wantILP32: "size=12;align=4;packed=false;declared-align=0;f@0:8;n@8:4",
		},
		{
			name:      "Result[u64, u8]",
			source:    "import(std)\npub S: type = struct { f: Result[u64, u8], n: u32 }",
			wantLP64:  "size=24;align=8;packed=false;declared-align=0;f@0:16;n@16:4",
			wantILP32: "size=24;align=8;packed=false;declared-align=0;f@0:16;n@16:4",
		},
		{
			name:      "refinement type",
			source:    "pub Slot: type = u16 where value < u16(8)\npub S: type = struct { f: Slot, n: u32 }",
			wantLP64:  "size=8;align=4;packed=false;declared-align=0;f@0:2;n@4:4",
			wantILP32: "size=8;align=4;packed=false;declared-align=0;f@0:2;n@4:4",
		},
		{
			name:      "semantic record",
			source:    "pub Rec: type = { a: u8, b: u32 }\npub S: type = struct { f: Rec, n: u32 }",
			wantLP64:  "size=12;align=4;packed=false;declared-align=0;f@0:8;n@8:4",
			wantILP32: "size=12;align=4;packed=false;declared-align=0;f@0:8;n@8:4",
		},
		{
			name:      "type alias",
			source:    "pub Word: type = u64\npub S: type = struct { f: Word, n: u32 }",
			wantLP64:  "size=16;align=8;packed=false;declared-align=0;f@0:8;n@8:4",
			wantILP32: "size=16;align=8;packed=false;declared-align=0;f@0:8;n@8:4",
		},
		{
			name:      "Atomic[u32]",
			source:    "pub S: type = struct { f: Atomic[u32], n: u32 }",
			wantLP64:  "size=8;align=4;packed=false;declared-align=0;f@0:4;n@4:4",
			wantILP32: "size=8;align=4;packed=false;declared-align=0;f@0:4;n@4:4",
		},
		{
			name:      "simd.F32x4",
			source:    "pub S: type = struct { f: simd.F32x4, n: u32 }",
			wantLP64:  "size=20;align=4;packed=false;declared-align=0;f@0:16;n@16:4",
			wantILP32: "size=20;align=4;packed=false;declared-align=0;f@0:16;n@16:4",
		},
		// An instance of an indexed sum type holds, for each variant, the
		// payload under the arguments in the order the variant's result
		// names the parameters (docs/spec/90-backend.md section 5c). In
		// Rel[i64, u8] both payloads are a u8; in the declaration's
		// order Swap held an i64 and the field was 16 bytes.
		{
			name:      "an instance whose result moves a parameter to the narrower argument",
			source:    "pub Rel[A, B]: type =\n  | Both: B => Rel[A, B]\n  | Swap: A => Rel[B, A]\npub S: type = struct { f: Rel[i64, u8], n: u32 }",
			wantLP64:  "size=12;align=4;packed=false;declared-align=0;f@0:8;n@8:4",
			wantILP32: "size=12;align=4;packed=false;declared-align=0;f@0:8;n@8:4",
		},
		{
			name:      "an instance whose result moves a parameter to the wider argument",
			source:    "pub Rel[A, B]: type =\n  | Both: B => Rel[A, B]\n  | Swap: A => Rel[B, A]\npub S: type = struct { f: Rel[u8, i64], n: u32 }",
			wantLP64:  "size=24;align=8;packed=false;declared-align=0;f@0:16;n@16:4",
			wantILP32: "size=24;align=8;packed=false;declared-align=0;f@0:16;n@16:4",
		},
		{
			name:      "an instance with one variant, whose payload is the second argument",
			source:    "pub One[A, B]: type =\n  | Swap: A => One[B, A]\npub S: type = struct { f: One[[1]u8, [64]u8], n: u32 }",
			wantLP64:  "size=72;align=4;packed=false;declared-align=0;f@0:68;n@68:4",
			wantILP32: "size=72;align=4;packed=false;declared-align=0;f@0:68;n@68:4",
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			lp64, err := New().WithPackageName("example.org/f1/p").WithPlatformSizes(32, 64).WithSource("p.oak", tc.source).APISnapshot("1.0.0").Get()
			if err != nil {
				t.Fatalf("LP64 APISnapshot failed: %v", err)
			}
			if got := lp64.Exports["S"].ABI; got != tc.wantLP64 {
				t.Fatalf("LP64 ABI = %q, want %q", got, tc.wantLP64)
			}
			if rec, hasRec := lp64.Exports["Rec"]; hasRec && rec.ABI != "" {
				t.Fatalf("semantic record Rec must not acquire its own public ABI: %+v", rec)
			}

			ilp32, err := New().WithPackageName("example.org/f1/p").WithPlatformSizes(32, 32).WithSource("p.oak", tc.source).APISnapshot("1.0.0").Get()
			if err != nil {
				t.Fatalf("ILP32 APISnapshot failed: %v", err)
			}
			if got := ilp32.Exports["S"].ABI; got != tc.wantILP32 {
				t.Fatalf("ILP32 ABI = %q, want %q", got, tc.wantILP32)
			}
		})
	}

	// Records rejected by `oak vet` with OAK-R0305 must also be rejected by
	// APISnapshot rather than fabricating an ABI the backends cannot build.
	for _, unplaceable := range []struct {
		name   string
		source string
	}{
		{"string", "pub S: type = struct { f: string, n: u32 }"},
		{"Option[string]", "import(std)\npub S: type = struct { f: Option[string], n: u32 }"},
		{"c.Ptr", "pub S: type = struct { f: c.Ptr, n: u32 }"},
		{"c.Int", "pub S: type = struct { f: c.Int, n: u32 }"},
	} {
		t.Run("rejects/"+unplaceable.name, func(t *testing.T) {
			_, err := New().WithPackageName("example.org/f1/p").WithSource("p.oak", unplaceable.source).APISnapshot("1.0.0").Get()
			if err == nil || !strings.Contains(err.Error(), CodeRecordLayout) {
				t.Fatalf("APISnapshot(%s) = %v, want %s", unplaceable.name, err, CodeRecordLayout)
			}
		})
	}

	// Cross-package struct, opaque struct, sum, and generic struct fields in ModuleAPISnapshot.
	modDir := writeModule(t, map[string]string{
		"oak.mod": "module example.org/f1mod\noak 0.1.0\nversion 1.0.0\n",
		"base/base.oak": `package base

pub(opaque) IP: type = struct { a: u32, b: u32, c: u32, d: u32 }
pub Kind: type = A | B: u64
pub Box[T]: type = struct { value: T }
`,
		"net/net.oak": `package net

import("example.org/f1mod/base")

pub Packet: type = struct { ip: base.IP, kind: base.Kind, boxed: base.Box[u16], label: []u8 }
`,
	})
	modSnap, err := ModuleAPISnapshot(modDir, "1.0.0")
	if err != nil {
		t.Fatalf("ModuleAPISnapshot with cross-package fields failed: %v", err)
	}
	pkt := modSnap.Packages["example.org/f1mod/net"].Exports["Packet"]
	if pkt.ABI == "" || !strings.Contains(pkt.ABI, "ip@0:16") || !strings.Contains(pkt.ABI, "kind@16:16") {
		t.Fatalf("unexpected cross-package Packet ABI: %+v", pkt)
	}

	// Fail closed: an unresolved field type in a required pub struct must still fail.
	badProgram := &ast.Program{
		Statements: []ast.Statement{
			&ast.ADTType{
				Name:     &ast.Identifier{Value: "Bad"},
				Exported: true,
				Variants: []*ast.ADTVariant{{
					Name: &ast.Identifier{Value: "Bad"},
					Literal: &ast.RecordLiteral{
						Token:  token.Token{TokenKind: token.STRUCT, Literal: "struct"},
						Fields: map[string]ast.Expression{"x": &ast.Identifier{Value: "UnknownForeignType"}},
						FieldOrder: []ast.RecordField{{
							Name:  "x",
							Value: &ast.Identifier{Value: "UnknownForeignType"},
						}},
					},
				}},
			},
		},
	}
	if _, err := resolvePublicStructLayouts(badProgram, Options{IntSize: 32, PtrSize: 64}); err == nil || !strings.Contains(err.Error(), "cannot resolve layouts for Bad") {
		t.Fatalf("unresolvable public struct must fail closed, got: %v", err)
	}
}

// modules-packages F3: refinement predicates, nominal refinement parameter
// spelling, pub tag schemas, pub protocols, and pub theorems are part of the
// API snapshot and changes to them classify as Major.
func TestAPISnapshotVerificationSurface(t *testing.T) {
	baseSrc := `
pub Slot: type = u16 where value < u16(8)
pub pick: (i: Slot): u16 = u16(i) + u16(1)
pub wire: tag = { name: string, id: u32 }
hidden_tag: tag = { secret: u32 }
pub Irq: protocol = {
  initial Off
  enable: Off -> On
  disable: On -> Off
}
hidden_proto: protocol = {
  initial A
  go: A -> B
}
pub small: theorem (x: u8) { x + u8(0) == x }
hidden_thm: theorem (x: u8) { x == x }
`
	base := mustPackageSnapshot(t, baseSrc)

	// 1. Refinement alias preserves `where` predicate, and `pick` keeps nominal `Slot`.
	if got := base.Exports["Slot"]; got.Kind != "alias" || got.Type != "alias(u16 where (value < u16(8)))" {
		t.Fatalf("Slot export = %+v", got)
	}
	if got := base.Exports["pick"]; got.Kind != "function" || got.Type != "fn(Slot)->u16" {
		t.Fatalf("pick export = %+v, want fn(Slot)->u16", got)
	}

	// 2. Tag schema exported; private tag excluded.
	if got := base.Exports["wire"]; got.Kind != "tag" || got.Type != "tag{id:u32,name:string}" {
		t.Fatalf("wire export = %+v", got)
	}
	if _, leaked := base.Exports["hidden_tag"]; leaked {
		t.Fatalf("private tag schema leaked into snapshot")
	}

	// 3. Protocol exported; private protocol excluded.
	if got := base.Exports["Irq"]; got.Kind != "protocol" || !strings.Contains(got.Type, "initial=Off") || !strings.Contains(got.Type, "enable:Off->On") {
		t.Fatalf("Irq export = %+v", got)
	}
	if _, leaked := base.Exports["hidden_proto"]; leaked {
		t.Fatalf("private protocol leaked into snapshot")
	}

	// 4. Theorem exported with Kind "theorem" and canonical statement; private theorem excluded.
	if got := base.Exports["small"]; got.Kind != "theorem" || got.Type != "theorem(x:u8){ ((x + u8(0)) == x) }" {
		t.Fatalf("small export = %+v", got)
	}
	if _, leaked := base.Exports["hidden_thm"]; leaked {
		t.Fatalf("private theorem leaked into snapshot")
	}

	// Patch edits: reordering tag schema fields and whitespace-only edits stay Patch.
	patchSrc := strings.Replace(baseSrc, "{ name: string, id: u32 }", "{ id: u32, name: string }", 1)
	patchSrc = strings.Replace(patchSrc, "x + u8(0) == x", "x+u8(0)==x", 1)
	if report := packageapi.Compare(base, mustPackageSnapshot(t, patchSrc)); report.Required != packageapi.Patch {
		t.Fatalf("tag field reorder + whitespace change must be patch, got %+v", report)
	}

	// Minor edits: adding a pub tag, protocol, or theorem is Minor.
	minorSrc := baseSrc + "\npub extra_thm: theorem (y: u8) { y == y }\n"
	if report := packageapi.Compare(base, mustPackageSnapshot(t, minorSrc)); report.Required != packageapi.Minor {
		t.Fatalf("adding pub theorem must be minor, got %+v", report)
	}

	// Major edits (V2, V3, V4, V5, V6 and variants).
	majorCases := []struct {
		name   string
		mutate func(string) string
		export string
	}{
		{
			name: "V2 tighten refinement predicate",
			mutate: func(s string) string {
				return strings.Replace(s, "value < u16(8)", "value < u16(4)", 1)
			},
			export: "Slot",
		},
		{
			name: "erase refinement parameter to base u16",
			mutate: func(s string) string {
				return strings.Replace(s, "pub pick: (i: Slot): u16 = u16(i) + u16(1)", "pub pick: (i: u16): u16 = i + u16(1)", 1)
			},
			export: "pick",
		},
		{
			name: "V3 remove pub tag schema",
			mutate: func(s string) string {
				return strings.Replace(s, "pub wire: tag = { name: string, id: u32 }\n", "", 1)
			},
			export: "wire",
		},
		{
			name: "V4 make pub tag schema private",
			mutate: func(s string) string {
				return strings.Replace(s, "pub wire: tag = { name: string, id: u32 }", "wire: tag = { name: string, id: u32 }", 1)
			},
			export: "wire",
		},
		{
			name: "change pub tag schema field type",
			mutate: func(s string) string {
				return strings.Replace(s, "pub wire: tag = { name: string, id: u32 }", "pub wire: tag = { name: string, id: u64 }", 1)
			},
			export: "wire",
		},
		{
			name: "V5 replace pub theorem statement",
			mutate: func(s string) string {
				return strings.Replace(s, "pub small: theorem (x: u8) { x + u8(0) == x }", "pub small: theorem (x: u8) { x == u8(0) }", 1)
			},
			export: "small",
		},
		{
			name: "downgrade pub theorem to function",
			mutate: func(s string) string {
				return strings.Replace(s, "pub small: theorem (x: u8) { x + u8(0) == x }", "pub small: (x: u8): Bool = x + u8(0) == x", 1)
			},
			export: "small",
		},
		{
			name: "remove pub theorem",
			mutate: func(s string) string {
				return strings.Replace(s, "pub small: theorem (x: u8) { x + u8(0) == x }\n", "", 1)
			},
			export: "small",
		},
		{
			name: "V6 remove pub protocol",
			mutate: func(s string) string {
				return strings.Replace(s, "pub Irq: protocol = {\n  initial Off\n  enable: Off -> On\n  disable: On -> Off\n}\n", "", 1)
			},
			export: "Irq",
		},
		{
			name: "change pub protocol transition",
			mutate: func(s string) string {
				return strings.Replace(s, "disable: On -> Off", "disable: On -> On", 1)
			},
			export: "Irq",
		},
		{
			name: "change pub protocol initial state",
			mutate: func(s string) string {
				return strings.Replace(s, "initial Off", "initial On", 1)
			},
			export: "Irq",
		},
	}

	for _, tc := range majorCases {
		t.Run(tc.name, func(t *testing.T) {
			next := mustPackageSnapshot(t, tc.mutate(baseSrc))
			report := packageapi.Compare(base, next)
			if report.Required != packageapi.Major {
				t.Fatalf("required = %s, want major (changes=%+v)", report.Required, report.Changes)
			}
			found := false
			for _, ch := range report.Changes {
				if ch.Name == tc.export && ch.Level == packageapi.Major {
					found = true
				}
			}
			if !found {
				t.Fatalf("expected major change on %q, got %+v", tc.export, report.Changes)
			}
		})
	}
}

// End-to-end determinism, VerifyArchiveAPI round-trip, and sealed compatibility
// over a module combining F1 (rich structs), F2 (effects/forbids), and F3
// (refinements, tags, protocols, theorems).
func TestModuleAPISnapshotCombinedDeterminismAndSealedRefinement(t *testing.T) {
	libDir := writeModule(t, map[string]string{
		"oak.mod": "module example.org/full\noak 0.1.0\nversion 1.0.0\n",
		"v/v.oak": `package v

pub Slot: type = u16 where value < u16(8)
pub pick: (i: Slot): u16 = u16(i) + u16(1)
pub wire: tag = { name: string }
pub Info: type = struct { label: []u8, slot: Slot, cb: (u32) -> u32 effects { } }
pub Irq: protocol = {
  initial Idle
  data { count: u8 }
  init { count: u8(0) }
  fire: Idle -> Active when data.count < u8(4) then { data.count = data.count + u8(1) }
  ack: Active -> Idle
}
pub small: theorem (x: u8) { x + u8(0) == x }
pub safe_add: (a: u32, b: u32): u32 forbids { Os.Syscall } = a + b
`,
	})

	first, err := ModuleAPISnapshot(libDir, "1.0.0")
	if err != nil {
		t.Fatalf("ModuleAPISnapshot failed: %v", err)
	}
	for i := 0; i < 3; i++ {
		next, err := ModuleAPISnapshot(libDir, "1.0.0")
		if err != nil {
			t.Fatal(err)
		}
		if !reflect.DeepEqual(first, next) {
			t.Fatalf("snapshot not deterministic on run %d", i)
		}
	}

	// Round-trip through VerifyArchiveAPI.
	raw, err := json.Marshal(first)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(libDir, "api.json"), raw, 0o644); err != nil {
		t.Fatal(err)
	}
	if err := VerifyArchiveAPI(libDir, packageapi.Version{Major: 1}); err != nil {
		t.Fatalf("VerifyArchiveAPI failed on combined module: %v", err)
	}

	// Sealed import over refinement type and function returning a rowed function type.
	appDir := writeModule(t, map[string]string{
		"oak.mod": "module example.org/fullapp\noak 0.1.0\nrequire example.org/full 1.0.0\nreplace example.org/full => " + libDir + "\n",
		"main.oak": `package main

v: { Slot: type, pick: (Slot) -> u16 } = import("example.org/full/v")

main: (): i32 = {
  s: v.Slot = v.Slot(u16(3))
  v.pick(s) == u16(4) ? 0 | 1
}
`,
	})
	problems, err := CheckSealedCompatibility(appDir, first)
	if err != nil || len(problems) != 0 {
		t.Fatalf("sealed import over refinement type must be compatible: err=%v problems=%+v", err, problems)
	}
}

// Verify that our API snapshot struct ABI numbers agree with the compiler's
// own static_assert layout model (`size_of`, `align_of`, `offset_of`) for
// views, spans, function pointers, tagged unions, Option[u32], refinements,
// semantic records, atomics, and SIMD vectors.
func TestAPISnapshotStructABIAgreesWithCompilerLayoutModel(t *testing.T) {
	source := `
import(std)

pub Slot: type = u16 where value < u16(8)
pub Rec: type = { a: u8, b: u32 }
pub Tag: type = Empty | Num: u64
pub Combined: type = struct {
  slot: Slot,
  rec: Rec,
  tag: Tag,
  opt: Option[u32],
  view_bytes: []u8,
  span_bytes: [*]u8,
  cb: (u32) -> u32,
  atom: Atomic[u32],
  vec: simd.F32x4,
}

static_assert(size_of[Combined]() == u32(104))
static_assert(align_of[Combined]() == u32(8))
static_assert(offset_of[Combined](slot) == u32(0))
static_assert(offset_of[Combined](rec) == u32(4))
static_assert(offset_of[Combined](tag) == u32(16))
static_assert(offset_of[Combined](opt) == u32(32))
static_assert(offset_of[Combined](view_bytes) == u32(40))
static_assert(offset_of[Combined](span_bytes) == u32(56))
static_assert(offset_of[Combined](cb) == u32(72))
static_assert(offset_of[Combined](atom) == u32(80))
static_assert(offset_of[Combined](vec) == u32(84))
`
	snap, err := New().WithPackageName("example.org/agree/p").WithPlatformSizes(32, 64).WithSource("agree.oak", source).APISnapshot("1.0.0").Get()
	if err != nil {
		t.Fatalf("APISnapshot failed: %v", err)
	}
	wantABI := "size=104;align=8;packed=false;declared-align=0;slot@0:2;rec@4:8;tag@16:16;opt@32:8;view_bytes@40:16;span_bytes@56:16;cb@72:8;atom@80:4;vec@84:16"
	if got := snap.Exports["Combined"].ABI; got != wantABI {
		t.Fatalf("Combined ABI = %q, want %q", got, wantABI)
	}
}

// Nested modules also project F1 structs, F2 effects/forbids, and F3
// verification surface cleanly with package-relative spelling.
func TestModuleAPISnapshotNestedModuleEffectsAndVerificationSurface(t *testing.T) {
	root := writeModule(t, map[string]string{
		"oak.mod": "module example.org/nested\noak 0.1.0\nversion 1.0.0\n",
		"pkg/pkg.oak": `package pkg

module inner {
  pub Slot: type = u16 where value < u16(8)
  pub pick: (i: Slot): u16 = u16(i) + u16(1)
  pub wire: tag = { name: string }
  pub Info: type = struct { label: []u8, slot: Slot }
  pub small: theorem (x: u8) { x + u8(0) == x }
  pub step: (n: u32): u32 = noisy(n) + u32(1)
  noisy: (n: u32): u32 effects { Os.Syscall } = n
}

pub pass: (i: inner.Slot): u16 = inner.pick(i)
`,
	})
	snap, err := ModuleAPISnapshot(root, "1.0.0")
	if err != nil {
		t.Fatalf("ModuleAPISnapshot failed: %v", err)
	}
	inner := snap.Packages["example.org/nested/pkg/inner"]
	if got := inner.Exports["Slot"]; got.Kind != "alias" || got.Type != "alias(u16 where (value < u16(8)))" {
		t.Fatalf("nested Slot = %+v", got)
	}
	if got := inner.Exports["pick"]; got.Type != "fn(Slot)->u16" {
		t.Fatalf("nested pick = %+v", got)
	}
	if got := inner.Exports["wire"]; got.Kind != "tag" || got.Type != "tag{name:string}" {
		t.Fatalf("nested wire = %+v", got)
	}
	if got := inner.Exports["Info"]; got.ABI == "" || !strings.Contains(got.ABI, "label@0:") {
		t.Fatalf("nested Info ABI = %+v", got)
	}
	if got := inner.Exports["small"]; got.Kind != "theorem" || got.Type != "theorem(x:u8){ ((x + u8(0)) == x) }" {
		t.Fatalf("nested small = %+v", got)
	}
	if got := inner.Exports["step"]; got.Effects != "effects{Os.Syscall}" {
		t.Fatalf("nested step = %+v", got)
	}
	outer := snap.Packages["example.org/nested/pkg"]
	if got := outer.Exports["pass"]; got.Type != "fn(example.org/nested/pkg/inner.Slot)->u16" {
		t.Fatalf("outer pass = %+v", got)
	}
}
