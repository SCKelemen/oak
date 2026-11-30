package compiler

import (
	"errors"
	"path/filepath"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/typechecker"
)

// One meaning for each diagnostic code (docs/spec/15-diagnostics.md
// sections 2.1 and 2.2, and its "Changes"). The registry itself, the table
// held against every package's constants, is diagnostic/registry_test.go;
// these tests run the programs and read the code each one is refused with.

// refusal compiles a program that must be refused and returns its
// diagnostics.
func refusal(t *testing.T, name string, comp Compilation) []*diagnostic.Diagnostic {
	t.Helper()
	_, err := comp.EmitC().Get()
	if err == nil {
		t.Fatalf("%s: the program was accepted", name)
	}
	var refused *DiagnosticError
	if !errors.As(err, &refused) {
		t.Fatalf("%s: want diagnostics, got %T: %v", name, err, err)
	}
	return refused.Diagnostics
}

// Three codes were each the value of two constants, so each named two
// conditions (v1 review 2026-11, diagnostics finding 6): OAK-F0110 the
// c.cstr argument rule and the custody shape of an extern binding,
// OAK-M0301 protocol declaration shape and generic package arity,
// OAK-T0601 an undefined equality and the operands of assert_eq. The
// second of each pair took the next free number of its block. Each
// condition is refused with its own code and never with its former twin's.
func TestEachConditionHasItsOwnCode(t *testing.T) {
	cases := []struct {
		name       string
		source     string            // a program of one file, or
		module     map[string]string // the files of a module
		want, twin string
	}{
		{
			name:   "c.cstr literal without a NUL",
			source: "c_strlen: (s: c.String): c.UInt64 = c.extern(\"strlen\")\nmain: (): i32 {\n  n: c.UInt64 = c_strlen(c.cstr(\"abc\"))\n  0\n}\n",
			want:   typechecker.CodeCStringArgument, twin: typechecker.CodeExternCustody,
		},
		{
			name:   "extern over a Buffer that is not a custody transition",
			source: "sync: (b: Buffer[f32, Device]): c.Int = c.extern(\"mlrt_sync\")\nmain: (): i32 = 0\n",
			want:   typechecker.CodeExternCustody, twin: typechecker.CodeCStringArgument,
		},
		{
			name:   "protocol without an initial state",
			source: "P: protocol = { a: X -> Y }\nmain: (): i32 = 0\n",
			want:   CodeProtocolShape, twin: CodeGenericPackageArity,
		},
		{
			name: "generic package imported without arguments",
			module: map[string]string{
				"oak.mod":       helloManifest,
				"pair/pair.oak": "package pair[T, N: u32]\n\npub capacity: (): u32 = N\n",
				"main.oak":      "package main\n\nimport(\"example.com/hello/pair\")\n\nmain: (): i32 = pair.capacity()\n",
			},
			want: CodeGenericPackageArity, twin: CodeProtocolShape,
		},
		{
			name:   "== on a generic sum instance",
			source: "Opt[T]: type =\n  | Some: T\n  | None\n\nmain: (): i32 {\n  a: Opt[i32] = .Some(1)\n  b: Opt[i32] = .Some(1)\n  (a == b) ? 42 | 1\n}\n",
			want:   typechecker.CodeEqualityUndefined, twin: typechecker.CodeAssertOperands,
		},
		{
			name:   "assert_eq over two widths",
			source: "main: (): i32 {\n  assert_eq(u32(1), u64(1))\n  0\n}\n",
			want:   typechecker.CodeAssertOperands, twin: typechecker.CodeEqualityUndefined,
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if tc.want == tc.twin {
				t.Fatalf("%s is the code of two conditions", tc.want)
			}
			comp := New().WithSource("condition.oak", tc.source)
			if tc.module != nil {
				comp = New().WithPackageDir(filepath.Join(writeModule(t, tc.module), "."))
			}
			found := false
			for _, d := range refusal(t, tc.name, comp) {
				switch d.Code {
				case tc.want:
					found = true
				case tc.twin:
					t.Errorf("refused with %s, the code of another condition: %s", tc.twin, d.PlainText())
				}
			}
			if !found {
				t.Errorf("not refused with %s", tc.want)
			}
		})
	}
}
