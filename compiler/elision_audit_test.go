package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
)

// provenLoop reads v[i] under `i < len(v)`: the checker proves the access
// in range, so a plain build elides its check.
const provenLoop = `sum: (v: []u32): u32 {
  total: u32 = 0
  i: u32 = 0
  while i < len(v) {
    total = total + v[i]
    i = i + u32(1)
  }
  total
}

main: (): i32 {
  data: [4]u32 = [4]u32{ 1, 2, 3, 4 }
  sum(view(&data)) == u32(10) ? 42 | 1
}
`

// The elision audit (`--sanitize=elision`, docs/spec/115-tooling.md section
// 1a) keeps every check the checker proved unnecessary: the C reads the
// element through the checked helper instead of the direct access, and the
// program means the same.
func TestElisionAuditKeepsProvenChecksInC(t *testing.T) {
	plain, err := New().WithSource("proven.oak", provenLoop).EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	audited, err := New().WithSource("proven.oak", provenLoop).WithElisionAudit().EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(plain, "( v ).base[ i ]") || strings.Contains(plain, "oak_view_index_u32( v, (u64)( i ) )") {
		t.Fatalf("the plain build no longer elides the proven read; the test needs a new proven access:\n%s", plain)
	}
	if strings.Contains(audited, "( v ).base[ i ]") || !strings.Contains(audited, "oak_view_index_u32( v, (u64)( i ) )") {
		t.Fatalf("the audited build elided the proven read:\n%s", audited)
	}
	_, code, abnormal := buildAndRunFrom(t, "elision_audit", New().WithSource("proven.oak", provenLoop).WithElisionAudit())
	if abnormal || code != 42 {
		t.Fatalf("audited program: exit=(%d,%v)", code, abnormal)
	}
}

// The audit reaches natively lowered bodies too: the native backend keeps
// the guards it would elide under the checker's facts, and the body still
// verifies against its Oak body.
func TestElisionAuditKeepsNativeGuards(t *testing.T) {
	native := func(audit bool) string {
		var infos []string
		comp := nativeShapeCompilation("proven.oak", provenLoop).WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
			if d.Source == "native" {
				infos = append(infos, d.Message)
			}
		})
		if audit {
			comp = comp.WithElisionAudit()
		}
		if _, err := comp.Check().Get(); err != nil {
			t.Fatalf("check: %v\n%s", err, strings.Join(infos, "\n"))
		}
		return strings.Join(infos, "\n")
	}
	plain, audited := native(false), native(true)
	if !strings.Contains(plain, "element guard(s) elided under the checker's own facts") {
		t.Fatalf("the plain native build elides no guard; the test needs a new proven access:\n%s", plain)
	}
	if strings.Contains(audited, "element guard(s) elided under the checker's own facts") {
		t.Fatalf("the audited native build elided guards:\n%s", audited)
	}
	if !strings.Contains(audited, "asm unit sum: proven equal") {
		t.Fatalf("the audited native body did not verify:\n%s", audited)
	}
}
