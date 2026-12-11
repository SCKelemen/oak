package borrowchecker

import (
	"strings"
	"testing"
)

func hasBorrowCode(bc *BorrowChecker, code string) bool {
	for _, d := range bc.Diagnostics() {
		if d.Code == code {
			return true
		}
	}
	return false
}

func TestInlineSpanWriteBlockedUnderLiveView(t *testing.T) {
	input := `
f: (): u8 {
  arr: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  v: []u8 = view(&arr)
  span(&arr)[0] = 99
  v[0]
}`
	bc, program, tc := setupBorrowCheckerForTest(input)
	if program == nil {
		t.Fatal("failed to parse test input")
	}
	if len(tc.Errors()) > 0 {
		t.Fatalf("unexpected typechecker errors: %v", tc.Errors())
	}
	bc.CheckProgram(program, tc.Env())
	if len(bc.Errors()) == 0 {
		t.Fatal("expected borrow error for inline span(&arr)[0] = 99 while view v is live")
	}
}

func TestInlineSpanWriteAllowedWithoutLiveBorrow(t *testing.T) {
	input := `
f: (): u8 {
  arr: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  span(&arr)[0] = 99
  arr[0]
}`
	bc, program, tc := setupBorrowCheckerForTest(input)
	if program == nil {
		t.Fatal("failed to parse test input")
	}
	if len(tc.Errors()) > 0 {
		t.Fatalf("unexpected typechecker errors: %v", tc.Errors())
	}
	bc.CheckProgram(program, tc.Env())
	if len(bc.Errors()) != 0 {
		t.Fatalf("expected inline span(&arr)[0] = 99 without live borrows to pass, got: %v", bc.Errors())
	}
}

func TestInlineElementFieldSpanBlockedUnderLiveView(t *testing.T) {
	input := `
Bucket: type = struct { data: [4]u8 }
f: (): u8 {
  buckets: [2]Bucket = [Bucket { data: [1, 2, 3, 4] }, Bucket { data: [5, 6, 7, 8] }]
  v: []u8 = view(&buckets[0].data)
  span(&buckets[0].data)[0] = 99
  v[0]
}`
	bc, program, tc := setupBorrowCheckerForTest(input)
	if program == nil {
		t.Fatal("failed to parse test input")
	}
	if len(tc.Errors()) > 0 {
		t.Fatalf("unexpected typechecker errors: %v", tc.Errors())
	}
	bc.CheckProgram(program, tc.Env())
	if len(bc.Errors()) == 0 {
		t.Fatal("expected borrow error for inline element-field span while view is live")
	}
}

func TestFFISpanMutAliasingRejected(t *testing.T) {
	cases := []struct {
		name      string
		call      string
		wantError bool
		wantSub   string
	}{
		{
			name:      "two mutable spans of same buffer",
			call:      "_ = copy2(c.span_mut_of(a), c.span_mut_of(a))",
			wantError: true,
			wantSub:   "writable operand",
		},
		{
			name:      "two out-parameters of same local",
			call:      "_ = out2(c.out(x), c.out(x))",
			wantError: true,
			wantSub:   "writable operand",
		},
		{
			name:      "distinct mutable spans accepted",
			call:      "_ = copy2(c.span_mut_of(a), c.span_mut_of(b))",
			wantError: false,
		},
		{
			name:      "two readable views of same buffer accepted",
			call:      "_ = copy2(c.span_of(v), c.span_of(v))",
			wantError: false,
		},
	}

	for _, tcCase := range cases {
		t.Run(tcCase.name, func(t *testing.T) {
			input := `
copy2: (p1: c.Ptr, n1: c.Size, p2: c.Ptr, n2: c.Size): c.Int = c.extern("copy2")
out2: (p1: c.Ptr, p2: c.Ptr): c.Int = c.extern("out2")
run: (a: [*]u8, b: [*]u8, v: []u8): () {
  x: c.Int = c.Int(0)
  unsafe {
    ` + tcCase.call + `
  }
}`
			bc, program, tc := setupBorrowCheckerForTest(input)
			if program == nil {
				t.Fatal("failed to parse test input")
			}
			if len(tc.Errors()) > 0 {
				t.Fatalf("unexpected typechecker errors: %v", tc.Errors())
			}
			bc.CheckProgram(program, tc.Env())
			if tcCase.wantError {
				if !hasBorrowCode(bc, string(CodeReborrowOverlap)) {
					t.Fatalf("expected %s for %q, got diagnostics: %v", CodeReborrowOverlap, tcCase.call, bc.Diagnostics())
				}
				foundSub := false
				for _, err := range bc.Errors() {
					if strings.Contains(err, tcCase.wantSub) {
						foundSub = true
						break
					}
				}
				if !foundSub {
					t.Fatalf("expected error containing %q, got: %v", tcCase.wantSub, bc.Errors())
				}
			} else if len(bc.Errors()) != 0 {
				t.Fatalf("expected no borrow errors for %q, got: %v", tcCase.call, bc.Errors())
			}
		})
	}
}
