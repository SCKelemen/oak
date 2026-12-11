package discipline

import (
	"strings"
	"testing"
)

func TestBoundedLoopRejectsWiderBoundVariable(t *testing.T) {
	cases := []struct {
		name      string
		input     string
		wantError bool
		wantSub   string
	}{
		{
			name: "u8 counter with u32 variable bound wraps",
			input: `
fn count(n: u32) -> u8 {
  i: u8 = 0
  while i < n {
    i = i + 1
  }
  i
}`,
			wantError: true,
			wantSub:   "can exceed the maximum of counter type u8",
		},
		{
			name: "u8 counter with u32 quotient bound still exceeds u8 max",
			input: `
fn count(n: u32) -> u8 {
  i: u8 = 0
  while i < n / 2 {
    i = i + 1
  }
  i
}`,
			wantError: true,
			wantSub:   "can exceed the maximum of counter type u8",
		},
		{
			name: "u8 counter with u8 variable bound is safe",
			input: `
fn count(n: u8) -> u8 {
  i: u8 = 0
  while i < n {
    i = i + 1
  }
  i
}`,
			wantError: false,
		},
		{
			name: "u8 counter with u16 variable bound divided by 256 fits u8",
			input: `
fn count(n: u16) -> u8 {
  i: u8 = 0
  while i < n / 256 {
    i = i + 1
  }
  i
}`,
			wantError: false,
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			result := analyze(t, tc.input)
			diags := result.Diagnostics()
			if tc.wantError {
				if len(diags) == 0 {
					t.Fatalf("expected bounded-loop diagnostic for %q, got none", tc.name)
				}
				found := false
				for _, d := range diags {
					if strings.Contains(d.PlainText(), tc.wantSub) {
						found = true
						break
					}
				}
				if !found {
					t.Fatalf("expected diagnostic containing %q, got %v", tc.wantSub, diags)
				}
			} else if len(diags) != 0 {
				t.Fatalf("expected clean analysis for %q, got %v", tc.name, diags)
			}
		})
	}
}
