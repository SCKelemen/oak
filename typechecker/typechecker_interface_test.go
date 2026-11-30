package typechecker

import (
	"testing"
)

func TestTypeChecker_InterfaceType(t *testing.T) {
	tests := []struct {
		input    string
		hasError bool
	}{
		{
			"Byte: type = u8\nError: type = Failed | TimedOut\nResult[T, E]: type = Ok: T | Err: E\nReader: interface = fn (self) read(buf: [*]Byte) -> Result[u32, Error]",
			false,
		},
		{
			"Byte: type = u8\nError: type = Failed | TimedOut\nResult[T, E]: type = Ok: T | Err: E\nWriter: interface = fn (self) write(data: []Byte) -> Result[u32, Error]",
			false,
		},
		// A signature naming a type nothing declares is an error at the
		// name (OAK-T1002), not a silent sum type of that name.
		{
			"Reader: interface = fn (self) read(buf: [*]Byte) -> Result[u32, Error]",
			true,
		},
		// The name an application applies is such a name too: these two
		// signatures used to pass with no Result declared.
		{
			"Byte: type = u8\nError: type = Failed | TimedOut\nReader: interface = fn (self) read(buf: [*]Byte) -> Result[u32, Error]",
			true,
		},
	}

	for _, tt := range tests {
		tc := setupTypeChecker(tt.input)
		program := parseSyntaxSpec(t, tt.input)
		tc.CheckProgram(program)

		hasError := len(tc.Errors()) > 0
		if hasError != tt.hasError {
			t.Errorf("input %q: expected error=%v, got errors=%v", tt.input, tt.hasError, tc.Errors())
		}
	}
}

func TestTypeChecker_InterfaceSatisfaction(t *testing.T) {
	tests := []struct {
		name     string
		input    string
		hasError bool
	}{
		{
			name: "type implements interface with matching method",
			input: `
Reader: interface = fn (self) read() -> i32
Uart: type = | Port: u32 | Closed
fn (u: Uart) read() -> i32 { 0 }
`,
			hasError: false,
		},
		{
			name: "type missing required method",
			input: `
Reader: interface = fn (self) read() -> i32
Uart: type = | Port: u32 | Closed
`,
			hasError: true, // Uart doesn't implement read method
		},
		{
			name: "method with wrong return type",
			input: `
Reader: interface = fn (self) read() -> i32
Uart: type = | Port: u32 | Closed
fn (u: Uart) read() -> u32 { 0 }
`,
			hasError: true, // Return type mismatch
		},
		{
			name: "method with wrong parameter count",
			input: `
Reader: interface = fn (self) read() -> i32
Uart: type = | Port: u32 | Closed
fn (u: Uart) read(extra: i32) -> i32 { 0 }
`,
			hasError: true, // Parameter count mismatch
		},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			tc := setupTypeChecker(tt.input)
			program := parseSyntaxSpec(t, tt.input+`
requires_reader[T: Reader]: (device: T): T = device
port: Uart
checked: Uart = requires_reader(port)
`)
			tc.CheckProgram(program)

			hasError := len(tc.Errors()) > 0
			if hasError != tt.hasError {
				t.Errorf("expected error=%v, got errors=%v", tt.hasError, tc.Errors())
			}
		})
	}
}

func TestTypeChecker_InterfaceMethodParameters(t *testing.T) {
	input := `
Reader: interface = fn (self) read(buf: i32, len: u32) -> i32
Uart: type = | Port: u32 | Closed
fn (u: Uart) read(buf: i32, len: u32) -> i32 { 0 }
`

	tc := setupTypeChecker(input)
	program := parseSyntaxSpec(t, input)
	tc.CheckProgram(program)

	if len(tc.Errors()) > 0 {
		t.Errorf("unexpected errors: %v", tc.Errors())
	}
}

func TestTypeChecker_InterfaceType_Simple(t *testing.T) {
	// Simple test that should definitely work
	tc := setupTypeChecker("x: i32 = 5")
	program := parseProgram("x: i32 = 5")
	tc.CheckProgram(program)
	if len(tc.Errors()) > 0 {
		t.Errorf("unexpected errors: %v", tc.Errors())
	}
}
