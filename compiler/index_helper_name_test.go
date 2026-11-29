package compiler

import (
	"strings"
	"testing"
)

func TestUserIndexFunctionAndCheckedIndexCoexist(t *testing.T) {
	const src = `pub index: (values: [3]i32, at: u32): i32 = values[at]
main: (): i32 = index([7, 42, 3], 1)`
	output, err := New().WithSource("index.oak", src).EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(output, "i32 oak_index(") || !strings.Contains(output, "return oak_0index(") {
		t.Fatal("missing source function or its checked array read")
	}
	if got := buildAndReturn(t, "index_function", src); got != 42 {
		t.Fatalf("C returned %d", got)
	}
}
