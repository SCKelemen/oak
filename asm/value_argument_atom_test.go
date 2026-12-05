package asm

import (
	"testing"

	"github.com/SCKelemen/oak/ast"
)

// The name of an instance is the checker's: a value argument from 2^63
// to 2^64-1 is a literal whose signed field holds the bit pattern
// (ast.IntegerLiteral.Wide), and the lane, printing that field, asked
// for `Tag_-1` where the declaration is `Tag_18446744073709551615`
// (docs/spec/94-assembler.md §9, "The name of an instance at a wide
// value").
func TestTypeApplicationNameAtAWideValue(t *testing.T) {
	apply := func(value int64, wide bool) ast.Expression {
		return &ast.IndexExpression{Left: &ast.Identifier{Value: "Tag"}, Index: &ast.IntegerLiteral{Value: value, Wide: wide}}
	}
	for _, c := range []struct {
		value int64
		wide  bool
		want  string
	}{
		{41, false, "Tag_41"},
		{0, false, "Tag_0"},
		{-1, true, "Tag_18446744073709551615"},
		{-9223372036854775808, true, "Tag_9223372036854775808"},
		{9223372036854775807, false, "Tag_9223372036854775807"},
	} {
		got, ok := TypeApplicationName(apply(c.value, c.wide))
		if !ok || got != c.want {
			t.Errorf("Tag[%d] (wide %v): got %q %v, want %q", c.value, c.wide, got, ok, c.want)
		}
	}
}
