package typechecker

import (
	"testing"

	"github.com/SCKelemen/oak/ast"
)

// TestMatchExpression_Exhaustiveness tests that match expressions are exhaustive
func TestMatchExpression_Exhaustiveness(t *testing.T) {
	tests := []struct {
		name     string
		input    string
		hasError bool
	}{
		{
			"exhaustive match on bool",
			`x: Bool = true; x ? | true => 1 | false => 0`,
			false,
		},
		{
			"non-exhaustive match on bool",
			`x: Bool = true; x ? | true => 1`,
			true, // Missing false case
		},
		{
			"exhaustive match with default",
			`x: Bool = true; x ? | true => 1 | _ => 0`,
			false,
		},
		{
			"exhaustive match on ADT with all variants",
			`Maybe: type = | Some: i32 | None; x: Maybe = .Some(5); x ? | .Some(v) => v | .None => 0`,
			false,
		},
		{
			"non-exhaustive match on ADT",
			`Maybe: type = | Some: i32 | None; x: Maybe = .Some(5); x ? | .Some(v) => v`,
			true, // Missing .None case
		},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			tc := setupTypeChecker(tt.input)
			program := parseSyntaxSpec(t, tt.input)
			tc.CheckProgram(program)

			hasError := len(tc.Errors()) > 0
			if hasError != tt.hasError {
				t.Errorf("input %q: expected error=%v, got errors=%v", tt.input, tt.hasError, tc.Errors())
			}
		})
	}
}

// TestMatchExpression_JoinTypes tests that match expressions return the join of branch types
func TestMatchExpression_JoinTypes(t *testing.T) {
	tests := []struct {
		name         string
		input        string
		expectedType string
	}{
		{
			"match with same return types",
			`x: Bool = true; x ? | true => 1 | false => 2`,
			"int", // Both branches return int
		},
		{
			"match with different return types creates union",
			`x: Bool = true; x ? | true => 1 | false => "hello"`,
			"int | string", // Union of int and string
		},
		{
			"match with never branch",
			`x: Bool = true; x ? | true => 1 | false => arm64.eret()`,
			"int", // never is absorbed in join
		},
		{
			"match with any branch",
			`top: any; x: Bool = true; x ? | true => 1 | false => top`,
			"any", // any is top, so join is any
		},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			tc := setupTypeChecker(tt.input)
			program := parseSyntaxSpec(t, tt.input)
			tc.CheckProgram(program)

			// Find the match expression and check its type
			var matchExpr *ast.MatchExpression
			for _, stmt := range program.Statements {
				if es, ok := stmt.(*ast.ExpressionStatement); ok {
					if me, ok := es.Expression.(*ast.MatchExpression); ok {
						matchExpr = me
						break
					}
				}
			}

			if matchExpr == nil {
				t.Fatalf("No match expression found in program")
			}

			matchType := tc.CheckExpression(matchExpr)
			if matchType == nil {
				t.Fatalf("Match expression type is nil, errors: %v", tc.Errors())
			}

			if matchType.String() != tt.expectedType {
				t.Errorf("Match expression type = %s, expected %s", matchType, tt.expectedType)
			}
		})
	}
}

// TestMatchExpression_NeverBranches tests that never branches are handled correctly
func TestMatchExpression_NeverBranches(t *testing.T) {
	tests := []struct {
		name     string
		input    string
		hasError bool
	}{
		{
			"match with never branch",
			`x: Bool = true; x ? | true => 1 | false => arm64.eret()`,
			false, // never is valid in match
		},
		{
			"match with all never branches",
			`x: Bool = true; x ? | true => arm64.eret() | false => arm64.eret()`,
			false, // All never branches => never return type
		},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			tc := setupTypeChecker(tt.input)
			program := parseSyntaxSpec(t, tt.input)
			tc.CheckProgram(program)

			hasError := len(tc.Errors()) > 0
			if hasError != tt.hasError {
				t.Errorf("input %q: expected error=%v, got errors=%v", tt.input, tt.hasError, tc.Errors())
			}
		})
	}
}

// TestMatchExpression_TypeNarrowing tests that pattern matching narrows types
func TestMatchExpression_TypeNarrowing(t *testing.T) {
	tests := []struct {
		name     string
		input    string
		hasError bool
	}{
		{
			"narrowing in match arm",
			`Maybe: type = | Some: i32 | None; x: Maybe = .Some(5); x ? | .Some(v) => v + 1 | .None => 0`,
			false, // v should be narrowed to i32 in .Some arm
		},
		{
			"narrowing with field access",
			`Outcome: type = | Ok: i32 | Err: string; x: Outcome = .Ok(42); x ? | .Ok(v) => v | .Err(e) => 0`,
			false, // v should be i32, e should be string
		},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			tc := setupTypeChecker(tt.input)
			program := parseSyntaxSpec(t, tt.input)
			tc.CheckProgram(program)

			hasError := len(tc.Errors()) > 0
			if hasError != tt.hasError {
				t.Errorf("input %q: expected error=%v, got errors=%v", tt.input, tt.hasError, tc.Errors())
			}
		})
	}
}

// TestMatchExpression_EmptyMatch tests edge cases
func TestMatchExpression_EmptyMatch(t *testing.T) {
	tc := setupTypeChecker("")
	tc.CheckExpression(&ast.MatchExpression{Scrutinee: &ast.Boolean{Value: true}})
	if len(tc.Errors()) == 0 {
		t.Fatal("empty match accepted")
	}
	checkSyntaxSpec(t, "x: never = arm64.eret(); x ? | _ => 1")
}

func TestMatchExpression_WildcardPattern(t *testing.T) {
	tests := []struct {
		name     string
		input    string
		hasError bool
	}{
		{
			"wildcard as last arm",
			`x: Bool = true; x ? | true => 1 | _ => 0`,
			false,
		},
		{
			"wildcard as first arm",
			`x: Bool = true; x ? | _ => 0 | true => 1`,
			false, // Wildcard should match first
		},
		{
			"multiple wildcards",
			`x: Bool = true; x ? | _ => 0 | _ => 1`,
			false, // Multiple wildcards are allowed (second is unreachable)
		},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			tc := setupTypeChecker(tt.input)
			program := parseSyntaxSpec(t, tt.input)
			tc.CheckProgram(program)

			hasError := len(tc.Errors()) > 0
			if hasError != tt.hasError {
				t.Errorf("input %q: expected error=%v, got errors=%v", tt.input, tt.hasError, tc.Errors())
			}
		})
	}
}
