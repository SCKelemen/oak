package main

import (
	"os"
	"path/filepath"
	"testing"

	"github.com/SCKelemen/oak/wasm/check"
)

func TestBuildWasm(t *testing.T) {
	t.Setenv("OAKOPT", os.Getenv("OAKOPT"))
	root := writeTree(t, map[string]string{"main.oak": "quot: (x: i32, y: i32): i32 = x / y\nmain: (): i32 = 42", "other/main.oak": "main: (): i32 = 7"})
	output := filepath.Join(root, "main.wasm")
	if code := oakCLI(os.Stdout, os.Stderr, "build", "--target", "core/wasm32", "-o", output, filepath.Join(root, "main.oak")); code != 0 {
		t.Fatalf("exit=%d", code)
	}
	bytes, err := os.ReadFile(output)
	if err != nil || len(bytes) < 8 || string(bytes[:4]) != "\x00asm" {
		t.Fatal("no Wasm binary", err)
	}
	if report, err := check.Validate(bytes); err != nil || report.Profile != "oak.wasm.scalar.v2" {
		t.Fatal("CLI wrote invalid Wasm bytes", err)
	}
	if code := oakCLI(os.Stdout, os.Stderr, "build", "--target", "core/wasm32", "--wasm-exports", "quot", "-o", output, filepath.Join(root, "main.oak")); code != 0 {
		t.Fatalf("selected export: exit=%d", code)
	}
	selected, err := os.ReadFile(output)
	if err != nil {
		t.Fatal(err)
	}
	report, err := check.Validate(selected)
	if err != nil || len(report.Exports) != 1 || report.Exports[0].Name != "quot" || report.Functions != 1 {
		t.Fatal("unexpected CLI export selection", report, err)
	}
	if code := oakCLI(os.Stdout, os.Stderr, "build", "--target", "linux/arm64", "--wasm-exports", "quot", filepath.Join(root, "main.oak")); code != 2 {
		t.Fatalf("non-Wasm target with --wasm-exports: exit=%d", code)
	}
	for _, args := range [][]string{{"--verified"}, {"--native"}, {"--emit-c"}, {"--cpu", "m4"}, {"--asm", "native"}, {"--opt", "3"}, {"--link", "oak"}} {
		badOutput := filepath.Join(root, "refused.wasm")
		all := append([]string{"--target", "core/wasm32", "-o", badOutput}, args...)
		all = append(all, filepath.Join(root, "main.oak"))
		if code := oakCLI(os.Stdout, os.Stderr, append([]string{"build"}, all...)...); code != 2 {
			t.Errorf("%v exit=%d", args, code)
		}
		if _, err := os.Stat(badOutput); !os.IsNotExist(err) {
			t.Fatal("refused build wrote an artifact")
		}
	}
	if code := oakCLI(os.Stdout, os.Stderr, "build", "--target", "core/wasm32", filepath.Join(root, "main.oak"), filepath.Join(root, "other/main.oak")); code != 2 {
		t.Fatalf("multiple Wasm inputs: exit=%d", code)
	}
}
