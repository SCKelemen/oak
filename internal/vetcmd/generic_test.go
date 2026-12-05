package vetcmd

import (
	"bytes"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// `oak vet` over a pattern in a module that holds a generic package
// (docs/spec/115-tooling.md section 1, "Generic packages"). A generic
// package is a template and no root of a build (OAK-M0305), so `oak vet
// ./...` failed for every module that holds one. A pattern leaves it out
// now and a line says so; an argument that names it is checked as it was.
// The command is run in this process.

// run runs `oak vet` and returns its status and its two streams, the
// module's directory written <mod>.
func run(module string, args ...string) (int, string, string) {
	var stdout, stderr bytes.Buffer
	code := vet(&stdout, &stderr, "", args)
	return code, stdout.String(), strings.ReplaceAll(stderr.String(), module, "<mod>")
}

func TestPatternLeavesAGenericPackageOut(t *testing.T) {
	module := t.TempDir()
	for name, text := range map[string]string{
		"oak.mod":              "module example.com/generic\noak 0.1.0\n",
		"main.oak":             "package main\n\nbytes := import(\"example.com/generic/pair\")[u8]\n\nmain: (): i32 = 41 + i32_bits_u32(bytes.one())\n",
		"geo/geo.oak":          "package geo\n\npub sum: (x: i32, y: i32): i32 = x + y\n",
		"pair/pair.oak":        "package pair[T]\n\npub Pair: type = struct { first: T, second: T }\npub one: (): u32 = u32(1)\n",
		"pair/table/table.oak": "package table[K, V]\n\npub two: (): u32 = u32(2)\n",
		"bad/bad.oak":          "package bad\n\npub wrong: (n: u32): u32 = missing(n)\n",
	} {
		path := filepath.Join(module, filepath.FromSlash(name))
		if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	t.Chdir(module)
	const (
		rest      = " is a generic package and is left out: it is built where a package imports it with arguments (docs/spec/83-modules.md section 6.7)\n"
		pair      = "oak vet: example.com/generic/pair (pair)" + rest
		refused   = "modules failed:\nerror[OAK-M0305]: <mod>/pair/pair.oak:1:1: generic package example.com/generic/pair cannot be the root of a build\n"
		unchecked = "typecheck failed:\nerror[OAK-T1001]: <mod>/bad/bad.oak:3:28: [type error] undefined variable: missing\n"
		clean     = ": no recorded assumptions\n"
	)
	table := "oak vet: example.com/generic/pair/table (" + filepath.Join("pair", "table") + ")" + rest
	for _, c := range []struct {
		args   []string
		status int
		stdout string
		stderr string
		why    string
	}{
		{[]string{"./geo/..."}, 0, "geo" + clean, "", "a pattern that reaches no generic package"},
		{[]string{"./pair/..."}, 0, "", pair + table, "a pattern that reaches generic packages alone: nothing fails"},
		{[]string{"./geo/...", "./pair/..."}, 0, "geo" + clean, pair + table, "two patterns"},
		{[]string{"./..."}, 1, "." + clean + "geo" + clean, pair + table + unchecked, "the status is the rest's: a package that does not check fails it"},
		{[]string{"pair"}, 1, "", refused, "the generic package named itself is checked as a root"},
		{[]string{"./pair", "./pair/..."}, 1, "", table + refused, "named itself beside a pattern that reaches it"},
		{[]string{".", "geo"}, 0, "." + clean + "geo" + clean, "", "no pattern"},
	} {
		code, stdout, stderr := run(module, c.args...)
		if code != c.status || stdout != c.stdout || stderr != c.stderr {
			t.Errorf("oak vet %s (%s):\n got: exit %d\n%s%s\nwant: exit %d\n%s%s", strings.Join(c.args, " "), c.why, code, stdout, stderr, c.status, c.stdout, c.stderr)
		}
	}
}
