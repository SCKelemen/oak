package compiler

import (
	"regexp"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/codegen/metal"
)

// Tests of emitted Metal state a line of it, and a line holds names of the
// program. The emitter writes every such name under a prefix of its own
// (codegen/metal/names.go), so a test says which name it means and the
// emitter's own functions say how it is written: no test copies a
// spelling. metalText reads a line written with the program's names
// marked:
//
//	$x           the value x: a local, a parameter, a field
//	$#x          the length of the buffer x
//	$@x          the scalar x as it crosses to the device in another type
//	$[p.f]       the parameter that carries field f of the record parameter p
//	$#[p.f]      the length beside it
//	$T[Name]     the struct of the record Name
//	$K[name]     the function of the kernel name
//	$H[name]     the helper name
//
// Everything else is Metal as the emitter writes it.
var metalMark = regexp.MustCompile(`\$([#@]?)(?:([TKH]?)\[([^\]]*)\]|([A-Za-z_\x{80}-\x{10FFFF}][A-Za-z0-9_\x{80}-\x{10FFFF}]*))`)

func metalText(line string) string {
	return metalMark.ReplaceAllStringFunc(line, func(mark string) string {
		m := metalMark.FindStringSubmatch(mark)
		length, kind, bracketed, plain := m[1] == "#", m[2], m[3], m[4]
		switch {
		case plain != "" && m[1] == "@":
			return metal.Crossed(plain)
		case plain != "" && length:
			return metal.Length(plain)
		case plain != "":
			return metal.Value(plain)
		case kind == "T":
			return metal.Record(bracketed)
		case kind == "K":
			return metal.Function(bracketed)
		case kind == "H":
			return metal.Helper(bracketed)
		}
		parameter, field, isField := strings.Cut(bracketed, ".")
		if !isField {
			panic("metalText: $[" + bracketed + "] names no field of a record parameter")
		}
		if length {
			return metal.FieldLength(parameter, field)
		}
		return metal.Field(parameter, field)
	})
}

// kernelLine is the first line of a kernel's function up to its
// parameters: the host asks for the kernel by its own name (its C
// spelling where it is outside ASCII), and the function is the emitter's.
func kernelLine(kernel string) string {
	return `[[host_name("` + metal.HostName(kernel) + `")]] kernel void ` + metal.Function(kernel) + "("
}

// TestMetalTextReadsItsMarks holds the notation to the emitter's
// functions.
func TestMetalTextReadsItsMarks(t *testing.T) {
	for line, want := range map[string]string{
		"$y[$gid] = $x[oak_check($gid, $#x, oak_fault)];":     metal.Value("y") + "[" + metal.Value("gid") + "] = " + metal.Value("x") + "[oak_check(" + metal.Value("gid") + ", " + metal.Length("x") + ", oak_fault)];",
		"$T[tensor__Tensor2] $x = { $[x.data], $#[x.data] };": metal.Record("tensor__Tensor2") + " " + metal.Value("x") + " = { " + metal.Field("x", "data") + ", " + metal.FieldLength("x", "data") + " };",
		"$K[relu]($H[clamp_relu]($t.$#data))":                 metal.Function("relu") + "(" + metal.Helper("clamp_relu") + "(" + metal.Value("t") + "." + metal.Length("data") + "))",
		"(uint)0u + 2.0f":                                     "(uint)0u + 2.0f",
	} {
		if got := metalText(line); got != want {
			t.Errorf("metalText(%q) = %q, want %q", line, got, want)
		}
	}
}
