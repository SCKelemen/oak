package compiler

import (
	"context"
	"strings"
	"testing"
	"time"

	"github.com/SCKelemen/oak/codegen/metal/gpu"
)

// A kernel, its parameters, a local, a helper and the fields of a record
// parameter named outside ASCII: a zero width joiner in the kernel's name
// and in a parameter's, U+00E4, U+00F6 and U+00DF elsewhere. The Metal
// compiler refuses the joiner as the C compiler does ("character <U+200D>
// not allowed in an identifier"), so the Metal lane spells a name as the C
// backend does (docs/spec/90-backend.md, "C identifier mangling"), under
// its own prefix (codegen/metal/names.go). The host asks the compiled
// library for the kernel by that spelling without the prefix, which is
// the function's host name: the device takes no host name with a joiner
// in it either ("invalid string literal value for 'host_name'
// attribute").
const kernelNamesOutsideASCIIProgram = `
Maße: type = struct {
  höhe: f32
  breite: f32
}

plüs: (a: f32, b: f32): f32 = a + b

k` + "\u200d" + `ern: (gid: u32, größe: []f32, m: Maße, a` + "\u200d" + `us: [*]f32): () (kernel) = {
  gid < len(größe) && gid < len(a` + "\u200d" + `us) ? {
    wärt: f32 = plüs(größe[gid], m.höhe)
    a` + "\u200d" + `us[gid] = wärt + m.breite
  }
}

main: (): i32 = {
  x: [2]f32 = [4.0, 7.0]
  out: [2]f32
  m: Maße = Maße { höhe: 2.0, breite: 1.0 }
  k` + "\u200d" + `ern(0, view(&x), m, span(&out))
  k` + "\u200d" + `ern(1, view(&x), m, span(&out))
  out[0] == 7.0 && out[1] == 10.0 ? 42 | 1
}
`

func TestE2EKernelNamesOutsideASCII(t *testing.T) {
	if code, abnormal := buildAndRun(t, "kernel_names", kernelNamesOutsideASCIIProgram); abnormal || code != 42 {
		t.Fatalf("exit=(%d,%v)", code, abnormal)
	}
	result, err := New().WithSource("kernel_names.oak", kernelNamesOutsideASCIIProgram).EmitMetal().Get()
	if err != nil {
		t.Fatal(err)
	}
	// The source's own commentary is not held to ASCII; its code is.
	for _, line := range strings.Split(result.Source, "\n") {
		code, _, _ := strings.Cut(line, "//")
		for i := 0; i < len(code); i++ {
			if code[i] >= 0x80 {
				t.Fatalf("the Metal source holds a character outside ASCII in its code:\n%s", line)
			}
		}
	}
	kernel := kernelNamed(t, result, "k\u200dern")
	if got, want := kernel.Entry(), "k_U00200dern"; got != want {
		t.Errorf("the kernel's function is %q, want %q", got, want)
	}
	for _, want := range []string{
		"// oak-kernel k\u200dern: gid grid; größe view f32 buffer 0,1; ",
		"; entry k_U00200dern\n",
		`[[host_name("k_U00200dern")]] kernel void `,
		kernelLine("k\u200dern"),
		"device const float* $größe [[buffer(0)]]",
		"constant float& $[m.höhe] [[buffer(",
		"float $höhe;",
		"float $wärt = ",
		"$a\u200dus[$gid] = ",
	} {
		if want = metalText(want); !strings.Contains(result.Source, want) {
			t.Errorf("the Metal source does not hold %q:\n%s", want, result.Source)
		}
	}
	// The descriptor names the kernel and its parameters as the program
	// does: a launch is recorded and replayed under those names.
	var params []string
	for _, p := range kernel.Params {
		params = append(params, p.Name)
	}
	if got, want := strings.Join(params, " "), "gid größe m.höhe m.breite a\u200dus"; got != want {
		t.Errorf("the kernel's parameters are %q, want %q", got, want)
	}
}

func TestKernelNamesOutsideASCIIOnDevice(t *testing.T) {
	if reason := gpu.Available(); reason != "" {
		t.Skip(reason)
	}
	ctx, cancel := context.WithTimeout(context.Background(), time.Minute)
	defer cancel()
	result := emitKernels(t, "package main\n"+kernelNamesOutsideASCIIProgram)
	out, err := gpu.Run(ctx, result.Source, kernelNamed(t, result, "k\u200dern"), 2, map[string]gpu.Arg{
		"größe": f32s(4, 7), "m.höhe": f32s(2), "m.breite": f32s(1), "a\u200dus": f32s(0, 0),
	})
	if err != nil {
		t.Fatal(err)
	}
	if out.Fault != 0 {
		t.Fatalf("fault %d", out.Fault)
	}
	expectF32s(t, "names outside ASCII", readF32s(t, out.Spans["a\u200dus"]), 7, 10)
}
