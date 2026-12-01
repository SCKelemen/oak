package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/diagnostic"
)

func latticeProductSource(t *testing.T) (string, string) {
	t.Helper()
	path := filepath.Join("spec", "oak", "lattice.oak")
	data, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	return path, string(data)
}

func TestBoundedProductExtraction(t *testing.T) {
	path, source := latticeProductSource(t)
	worker, err := compiler.New().WithSource(path, source).
		EmitLeanRoots("Oak.BoundedProduct", []string{"dnf_product"}).Get()
	if err != nil {
		t.Fatal(err)
	}
	snapshot := filepath.Join("spec", "lean", "Oak", "BoundedProductExtracted.lean")
	if os.Getenv("OAK_LEAN_EXTRACT_UPDATE") == "1" {
		if err := os.WriteFile(snapshot, []byte(worker), 0644); err != nil {
			t.Fatal(err)
		}
	}
	got, err := os.ReadFile(snapshot)
	if err != nil || string(got) != worker {
		t.Fatalf("bounded product extraction drift (%v); regenerate with OAK_LEAN_EXTRACT_UPDATE=1", err)
	}
}

func TestBoundedProductAllWords(t *testing.T) {
	path, source := latticeProductSource(t)
	comp := compiler.New().WithSource(path, source)
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("C compiler unavailable")
	}
	cases := []string{"hosted"}
	if runtime.GOOS == "darwin" && runtime.GOARCH == "arm64" {
		cases = append(cases, "native")
	}
	for _, mode := range cases {
		t.Run(mode, func(t *testing.T) {
			dir := t.TempDir()
			objPath := filepath.Join(dir, "product.o")
			cPath := filepath.Join(dir, "product.c")
			exe := filepath.Join(dir, "all-products")
			args := []string{"-std=c99", "-O2", cPath}
			var code string
			if mode == "native" {
				t.Setenv("OAK_NATIVE_ONLY", "dnf_product")
				proven := false
				withSink := comp.WithNativeBodies().WithNativeAsm().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
					if d.Source == "native" && strings.HasPrefix(d.Message, "native backend: asm unit dnf_product: proven equal") {
						proven = true
					}
				})
				out, err := withSink.EmitNative(compiler.HostObjectFormat()).Get()
				if err != nil || !proven || len(out.Object) == 0 {
					t.Fatalf("native product: proven=%t, object bytes=%d, error=%v", proven, len(out.Object), err)
				}
				if err := os.WriteFile(objPath, out.Object, 0600); err != nil {
					t.Fatal(err)
				}
				args = append(args, objPath)
				code = out.C
			} else {
				out, err := comp.EmitC().Get()
				if err != nil {
					t.Fatal(err)
				}
				code = out
			}
			oracle, err := os.ReadFile(filepath.Join("benchmarks", "solver", "dnf_product.c"))
			if err != nil {
				t.Fatal(err)
			}
			translation := "#define main oak_product_unused_main\n" + code + "\n#undef main\n" + string(oracle)
			if err := os.WriteFile(cPath, []byte(translation), 0600); err != nil {
				t.Fatal(err)
			}
			if output, err := exec.CommandContext(t.Context(), cc, append(args, "-o", exe)...).CombinedOutput(); err != nil {
				t.Fatalf("compile %s: %v\n%s", mode, err, output)
			}
			if output, err := exec.CommandContext(t.Context(), exe).CombinedOutput(); err != nil {
				t.Fatalf("all 65,536 %s products: %v\n%s", mode, err, output)
			}
		})
	}
}
