package compiler

import (
	"fmt"
	"math"
	"math/rand/v2"
	"strings"
	"testing"
)

// The kernels package (stdlib/kernels.oak): the canonical matvec, the wide
// row sum and the layer norm lifted from the ml tensor compiler. These
// tests need no GPU: a kernel called from Oak runs its host realization
// (docs/spec/56-kernels.md), once per lane per position, and that is what
// is held to the oracle here. The oracle is the canonical order written
// out in Go's float32 (canonSum, e2e_stdlib_canon_test.go) and the layer
// norm's formula in Go's float32; the Metal text is checked for the
// threadgroup shapes only. Device agreement is the Launch targets' job
// (examples/kernels).

const kernelsDriver = `package main

k := import("kernels")

main: (): i32 {
  wbits: [%d]u32 = %s
  xbits: [%d]u32 = %s
  want: [%d]u32 = %s
  w: [%d]f32
  x: [%d]f32
  sq: [%d]f32
  i: u32 = u32(0)
  while i < u32(%d) {
    w[i] = f32_bits_u32(wbits[i])
    sq[i] = w[i] * w[i]
    i = i + u32(1)
  }
  j: u32 = u32(0)
  while j < u32(%d) {
    x[j] = f32_bits_u32(xbits[j])
    j = j + u32(1)
  }
  failed: i32 = 0

  // matvec32: three rows of 384 = 128 * 3.
  mv: [3]f32 = [0.0, 0.0, 0.0]
  g: u32 = u32(0)
  while g < u32(3) {
    k.matvec32(g, view(&w)[u32(0):u32(1152)], view(&x)[u32(0):u32(384)], span(&mv), u32(384), u32(3))
    g = g + u32(1)
  }
  g = u32(0)
  while g < u32(3) {
    failed == 0 && u32_bits_f32(mv[g]) != want[g] ? { failed = 1 }
    g = g + u32(1)
  }

  // rowsum256: two rows of 768.
  rs: [2]f32 = [0.0, 0.0]
  g = u32(0)
  while g < u32(2) {
    k.rowsum256(g, view(&w), span(&rs), u32(768))
    g = g + u32(1)
  }
  g = u32(0)
  while g < u32(2) {
    failed == 0 && u32_bits_f32(rs[g]) != want[u32(3) + g] ? { failed = 2 }
    g = g + u32(1)
  }

  // layer_norm256: three rows of 512, gamma and beta from x.
  ln: [1536]f32
  eps: f32 = 0.00001
  g = u32(0)
  while g < u32(3) {
    k.layer_norm256(g, view(&w), view(&sq), view(&x)[u32(0):u32(512)], view(&x)[u32(512):u32(1024)], span(&ln), u32(512), eps)
    g = g + u32(1)
  }
  e: u32 = u32(0)
  while e < u32(1536) {
    failed == 0 && u32_bits_f32(ln[e]) != want[u32(5) + e] ? { failed = 3 }
    e = e + u32(1)
  }
  failed
}
`

func kernelsCorpus() (w, x []float32) {
	rng := rand.New(rand.NewPCG(114, 2026))
	draw := func(n int) []float32 {
		out := make([]float32, n)
		for i := range out {
			sign := float32(1)
			if rng.IntN(2) == 0 {
				sign = -1
			}
			out[i] = sign * (1 + float32(rng.IntN(1<<24))/(1<<24)) * float32(math.Ldexp(1, rng.IntN(12)-6))
		}
		return out
	}
	return draw(1536), draw(1024)
}

func f32Bits(values []float32) []uint32 {
	out := make([]uint32, len(values))
	for i, v := range values {
		out[i] = math.Float32bits(v)
	}
	return out
}

func TestE2EStdlibKernelsMatchCanonicalOrder(t *testing.T) {
	w, x := kernelsCorpus()
	var want []float32
	// matvec32: the canonical sum of the products at 32 lanes, runs of 4.
	for row := 0; row < 3; row++ {
		products := make([]float32, 384)
		for i := range products {
			products[i] = w[row*384+i] * x[i]
		}
		want = append(want, canonSum(products, 32, 4))
	}
	// rowsum256: the canonical sum of the row at 256 lanes, runs of 4.
	for row := 0; row < 2; row++ {
		want = append(want, canonSum(w[row*768:row*768+768], 256, 4))
	}
	// layer_norm256: the formula over the canonical sums.
	for row := 0; row < 3; row++ {
		xs := w[row*512 : row*512+512]
		sq := make([]float32, 512)
		for i, v := range xs {
			sq[i] = v * v
		}
		total, totalSq := canonSum(xs, 256, 4), canonSum(sq, 256, 4)
		n := float32(512)
		mean := total / n
		// The explicit conversions round each product before it is added:
		// Go may otherwise fuse x*y + z into one rounding, and Oak never does.
		variance := totalSq/n - float32(mean*mean)
		if !(variance > 0) {
			variance = 0
		}
		rstd := 1 / float32(math.Sqrt(float64(variance+float32(0.00001))))
		for i, v := range xs {
			want = append(want, float32((v-mean)*rstd*x[i])+x[512+i])
		}
	}
	src := fmt.Sprintf(kernelsDriver, len(w), oakU32Literal(f32Bits(w)), len(x), oakU32Literal(f32Bits(x)),
		len(want), oakU32Literal(f32Bits(want)), len(w), len(x), len(w), len(w), len(x))
	root := writeModule(t, map[string]string{"oak.mod": helloManifest, "main.oak": src})
	code, abnormal := buildPackageAndRun(t, New().WithPackageDir(root))
	if abnormal || code != 0 {
		t.Fatalf("exit=(%d, abnormal=%v): 1 matvec32, 2 rowsum256, 3 layer_norm256 disagrees with the canonical order", code, abnormal)
	}

	// The device text exists for each kernel with the group it declares
	// (descriptor names are mangled: an underscore is spelled _u).
	result, err := New().WithPackageDir(root).EmitMetal().Get()
	if err != nil {
		t.Fatalf("Metal emission failed: %v", err)
	}
	for name, group := range map[string]int64{"matvec32": 32, "rowsum256": 256, "layer_unorm256": 256} {
		found := false
		for _, k := range result.Kernels {
			if strings.HasSuffix(k.Name, name) {
				found = true
				if k.Threadgroup != group {
					t.Fatalf("%s: threadgroup %d, want %d", k.Name, k.Threadgroup, group)
				}
			}
		}
		if !found {
			t.Fatalf("no kernel descriptor for %s in %+v", name, result.Kernels)
		}
	}
}
