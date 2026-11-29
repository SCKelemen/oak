package compiler

import (
	"path/filepath"
	"testing"
)

// Time the public package entry points including source/module loading.
// These are unchanged project packages with scalar kernels, modules, and
// standard-library generics. Report the declaration count to make corpus
// changes visible alongside wall time and allocations.
func BenchmarkProjectFrontend(b *testing.B) {
	for _, fixture := range []struct{ name, dir string }{
		{"kernels", "../benchmarks/kernels/oak"},
		{"sort", "../benchmarks/stdlib/oak/sort"},
		{"modules", "../examples/modules"},
		{"timesim", "../examples/timesim"},
	} {
		dir := filepath.FromSlash(fixture.dir)
		b.Run(fixture.name+"/parse", func(b *testing.B) {
			b.ReportAllocs()
			var count int
			for b.Loop() {
				tree, err := New().WithPackageDir(dir).Parse().Get()
				if err != nil {
					b.Fatal(err)
				}
				count = len(tree.Root.Statements)
			}
			b.ReportMetric(float64(count), "declarations/op")
		})
		b.Run(fixture.name+"/check", func(b *testing.B) {
			b.ReportAllocs()
			var count int
			for b.Loop() {
				model, err := New().WithPackageDir(dir).Check().Get()
				if err != nil {
					b.Fatal(err)
				}
				count = len(model.Tree.Root.Statements)
			}
			b.ReportMetric(float64(count), "declarations/op")
		})
	}
}
