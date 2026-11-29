package main

import (
	"path/filepath"
	"testing"
)

// An LRAT certificate checks the emitted formula. The formula must retain
// the original index width for a source read or store. A trapping constant
// store may remain open when outside a solver's place-lowering subset.
func TestSolverPreservesArrayIndexWidth(t *testing.T) {
	guardedProofRows(t, filepath.Join("prove", "testdata", "wide-array-indices.oak"), map[string]string{
		"false_wide_read":    "RRRR",
		"false_signed_read":  "RRRR",
		"guarded_read":       "DDDD",
		"false_pair_read":    "RRRR",
		"false_high_store":   "----",
		"false_stride_store": "----",
		"valid_store":        "DDDD",
	})
}
