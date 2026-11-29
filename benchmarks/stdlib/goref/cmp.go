package main

import (
	"cmp"
	"math"
	"slices"
)

// ---- cmp -------------------------------------------------------------------

const (
	clampLow  = uint32(0x40000000)
	clampHigh = uint32(0xC0000000)
)

var (
	cmpInput, cmpWork     []uint32
	totalInput, totalWork []float64
	clampInput, clampWork []uint32
)

func cmpSetup(scale float64) {
	n := scaled(scale, 100000)
	clampCount := scaled(scale, 4000000)
	cmpInput = fillU32(n, 21)
	cmpWork = make([]uint32, n)
	patterns := fillU64(n, 22)
	totalInput = make([]float64, n)
	for i, pattern := range patterns {
		totalInput[i] = math.Float64frombits(pattern)
	}
	totalWork = make([]float64, n)
	clampInput = fillU32(clampCount, 23)
	clampWork = make([]uint32, clampCount)
	for _, w := range workloads {
		switch w.name {
		case "cmp/sort_compare":
			w.items, w.bytes = uint64(n), uint64(n)*4
		case "cmp/sort_total_f64":
			w.items, w.bytes = uint64(n), uint64(n)*8
		case "cmp/clamp":
			w.items, w.bytes = uint64(clampCount), uint64(clampCount)*4
		}
	}
}

// cmpSortCompare is the comparator form: slices.SortFunc over cmp.Compare.
func cmpSortCompare() uint64 {
	copy(cmpWork, cmpInput)
	slices.SortFunc(cmpWork, cmp.Compare[uint32])
	return fnvU32(cmpWork)
}

// totalKey is IEEE 754 totalOrder as a signed key over the pattern.
func totalKey(x float64) int64 {
	pattern := math.Float64bits(x)
	if int64(pattern) < 0 {
		return int64(pattern ^ 0x7FFFFFFFFFFFFFFF)
	}
	return int64(pattern)
}

func cmpSortTotal() uint64 {
	copy(totalWork, totalInput)
	slices.SortFunc(totalWork, func(a, b float64) int { return cmp.Compare(totalKey(a), totalKey(b)) })
	acc := uint64(fnvOffset)
	for _, value := range totalWork {
		acc = (acc ^ math.Float64bits(value)) * fnvPrime
	}
	return acc
}

func cmpClamp() uint64 {
	copy(clampWork, clampInput)
	for i, value := range clampWork {
		clampWork[i] = min(max(value, clampLow), clampHigh)
	}
	return fnvU32(clampWork)
}
