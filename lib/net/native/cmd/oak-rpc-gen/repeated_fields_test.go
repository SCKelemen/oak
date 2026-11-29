package main

import (
	"math/rand"
	"testing"

	"google.golang.org/protobuf/encoding/protowire"
)

func TestGeneratedRepeatedWindowsMatchGo(t *testing.T) {
	cases := [][]byte{nil, {10, 0}, {10, 0, 10, 0}, {8, 1}, {10, 1, 255}, {10, 0, 0x80}, {10, 0x80, 0}}
	appendValue := func(dst []byte, n protowire.Number, value []byte) []byte {
		return protowire.AppendBytes(protowire.AppendTag(dst, n, protowire.BytesType), value)
	}
	rng := rand.New(rand.NewSource(8153))
	labels := []string{"", "oak", "🌳", "é", "a\x00b"}
	for range 2048 {
		var wire []byte
		for range rng.Intn(12) + 1 {
			switch rng.Intn(5) {
			case 0, 1:
				wire = appendValue(wire, 1, []byte(labels[rng.Intn(len(labels))]))
			case 2, 3:
				raw := make([]byte, rng.Intn(6))
				for i := range raw {
					raw[i] = byte(rng.Intn(256))
				}
				wire = appendValue(wire, 2048, raw)
			default:
				// This occurrence has the same number as labels and a different wire type.
				wire = protowire.AppendVarint(protowire.AppendTag(wire, 1, protowire.VarintType), rng.Uint64())
			}
		}
		cases = append(cases, wire, wire[:rng.Intn(len(wire))])
	}
	checkGeneratedFields(t, "repeated", cases, nil)
}
