package main

import (
	"math"
	"math/rand"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"google.golang.org/protobuf/encoding/protowire"
)

func TestGeneratedOptionalFieldsMatchGo(t *testing.T) {
	// Includes a wrong wire type for field 1, a noncanonical false,
	// a zero overwriting a nonzero, and a truncated suffix after a match.
	cases := [][]byte{nil, {10, 0}, {56, 128, 0}, {8, 3, 8, 0}, {8, 0, 128}}
	fields := []protowire.Number{1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, protowire.MaxValidNumber}
	add := func(dst []byte, n protowire.Number, bits uint64) []byte {
		switch n {
		case 8, 10, 12:
			b := uint32(bits)
			if n == 12 && math.IsNaN(float64(math.Float32frombits(b))) {
				b |= 1 << 22 // Go reflection widens float32.
			}
			return protowire.AppendFixed32(protowire.AppendTag(dst, n, protowire.Fixed32Type), b)
		case 9, 11, 13:
			return protowire.AppendFixed64(protowire.AppendTag(dst, n, protowire.Fixed64Type), bits)
		case 16:
			raw := []byte{0, 255, byte(bits)}
			return protowire.AppendBytes(protowire.AppendTag(dst, n, protowire.BytesType), raw[:bits%4])
		case protowire.MaxValidNumber:
			text := []string{"", "oak", "雪", "🌳\x00"}
			return protowire.AppendString(protowire.AppendTag(dst, n, protowire.BytesType), text[bits%4])
		default:
			return protowire.AppendVarint(protowire.AppendTag(dst, n, protowire.VarintType), bits)
		}
	}
	for _, n := range fields {
		for _, bits := range []uint64{0, 1, 1 << 31, 1 << 63, math.MaxUint64} {
			wire := add(nil, n, bits)
			cases = append(cases, wire, add(wire, n, 0))
			for cut := 1; cut < len(wire); cut++ {
				cases = append(cases, wire[:cut])
			}
		}
	}
	badText := protowire.AppendBytes(protowire.AppendTag(nil, protowire.MaxValidNumber, protowire.BytesType), []byte{255})
	cases = append(cases, badText, add(badText, protowire.MaxValidNumber, 0))
	rng := rand.New(rand.NewSource(7342))
	for range 2048 {
		var wire []byte
		for _, i := range rng.Perm(len(fields)) {
			n := fields[i]
			switch rng.Intn(4) {
			case 0:
				continue
			case 1:
				wire = add(wire, n, 0)
			case 2:
				wire = add(wire, n, rng.Uint64())
			case 3:
				wire = add(wire, n, rng.Uint64())
				wire = add(wire, n, 0)
			}
		}
		cases = append(cases, wire)
	}
	checkGeneratedFields(t, "optional", cases, nil)
}

func TestPresenceAccessorScope(t *testing.T) {
	dir := t.TempDir()
	schemas := map[string]string{
		"old.proto": `syntax="proto2"; enum Closed { LEGACY=5; }
			message Old { optional int32 legacy=1 [default=42]; optional Closed state=2; }`,
		"scope.proto": `syntax="proto3"; import "old.proto";
			enum Mode { IDLE=0; }
			message M {
				int32 implicit=1;
				optional int32 tracked=2;
				oneof choice { int32 alternate=3; Mode state=7; }
				repeated int32 list=4;
				map<string, int32> table=5;
				optional Old nested=6;
				repeated Mode modes=8;
				map<string, Mode> lookup=9;
			}
			service Scope { rpc Check(M) returns (Old); }`,
	}
	for name, source := range schemas {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(source), 0600); err != nil {
			t.Fatal(err)
		}
	}
	packages, err := generate(t.Context(), []string{dir}, []string{"scope.proto"})
	if err != nil {
		t.Fatal(err)
	}
	code := packages[filepath.Join("svc_scope", "service.oak")]
	if strings.Contains(code, "pub Enum") {
		t.Fatalf("generated an enum for an unsupported field:\n%s", code)
	}
	if !strings.Contains(code, "pub has_m_tracked:") || strings.Count(code, "pub has_") != 1 {
		t.Fatalf("unexpected presence accessors:\n%s", code)
	}
	if strings.Count(code, "pub get_") != 2 || !strings.Contains(code, "pub get_m_implicit:") || !strings.Contains(code, "pub get_m_tracked:") {
		t.Fatalf("unexpected getters:\n%s", code)
	}
}
