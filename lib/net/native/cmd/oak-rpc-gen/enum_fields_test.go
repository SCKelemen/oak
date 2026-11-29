package main

import (
	"math"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"google.golang.org/protobuf/encoding/protowire"
)

func TestGeneratedEnumFieldsMatchGo(t *testing.T) {
	fields := []protowire.Number{1, 16, 2048}
	add := func(dst []byte, field protowire.Number, word uint64) []byte {
		return protowire.AppendVarint(protowire.AppendTag(dst, field, protowire.VarintType), word)
	}
	cases := [][]byte{nil, {10, 0}, {8, 0x82, 0}, {8, 2, 0x80}, {8, 2, 10, 0}}
	for _, field := range fields {
		for _, word := range []uint64{0, 2, 23, 17, 127, 128, math.MaxInt32, 1 << 31, math.MaxUint32,
			1<<32 + 2, math.MaxUint64 - math.MaxInt32, math.MaxUint64} {
			wire := add(nil, field, word)
			cases = append(cases, wire, add(wire, field, 0))
			for cut := 1; cut < len(wire); cut++ {
				cases = append(cases, wire[:cut])
			}
		}
	}
	rng := rand.New(rand.NewSource(8128))
	for range 4096 {
		var wire []byte
		for _, i := range rng.Perm(len(fields)) {
			field := fields[i]
			switch rng.Intn(4) {
			case 0:
				continue
			case 1:
				wire = add(wire, field, 0)
			case 2:
				wire = add(wire, field, rng.Uint64())
			case 3:
				wire = add(wire, field, 2)
				wire = add(wire, field, uint64(int64(int32(rng.Uint32()))))
			}
		}
		cases = append(cases, wire)
	}
	checkGeneratedFields(t, "enum", cases, appendNumericValues)
}

func TestEnumNameCollision(t *testing.T) {
	// A value of one enum and the type of another share an Oak spelling.
	dir := t.TempDir()
	src := `syntax="proto3"; enum Mode { READY=0; } enum Mode_READY { ZERO=0; }
		message Msg { Mode first=1; Mode_READY second=2; }
		service Example { rpc Check(Msg) returns (Msg); }`
	if err := os.WriteFile(filepath.Join(dir, "schema.proto"), []byte(src), 0600); err != nil {
		t.Fatal(err)
	}
	_, err := generate(t.Context(), []string{dir}, []string{"schema.proto"})
	if err == nil || !strings.Contains(err.Error(), "Oak enum name EnumMode_READY collides") {
		t.Fatalf("got %v, want a diagnostic naming the colliding Oak symbol", err)
	}
}

func TestDifferentEnumTypesAreRejected(t *testing.T) {
	oak := os.Getenv("OAK")
	if oak == "" {
		t.Skip("set OAK to check the generated enum types")
	}
	dir := writeFixtureBindings(t, filepath.Join("testdata", "enum"))
	src := `package main
svc := import("example.com/check/svc_numbersapi")
main: (): i32 {
  wire: [16]u8
  wrong: svc.Enumremote_Mode = svc.Enumremote_Mode_READ
  svc.put_numbers_primary(span(&wire), u32(0), wrong) ? | .Ok(_) => i32(0) | .Err(_) => i32(1)
}
`
	if err := os.WriteFile(filepath.Join(dir, "main.oak"), []byte(src), 0600); err != nil {
		t.Fatal(err)
	}
	out, err := exec.CommandContext(t.Context(), oak, "build", "-o", filepath.Join(dir, "main"), dir).CombinedOutput()
	if err == nil || !strings.Contains(string(out), "EnumNumbers") || !strings.Contains(string(out), "Enumremote") {
		t.Fatalf("expected incompatible enum types, got %v\n%s", err, out)
	}
}
