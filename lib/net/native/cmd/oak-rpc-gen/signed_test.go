package main

import (
	"bytes"
	"encoding/binary"
	"math"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"testing"

	"github.com/bufbuild/protocompile"
	"google.golang.org/protobuf/encoding/protowire"
	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/reflect/protoreflect"
	"google.golang.org/protobuf/types/dynamicpb"
)

// Compile the generated getters and writers and compare their output with the
// Go descriptor-based codec. The one-byte frame length is outside the message.
func TestGeneratedSignedFieldsMatchGo(t *testing.T) {
	oak := os.Getenv("OAK")
	if oak == "" {
		t.Skip("set OAK to exercise the generated code with the host compiler")
	}
	fixture := filepath.Join("testdata", "signed")
	dir := t.TempDir()
	files, err := generate(t.Context(), []string{fixture}, []string{"numbers.proto"})
	if err != nil {
		t.Fatal(err)
	}
	for path, code := range files {
		if err := writePackage(filepath.Join(dir, path), code); err != nil {
			t.Fatal(err)
		}
	}
	driver, err := os.ReadFile(filepath.Join(fixture, "main.oak"))
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "main.oak"), driver, 0600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "oak.mod"), []byte("module example.com/check\noak 0.1.0\n"), 0600); err != nil {
		t.Fatal(err)
	}
	compiler := protocompile.Compiler{Resolver: &protocompile.SourceResolver{ImportPaths: []string{fixture}}}
	desc, err := compiler.Compile(t.Context(), "numbers.proto")
	if err != nil {
		t.Fatal(err)
	}
	message := dynamicpb.NewMessage(desc[0].Messages().ByName("Numbers"))

	// Include missing fields, duplicate defaults, padded input, wrong wire
	// types, malformed tails and every possible tenth byte of an int32.
	cases := [][]byte{nil, {8, 0}, {8, 1, 8, 0}, {8, 0x81, 0}, {0x88, 0, 1}, {10, 1, 42}, {8, 2, 0x80}, {8, 0x80}}
	for b := range 256 {
		wire := append([]byte{8}, bytes.Repeat([]byte{0xff}, 9)...)
		cases = append(cases, append(wire, byte(b)))
	}
	fields := []protowire.Number{1, 2, 16, protowire.MaxValidNumber}
	add := func(dst []byte, number protowire.Number, word uint64) []byte {
		return protowire.AppendVarint(protowire.AppendTag(dst, number, protowire.VarintType), word)
	}
	for _, field := range fields {
		for _, bits := range []uint64{0, 1, 127, 128, math.MaxInt32, 1 << 31, math.MaxUint32, 1 << 32, 1<<32 + 1, math.MaxInt64, 1 << 63, math.MaxUint64} {
			cases = append(cases, add(nil, field, bits))
		}
	}
	rng := rand.New(rand.NewSource(7181))
	for range 4096 {
		var wire []byte
		for _, i := range rng.Perm(len(fields)) {
			v := rng.Uint64() >> rng.Intn(64)
			wire = add(wire, fields[i], v)
			if rng.Intn(3) == 0 {
				wire = add(wire, fields[i], ^v)
			}
		}
		cases = append(cases, wire)
	}

	var input bytes.Buffer
	want := make([][]byte, len(cases))
	for i, wire := range cases {
		if len(wire) > math.MaxUint8 {
			t.Fatalf("case %d exceeds the one-byte frame length", i)
		}
		input.WriteByte(byte(len(wire)))
		input.Write(wire)
		if err := (proto.UnmarshalOptions{DiscardUnknown: true}).Unmarshal(wire, message); err != nil {
			want[i] = []byte{255}
			continue
		}
		b, err := (proto.MarshalOptions{Deterministic: true}).Marshal(message)
		if err != nil {
			t.Fatal(err)
		}
		header := []byte{byte(24 + len(b))}
		fields := message.Descriptor().Fields()
		for index := range fields.Len() {
			field := fields.Get(index)
			val := message.Get(field).Int()
			switch field.Kind() {
			case protoreflect.Int32Kind, protoreflect.Sint32Kind:
				header = binary.LittleEndian.AppendUint32(header, uint32(val))
			default:
				header = binary.LittleEndian.AppendUint64(header, uint64(val))
			}
		}
		want[i] = append(header, b...)
	}
	cmd := exec.CommandContext(t.Context(), oak, "run", dir)
	cmd.Stdin = &input
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	got, err := cmd.Output()
	if err != nil {
		t.Fatalf("generated signed codec: %v\n%s", err, stderr.Bytes())
	}
	for i, expected := range want {
		if !bytes.HasPrefix(got, expected) {
			t.Fatalf("case %d, wire %x: got %x, want %x", i, cases[i], got[:min(len(got), len(expected))], expected)
		}
		got = got[len(expected):]
	}
	if len(got) != 0 {
		t.Fatalf("%d unexpected result bytes", len(got))
	}
	t.Logf("matched Go protobuf on %d messages", len(cases))
}
