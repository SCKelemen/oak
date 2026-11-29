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

	checkGeneratedFields(t, "signed", cases, appendNumericValues)
}

func TestGeneratedFixedFieldsMatchGo(t *testing.T) {
	fields := []protowire.Number{1, 2, 16, 17, 2048, protowire.MaxValidNumber}
	add := func(dst []byte, index int, word uint64) []byte {
		if index%2 == 0 {
			b := uint32(word)
			// Go's reflect.Value.Float widens float32 to float64, which can
			// quiet a signaling NaN. Test those payloads with the raw Oak
			// byte oracle instead of asking the reflection API for the bits.
			if index == 4 && math.IsNaN(float64(math.Float32frombits(b))) {
				b |= 1 << 22
			}
			return protowire.AppendFixed32(protowire.AppendTag(dst, fields[index], protowire.Fixed32Type), b)
		}
		return protowire.AppendFixed64(protowire.AppendTag(dst, fields[index], protowire.Fixed64Type), word)
	}
	cases := [][]byte{nil, {8, 1}, {13, 0, 0, 0, 0, 0x80}}
	for i := range fields {
		for _, bits := range []uint64{0, 1, math.MaxUint32, math.MaxUint64, 1 << 31, 1 << 63,
			0x7f800000, 0xff800000, 0xffc12345, 0x7ff0000000000000, 0xfff0000000000000, 0x7ff8123456789abc} {
			wire := add(nil, i, bits)
			cases = append(cases, wire)
			for cut := 1; cut < len(wire); cut++ {
				cases = append(cases, wire[:cut])
			}
		}
	}
	rng := rand.New(rand.NewSource(7290))
	for range 2048 {
		var wire []byte
		for _, i := range rng.Perm(len(fields)) {
			wire = add(wire, i, rng.Uint64())
			if rng.Intn(4) == 0 {
				wire = add(wire, i, rng.Uint64())
			}
		}
		cases = append(cases, wire)
	}
	checkGeneratedFields(t, "fixed", cases, appendNumericValues)
}

// The numeric fixtures also report the decoded bits independently of their
// serialized output. The presence fixture reports the normalized message.
func appendNumericValues(t *testing.T, frame []byte, message protoreflect.Message) []byte {
	t.Helper()
	fields := message.Descriptor().Fields()
	for index := range fields.Len() {
		field := fields.Get(index)
		value := message.Get(field)
		switch field.Kind() {
		case protoreflect.EnumKind:
			frame = binary.LittleEndian.AppendUint32(frame, uint32(value.Enum()))
		case protoreflect.Int32Kind, protoreflect.Sint32Kind, protoreflect.Sfixed32Kind:
			frame = binary.LittleEndian.AppendUint32(frame, uint32(value.Int()))
		case protoreflect.Int64Kind, protoreflect.Sint64Kind, protoreflect.Sfixed64Kind:
			frame = binary.LittleEndian.AppendUint64(frame, uint64(value.Int()))
		case protoreflect.Fixed32Kind:
			frame = binary.LittleEndian.AppendUint32(frame, uint32(value.Uint()))
		case protoreflect.Fixed64Kind:
			frame = binary.LittleEndian.AppendUint64(frame, value.Uint())
		case protoreflect.FloatKind:
			frame = binary.LittleEndian.AppendUint32(frame, math.Float32bits(float32(value.Float())))
		case protoreflect.DoubleKind:
			frame = binary.LittleEndian.AppendUint64(frame, math.Float64bits(value.Float()))
		default:
			t.Fatalf("unhandled fixture field %v", field.FullName())
		}
	}
	return frame
}

func writeFixtureBindings(t *testing.T, fixture string) string {
	t.Helper()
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
	if err := os.WriteFile(filepath.Join(dir, "oak.mod"), []byte("module example.com/check\noak 0.1.0\n"), 0600); err != nil {
		t.Fatal(err)
	}
	return dir
}

func checkGeneratedFields(t *testing.T, fixtureName string, cases [][]byte, appendValues func(*testing.T, []byte, protoreflect.Message) []byte) {
	t.Helper()
	oak := os.Getenv("OAK")
	if oak == "" {
		t.Skip("set OAK to exercise the generated code with the host compiler")
	}
	fixture := filepath.Join("testdata", fixtureName)
	dir := writeFixtureBindings(t, fixture)
	for _, path := range []string{filepath.Join("testdata", "frames.oak"), filepath.Join(fixture, "codec.oak")} {
		data, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(dir, filepath.Base(path)), data, 0600); err != nil {
			t.Fatal(err)
		}
	}
	compiler := protocompile.Compiler{Resolver: &protocompile.SourceResolver{ImportPaths: []string{fixture}}}
	desc, err := compiler.Compile(t.Context(), "numbers.proto")
	if err != nil {
		t.Fatal(err)
	}
	message := dynamicpb.NewMessage(desc[0].Messages().ByName("Numbers"))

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
		frame := []byte{0}
		if appendValues != nil {
			frame = appendValues(t, frame, message)
		}
		frame = append(frame, b...)
		frame[0] = byte(len(frame) - 1)
		want[i] = frame
	}
	cmd := exec.CommandContext(t.Context(), oak, "run", dir)
	cmd.Stdin = &input
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	got, err := cmd.Output()
	if err != nil {
		t.Fatalf("generated %s codec: %v\n%s", fixtureName, err, stderr.Bytes())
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
