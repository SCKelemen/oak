package main

import (
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"testing"
)

func TestEchoBindingsMatchSchema(t *testing.T) {
	dir := filepath.Join("..", "..", "..", "examples")
	out, err := generate(context.Background(), []string{dir}, []string{"echo.proto"})
	if err != nil {
		t.Fatal(err)
	}
	if len(out) != 1 {
		t.Fatalf("generated %d packages", len(out))
	}
	for path, text := range out {
		example, err := os.ReadFile(filepath.Join(dir, path))
		if err != nil {
			t.Fatal(err)
		}
		if string(example) != text {
			t.Fatal("regenerate the checked-in echo bindings")
		}
	}
}

func TestGeneratedScalarAccessors(t *testing.T) {
	oak := os.Getenv("OAK")
	if oak == "" {
		t.Skip("set OAK to exercise the generated code with the host compiler")
	}
	dir := t.TempDir()
	rpc, err := filepath.Abs("../../..")
	if err != nil {
		t.Fatal(err)
	}
	files := map[string]string{
		"numbers.proto": `syntax="proto3"; message Numbers { uint32 small=1; uint64 big=2; bool yes=3; bytes raw=4; } service NumbersAPI { rpc Check(Numbers) returns (Numbers); }`,
		"oak.mod":       "module example.com/check\nrequire github.com/sckelemen/oak/lib/rpc 0.1.0\nreplace github.com/sckelemen/oak/lib/rpc => " + rpc + "\n",
		"main.oak": `package main
import("example.com/check/svc_numbersapi")
import("protobuf")
check: (): Result[Bool, protobuf.Error] {
  data: [40]u8
  a: u32 = try svc_numbersapi.put_numbers_small(span(&data), u32(0), u32(4294967295))
  b: u32 = try svc_numbersapi.put_numbers_big(span(&data), a, u64(18446744073709551615))
  c: u32 = try svc_numbersapi.put_numbers_yes(span(&data), b, true)
  n: u32 = try svc_numbersapi.put_numbers_raw(span(&data), c, str_bytes("abc"))
  whole: []u8 = view(&data)
  src: []u8 = subslice(whole, u32(0), n)
  small: u32 = try svc_numbersapi.get_numbers_small(src)
  big: u64 = try svc_numbersapi.get_numbers_big(src)
  yes: Bool = try svc_numbersapi.get_numbers_yes(src)
  raw: protobuf.Window = try svc_numbersapi.get_numbers_raw(src)
  .Ok(small == u32(4294967295) && big == u64(18446744073709551615) && yes && raw.size == u32(3) && src[raw.start] == u8(97))
}
main: (): i32 = check() ? | .Ok(ok) => { ok ? i32(0) | i32(1) } | .Err(e) => i32(1)
`,
	}
	for name, source := range files {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(source), 0600); err != nil {
			t.Fatal(err)
		}
	}
	generated, err := generate(t.Context(), []string{dir}, []string{"numbers.proto"})
	if err != nil {
		t.Fatal(err)
	}
	for name, source := range generated {
		if err := writePackage(filepath.Join(dir, name), source); err != nil {
			t.Fatal(err)
		}
	}
	if out, err := exec.CommandContext(t.Context(), oak, "run", dir).CombinedOutput(); err != nil {
		t.Fatalf("Oak scalar round trip: %v\n%s", err, out)
	}
}
