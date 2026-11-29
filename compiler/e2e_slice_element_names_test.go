package compiler

import (
	"context"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/stdlib"
)

// A slice of a view or a span keeps its access mode for every element type
// (docs/spec/50-borrowing.md §7). The C backend lowers `v[lo:hi]` to a
// helper that takes and returns the view or span struct, and that struct is
// named from the element's C spelling made an identifier fragment
// (docs/spec/90-backend.md §10, "Owned arrays as values"). The v1 review
// (stdlib-core F2) found the helper spelling the struct from the element's
// C spelling itself, which is another name whenever the spelling is not
// such a fragment already: a record of another package
// (oak_slab__SlabSlot), an atomic cell (_Atomic u32), a foreign pointer
// (void *). The C compiler then rejected the helper for a type the file
// never declares.

const sliceModuleManifest = "module example.com/slices\noak 0.1.0\n"

// sliceElementPrograms are modules whose main slices views and spans of
// such elements.
var sliceElementPrograms = []struct {
	name  string
	files map[string]string
	// want is the result of main on every lane.
	want int
	// foreign marks a program that holds values of the C boundary, which
	// the interpreter does not model.
	foreign bool
}{
	// The review's reproduction.
	{name: "library record", want: 2, files: map[string]string{"main.oak": `package main

import("hash_table")

main: (): i32 {
  slots: [4]hash_table.HashSetSlot
  whole: []hash_table.HashSetSlot = view(&slots)
  part: []hash_table.HashSetSlot = whole[u32(0):u32(2)]
  i32_bits_u32(len(part))
}
`}},
	// A package imported by path: its record, an instance of its generic
	// record and its tagged union as elements; a slice of the owned array, of
	// a view and of a slice; an element read from a slice; a store through a
	// span slice; and a slice the package takes of its own record.
	{name: "user package", want: 77, files: map[string]string{
		"store/store.oak": `package store

pub Slot: type = struct { key: u64, state: u8 }

pub Pair[T]: type = struct { left: T, right: T }

pub Mode: type = Idle | Busy: u32

pub total: (items: []Slot): u64 {
  sum: u64 = 0
  i: u32 = 0
  while i < len(items) {
    sum = sum + items[i].key
    i = i + u32(1)
  }
  sum
}

pub total_from: (items: []Slot, start: u32): u64 = total(items[start:len(items)])

pub busy: (modes: []Mode): u32 {
  count: u32 = 0
  i: u32 = 0
  while i < len(modes) {
    count = count + (modes[i] ? | .Idle => u32(0) | .Busy(n) => n)
    i = i + u32(1)
  }
  count
}
`,
		"main.oak": `package main

import("example.com/slices/store")

main: (): i32 {
  slots: [6]store.Slot
  i: u32 = 0
  while i < u32(6) {
    slots[i] = store.Slot { key: u64(i) + u64(1), state: u8(0) }
    i = i + u32(1)
  }
  // keys 1..6: the owned array sliced in place holds 1, 2
  direct: u64 = store.total(slots[u32(0):u32(2)])
  // [1:5] holds 2, 3, 4, 5 and [1:3] of that holds 3, 4
  mid: u64 = 0
  inner: u64 = 0
  rest: u64 = 0
  edge: u64 = 0
  {
    whole: []store.Slot = view(&slots)
    part: []store.Slot = whole[u32(1):u32(5)]
    nested: []store.Slot = whole[u32(1):u32(5)][u32(1):u32(3)]
    mid = store.total(part)
    inner = store.total(nested)
    rest = store.total_from(whole, u32(4))
    edge = whole[u32(4):u32(6)][1].key
  }
  // a store through a slice of a span slice reaches slots[3]
  {
    wide: [*]store.Slot = span(&slots)
    cut: [*]store.Slot = wide[u32(2):u32(6)][u32(1):u32(2)]
    cut[0].key = u64(20)
  }
  pairs: [4]store.Pair[u32]
  pairs[2].left = u32(5)
  pairs[2].right = u32(6)
  got: u32 = 0
  {
    pv: []store.Pair[u32] = view(&pairs)
    tail: []store.Pair[u32] = pv[u32(2):u32(4)]
    got = tail[0].left + tail[0].right + len(tail)
  }
  modes: [3]store.Mode
  first: store.Mode = .Busy(4)
  last: store.Mode = .Busy(3)
  modes[0] = first
  modes[2] = last
  worked: u32 = 0
  {
    mv: []store.Mode = view(&modes)
    worked = store.busy(mv[u32(1):u32(3)])
  }
  // 3 + 14 + 7 + 11 + 6 + 20 + 13 + 3
  i32_bits_u32(u32_trunc_u64(direct + mid + inner + rest + edge + slots[3].key) + got + worked)
}
`}},
	// Elements of the root package whose C spellings are not identifiers.
	{name: "atomic cells", want: 72, files: map[string]string{"main.oak": `package main

main: (): i32 {
  cells: [4]Atomic[u32]
  all: [*]Atomic[u32] = span(&cells)
  atomic_store_release(all[2], u32(7))
  tail: [*]Atomic[u32] = all[u32(2):u32(4)]
  i32_bits_u32(atomic_load_acquire(tail[0]) * u32(10) + len(tail))
}
`}},
	{name: "foreign pointers", want: 3, foreign: true, files: map[string]string{"main.oak": `package main

main: (): i32 {
  storage: [4]c.Ptr
  slots: [*]c.Ptr = span(&storage)
  head: [*]c.Ptr = slots[u32(0):u32(3)]
  i32_bits_u32(len(head))
}
`}},
}

// runSliceC compiles emitted C, with the native lane's companion object when
// that lane lowered a body, and runs the program.
func runSliceC(t *testing.T, name, code string, object []byte, flags ...string) (exit int, abnormal bool) {
	t.Helper()
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler on PATH")
	}
	dir := t.TempDir()
	cPath := filepath.Join(dir, name+".c")
	if err := os.WriteFile(cPath, []byte(code), 0o644); err != nil {
		t.Fatal(err)
	}
	args := append([]string{"-std=c99", "-O1", "-ffp-contract=off"}, flags...)
	args = append(args, "-o", filepath.Join(dir, name), cPath)
	if object != nil {
		objPath := filepath.Join(dir, name+"_native.o")
		if err := os.WriteFile(objPath, object, 0o644); err != nil {
			t.Fatal(err)
		}
		args = append(args, objPath)
	}
	if out, err := exec.Command(cc, append(args, "-lm")...).CombinedOutput(); err != nil {
		t.Fatalf("%s: cc rejected the emitted C: %v\n%s", name, err, out)
	}
	ctx, cancel := context.WithTimeout(context.Background(), runDeadline)
	defer cancel()
	out, err := exec.CommandContext(ctx, filepath.Join(dir, name)).CombinedOutput()
	if ctx.Err() == context.DeadlineExceeded {
		t.Fatalf("%s did not finish within %s (killed)", name, runDeadline)
	}
	if err != nil && len(out) != 0 {
		t.Logf("%s output:\n%s", name, out)
	}
	var exitErr *exec.ExitError
	switch {
	case err == nil:
		return 0, false
	case errors.As(err, &exitErr):
		return exitErr.ExitCode(), exitErr.ExitCode() < 0
	}
	t.Fatalf("%s: %v", name, err)
	return 0, false
}

// The C lane, the C lane under AddressSanitizer and
// UndefinedBehaviorSanitizer, the native lane as `oak build --native`
// configures it (a body that holds a slice stays with the C backend) and the
// interpreter agree on each program.
func TestE2ESliceElementNames(t *testing.T) {
	for _, tt := range sliceElementPrograms {
		t.Run(tt.name, func(t *testing.T) {
			files := map[string]string{"oak.mod": sliceModuleManifest}
			for name, text := range tt.files {
				files[name] = text
			}
			root := writeModule(t, files)
			agree := func(lane string, exit int, abnormal bool) {
				t.Helper()
				if abnormal || exit != tt.want {
					t.Errorf("%s lane: exit = (%d, abnormal=%v), want %d", lane, exit, abnormal, tt.want)
				}
			}
			code, err := New().WithPackageDir(root).EmitC().Get()
			if err != nil {
				t.Fatalf("compilation failed: %v", err)
			}
			exit, abnormal := runSliceC(t, "slice_c", code, nil)
			agree("C", exit, abnormal)
			exit, abnormal = runSliceC(t, "slice_sanitized", code, nil, "-O0", "-g", "-fsanitize=address,undefined", "-fno-sanitize-recover=all")
			agree("sanitized C", exit, abnormal)
			if runtime.GOARCH == "arm64" {
				native, err := New().WithPackageDir(root).WithNativeBodies().WithNativeAsm().WithEntryReachable().EmitNative(HostObjectFormat()).Get()
				if err != nil {
					t.Fatalf("native compilation failed: %v", err)
				}
				exit, abnormal = runSliceC(t, "slice_native", native.C, native.Object)
				agree("native", exit, abnormal)
			}
			if tt.foreign {
				return
			}
			if got := interpretModule(t, root); got != int64(tt.want) {
				t.Errorf("interpreter: main() = %d, want %d", got, tt.want)
			}
		})
	}
}

var (
	// libraryRecordDecl matches the declaration of an exported record that
	// takes no type parameters in the source of a library package.
	libraryRecordDecl = regexp.MustCompile(`(?m)^pub(?:\(opaque\))? ([A-Za-z][A-Za-z0-9_]*): type = struct\b`)
	// A type the library names is capitalized; a scalar other than Bool is
	// not.
	libraryNamedType   = regexp.MustCompile(`[A-Z][A-Za-z0-9_]*`)
	libraryLineComment = regexp.MustCompile(`//[^\n]*`)
)

// libraryRecord names one such record of a library package: the first whose
// fields are scalars and arrays of scalars, or else the first one, which is
// sliced as a span only. A record with an atomic cell in it, in a field or
// in a record nested in one, is borrowed through a span and never through a
// view (docs/spec/65-machine-memory.md §1); a record whose fields name no
// type but Bool has no cell.
func libraryRecord(source string) (name string, viewable, found bool) {
	for _, match := range libraryRecordDecl.FindAllStringSubmatchIndex(source, -1) {
		record, rest := source[match[2]:match[3]], source[match[1]:]
		opening, closing := strings.Index(rest, "{"), strings.Index(rest, "}")
		if opening < 0 || closing < opening {
			continue
		}
		scalars := true
		for _, named := range libraryNamedType.FindAllString(libraryLineComment.ReplaceAllString(rest[opening:closing], ""), -1) {
			scalars = scalars && named == "Bool"
		}
		if scalars {
			return record, true, true
		}
		if !found {
			name, found = record, true
		}
	}
	return name, false, found
}

// librarySliceProgram slices a view and a span of one record of every
// library package that exports one, each in its own function; main returns
// the sum of the functions' results, 23 a package.
func librarySliceProgram() (program string, packages int) {
	paths := make([]string, 0, len(stdlib.Packages))
	for path := range stdlib.Packages {
		paths = append(paths, path)
	}
	sort.Strings(paths)
	var imports, functions, calls strings.Builder
	for _, path := range paths {
		record, viewable, found := libraryRecord(stdlib.Packages[path])
		if !found {
			continue
		}
		packages++
		alias := "lib_" + strings.NewReplacer("/", "_", ".", "_", "-", "_").Replace(path)
		element := alias + "." + record
		fmt.Fprintf(&imports, "%s := import(%q)\n", alias, path)
		fmt.Fprintf(&functions, "\nslice_%s: (): u32 {\n  slots: [4]%s\n  viewed: u32 = 2\n", alias, element)
		if viewable {
			fmt.Fprintf(&functions, "  {\n    whole: []%s = view(&slots)\n    part: []%s = whole[u32(1):u32(3)]\n    viewed = len(part)\n  }\n", element, element)
		}
		fmt.Fprintf(&functions, "  spanned: u32 = 0\n  {\n    wide: [*]%s = span(&slots)\n    cut: [*]%s = wide[u32(0):u32(3)]\n    spanned = len(cut)\n  }\n  viewed * u32(10) + spanned\n}\n", element, element)
		fmt.Fprintf(&calls, "  total = total + slice_%s()\n", alias)
	}
	return "package main\n\n" + imports.String() + functions.String() + "\nmain: (): i32 {\n  total: u32 = 0\n" + calls.String() + "  i32_bits_u32(total)\n}\n", packages
}

// The acceptance of stdlib-core F2: one record of every library package that
// exports one, sliced as a view and as a span. The review found the defect
// in the library packages and not in the flat prelude, whose types are
// unqualified. The packages are read from the registry, so a new one is
// covered when it is registered. The interpreter runs the program; the
// emitted C is checked by the C compiler and not linked, because the
// program imports the packages that link only with the networking archive
// or with the test runner's host. The packages whose only records take type
// parameters (tensor, shape) hold a borrow in them; the generic instance
// above stands for those.
func TestE2ESliceLibraryRecords(t *testing.T) {
	program, packages := librarySliceProgram()
	t.Logf("one record of each of %d library packages", packages)
	// The packages the review names are among them.
	for _, name := range []string{"hash_table", "slab", "array_list"} {
		if !strings.Contains(program, "\nslice_lib_"+name+": ") {
			t.Fatalf("no record of %s is sliced; libraryRecordDecl no longer matches the library's declarations", name)
		}
	}
	t.Cleanup(func() {
		if t.Failed() {
			t.Logf("main.oak, as librarySliceProgram wrote it:\n%s", program)
		}
	})
	root := writeModule(t, map[string]string{"oak.mod": sliceModuleManifest, "main.oak": program})
	if got, want := interpretModule(t, root), int64(23*packages); got != want {
		t.Errorf("interpreter: main() = %d, want %d (23 for each of %d packages)", got, want, packages)
	}
	output, err := New().WithPackageDir(root).EmitC().Get()
	if err != nil {
		t.Fatalf("compilation failed: %v", err)
	}
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler on PATH")
	}
	cPath := filepath.Join(t.TempDir(), "program.c")
	if err := os.WriteFile(cPath, []byte(output), 0o644); err != nil {
		t.Fatal(err)
	}
	if out, err := exec.Command(cc, "-std=c99", "-fsyntax-only", cPath).CombinedOutput(); err != nil {
		t.Fatalf("cc rejected the emitted C: %v\n%s", err, out)
	}
}
