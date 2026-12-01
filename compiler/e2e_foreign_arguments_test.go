package compiler

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// Some forms have no value of their own for the C backend to call: the
// emitter recognizes them by their spelling and writes what they mean in
// place. The foreign forms of docs/spec/92-ffi.md are the largest family:
// `c.own[T](p, n)`, `c.borrow[T](p, n)`, `c.borrow_mut[T](p, n)`,
// `c.borrow_string(p)`, `c.fn_at(p)`, `c.msg_send[sig](receiver, selector,
// args...)` and the conversions `c.T(x)` (sections 2.2, 2.7, 2.8, 2.10 and
// 2.12); the atomic operations, the layout queries and the instruction
// functions of `arm64` and `simd` are the others. Their arguments are
// ordinary expressions, and the specification says so of the first of them
// (section 2.7.1: "Calls used to obtain the pointer or count ... retain
// their effects").
//
// The C lane lost such a form in three ways, all in the pass that makes C
// evaluate operands left to right (codegen/sequence.go;
// docs/spec/90-backend.md section 15):
//
//   - The callee `c.own[u8]` was taken for a value that is evaluated. Beside
//     an argument that is a call, the pass held it in a temporary,
//     `__typeof__( c.own[ u8 ] ) oak__seq_0 = c.own[ u8 ];`, and the C
//     compiler stopped on a program `oak vet` had accepted. Every form
//     with a bracket did that.
//   - A conversion `c.T(f())` was never held, so a call inside it stayed
//     where it was while the calls after it were moved ahead of it:
//     `three(a(), c.UInt32(b()), d())` ran a, d, b. An instruction
//     function of `arm64` or `simd` in the middle did the same.
//   - `c.borrow_string(f())` wrote its operand twice, and called f twice:
//     the view's base came from one call and its length from the other.
//
// The tests in this file hold the lane to the class. Each cell is one
// program: a form, the argument of it that is written out, and the shape
// of expression written there. Every producer of a value leaves a mark in
// a log, so the program knows how often and in which order its operands
// ran, and it exits 7 only when the form's value and that order are the
// ones the same program has with each operand bound to a local first,
// which is the cell named `local` in every row.

// foreignShapes are the shapes of expression a cell writes at an argument.
// `local` binds the value first and names it: the oracle of its row.
var foreignShapes = []string{"local", "call", "inlined", "extern", "conditional", "match", "block", "field"}

// foreignOperand is one argument of a cell.
type foreignOperand struct {
	// bound is the statement that binds the value to a local first, for
	// the shape `local`; text is what is written at the argument.
	bound string
	text  string
	// ticks are the marks the operand leaves in the log, in order.
	ticks []int
	// absent marks a shape the checker has no expression for.
	absent bool
}

// numberOperand writes a u32 that is want, in the given shape. A producer
// that runs code leaves mark in the log.
func numberOperand(shape, name string, mark, want int) foreignOperand {
	call := fmt.Sprintf("num_call(span(&log), u32(%d), u32(%d))", mark, want)
	switch shape {
	case "local":
		return foreignOperand{bound: fmt.Sprintf("  %s: u32 = %s\n", name, call), text: name, ticks: []int{mark}}
	case "call":
		return foreignOperand{text: call, ticks: []int{mark}}
	case "inlined":
		// A leaf the source inliner expands wherever it reaches the call.
		return foreignOperand{text: fmt.Sprintf("num_leaf(u32(%d))", want)}
	case "extern":
		// The specification's own example (docs/spec/92-ffi.md section
		// 2.7.1): the result of an extern, converted.
		return foreignOperand{text: fmt.Sprintf("u32_bits_i32(i32(abs(c.Int(i32(0) - i32(%d)))))", want)}
	case "conditional":
		return foreignOperand{text: fmt.Sprintf("big ? %s | u32(99)", call), ticks: []int{mark}}
	case "match":
		return foreignOperand{text: fmt.Sprintf("mode ? | .Small => u32(99) | .Large => %s", call), ticks: []int{mark}}
	case "block":
		return foreignOperand{text: fmt.Sprintf("big ? {\n      inner: u32 = %s\n      inner\n    } | { u32(99) }", call), ticks: []int{mark}}
	case "field":
		return foreignOperand{text: fmt.Sprintf("dims(span(&log), u32(%d), u32(%d)).n", mark, want), ticks: []int{mark}}
	}
	panic("no number shape " + shape)
}

// pointerOperand writes a c.Ptr of one kind (the producers are in
// foreignPointerKinds), in the given shape.
func pointerOperand(shape, name, kind string, mark int) foreignOperand {
	call := fmt.Sprintf("%s_call(span(&log), u32(%d))", kind, mark)
	switch shape {
	case "local":
		return foreignOperand{bound: fmt.Sprintf("  %s: c.Ptr = %s\n", name, call), text: name, ticks: []int{mark}}
	case "call":
		return foreignOperand{text: call, ticks: []int{mark}}
	case "inlined":
		return foreignOperand{text: kind + "_leaf()"}
	case "extern":
		return foreignOperand{text: foreignPointerKinds[kind]}
	case "conditional":
		return foreignOperand{text: fmt.Sprintf("big ? %s | c.null()", call), ticks: []int{mark}}
	case "match":
		return foreignOperand{text: fmt.Sprintf("mode ? | .Small => c.null() | .Large => %s", call), ticks: []int{mark}}
	case "block":
		return foreignOperand{text: fmt.Sprintf("big ? {\n      inner: c.Ptr = %s\n      inner\n    } | { c.null() }", call), ticks: []int{mark}}
	case "field":
		// A record cannot hold a c.Ptr (OAK-R0305: the type has no
		// established placement), so no call's result has such a field.
		return foreignOperand{absent: true}
	}
	panic("no pointer shape " + shape)
}

// foreignPointerKinds are the pointers a cell needs and the foreign call
// that makes each.
var foreignPointerKinds = map[string]string{
	"zeroed":   `calloc(c.Size(u32(64)), c.Size(u32(1)))`,
	"text":     `strdup(c.String("hello"))`,
	"function": `dlsym(dlopen(c.null(), c.Int(i32(2))), c.String("abs"))`,
	"class":    `objc.objc_class(str_bytes("NSString\0"))`,
	"selector": `objc.objc_sel(str_bytes("alloc\0"))`,
}

// foreignPrelude declares what every cell uses: the log, the producers of
// numbers, and a sum type for the match shape.
const foreignPrelude = `abs: (x: c.Int): c.Int = c.extern("abs")

Dims: type = struct { n: u32, pad: u32 }
Mode: type = Small | Large

tick: (log: [*]u32, mark: u32): () {
  log[0] = log[0] * u32(10) + mark
}

num_call: (log: [*]u32, mark: u32, want: u32): u32 {
  tick(log, mark)
  n: u32 = 0
  while n < want {
    n = n + u32(1)
  }
  n
}

num_leaf: (want: u32): u32 = want

dims: (log: [*]u32, mark: u32, want: u32): Dims {
  tick(log, mark)
  Dims { n: want, pad: u32(0) }
}
`

// foreignBufferHelpers write through a span and read through a view.
const foreignBufferHelpers = `
calloc: (n: c.Size, width: c.Size): c.Ptr = c.extern("calloc")
free: (p: c.Ptr): () = c.extern("free")

fill: (all: [*]u8): () {
  i: u32 = 0
  while i < len(all) {
    all[i] = u8_trunc_u32(i + u32(1))
    i = i + u32(1)
  }
}

total: (all: []u8): u32 {
  sum: u32 = 0
  i: u32 = 0
  while i < len(all) {
    sum = sum + u32(all[i])
    i = i + u32(1)
  }
  sum
}
`

// pointerProducers declares the two producers of one kind of pointer: one
// that leaves its mark and stays a call, and a leaf.
func pointerProducers(kind string) string {
	made := foreignPointerKinds[kind]
	return fmt.Sprintf(`
%[1]s_call: (log: [*]u32, mark: u32): c.Ptr {
  tick(log, mark)
  %[2]s
}

%[1]s_leaf: (): c.Ptr = %[2]s
`, kind, made)
}

// foreignRow is one form and the argument of it a cell writes out.
type foreignRow struct {
	name string
	// declarations are the top-level declarations the row adds to the
	// prelude; setup the statements of main ahead of the operands.
	declarations string
	setup        string
	// operands builds the row's operands in the given shape, in the order
	// they are written.
	operands func(shape string) []foreignOperand
	// body is the statements that use the form with the operands written
	// in, and leave the verdict on the form's value in `ok`.
	body func(args []string) string
	// framework names the framework of a row that needs a module; such a
	// row runs on an arm64 Darwin host only.
	framework string
}

const (
	zeroedPointers   = "\ncalloc: (n: c.Size, width: c.Size): c.Ptr = c.extern(\"calloc\")\n"
	textPointers     = "\nstrdup: (s: c.String): c.Ptr = c.extern(\"strdup\")\n"
	functionPointers = "\ndlopen: (path: c.Ptr, mode: c.Int): c.Ptr = c.extern(\"dlopen\")\ndlsym: (handle: c.Ptr, name: c.String): c.Ptr = c.extern(\"dlsym\")\n"
)

// bufferRows are the three inbound buffer forms with each argument, and
// both, written out.
func bufferRows() []foreignRow {
	forms := []struct{ name, binding, use string }{
		{"c.own", "doc: Buffer[u8] = c.own[u8](%s, %s)", `    fill(span(&doc))
    ok = len(doc) == u32(16) && total(view(&doc)) == u32(136)
    free(c.disown(doc))
`},
		{"c.borrow", "seen: []u8 = c.borrow[u8](%s, %s)", `    ok = len(seen) == u32(16) && total(seen) == u32(0)
`},
		{"c.borrow_mut", "held: [*]u8 = c.borrow_mut[u8](%s, %s)", `    fill(held)
    ok = len(held) == u32(16) && held[0] == u8(1) && held[15] == u8(16)
`},
	}
	var rows []foreignRow
	for _, form := range forms {
		body := func(args []string) string {
			return "  unsafe {\n    " + fmt.Sprintf(form.binding, args[0], args[1]) + "\n" + form.use + "  }\n"
		}
		declarations := foreignBufferHelpers + pointerProducers("zeroed")
		rows = append(rows,
			foreignRow{name: form.name + "/pointer", declarations: declarations, body: body, operands: func(shape string) []foreignOperand {
				return []foreignOperand{pointerOperand(shape, "p", "zeroed", 1), numberOperand("local", "n", 2, 16)}
			}},
			foreignRow{name: form.name + "/count", declarations: declarations, body: body, operands: func(shape string) []foreignOperand {
				return []foreignOperand{pointerOperand("local", "p", "zeroed", 1), numberOperand(shape, "n", 2, 16)}
			}},
			foreignRow{name: form.name + "/both", declarations: declarations, body: body, operands: func(shape string) []foreignOperand {
				return []foreignOperand{pointerOperand(shape, "p", "zeroed", 1), numberOperand(shape, "n", 2, 16)}
			}},
		)
	}
	return rows
}

// pointerRows are the forms that take one pointer.
func pointerRows() []foreignRow {
	return []foreignRow{
		{
			name:         "c.borrow_string/pointer",
			declarations: textPointers + pointerProducers("text"),
			operands: func(shape string) []foreignOperand {
				return []foreignOperand{pointerOperand(shape, "p", "text", 1)}
			},
			body: func(args []string) string {
				return fmt.Sprintf(`  unsafe {
    text: []u8 = c.borrow_string(%s)
    ok = len(text) == u32(5) && text[1] == u8(101)
  }
`, args[0])
			},
		},
		{
			name:         "c.fn_at/pointer",
			declarations: functionPointers + pointerProducers("function"),
			operands: func(shape string) []foreignOperand {
				return []foreignOperand{pointerOperand(shape, "p", "function", 1)}
			},
			body: func(args []string) string {
				return fmt.Sprintf(`  unsafe {
    abs_at: c.Fn[(c.Int) -> c.Int] = c.fn_at(%s)
    ok = i32(abs_at(c.Int(i32(0) - i32(16)))) == i32(16)
  }
`, args[0])
			},
		},
		{
			// A call through the binding is lowered by the binding's name,
			// to a cast and a call (section 2.10.2).
			name:         "c.Fn call/argument",
			declarations: functionPointers + pointerProducers("function"),
			setup:        "  found: c.Ptr = function_leaf()\n",
			operands: func(shape string) []foreignOperand {
				return []foreignOperand{numberOperand(shape, "n", 1, 16)}
			},
			body: func(args []string) string {
				return fmt.Sprintf(`  unsafe {
    abs_at: c.Fn[(c.Int) -> c.Int] = c.fn_at(found)
    ok = i32(abs_at(c.Int(i32_bits_u32(%s)))) == i32(16)
  }
`, args[0])
			},
		},
	}
}

// messageRows are the Objective-C message send with its receiver, its
// selector, both, and a converted argument written out.
func messageRows() []foreignRow {
	const declarations = "\n"
	producers := pointerProducers("class") + pointerProducers("selector")
	const setup = `  init_utf8: c.Ptr = objc.objc_sel(str_bytes("initWithUTF8String:\0"))
  length_sel: c.Ptr = objc.objc_sel(str_bytes("length\0"))
  letters: [4]u8 = [4]u8{ 111, 97, 107, 0 }
  oak: []u8 = view(&letters)
`
	send := func(args []string) string {
		return fmt.Sprintf(`  unsafe {
    fresh: c.Ptr = c.msg_send[() -> c.Ptr](%s, %s)
    made: c.Ptr = c.msg_send[(c.String) -> c.Ptr](fresh, init_utf8, c.cstr(oak))
    ok = u64(c.msg_send[() -> c.UInt64](made, length_sel)) == u64(3)
  }
`, args[0], args[1])
	}
	return []foreignRow{
		{name: "c.msg_send/receiver", framework: "Foundation", declarations: declarations + producers, setup: setup, body: send, operands: func(shape string) []foreignOperand {
			return []foreignOperand{pointerOperand(shape, "recv", "class", 1), pointerOperand("local", "sel", "selector", 2)}
		}},
		{name: "c.msg_send/selector", framework: "Foundation", declarations: declarations + producers, setup: setup, body: send, operands: func(shape string) []foreignOperand {
			return []foreignOperand{pointerOperand("local", "recv", "class", 1), pointerOperand(shape, "sel", "selector", 2)}
		}},
		{name: "c.msg_send/both", framework: "Foundation", declarations: declarations + producers, setup: setup, body: send, operands: func(shape string) []foreignOperand {
			return []foreignOperand{pointerOperand(shape, "recv", "class", 1), pointerOperand(shape, "sel", "selector", 2)}
		}},
		{
			name: "c.msg_send/argument", framework: "Foundation", declarations: declarations,
			setup: `  number_class: c.Ptr = objc.objc_class(str_bytes("NSNumber\0"))
  number_with_int: c.Ptr = objc.objc_sel(str_bytes("numberWithInt:\0"))
  int_value: c.Ptr = objc.objc_sel(str_bytes("intValue\0"))
`,
			operands: func(shape string) []foreignOperand {
				return []foreignOperand{numberOperand(shape, "n", 1, 16)}
			},
			body: func(args []string) string {
				return fmt.Sprintf(`  unsafe {
    boxed: c.Ptr = c.msg_send[(c.Int) -> c.Ptr](number_class, number_with_int, c.Int(i32_bits_u32(%s)))
    ok = i32(c.msg_send[() -> c.Int](boxed, int_value)) == i32(16)
  }
`, args[0])
			},
		},
	}
}

// conversionRows are a `c.T(x)` conversion as the only argument of a
// foreign call, as both arguments, and between two calls.
func conversionRows() []foreignRow {
	owned := func(allocation string) string {
		return allocation + `  unsafe {
    doc: Buffer[u8] = c.own[u8](p, u32(16))
    fill(span(&doc))
    ok = len(doc) == u32(16) && total(view(&doc)) == u32(136)
    free(c.disown(doc))
  }
`
	}
	return []foreignRow{
		{
			name:         "c.Size/alone",
			declarations: foreignBufferHelpers,
			operands: func(shape string) []foreignOperand {
				return []foreignOperand{numberOperand(shape, "n", 1, 16)}
			},
			body: func(args []string) string {
				return owned(fmt.Sprintf("  p: c.Ptr = calloc(c.Size(%s), c.Size(u32(4)))\n", args[0]))
			},
		},
		{
			name:         "c.Size/both",
			declarations: foreignBufferHelpers,
			operands: func(shape string) []foreignOperand {
				return []foreignOperand{numberOperand(shape, "n", 1, 16), numberOperand(shape, "width", 2, 4)}
			},
			body: func(args []string) string {
				return owned(fmt.Sprintf("  p: c.Ptr = calloc(c.Size(%s), c.Size(%s))\n", args[0], args[1]))
			},
		},
		{
			name:         "c.UInt32/between calls",
			declarations: "\npub three: (a: u32, b: c.UInt32, d: u32): u32 = a + u32(b) + d\n",
			operands: func(shape string) []foreignOperand {
				return []foreignOperand{numberOperand("call", "", 1, 1), numberOperand(shape, "n", 2, 16), numberOperand("call", "", 3, 3)}
			},
			body: func(args []string) string {
				return fmt.Sprintf("  got: u32 = three(%s, c.UInt32(%s), %s)\n  ok = got == u32(20)\n", args[0], args[1], args[2])
			},
		},
	}
}

// libraryRows are the instruction functions of the other two libraries the
// emitter lowers by name, between two calls.
func libraryRows() []foreignRow {
	between := func(name, call string, want int) foreignRow {
		return foreignRow{
			name:         name + "/between calls",
			declarations: "\npub three: (a: u32, b: u32, d: u32): u32 = a + b + d\n",
			operands: func(shape string) []foreignOperand {
				return []foreignOperand{numberOperand("call", "", 1, 1), numberOperand(shape, "n", 2, 16), numberOperand("call", "", 3, 3)}
			},
			body: func(args []string) string {
				return fmt.Sprintf("  got: u32 = three(%s, %s(%s), %s)\n  ok = got == u32(%d)\n", args[0], call, args[1], args[2], want)
			},
		}
	}
	return []foreignRow{
		between("arm64.clz32", "arm64.clz32", 1+27+3),
		between("simd.popcount_u32", "simd.popcount_u32", 1+1+3),
	}
}

// atomicRows are the atomic operations with the value, the index of the
// cell, and both written out.
func atomicRows() []foreignRow {
	const cells = "\ncounter: Atomic[u32]\ncells: [4]Atomic[u32]\n"
	value := func(shape string) []foreignOperand {
		return []foreignOperand{numberOperand(shape, "n", 1, 16)}
	}
	return []foreignRow{
		{name: "atomic_store/value", declarations: cells, operands: value, body: func(args []string) string {
			return fmt.Sprintf("  atomic_store_relaxed(counter, %s)\n  ok = atomic_load_relaxed(counter) == u32(16)\n", args[0])
		}},
		{name: "atomic_fetch_add/value", declarations: cells, operands: value, body: func(args []string) string {
			return fmt.Sprintf("  before: u32 = atomic_fetch_add_relaxed(counter, %s)\n  ok = before == u32(0) && atomic_load_relaxed(counter) == u32(16)\n", args[0])
		}},
		{name: "atomic_exchange/value", declarations: cells, operands: value, body: func(args []string) string {
			return fmt.Sprintf("  before: u32 = atomic_exchange_relaxed(counter, %s)\n  ok = before == u32(0) && atomic_load_relaxed(counter) == u32(16)\n", args[0])
		}},
		{
			name: "atomic_compare_exchange/both", declarations: cells,
			operands: func(shape string) []foreignOperand {
				return []foreignOperand{numberOperand(shape, "expected", 1, 0), numberOperand(shape, "desired", 2, 16)}
			},
			body: func(args []string) string {
				return fmt.Sprintf("  seen: u32 = atomic_compare_exchange_relaxed_relaxed(counter, %s, %s)\n  ok = seen == u32(0) && atomic_load_relaxed(counter) == u32(16)\n", args[0], args[1])
			},
		},
		{
			name: "atomic_load/index", declarations: cells,
			setup: "  atomic_store_relaxed(cells[2], u32(16))\n",
			operands: func(shape string) []foreignOperand {
				return []foreignOperand{numberOperand(shape, "slot", 1, 2)}
			},
			body: func(args []string) string {
				return fmt.Sprintf("  got: u32 = atomic_load_relaxed(cells[%s])\n  ok = got == u32(16)\n", args[0])
			},
		},
		{
			name: "atomic_store/index and value", declarations: cells,
			operands: func(shape string) []foreignOperand {
				return []foreignOperand{numberOperand(shape, "slot", 1, 2), numberOperand(shape, "n", 2, 16)}
			},
			body: func(args []string) string {
				return fmt.Sprintf("  atomic_store_relaxed(cells[%s], %s)\n  ok = atomic_load_relaxed(cells[2]) == u32(16)\n", args[0], args[1])
			},
		},
	}
}

// rewrittenRows are the forms with a type argument that the checker
// rewrites to a plain name before the emitter sees them: the layout
// queries and a generic call. The type argument is no expression, so the
// shape is written at the sibling.
func rewrittenRows() []foreignRow {
	beside := func(name, query string, want int) foreignRow {
		return foreignRow{
			name:         name + "/beside",
			declarations: "\npub pair: (a: u32, b: u32): u32 = a * u32(100) + b\n",
			operands: func(shape string) []foreignOperand {
				return []foreignOperand{numberOperand(shape, "n", 1, 16)}
			},
			body: func(args []string) string {
				return fmt.Sprintf("  got: u32 = pair(%s, %s)\n  ok = got == u32(%d)\n", query, args[0], want*100+16)
			},
		}
	}
	return []foreignRow{
		beside("size_of[T]()", "size_of[Dims]()", 8),
		beside("align_of[T]()", "align_of[Dims]()", 4),
		beside("offset_of[T](f)", "offset_of[Dims](pad)", 4),
		{
			name:         "f[T](a, b)/both",
			declarations: "\npick[T]: (a: T, b: T): T = a < b ? a | b\n",
			operands: func(shape string) []foreignOperand {
				return []foreignOperand{numberOperand(shape, "a", 1, 16), numberOperand(shape, "b", 2, 20)}
			},
			body: func(args []string) string {
				return fmt.Sprintf("  got: u32 = pick[u32](%s, %s)\n  ok = got == u32(16)\n", args[0], args[1])
			},
		},
	}
}

// foreignCell is one program of the sweep.
type foreignCell struct {
	name      string
	source    string
	framework string
}

// foreignCells crosses every row with every shape.
func foreignCells() []foreignCell {
	var rows []foreignRow
	rows = append(rows, bufferRows()...)
	rows = append(rows, pointerRows()...)
	rows = append(rows, messageRows()...)
	rows = append(rows, conversionRows()...)
	rows = append(rows, libraryRows()...)
	rows = append(rows, atomicRows()...)
	rows = append(rows, rewrittenRows()...)
	var cells []foreignCell
	for _, row := range rows {
		for _, shape := range foreignShapes {
			if cell, ok := row.cell(shape); ok {
				cells = append(cells, cell)
			}
		}
	}
	// The receiver of a send is another send: `[[NSString alloc]
	// initWithUTF8String:]`, the way the forms are meant to be written.
	nested := messageRows()[0]
	cells = append(cells, foreignCell{name: "c.msg_send/receiver/send", framework: nested.framework, source: foreignProgram(nested, nil, `  unsafe {
    made: c.Ptr = c.msg_send[(c.String) -> c.Ptr](c.msg_send[() -> c.Ptr](class_call(span(&log), u32(1)), selector_call(span(&log), u32(2))), init_utf8, c.cstr(oak))
    ok = u64(c.msg_send[() -> c.UInt64](made, length_sel)) == u64(3)
  }
`, 12)})
	return cells
}

// cell writes the row's program for one shape; ok is false where the
// checker has no expression of that shape for an operand.
func (row foreignRow) cell(shape string) (foreignCell, bool) {
	operands := row.operands(shape)
	var bound []string
	var args []string
	var ticks []int
	for _, operand := range operands {
		if operand.absent {
			return foreignCell{}, false
		}
		if operand.bound != "" {
			// Bound first: its marks come ahead of every operand that is
			// written at the form.
			bound = append(bound, operand.bound)
			ticks = append(ticks, operand.ticks...)
		}
		args = append(args, operand.text)
	}
	for _, operand := range operands {
		if operand.bound == "" {
			ticks = append(ticks, operand.ticks...)
		}
	}
	order := 0
	for _, mark := range ticks {
		order = order*10 + mark
	}
	return foreignCell{
		name:      row.name + "/" + shape,
		framework: row.framework,
		source:    foreignProgram(row, bound, row.body(args), order),
	}, true
}

// foreignProgram assembles a cell: 7 when the form's value is right and
// the log holds order; 3 when only the value is right, which is an
// operand that ran twice or out of turn; 2 otherwise.
func foreignProgram(row foreignRow, bound []string, body string, order int) string {
	var source strings.Builder
	if row.framework != "" {
		source.WriteString("package main\nimport(\"objc\")\n\n")
	}
	source.WriteString(foreignPrelude)
	source.WriteString(row.declarations)
	source.WriteString("\nmain: (): i32 {\n  log: [1]u32\n  big: Bool = true\n  mode: Mode = Mode.Large\n  ok: Bool = false\n")
	source.WriteString(row.setup)
	for _, statement := range bound {
		source.WriteString(statement)
	}
	source.WriteString(body)
	fmt.Fprintf(&source, "  ok ? (log[0] == u32(%d) ? 7 | 3) | 2\n}\n", order)
	return source.String()
}

// TestForeignFormsTakeEveryArgumentShape is the sweep. The cell names are
// the rows and columns of the table in the pull request that fixed the
// lane; with OAK_FOREIGN_ARGUMENT_CELLS set to a directory the test also
// writes each cell there (a file, or a module directory for a cell that
// needs a framework), for the lanes a test of this package does not
// drive: `oak vet` and `oak build` at each `--opt`.
func TestForeignFormsTakeEveryArgumentShape(t *testing.T) {
	dump := os.Getenv("OAK_FOREIGN_ARGUMENT_CELLS")
	for _, cell := range foreignCells() {
		t.Run(cell.name, func(t *testing.T) {
			t.Parallel()
			manifest := "module example.com/cell\noak 0.1.0\n"
			if cell.framework != "" {
				manifest += "framework " + cell.framework + "\n"
			}
			if dump != "" {
				name := strings.NewReplacer("/", "-", " ", "_", "[", "", "]", "", "(", "", ")", "", ",", "").Replace(cell.name)
				if cell.framework == "" {
					if err := os.WriteFile(filepath.Join(dump, name+".oak"), []byte(cell.source), 0o644); err != nil {
						t.Fatal(err)
					}
				} else {
					dir := filepath.Join(dump, name)
					if err := os.MkdirAll(dir, 0o755); err != nil {
						t.Fatal(err)
					}
					for file, text := range map[string]string{"oak.mod": manifest, "main.oak": cell.source} {
						if err := os.WriteFile(filepath.Join(dir, file), []byte(text), 0o644); err != nil {
							t.Fatal(err)
						}
					}
				}
			}
			if cell.framework != "" {
				skipWithoutObjC(t)
				root := writeModule(t, map[string]string{"oak.mod": manifest, "main.oak": cell.source})
				if code := buildLinkedAndRun(t, New().WithPackageDir(root)); code != 7 {
					t.Fatalf("exit = %d, want 7\n%s", code, cell.source)
				}
				return
			}
			_, code, abnormal := buildAndRunFrom(t, "cell", New().WithSource("cell.oak", cell.source))
			if abnormal || code != 7 {
				t.Fatalf("exit = %d, abnormal %t, want 7\n%s", code, abnormal, cell.source)
			}
		})
	}
}

// The helper `c.borrow_string` is lowered to is the emitter's name under
// the prefix every Oak function takes, so a function of the program that
// is called `borrow_string` keeps another C name and both are called.
func TestBorrowStringHelperLeavesTheProgramItsName(t *testing.T) {
	const program = `strdup: (s: c.String): c.Ptr = c.extern("strdup")
free: (p: c.Ptr): () = c.extern("free")

borrow_string: (n: u32): u32 = n + u32(2)

main: (): i32 {
  p: c.Ptr = strdup(c.String("hello"))
  n: u32 = 0
  unsafe {
    text: []u8 = c.borrow_string(p)
    n = borrow_string(len(text))
  }
  free(p)
  n == u32(7) ? 7 | 2
}
`
	_, code, abnormal := buildAndRunFrom(t, "helper", New().WithSource("helper.oak", program))
	if abnormal || code != 7 {
		t.Fatalf("exit = %d, abnormal %t, want 7\n%s", code, abnormal, program)
	}
}

// A conversion that is held is held in the C type it converts to, for
// every row of the conversion table (docs/spec/92-ffi.md section 2.2):
// with a call inside the conversion and a call after it, both are
// evaluated ahead of the statement, and the temporary of the first is a
// `size_t`, an `int8_t`, a `double`. The program converts back where the
// table has an inverse, and checks the value and the order of the calls.
func TestHeldConversionHasItsCType(t *testing.T) {
	for _, conversion := range []struct{ member, operand, five string }{
		{"Int8", "i8", "5"}, {"Int16", "i16", "5"}, {"Int32", "i32", "5"}, {"Int64", "i64", "5"},
		{"UInt8", "u8", "5"}, {"UInt16", "u16", "5"}, {"UInt32", "u32", "5"}, {"UInt64", "u64", "5"},
		{"Char", "u8", "5"}, {"Int", "i32", "5"}, {"UInt", "u32", "5"}, {"Size", "u32", "5"},
		{"Float", "f32", "5.0"}, {"Double", "f64", "5.0"},
	} {
		t.Run("c."+conversion.member, func(t *testing.T) {
			t.Parallel()
			// `c.Size` has no conversion back; its consumer answers the
			// other argument.
			back, want := conversion.operand+"(a)", "five"
			if conversion.member == "Size" {
				back, want = "b", "u32(2)"
			}
			program := fmt.Sprintf(`tick: (log: [*]u32, mark: u32): u32 {
  log[0] = log[0] * u32(10) + mark
  mark
}

make: (log: [*]u32): %[2]s {
  _ = tick(log, u32(1))
  made: %[2]s = %[3]s
  made
}

pub take: (a: c.%[1]s, b: u32): %[2]s = %[4]s

main: (): i32 {
  log: [1]u32
  five: %[2]s = %[3]s
  got: %[2]s = take(c.%[1]s(make(span(&log))), tick(span(&log), u32(2)))
  got == %[5]s ? (log[0] == u32(12) ? 7 | 3) | 2
}
`, conversion.member, conversion.operand, conversion.five, back, want)
			_, code, abnormal := buildAndRunFrom(t, "conversion", New().WithSource("conversion.oak", program))
			if abnormal || code != 7 {
				t.Fatalf("exit = %d, abnormal %t, want 7\n%s", code, abnormal, program)
			}
		})
	}
}
