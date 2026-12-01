package evaluator

import (
	"math"
	"strconv"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/object"
)

// evalBorrowInvocation realizes view(&owner), span(&owner), and
// subslice(v, start, n) over the interpreter's arrays
// (docs/spec/50-borrowing.md). subslice admits start <= len and
// n <= len - start — compared without adding, exactly the backend helper —
// and derives a window of the same mutability class over the same storage.
func evalBorrowInvocation(name string, call *ast.InvocationExpression, env *object.Environment) (object.Object, bool) {
	args := call.Arguments
	switch name {
	case "view", "span":
		if len(args) != 1 {
			return newError("%s expects one owned array", name), true
		}
		operand := args[0]
		if prefix, isPrefix := operand.(*ast.PrefixExpression); isPrefix && prefix.Operator == "&" {
			operand = prefix.Right
		}
		owner := Eval(operand, env)
		if isAbrupt(owner) {
			return owner, true
		}
		if _, named := args[0].(*ast.Identifier); named && name == "view" {
			if span, ok := owner.(*object.View); ok && span.Writable {
				view := *span
				view.Writable = false
				return &view, true
			}
		}
		array, isArray := owner.(*object.Array)
		if !isArray {
			return newError("%s requires an owned array, got %s", name, owner.Type()), true
		}
		return &object.View{Array: array, Start: 0, Len: len(array.Elements), Writable: name == "span"}, true
	case "view_as":
		// The scalar view of a view of records (docs/spec/50-borrowing.md
		// section 8d): the fields of every record in declaration order,
		// fixed-array fields spliced. The owner cannot be written while the
		// view lives, so a copy is the same view.
		if len(args) != 1 {
			return newError("view_as expects one view of records"), true
		}
		source := Eval(args[0], env)
		if isAbrupt(source) {
			return source, true
		}
		view, isView := literalView(source)
		if !isView {
			return newError("view_as requires a view, got %s", source.Type()), true
		}
		declaredOrder, factor := env.ScalarViewLayout(call)
		if view.Len > 0 && factor == 0 {
			// In the unchecked interpreter, recover the row width from the
			// first value. Checked casts use the type's fixed field extents.
			row, ok := view.Array.Elements[view.Start].(*object.Record)
			if !ok {
				return newError("view_as requires a view of records"), true
			}
			for _, name := range row.Order {
				if field, ok := row.Fields[name].(*object.Array); ok {
					factor += int64(len(field.Elements))
				} else {
					factor++
				}
			}
		}
		if view.Len > 0 && factor > math.MaxUint32/int64(view.Len) {
			return newError("view_as scalar length exceeds u32"), true
		}
		flat := &object.Array{}
		for i := 0; i < view.Len; i++ {
			record, isRecord := view.Array.Elements[view.Start+i].(*object.Record)
			if !isRecord {
				return newError("view_as requires a view of records, got %s", view.Array.Elements[view.Start+i].Type()), true
			}
			order := declaredOrder
			if order == nil {
				order = record.Order // the unchecked interpreter uses the constructed value
			}
			for _, name := range order {
				switch field := record.Fields[name].(type) {
				case *object.Array:
					flat.Elements = append(flat.Elements, field.Elements...)
				default:
					flat.Elements = append(flat.Elements, field)
				}
			}
		}
		return &object.View{Array: flat, Start: 0, Len: len(flat.Elements), Writable: false}, true
	case "span_as":
		return newError("span_as requires the native backend; the interpreter cannot alias a record's storage as scalars"), true
	case "subslice":
		if len(args) != 3 {
			return newError("subslice expects (view, start, len)"), true
		}
		source := Eval(args[0], env)
		if isAbrupt(source) {
			return source, true
		}
		view, isView := literalView(source)
		if !isView {
			return newError("subslice requires a view or span, got %s", source.Type()), true
		}
		startObj := Eval(args[1], env)
		if isAbrupt(startObj) {
			return startObj, true
		}
		countObj := Eval(args[2], env)
		if isAbrupt(countObj) {
			return countObj, true
		}
		start, okS := sequenceBound(startObj)
		count, okN := sequenceBound(countObj)
		if !okS || !okN {
			return newError("subslice bounds must be non-negative integers"), true
		}
		if start > uint64(view.Len) || count > uint64(view.Len)-start {
			return newError("subslice out of range: start %s, len %s over a %d-element %s", startObj.Inspect(), countObj.Inspect(), view.Len, view.Type()), true
		}
		return &object.View{Array: view.Array, Start: view.Start + int(start), Len: int(count), Writable: view.Writable}, true
	}
	return nil, false
}

// window is the element storage a builtin operates on: an owned array
// whole, or the elements a view/span selects. Builtins that take []T or
// [*]T (is_valid_utf8, simd loads and stores, get) go through it so that
// borrowed windows and owned arrays are one case.
type window struct {
	array    *object.Array
	start    int
	length   int
	writable bool
}

func elementWindow(obj object.Object) (window, bool) {
	switch v := obj.(type) {
	case *object.Array:
		return window{array: v, start: 0, length: len(v.Elements), writable: true}, true
	case *object.View:
		return window{array: v.Array, start: v.Start, length: v.Len, writable: v.Writable}, true
	}
	return window{}, false
}

func (w window) get(i int) object.Object        { return w.array.Elements[w.start+i] }
func (w window) set(i int, value object.Object) { w.array.Elements[w.start+i] = value }

// bytes reads the window as byte values; false when an element is not a byte.
func (w window) bytes() ([]byte, bool) {
	out := make([]byte, 0, w.length)
	for i := 0; i < w.length; i++ {
		integer, ok := w.get(i).(*object.Integer)
		if !ok || integer.Value < 0 || integer.Value > 255 {
			return nil, false
		}
		out = append(out, byte(integer.Value))
	}
	return out, true
}

// sequenceBound projects an integer onto the range used by sequence guards.
// A high u128 word maps to a sentinel above every representable length.
// Signed negatives also exceed the maximum length when read as u64.
func sequenceBound(value object.Object) (uint64, bool) {
	switch n := value.(type) {
	case *object.Integer:
		return uint64(n.Value), true
	case *object.U128:
		if n.Hi != 0 {
			return math.MaxUint64, true
		}
		return n.Lo, true
	default:
		return 0, false
	}
}

// evalSliceExpression realizes v[lo:hi] over an owned array or a view: a
// window [lo, hi) with 0 <= lo <= hi <= len, sharing the source's storage.
// Read-only versus writable is the declared type's business, enforced by
// the type checker; the interpreter keeps the source's class (an owned
// array's slice is writable).
func evalSliceExpression(expr *ast.SliceExpression, env *object.Environment) object.Object {
	source := Eval(expr.Seq, env)
	if isAbrupt(source) {
		return source
	}
	var array *object.Array
	base, length := 0, 0
	writable := true
	switch s := source.(type) {
	case *object.Array:
		array, length = s, len(s.Elements)
	case *object.View:
		array, base, length, writable = s.Array, s.Start, s.Len, s.Writable
	default:
		return newError("slice requires an array, view, or span, got %s", source.Type())
	}
	lo, hi := uint64(0), uint64(length)
	var lowValue, highValue object.Object
	var ok bool
	if expr.Low != nil {
		lowValue = Eval(expr.Low, env)
		if isAbrupt(lowValue) {
			return lowValue
		}
		if lo, ok = sequenceBound(lowValue); !ok {
			return newError("slice bound must be an integer, got %s", lowValue.Type())
		}
	}
	if expr.High != nil {
		highValue = Eval(expr.High, env)
		if isAbrupt(highValue) {
			return highValue
		}
		if hi, ok = sequenceBound(highValue); !ok {
			return newError("slice bound must be an integer, got %s", highValue.Type())
		}
	}
	if hi < lo || hi > uint64(length) {
		lowText, highText := "0", strconv.Itoa(length)
		if lowValue != nil {
			lowText = lowValue.Inspect()
		}
		if highValue != nil {
			highText = highValue.Inspect()
		}
		return newError("slice out of range: [%s:%s] over %d elements", lowText, highText, length)
	}
	return &object.View{Array: array, Start: base + int(lo), Len: int(hi - lo), Writable: writable}
}

// literalView is the view or span an operand of a derivation denotes. A
// view or a span is itself. An array is one where the checker typed an
// array literal as a view or a span: an argument
// (`frame([1, 2, 3, 4], 1)`) or a binding (`v: []u8 = [1, 2, 3, 4]`). The
// literal is its own storage, all of it, which is the view the compiled
// lanes build of it (docs/spec/90-backend.md section 6a). The interpreter
// keeps the array as the value, since an index and `len` read either; a
// derivation asked for a view and refused it, so a session stopped on a
// program a build runs. The window is writable as a slice of an array is
// (evalSliceExpression): the checker has already refused a store through
// what it typed as a view.
func literalView(source object.Object) (*object.View, bool) {
	switch value := source.(type) {
	case *object.View:
		return value, true
	case *object.Array:
		return &object.View{Array: value, Start: 0, Len: len(value.Elements), Writable: true}, true
	}
	return nil, false
}
