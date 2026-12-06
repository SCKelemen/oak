package compiler

// Reflective syntax-tree utilities shared by the standard-library loader
// (token stamping) — generic-function specialization itself lives in the
// type checker (typechecker/genericfn.go), the single resolution authority.

import (
	"reflect"
	"sort"

	"github.com/SCKelemen/oak/ast"
)

// ASTs are trees of exported syntax data. Clone interface/map/slice members too:
// separate instantiations must never mutate a shared template or each other.
func cloneSyntax(v reflect.Value) reflect.Value {
	return cloneSyntaxGraph(v, nil)
}

// A validation copy must preserve shared nodes (for example record fields)
// and relate each original call to the exact node its checker resolved.
func cloneSyntaxGraph(v reflect.Value, copies map[any]reflect.Value) reflect.Value {
	switch v.Kind() {
	case reflect.Pointer:
		return cloneSyntaxPointer(v, copies)
	case reflect.Interface, reflect.Struct, reflect.Slice, reflect.Map:
		if v.Kind() == reflect.Struct && !syntaxHasReferences(v.Type()) {
			return v
		}
		out := reflect.New(v.Type()).Elem()
		out.Set(v)
		cloneSyntaxReferences(out, copies)
		return out
	default:
		return v
	}
}

func cloneSyntaxPointer(v reflect.Value, copies map[any]reflect.Value) reflect.Value {
	if v.IsNil() {
		return reflect.Zero(v.Type())
	}
	if copies != nil {
		if existing, found := copies[v.Interface()]; found {
			return existing
		}
	}
	out := reflect.New(v.Type().Elem())
	if copies != nil {
		copies[v.Interface()] = out
	}
	out.Elem().Set(v.Elem())
	cloneSyntaxReferences(out.Elem(), copies)
	return out
}

// The destination already holds the source's scalar fields. Replace its
// mutable references in place, allocating each pointed-to struct only once.
func cloneSyntaxReferences(dst reflect.Value, copies map[any]reflect.Value) {
	switch dst.Kind() {
	case reflect.Interface:
		if !dst.IsNil() {
			dst.Set(cloneSyntaxGraph(dst.Elem(), copies))
		}
	case reflect.Pointer:
		dst.Set(cloneSyntaxPointer(dst, copies))
	case reflect.Struct:
		// A record literal's two views of a field's value take one copy
		// of it (compiler/record_fields.go).
		literal, isLiteral := recordLiteralAt(dst)
		for _, i := range syntaxFields(dst.Type()) {
			if isLiteral && (i == recordFieldsIndex || i == recordOrderIndex) {
				continue
			}
			cloneSyntaxReferences(dst.Field(i), copies)
		}
		if isLiteral {
			cloneRecordFields(literal, copies)
		}
	case reflect.Slice:
		if dst.IsNil() {
			return
		}
		out := reflect.MakeSlice(dst.Type(), dst.Len(), dst.Len())
		reflect.Copy(out, dst)
		dst.Set(out)
		if syntaxHasReferences(out.Type().Elem()) {
			for i := 0; i < out.Len(); i++ {
				cloneSyntaxReferences(out.Index(i), copies)
			}
		}
	case reflect.Map:
		if dst.IsNil() {
			return
		}
		out := reflect.MakeMapWithSize(dst.Type(), dst.Len())
		iter := dst.MapRange()
		for iter.Next() {
			out.SetMapIndex(iter.Key(), cloneSyntaxGraph(iter.Value(), copies))
		}
		dst.Set(out)
	}
}

// Visit expression slots before their children. Member names after '.' are
// labels, not variable/type references. Map order is sorted for determinism.
func transformSyntax(v reflect.Value, visit func(ast.Expression) (ast.Expression, error)) error {
	if !v.IsValid() {
		return nil
	}
	switch v.Kind() {
	case reflect.Interface:
		if v.IsNil() {
			return nil
		}
		if e, ok := v.Interface().(ast.Expression); ok {
			replacement, err := visit(e)
			if err != nil {
				return err
			}
			value := reflect.ValueOf(replacement)
			// Visitors usually retain the node. Compare with the slot after
			// the visit: a callback may also have rebound it. Pointer identity
			// includes the dynamic type, even for typed nils.
			if !value.IsValid() {
				v.Set(reflect.Zero(v.Type()))
				return nil
			}
			if value.Kind() != reflect.Pointer || v.Interface() != replacement || !v.CanSet() {
				v.Set(value)
			}
		}
		return transformSyntax(v.Elem(), visit)
	case reflect.Pointer:
		if v.IsNil() {
			return nil
		}
		if index, ok := v.Interface().(*ast.IndexExpression); ok && index.Dot {
			return transformSyntax(reflect.ValueOf(&index.Left).Elem(), visit)
		}
		return transformSyntax(v.Elem(), visit)
	case reflect.Struct:
		// A replacement of a record literal's field is made once, and
		// stands in both views (compiler/record_fields.go).
		if literal, isLiteral := recordLiteralAt(v); isLiteral {
			return transformRecordLiteral(literal, v, visit)
		}
		for _, i := range syntaxFields(v.Type()) {
			if err := transformSyntax(v.Field(i), visit); err != nil {
				return err
			}
		}
	case reflect.Slice:
		for i := 0; i < v.Len(); i++ {
			if err := transformSyntax(v.Index(i), visit); err != nil {
				return err
			}
		}
	case reflect.Map:
		if v.Len() == 0 {
			return nil
		}
		// AST expression maps have string keys. Sorting avoids randomized discovery
		// order changing specialization order and generated output.
		// The keys of a map are distinct, so the order is the same one
		// whichever sort gives it. An insertion sort here compared the
		// fields of a record of 20,000 two hundred million times, once for
		// each pass that walks the tree.
		keys := v.MapKeys()
		sort.Slice(keys, func(i, j int) bool { return keys[i].String() < keys[j].String() })
		for _, key := range keys {
			value := reflect.New(v.Type().Elem()).Elem()
			value.Set(v.MapIndex(key))
			if err := transformSyntax(value, visit); err != nil {
				return err
			}
			v.SetMapIndex(key, value)
		}
	}
	return nil
}
