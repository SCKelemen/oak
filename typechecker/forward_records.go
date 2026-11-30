package typechecker

// A record named before it is declared (docs/spec/40-records.md section
// 13a).
//
// Type declarations are checked in dependency order, so a declaration that
// names an earlier one holds that type. Records that name themselves or
// each other where they do not store one another, behind a view, a span, a
// Buffer or a function type, cannot be ordered: the field's type is
// written while the record it names has no type yet, and what the field
// holds is the name.
//
//	Node: type = struct { value: u8, kids: []Node }
//
// The name used to stay a name. Reading the field gave a type that printed
// as the record and was none: `weight(n.kids[0])` was "expected Node, got
// Node (a type name with no declaration)", and a literal's `kids` could
// not be given a view of nodes.
//
// The stored type keeps the name, so no type contains itself and every
// walk over a type ends. The name is resolved where a stored type is read:
// each expression's type and each expected type (checkExpressionContext),
// both sides of an assignability decision (isAssignable) and a variant's
// payload (instantiatedVariantPayload) pass through declaredRecords, which
// puts the declared record in the name's place. What an expression has is
// then the record, with its fields, for the checker, the borrow checker and
// the backends alike.
//
// Only a name behind a pointer is left this way. What a declaration stores
// is declared before it (recursive_types.go orderTypeDeclarations), so a
// field or a payload held by value has its type from the start, and an
// analysis that asks what a value stores finds it. The two that decide
// which values carry a borrow resolve a name all the same
// (borrow_storage.go), because an order that cannot be found, among
// declarations that store each other, is an error the checker reports and
// then checks on.

// forwardRecords is what the resolution of such names keeps.
type forwardRecords struct {
	// named are the names a type expression used before any type was
	// declared under them.
	named map[string]bool
	// records are those of them that a record was declared under, by name.
	records map[string]*RecordType
	// instances are the references by name to an instance of a generic
	// record that the instance's own field holds (mono.go
	// recordInstanceReference). A name the program writes that is spelled
	// like an instance's symbol is not one of them.
	instances map[*ADTType]bool
}

// noteNamedBeforeDeclared records a name that a type expression resolved
// to no declared type, while the type declarations are being checked: only
// a declaration can come before the declaration it names. A type
// expression read afterwards names what is declared, and it may be read
// from several goroutines at once (the prover resolves the parameter types
// of the theorems it explores together), so nothing is written then.
func (tc *TypeChecker) noteNamedBeforeDeclared(name string) {
	if !tc.sums.declaring {
		return
	}
	if tc.forward.named == nil {
		tc.forward.named = make(map[string]bool)
	}
	tc.forward.named[name] = true
}

// noteInstanceReference records a reference by name to an instance of a
// generic record.
func (tc *TypeChecker) noteInstanceReference(reference *ADTType) {
	if tc.forward.instances == nil {
		tc.forward.instances = make(map[*ADTType]bool)
	}
	tc.forward.instances[reference] = true
}

// resolveForwardRecords ends the checking of type declarations: every
// name that was used before its declaration and that a record now has is
// that record from here on.
func (tc *TypeChecker) resolveForwardRecords() {
	for name := range tc.forward.named {
		declared, ok := tc.env.GetType(name)
		if !ok {
			continue
		}
		record, isRecord := declared.(*RecordType)
		if !isRecord || record.Name != name {
			continue
		}
		if tc.forward.records == nil {
			tc.forward.records = make(map[string]*RecordType)
		}
		tc.forward.records[name] = record
	}
}

// forwardRecord is the record that name stands for when it was written
// before the record was declared, and nil for any other name: a sum, a
// type parameter, a name with no declaration.
func (tc *TypeChecker) forwardRecord(name *ADTType) *RecordType {
	if name == nil {
		return nil
	}
	if record := tc.forward.records[name.Name]; record != nil {
		return record
	}
	if tc.forward.instances[name] {
		return tc.recordInstantiationCache[name.Name]
	}
	return nil
}

// declaredRecords is typ with each name of a record that was declared
// after the name was written replaced by that record. It does not look
// inside a named record, whose own fields keep their names, so it ends on
// a record that names itself. A type with no such name is returned as it
// is.
func (tc *TypeChecker) declaredRecords(typ Type) Type {
	if len(tc.forward.records) == 0 && len(tc.forward.instances) == 0 {
		return typ
	}
	return tc.withDeclaredRecords(typ)
}

func (tc *TypeChecker) withDeclaredRecords(typ Type) Type {
	switch t := typ.(type) {
	case *ADTType:
		if record := tc.forwardRecord(t); record != nil {
			return record
		}
	case *ArrayType:
		if t == nil {
			return typ
		}
		if element := tc.withDeclaredRecords(t.ElementType); element != t.ElementType {
			resolved := *t
			resolved.ElementType = element
			return &resolved
		}
	case *FunctionType:
		if t == nil {
			return typ
		}
		parameters, changed := tc.listWithDeclaredRecords(t.Parameters)
		result := tc.withDeclaredRecords(t.ReturnType)
		if changed || result != t.ReturnType {
			resolved := *t
			resolved.Parameters, resolved.ReturnType = parameters, result
			return &resolved
		}
	case *GenericType:
		if t == nil {
			return typ
		}
		if arguments, changed := tc.listWithDeclaredRecords(t.TypeArgs); changed {
			resolved := *t
			resolved.TypeArgs = arguments
			return &resolved
		}
	case *NarrowedADTVariantType:
		if t == nil {
			return typ
		}
		if arguments, changed := tc.listWithDeclaredRecords(t.TypeArgs); changed {
			resolved := *t
			resolved.TypeArgs = arguments
			return &resolved
		}
	case *BufferType:
		if t == nil {
			return typ
		}
		if element := tc.withDeclaredRecords(t.Element); element != t.Element {
			resolved := *t
			resolved.Element = element
			return &resolved
		}
	case *UnionType:
		if t == nil {
			return typ
		}
		if members, changed := tc.listWithDeclaredRecords(t.Types); changed {
			resolved := *t
			resolved.Types = members
			return &resolved
		}
	case *IntersectionType:
		if t == nil {
			return typ
		}
		if members, changed := tc.listWithDeclaredRecords(t.Types); changed {
			resolved := *t
			resolved.Types = members
			return &resolved
		}
	case *RecordType:
		// A named record is the end of the walk. An anonymous shape is its
		// fields.
		if t == nil || t.Name != "" {
			return typ
		}
		var fields map[string]Type
		for name, field := range t.Fields {
			resolvedField := tc.withDeclaredRecords(field)
			if resolvedField == field {
				continue
			}
			if fields == nil {
				fields = make(map[string]Type, len(t.Fields))
				for other, kept := range t.Fields {
					fields[other] = kept
				}
			}
			fields[name] = resolvedField
		}
		if fields != nil {
			resolved := *t
			resolved.Fields = fields
			return &resolved
		}
	}
	return typ
}

// listWithDeclaredRecords is withDeclaredRecords over a list, which is
// copied only when a member changes.
func (tc *TypeChecker) listWithDeclaredRecords(types []Type) ([]Type, bool) {
	var resolved []Type
	for i, member := range types {
		with := tc.withDeclaredRecords(member)
		if with == member {
			continue
		}
		if resolved == nil {
			resolved = append([]Type(nil), types...)
		}
		resolved[i] = with
	}
	if resolved == nil {
		return types, false
	}
	return resolved, true
}
