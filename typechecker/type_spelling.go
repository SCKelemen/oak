package typechecker

// Type spellings in diagnostics (docs/spec/15-diagnostics.md §4).
//
// A message that names two types says that they differ, so it must not
// spell them alike. Two different types can share a spelling: an instance
// of a generic record is spelled by its symbol (Box[u8] is Box_u8), and so
// is a type position that writes Box_u8 where nothing declares that name;
// two type parameters of different declarations are both T; an open and a
// closed record shape list the same fields. Whenever one diagnostic names
// types that are different and spelled alike, each is qualified by what
// tells it apart. "Different" is the closed identity judgment
// (latticeAtomIdentical), never a comparison of spellings.

import (
	"fmt"
	"slices"
	"strings"
)

// distinctSpellings prepares the format arguments of one diagnostic: every
// type that shares its spelling with a different type among them is
// replaced by its qualified spelling. Other arguments, and the arguments
// of a diagnostic with no such pair, are returned as they are.
func (tc *TypeChecker) distinctSpellings(args []interface{}) []interface{} {
	// Two declared records that one message tells apart are named by
	// their declarations (value_types.go).
	args = declaredRecordSpellings(args)
	var types []Type
	var positions []int
	for i, arg := range args {
		if typ, isType := arg.(Type); isType {
			types = append(types, typ)
			positions = append(positions, i)
		}
	}
	if len(types) < 2 {
		return args
	}
	spellings, qualified := tc.spellTypes(types)
	if !qualified {
		return args
	}
	out := slices.Clone(args)
	for k, position := range positions {
		out[position] = spellings[k]
	}
	return out
}

// spellPair spells two types that one message names, for a diagnostic
// whose text is formatted before it is added.
func (tc *TypeChecker) spellPair(first, second Type) (string, string) {
	spellings, _ := tc.spellTypes([]Type{first, second})
	return spellings[0], spellings[1]
}

// spellTypes returns the spelling of each type as one diagnostic prints
// it, and whether any was qualified. Types that are identical keep one
// spelling; different types never share one.
func (tc *TypeChecker) spellTypes(types []Type) ([]string, bool) {
	spellings := make([]string, len(types))
	for i, typ := range types {
		spellings[i] = fmt.Sprint(typ)
	}
	qualified := false
	done := make([]bool, len(types))
	for i := range types {
		if done[i] {
			continue
		}
		// The types spelled like types[i], split into the different types
		// among them, in order of appearance.
		plain := spellings[i]
		var classes [][]int
		for j := i; j < len(types); j++ {
			if done[j] || spellings[j] != plain {
				continue
			}
			done[j] = true
			placed := false
			for c, members := range classes {
				if latticeAtomIdentical(types[members[0]], types[j]) {
					classes[c] = append(members, j)
					placed = true
					break
				}
			}
			if !placed {
				classes = append(classes, []int{j})
			}
		}
		if len(classes) < 2 {
			continue
		}
		qualified = true
		texts := make([]string, len(classes))
		distinct := true
		for c, members := range classes {
			texts[c] = plain
			if origin := tc.spellingOrigin(types[members[0]], plain); origin != "" {
				texts[c] = plain + " (" + origin + ")"
			}
			distinct = distinct && !slices.Contains(texts[:c], texts[c])
		}
		for c, members := range classes {
			if !distinct {
				// Nothing nameable tells them apart (two type parameters
				// called T): say that they are different types.
				texts[c] = fmt.Sprintf("%s (type %d of the %d spelled this way)", plain, c+1, len(classes))
			}
			for _, member := range members {
				spellings[member] = texts[c]
			}
		}
	}
	return spellings, qualified
}

// spellingOrigin says where the names inside a type come from, for the
// names whose origin is not their spelling: an instance of a generic
// record, and a name that no declaration introduces. whole is the type's
// plain spelling; a note about the whole type does not repeat it.
func (tc *TypeChecker) spellingOrigin(root Type, whole string) string {
	var notes []string
	note := func(name, origin string) {
		if name != whole {
			origin = name + " is " + origin
		}
		if !slices.Contains(notes, origin) {
			notes = append(notes, origin)
		}
	}
	var visit func(typ Type)
	visitAll := func(types []Type) {
		for _, typ := range types {
			visit(typ)
		}
	}
	visit = func(typ Type) {
		switch t := typ.(type) {
		case *RecordType:
			if t == nil {
				return
			}
			if t.Struct && t.Name != "" {
				if instance, isInstance := tc.recordInstantiationArgs[t.Name]; isInstance {
					note(t.Name, "the instance "+tc.instanceSpelling(instance))
				}
				return
			}
			for _, field := range t.orderedFieldNames() {
				visit(t.Fields[field])
			}
		case *ADTType:
			if t != nil && tc.adtTypes[t.Name] == nil {
				note(t.Name, "a type name with no declaration")
			}
		case *ArrayType:
			if t != nil {
				visit(t.ElementType)
			}
		case *FunctionType:
			if t != nil {
				visitAll(t.Parameters)
				visit(t.ReturnType)
			}
		case *GenericType:
			if t != nil {
				visitAll(t.TypeArgs)
			}
		case *NarrowedADTVariantType:
			if t != nil {
				visitAll(t.TypeArgs)
			}
		case *UnionType:
			if t != nil {
				visitAll(t.Types)
			}
		case *IntersectionType:
			if t != nil {
				visitAll(t.Types)
			}
		case *BufferType:
			if t != nil {
				visit(t.Element)
			}
		case *AtomicType:
			if t != nil {
				visit(t.Element)
			}
		case *CFnType:
			if t != nil {
				visitAll(t.Parameters)
				visit(t.ReturnType)
			}
		}
	}
	visit(root)
	return strings.Join(notes, "; ")
}

// instanceSpelling is the source spelling of a record instance: the
// template applied to its arguments (docs/spec/20-types.md §11.2), with
// an argument that is itself an instance spelled the same way.
func (tc *TypeChecker) instanceSpelling(instance RecordInstantiation) string {
	args := make([]string, len(instance.Args))
	for i, arg := range instance.Args {
		args[i] = fmt.Sprint(arg)
		if record, isRecord := arg.(*RecordType); isRecord && record != nil && record.Name != "" {
			if nested, isInstance := tc.recordInstantiationArgs[record.Name]; isInstance {
				args[i] = tc.instanceSpelling(nested)
			}
		}
	}
	return instance.Template + "[" + strings.Join(args, ", ") + "]"
}
