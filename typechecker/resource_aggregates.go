package typechecker

// Resource paths through aggregates (docs/spec/50-borrowing.md section 9,
// "Resources through aggregates"): a record field holding a resource is the
// path root.field, an ADT payload holding one is root.$Variant, and paths
// compose through nested records and ADTs, including generic
// instantiations such as Option[Handle] and Result[Handle, E]. A path is a
// location the flow analysis tracks like a named resource.

// resourcePathsOf enumerates the resource-typed paths strictly below root
// for a value of type typ. A resource type itself has no paths below it.
func (tc *TypeChecker) resourcePathsOf(root string, typ Type, resourceTypes map[string]bool) []string {
	paths, _ := tc.resourcePathsAndTypes(root, typ, resourceTypes)
	return paths
}

// resourcePathTypesOf maps each resource path below root to the nominal
// name of the resource type it holds.
func (tc *TypeChecker) resourcePathTypesOf(root string, typ Type, resourceTypes map[string]bool) map[string]string {
	_, types := tc.resourcePathsAndTypes(root, typ, resourceTypes)
	return types
}

func (tc *TypeChecker) resourcePathsAndTypes(root string, typ Type, resourceTypes map[string]bool) ([]string, map[string]string) {
	types := make(map[string]string)
	if typ == nil || resourceTypes[nominalTypeName(typ)] {
		return nil, types
	}
	var paths []string
	active := make(map[string]bool)
	var visit func(prefix string, t Type, depth int)
	visit = func(prefix string, t Type, depth int) {
		if t == nil || depth > 8 {
			return
		}
		if resourceTypes[nominalTypeName(t)] {
			paths = append(paths, prefix)
			types[prefix] = nominalTypeName(t)
			return
		}
		if record, isRecord := t.(*RecordType); isRecord && record != nil {
			for _, name := range record.orderedFieldNames() {
				visit(prefix+"."+name, record.Fields[name], depth+1)
			}
			return
		}
		if arr, isArr := t.(*ArrayType); isArr && arr != nil && arr.ElementType != nil {
			visit(prefix+"[]", arr.ElementType, depth+1)
			return
		}
		name, _, args, isADT := adtInstantiation(t)
		if !isADT || tc.adtTypes == nil {
			return
		}
		def := tc.adtTypes[name]
		if def == nil || active[name] {
			return
		}
		active[name] = true
		defer delete(active, name)
		for _, variant := range def.Variants {
			// The payload a value of the instance holds: under the
			// arguments as the variant's result names the parameters
			// (payload_arguments.go). A resource in the payload of
			// `Swap: A => One[B, A]` is the second argument's.
			payload := tc.instantiatedVariantPayload(name, variant, tc.payloadBindings(def, variant, args))
			if payload == nil {
				continue
			}
			visit(prefix+".$"+variant.Name, payload, depth+1)
		}
	}
	visit(root, typ, 0)
	return paths, types
}

// expandResourceTemplates adds, for every resource type that is a record
// template, the names of its instantiations: a typestate-indexed handle
// is a resource in every state (docs/spec/112-protocols.md section 5a).
func (tc *TypeChecker) expandResourceTemplates(types map[string]bool) map[string]bool {
	out := make(map[string]bool, len(types))
	for name := range types {
		out[name] = true
	}
	for mangled, inst := range tc.recordInstantiationArgs {
		if types[inst.Template] {
			out[mangled] = true
		}
	}
	return out
}

// resourceLike reports whether a type is a resource or an aggregate with
// resource paths below it: the types a resource contract may govern.
func (tc *TypeChecker) resourceLike(typ Type, resourceTypes map[string]bool) bool {
	if typ == nil {
		return false
	}
	return resourceTypes[nominalTypeName(typ)] || len(tc.resourcePathsOf("r", typ, resourceTypes)) > 0
}

// payloadTypeOfVariant is the instantiated payload type of variant in an ADT
// value of type typ, or nil when typ is not that ADT or the variant carries
// no payload.
func (tc *TypeChecker) payloadTypeOfVariant(typ Type, variantName string) Type {
	name, _, args, isADT := adtInstantiation(typ)
	if !isADT || tc.adtTypes == nil {
		return nil
	}
	def := tc.adtTypes[name]
	if def == nil {
		return nil
	}
	variant, found := tc.findADTVariant(name, variantName)
	if !found || variant == nil {
		return nil
	}
	return tc.instantiatedVariantPayload(name, variant, tc.payloadBindings(def, variant, args))
}
