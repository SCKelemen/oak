package asm

import "testing"

// A variant an instance of an indexed sum type excludes is no value of
// the instance (ast.ADTVariant.Excluded; docs/spec/30-adts-patterns.md
// §9): its tag is outside what a well-typed input holds, for the verifier
// (recordTagDomains) and for the theorem decider (tagsNameVariants). A
// variant that is not marked stays in, so what the checker has not
// decided is still a possible value.
func TestExcludedVariantIsOutsideTheTagDomain(t *testing.T) {
	word := &oakType{kind: oakScalar, width: 64}
	instance := func(excluded ...bool) *oakType {
		typ := &oakType{kind: oakADT, name: "Expr_i64"}
		for i, name := range []string{"Int", "Flag", "Id"} {
			typ.variants = append(typ.variants, oakVariant{name: name, tag: int64(i), payload: word, excluded: excluded[i]})
		}
		return typ
	}
	value := func(typ *oakType) *oakValue {
		v := &oakValue{typ: typ, fields: map[string]*oakValue{"tag": {typ: &oakType{kind: oakScalar, width: 32}, scalar: paramTerm("e.tag", 32)}}}
		for _, variant := range typ.variants {
			v.fields[variant.name] = &oakValue{typ: word, scalar: paramTerm("e."+variant.name, 64)}
		}
		return v
	}
	cases := []struct {
		name     string
		excluded []bool
		inside   []bool // tag 0, 1, 2, 3
	}{
		{"none_excluded", []bool{false, false, false}, []bool{true, true, true, false}},
		{"the_second_excluded", []bool{false, true, false}, []bool{true, false, true, false}},
		{"the_first_excluded", []bool{true, false, false}, []bool{false, true, true, false}},
		{"every_variant_excluded", []bool{true, true, true}, []bool{false, false, false, false}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			typ := instance(tc.excluded...)
			lo := &oakLowering{}
			lo.recordTagDomains(typ, "e")
			cond := lo.domainCondition()
			names := tagsNameVariants(value(typ))
			for tag, want := range tc.inside {
				env := map[string]uint64{"e.tag": uint64(tag)}
				if got := lo.inDomain(env); got != want {
					t.Errorf("tag %d: inDomain is %v, want %v", tag, got, want)
				}
				if cond == nil {
					t.Fatalf("the domain has no condition")
				}
				if got := cond.eval(env)&1 == 1; got != want {
					t.Errorf("tag %d: the domain condition is %v, want %v", tag, got, want)
				}
				if got := names.eval(env)&1 == 1; got != want {
					t.Errorf("tag %d: the theorem hypothesis is %v, want %v", tag, got, want)
				}
			}
		})
	}
}
