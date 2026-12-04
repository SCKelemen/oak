package calleebinding

import (
	"sort"

	"github.com/SCKelemen/oak/semir"
	"github.com/SCKelemen/oak/typechecker"
)

// Spellings lists every name the checker gives a meaning in a call without
// a declaration of the program, by family, each with a call the builtin's
// rule accepts where the name has one outside a place of its own (a
// kernel, a test, an asm unit): the primitive types, whose name is a
// constructor; the builtins with a fixed name; the atomic operations; the
// checked arithmetic and the conversions over the scalar types; the layout
// queries, in both of their forms; and the float intrinsics.
func Spellings() []Spelling {
	var out []Spelling
	out = append(out, constructors()...)
	out = append(out, fixedNames()...)
	out = append(out, atomics()...)
	out = append(out, arithmetic()...)
	out = append(out, conversions()...)
	out = append(out, layoutQueries()...)
	out = append(out, floatIntrinsics()...)
	return out
}

// SpellingNamed returns the spellings of one name: one, or two for a
// layout query.
func SpellingNamed(name string) []Spelling {
	var out []Spelling
	for _, spelling := range Spellings() {
		if spelling.Name == name {
			out = append(out, spelling)
		}
	}
	return out
}

// scalar is the declared function where no function can take the builtin's
// arguments: one of a u32. A call written for the builtin is a wrong call
// of it.
func (s Spelling) scalar() Spelling {
	s.dparams, s.dptypes, s.dresult, s.dconstant = "v: u32", "u32", "u32", "12"
	return s
}

var (
	integerTypes = []string{"u8", "u16", "u32", "u64", "u128", "i8", "i16", "i32", "i64"}
	// machineTypes are the integer types whose width is the target's
	// (docs/spec/20-types.md section 11.1), and the two aliases.
	machineTypes = []string{"int", "uint", "uptr", "byte", "rune"}
	storageTypes = []string{"f16", "bf16", "f8e4m3", "f8e5m2"}
)

func constructors() []Spelling {
	var out []Spelling
	for _, name := range append(append([]string{}, integerTypes...), machineTypes...) {
		spelling := Spelling{Name: name, Family: "primitive type",
			args: "5", params: "v: " + name, ptypes: name, result: name, constant: "12",
			isBuiltin: "$V == 5", isOther: "$V == 12", identity: "0",
			inferred: true, bound: true, returned: true, initializer: "5"}
		// An alias is compared and added as its carrier: a `byte` beside
		// a literal, or beside a `u8`, is refused as two types.
		if carrier := map[string]string{"byte": "u8", "rune": "u32"}[name]; carrier != "" {
			spelling.isBuiltin, spelling.isOther, spelling.identity = carrier+"($V) == 5", carrier+"($V) == 12", ""
		}
		out = append(out, spelling)
	}
	// A ptr has no arithmetic: no zero stands beside a `+`.
	// It is compared with a ptr: beside a literal it is refused as two
	// types.
	out = append(out, Spelling{Name: "ptr", Family: "primitive type",
		top:  []string{"five@: ptr = 5", "twelve@: ptr = 12"},
		args: "5", params: "v: ptr", ptypes: "ptr", result: "ptr", constant: "12",
		isBuiltin: "$V == five@", isOther: "$V == twelve@",
		inferred: true, bound: true, returned: true, initializer: "5"})
	for _, name := range []string{"f32", "f64"} {
		out = append(out, Spelling{Name: name, Family: "primitive type",
			args: "1.5", params: "v: " + name, ptypes: name, result: name, constant: "8.5",
			isBuiltin: "$V == 1.5", isOther: "$V == 8.5",
			inferred: true, bound: true, returned: true, initializer: "1.5"})
	}
	// A storage format has no constructor (section 11.3.1): the checker
	// gives the call that meaning, and refuses it.
	for _, name := range storageTypes {
		out = append(out, Spelling{Name: name, Family: "primitive type",
			args: "1.5", params: "v: f32", ptypes: "f32", result: name, constant: storageConstant(name, name),
			isBuiltin: "f32($V) == 1.5", isOther: "f32($V) == 12.0",
			inferred: true, bound: true, returned: true})
	}
	out = append(out, Spelling{Name: "string", Family: "primitive type",
		setup: []string{`s@: string = "abc"`},
		args:  "s@", params: "v: string", ptypes: "string", result: "string", constant: `"zzz"`,
		isBuiltin: `$V == "abc"`, isOther: `$V == "zzz"`})
	return out
}

// storageConstant is 12 in a storage format, written without the name the
// row declares: by rounding, or from its bits.
func storageConstant(format, taken string) string {
	if round := format + "_round_f32"; round != taken {
		return round + "(12.0)"
	}
	bits := map[string]string{"f16": "f16_bits_u16(18944)", "bf16": "bf16_bits_u16(16704)", "f8e4m3": "f8e4m3_bits_u8(84)", "f8e5m2": "f8e5m2_bits_u8(74)"}
	return bits[format]
}

func fixedNames() []Spelling {
	array := []string{"a@: [3]u8 = [97, 98, 99]"}
	viewed := append(append([]string{}, array...), "w@: []u8 = view(&a@)")
	counted := []string{"hits@: u32 = 0"}
	count := "{\n  hits@ = hits@ + 1\n}"
	shapes := map[string]Spelling{
		"len": {setup: array, args: "a@", params: "v: [3]u8", ptypes: "[3]u8", result: "u32", constant: "12",
			isBuiltin: "$V == 3", isOther: "$V == 12", inferred: true, bound: true, returned: true},
		"view": Spelling{setup: array, args: "&a@", result: "[]u8",
			isBuiltin: "len($V) == 3", isOther: "false", inferred: true, bound: true}.scalar(),
		"span": Spelling{setup: array, args: "&a@", result: "[*]u8",
			isBuiltin: "len($V) == 3", isOther: "false", inferred: true, bound: true}.scalar(),
		"subslice": Spelling{setup: viewed, args: "w@, 0, 2", result: "[]u8",
			isBuiltin: "len($V) == 2", isOther: "false", inferred: true, bound: true}.scalar(),
		// The two reinterpretations take their target in brackets; the
		// plain call is refused in the builtin's name.
		"view_as": Spelling{setup: viewed, args: "w@", result: "[]u8",
			isBuiltin: "len($V) == 3", isOther: "false", inferred: true, bound: true}.scalar(),
		"span_as": Spelling{setup: viewed, args: "w@", result: "[]u8",
			isBuiltin: "len($V) == 3", isOther: "false", inferred: true, bound: true}.scalar(),
		"str_bytes": Spelling{setup: []string{`s@: string = "abc"`}, args: "s@", result: "[]u8",
			isBuiltin: "len($V) == 3", isOther: "false", inferred: true, bound: true, bindingOnly: true}.scalar(),
		"str_from_utf8": Spelling{setup: viewed, args: "w@", result: "string",
			isBuiltin: `$V == "abc"`, isOther: "false", inferred: true, bound: true, bindingOnly: true}.scalar(),
		"is_valid_utf8": {setup: viewed, args: "w@", params: "v: []u8", ptypes: "[]u8", result: "Bool", constant: "false",
			isBuiltin: "$V == true", isOther: "$V == false", inferred: true, bound: true, returned: true},
		"assert": {top: counted, args: "1 == 1", params: "c: Bool", ptypes: "Bool", result: "()", constant: count,
			isBuiltin: "hits@ == 0", isOther: "hits@ == 1", unit: true},
		"assert_eq": {top: counted, setup: []string{"p@: u32 = 1"}, args: "p@, p@", params: "a: u32, b: u32", ptypes: "u32, u32", result: "()", constant: count,
			isBuiltin: "hits@ == 0", isOther: "hits@ == 1", unit: true},
		"assert_ne": {top: counted, setup: []string{"p@: u32 = 1", "q@: u32 = 2"}, args: "p@, q@", params: "a: u32, b: u32", ptypes: "u32, u32", result: "()", constant: count,
			isBuiltin: "hits@ == 0", isOther: "hits@ == 1", unit: true},
		"static_assert": {top: counted, args: "1 == 1", params: "c: Bool", ptypes: "Bool", result: "()", constant: count,
			isBuiltin: "hits@ == 0", isOther: "hits@ == 1", unit: true},
		"volatile_zero": {top: counted, setup: array, args: "span(&a@)", params: "v: [*]u8", ptypes: "[*]u8", result: "()", constant: count,
			isBuiltin: "a@[0] == 0", isOther: "hits@ == 1", unit: true},
		// The four below belong to a place of their own: an asm-backed
		// function, a test, a kernel. Outside it the builtin's rule
		// refuses the call.
		"address_of": Spelling{args: "main", result: "u64",
			isBuiltin: "$V != 0", isOther: "false", inferred: true, bound: true, returned: true}.scalar(),
		"test_launch": Spelling{top: counted, args: "main, 1", result: "()",
			isBuiltin: "hits@ == 0", isOther: "hits@ == 1", unit: true}.scalar(),
		"lane": {args: "64", params: "v: u32", ptypes: "u32", result: "u32", constant: "12",
			isBuiltin: "$V == 0", isOther: "$V == 12", inferred: true, bound: true, returned: true},
		"barrier": {top: counted, args: "", params: "", ptypes: "", result: "()", constant: count,
			isBuiltin: "hits@ == 0", isOther: "hits@ == 1", unit: true},
		"simd_shuffle_xor": {setup: []string{"q@: f32 = 1.5"}, args: "q@, 16", params: "v: f32, k: u32", ptypes: "f32, u32", result: "f32", constant: "8.5",
			isBuiltin: "$V == 1.5", isOther: "$V == 8.5", inferred: true, bound: true, returned: true},
	}
	var out []Spelling
	for _, name := range typechecker.NamedCallBuiltinNames() {
		spelling, known := shapes[name]
		if !known {
			// A builtin this table has no call for is still a row of
			// every kind: its call is one of a u32, which the builtin's
			// rule may refuse.
			spelling = Spelling{args: "1", params: "v: u32", ptypes: "u32", result: "u32", constant: "12",
				isBuiltin: "$V != 12", isOther: "$V == 12", inferred: true, bound: true, returned: true}
		}
		spelling.Name, spelling.Family = name, "fixed name"
		out = append(out, spelling)
	}
	return out
}

func atomics() []Spelling {
	cell := []string{"cell@: Atomic[u32]"}
	counted := append(append([]string{}, cell...), "hits@: u32 = 0")
	count := "{\n  hits@ = hits@ + 1\n}"
	var out []Spelling
	for _, name := range semir.AtomicBuiltinNames() {
		spec, _ := semir.LookupAtomicBuiltin(name)
		var spelling Spelling
		switch {
		case spec.Kind == semir.AtomicBuiltinFence:
			spelling = Spelling{top: counted, args: "", params: "", ptypes: "", result: "()", constant: count,
				isBuiltin: "hits@ == 0", isOther: "hits@ == 1", unit: true}
		case !spec.ReturnsValue():
			// A store: read back through a load of another order.
			load := "atomic_load_seq_cst"
			spelling = Spelling{top: counted, args: "cell@, 5", result: "()",
				isBuiltin: load + "(cell@) == 5", isOther: "hits@ == 1", unit: true,
				dparams: "v: u32, w: u32", dptypes: "u32, u32", dresult: "()", dconstant: count}
		case spec.Arity == 1:
			spelling = Spelling{top: cell, args: "cell@", result: "u32",
				isBuiltin: "$V == 0", isOther: "$V == 12", inferred: true, bound: true, returned: true}.scalar()
		case spec.Arity == 2:
			spelling = Spelling{top: cell, args: "cell@, 5", result: "u32",
				isBuiltin: "$V == 0", isOther: "$V == 12", inferred: true, bound: true, returned: true,
				dparams: "v: u32, w: u32", dptypes: "u32, u32", dresult: "u32", dconstant: "12"}
		default:
			spelling = Spelling{top: cell, args: "cell@, 0, 5", result: "u32",
				isBuiltin: "$V == 0", isOther: "$V == 12", inferred: true, bound: true, returned: true,
				dparams: "v: u32, w: u32, x: u32", dptypes: "u32, u32, u32", dresult: "u32", dconstant: "12"}
		}
		spelling.Name, spelling.Family = name, "atomic"
		out = append(out, spelling)
	}
	return out
}

func arithmetic() []Spelling {
	arguments := map[string][2]string{"add": {"2, 3", "5"}, "sub": {"5, 3", "2"}, "mul": {"2, 3", "6"}}
	var out []Spelling
	for _, typ := range integerTypes {
		for _, operation := range []string{"checked", "saturating", "trapping"} {
			for _, kind := range []string{"add", "sub", "mul"} {
				name := typ + "_" + operation + "_" + kind
				if _, _, _, ok := typechecker.ArithmeticParts(name); !ok {
					continue
				}
				spelling := Spelling{Name: name, Family: "arithmetic",
					args: arguments[kind][0], params: "a: " + typ + ", b: " + typ, ptypes: typ + ", " + typ, result: typ, constant: "12",
					isBuiltin: "$V == " + arguments[kind][1], isOther: "$V == 12", identity: "0, 0",
					inferred: true, bound: true, returned: true, initializer: arguments[kind][0]}
				if operation == "checked" {
					spelling.result, spelling.constant, spelling.identity = "Result["+typ+", Overflow]", ".Ok(12)", ""
					spelling.isBuiltin = "($V ? .Ok(v) => v == " + arguments[kind][1] + " | .Err(e) => false)"
					spelling.isOther = "($V ? .Ok(v) => v == 12 | .Err(e) => false)"
				}
				out = append(out, spelling)
			}
		}
	}
	return out
}

// five and twelve are the two values in each scalar type: what the row
// converts, and what the declared function gives.
func literal(typ, integer string) string {
	switch typ {
	case "f32", "f64":
		return integer + ".0"
	}
	return integer
}

// bitsOfFive is 5.0 in each floating-point format, as the integer of its
// width.
var bitsOfFive = map[string]string{"f32": "1084227584", "f64": "4617315517961601024", "f16": "17664", "bf16": "16544", "f8e4m3": "74", "f8e5m2": "69"}

func isStorage(typ string) bool {
	for _, format := range storageTypes {
		if typ == format {
			return true
		}
	}
	return false
}

func isFloat(typ string) bool { return typ == "f32" || typ == "f64" || isStorage(typ) }

func conversions() []Spelling {
	types := append(append(append([]string{}, integerTypes...), "f32", "f64"), storageTypes...)
	var out []Spelling
	for _, target := range types {
		for _, operation := range []string{"trunc", "checked", "saturating", "bits", "round"} {
			for _, source := range types {
				name := target + "_" + operation + "_" + source
				if !typechecker.CallBuiltinName(name) {
					continue
				}
				// The operand: 5 in the source type, and for a
				// reinterpretation into a float the bits of 5.0.
				operand := literal(source, "5")
				if operation == "bits" && isFloat(target) && !isFloat(source) {
					operand = bitsOfFive[target]
				}
				setup := "n@: " + source + " = " + operand
				if isStorage(source) {
					setup = "n@: " + source + " = " + source + "_round_f32(5.0)"
					if name == source+"_round_f32" {
						setup = "n@: " + source + " = " + source + "_bits_" + map[string]string{"f16": "u16", "bf16": "u16", "f8e4m3": "u8", "f8e5m2": "u8"}[source] + "(" + bitsOfFive[source] + ")"
					}
				}
				// The value: 5 in the target type, and for a
				// reinterpretation of a float its bits.
				want := literal(target, "5")
				if operation == "bits" && isFloat(source) && !isFloat(target) {
					want = bitsOfFive[source]
				}
				spelling := Spelling{Name: name, Family: "conversion",
					setup: []string{setup}, args: "n@", params: "v: " + source, ptypes: source, result: target,
					constant: literal(target, "12"), isBuiltin: "$V == " + want, isOther: "$V == " + literal(target, "12"),
					inferred: true, bound: true, returned: true}
				if !isFloat(target) && !isFloat(source) {
					spelling.identity, spelling.initializer = "0", "5"
				}
				if isStorage(target) {
					spelling.constant = storageConstant(target, name)
					spelling.isBuiltin, spelling.isOther = "f32($V) == 5.0", "f32($V) == 12.0"
				}
				if operation == "checked" {
					spelling.result, spelling.constant, spelling.identity = "Result["+target+", Overflow]", ".Ok("+literal(target, "12")+")", ""
					spelling.isBuiltin = "($V ? .Ok(v) => v == " + want + " | .Err(e) => false)"
					spelling.isOther = "($V ? .Ok(v) => v == " + literal(target, "12") + " | .Err(e) => false)"
				}
				out = append(out, spelling)
			}
		}
	}
	return out
}

func layoutQueries() []Spelling {
	pair := []string{"Pair@: type = struct { a: u32, b: u32 }"}
	var out []Spelling
	for _, name := range []string{"align_of", "offset_of", "size_of"} {
		// The query, written with its type argument.
		query := Spelling{Name: name, Form: "[T]", Family: "layout query", typeArgument: "u32",
			args: "", result: "u32", isBuiltin: "$V == 4", isOther: "$V == 12",
			inferred: true, bound: true, returned: true, initializer: "",
			dparams: "", dptypes: "", dresult: "u32", dconstant: "12"}
		if name == "offset_of" {
			query.top, query.typeArgument, query.args = pair, "Pair@", "b"
		}
		out = append(out, query)
		// The plain call, which is a call of the program's function and
		// names nothing without one.
		out = append(out, Spelling{Name: name, Family: "layout query",
			args: "1", params: "v: u32", ptypes: "u32", result: "u32", constant: "12",
			isBuiltin: "$V == 4", isOther: "$V == 12", inferred: true, bound: true, returned: true})
	}
	return out
}

func floatIntrinsics() []Spelling {
	type shape struct {
		args, value string
		arity       int
		boolean     bool
	}
	shapes := map[string]shape{
		"abs": {"q@", "2.25", 1, false}, "ceil": {"q@", "3.0", 1, false}, "floor": {"q@", "2.0", 1, false},
		"round": {"q@", "2.0", 1, false}, "round_even": {"q@", "2.0", 1, false}, "sqrt": {"q@", "1.5", 1, false},
		"trunc":     {"q@", "2.0", 1, false},
		"is_finite": {"q@", "true", 1, true}, "is_infinite": {"q@", "false", 1, true}, "is_nan": {"q@", "false", 1, true}, "is_normal": {"q@", "true", 1, true},
		"copysign": {"q@, p@", "2.25", 2, false}, "max": {"q@, p@", "4.0", 2, false}, "max_num": {"q@, p@", "4.0", 2, false},
		"min": {"q@, p@", "2.25", 2, false}, "min_num": {"q@, p@", "2.25", 2, false},
		"total_order": {"q@, p@", "true", 2, true},
		"fma":         {"q@, p@, p@", "13.0", 3, false},
	}
	names := typechecker.FloatIntrinsicNames()
	sort.Strings(names)
	var out []Spelling
	for _, name := range names {
		sh, known := shapes[name]
		if !known {
			sh = shape{"q@", "2.25", 1, false}
		}
		params, ptypes := "a: f64", "f64"
		for i := 1; i < sh.arity; i++ {
			params += ", " + string(rune('a'+i)) + ": f64"
			ptypes += ", f64"
		}
		spelling := Spelling{Name: name, Family: "float intrinsic",
			setup: []string{"q@: f64 = 2.25", "p@: f64 = 4.0"}, args: sh.args, params: params, ptypes: ptypes, result: "f64", constant: "99.0",
			isBuiltin: "$V == " + sh.value, isOther: "$V == 99.0", inferred: true, bound: true, returned: true}
		if sh.boolean {
			other := "false"
			if sh.value == "false" {
				other = "true"
			}
			spelling.result, spelling.constant, spelling.isOther = "Bool", other, "$V == "+other
		}
		out = append(out, spelling)
	}
	return out
}
