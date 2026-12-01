package compiler

import (
	"fmt"
	"regexp"
	"strings"
)

// The twins of defect D33 (docs/notes/library-language-requests-2026-11.md):
// a conditional, a match or a block in the position of the thing that is
// indexed, sliced, measured, stored through or read for a field.
//
// A twin is a form (how the conditional yields the value), a value (a view,
// a span, a record that holds a view, a string, an owned array; all it
// borrows is declared before the conditional) and a use of the value where
// it stands. Its oracle is the value of the arm that is taken, bound to a
// local first, and the same use of the local: the two programs must give
// one result.

const inPlacePrelude = `Cursor[R]: type = struct { data: View[u8, R], pos: u32 }
open[R]: (buf: View[u8, R]): Cursor[R] = Cursor { data: buf, pos: 7 }
frame[R]: (buf: View[u8, R], at: u32): View[u8, R] = subslice(buf, at, len(buf) - at)
Rec: type = struct { data: [4]u8, n: u32 }
Opt: type = Some: u32 | None
`

// inPlaceValue is what the arms yield: its kind and type, the storage it
// borrows (declared before the conditional), the bindings made from that
// storage, and the expression. Each is written for an arm's letter.
type inPlaceValue struct {
	name, kind, typ string
	owners          func(arm string, first int) []string
	derived         func(arm string) []string
	value           func(arm string) string
}

func inPlaceArrays(arm string, first int) []string {
	return []string{fmt.Sprintf("%s: [4]u8 = [4]u8{ %d, %d, %d, %d }", arm, first, first+1, first+2, first+3)}
}

func inPlaceNothing(string) []string { return nil }

func inPlaceViewBinding(arm string) []string {
	return []string{"v" + arm + ": []u8 = view(&" + arm + ")"}
}

func inPlaceSpanBinding(arm string) []string {
	return []string{"s" + arm + ": [*]u8 = span(&" + arm + ")"}
}

func inPlaceText(arm string) string {
	if arm == "a" {
		return `"alpha"`
	}
	return `"be"`
}

var inPlaceValues = []inPlaceValue{
	{"view", "view", "[]u8", inPlaceArrays, inPlaceNothing, func(s string) string { return "view(&" + s + ")" }},
	{"array-slice", "view", "[]u8", inPlaceArrays, inPlaceNothing, func(s string) string { return s + "[0:3]" }},
	{"bound-view", "view", "[]u8", inPlaceArrays, inPlaceViewBinding, func(s string) string { return "v" + s }},
	{"subslice", "view", "[]u8", inPlaceArrays, inPlaceViewBinding, func(s string) string { return "subslice(v" + s + ", u32(0), u32(3))" }},
	{"slice-of-bound", "view", "[]u8", inPlaceArrays, inPlaceViewBinding, func(s string) string { return "v" + s + "[u32(0):u32(3)]" }},
	{"region-call", "view", "[]u8", inPlaceArrays, inPlaceNothing, func(s string) string { return "frame(view(&" + s + "), u32(1))" }},
	{"element-field", "view", "[]u8", func(s string, first int) []string {
		return []string{s + ": [1]Rec", fmt.Sprintf("%s[0].data = [%d, %d, %d, %d]", s, first, first+1, first+2, first+3)}
	}, inPlaceNothing, func(s string) string { return "view(&" + s + "[0].data)" }},
	{"record-field", "view", "[]u8", func(s string, first int) []string {
		return []string{s + ": Rec", fmt.Sprintf("%s.data = [%d, %d, %d, %d]", s, first, first+1, first+2, first+3)}
	}, inPlaceNothing, func(s string) string { return "view(&" + s + ".data)" }},
	{"view-of-span", "view", "[]u8", inPlaceArrays, inPlaceSpanBinding, func(s string) string { return "view(s" + s + ")" }},
	{"span", "span", "[*]u8", inPlaceArrays, inPlaceNothing, func(s string) string { return "span(&" + s + ")" }},
	{"bound-span", "span", "[*]u8", inPlaceArrays, inPlaceSpanBinding, func(s string) string { return "s" + s }},
	{"span-subslice", "span", "[*]u8", inPlaceArrays, inPlaceSpanBinding, func(s string) string { return "subslice(s" + s + ", u32(0), u32(3))" }},
	{"record-call", "record", "Cursor", inPlaceArrays, inPlaceNothing, func(s string) string { return "open(view(&" + s + "))" }},
	{"record-literal", "record", "Cursor", inPlaceArrays, inPlaceNothing, func(s string) string { return "Cursor { data: view(&" + s + "), pos: u32(7) }" }},
	{"bound-record", "record", "Cursor", inPlaceArrays, func(s string) []string { return []string{"c" + s + ": Cursor = open(view(&" + s + "))"} }, func(s string) string { return "c" + s }},
	{"string-literal", "string", "string", func(string, int) []string { return nil }, inPlaceNothing, inPlaceText},
	{"bound-string", "string", "string", func(s string, _ int) []string { return []string{"t" + s + ": string = " + inPlaceText(s)} }, inPlaceNothing, func(s string) string { return "t" + s }},
	{"array", "array", "[4]u8", inPlaceArrays, inPlaceNothing, func(s string) string { return s }},
	{"array-literal", "array", "[4]u8", func(string, int) []string { return nil }, inPlaceNothing, func(s string) string {
		if s == "a" {
			return "[4]u8{ 1, 2, 3, 4 }"
		}
		return "[4]u8{ 5, 6, 7, 8 }"
	}},
}

// inPlaceUse is what is done with the value where it stands: the
// statements, given the expression, and the program's result.
type inPlaceUse struct {
	name       string
	statements func(expr string) []string
	result     string
}

var inPlaceUses = map[string][]inPlaceUse{
	"view": {
		{"index", func(e string) []string { return []string{"x: u8 = (" + e + ")[1]"} }, "i32(x)"},
		{"index-var", func(e string) []string { return []string{"x: u8 = (" + e + ")[at]"} }, "i32(x)"},
		{"slice", func(e string) []string { return []string{"x: u8 = (" + e + ")[u32(1):u32(3)][1]"} }, "i32(x)"},
		{"len", func(e string) []string { return []string{"n: u32 = len(" + e + ")"} }, "i32_bits_u32(n)"},
		{"subslice", func(e string) []string { return []string{"x: u8 = subslice(" + e + ", u32(1), u32(2))[1]"} }, "i32(x)"},
		// Out of range: the twin and its oracle both trap.
		{"index-out", func(e string) []string { return []string{"x: u8 = (" + e + ")[at + u32(8)]"} }, "i32(x)"},
	},
	"span": {
		{"index", func(e string) []string { return []string{"x: u8 = (" + e + ")[1]"} }, "i32(x)"},
		{"len", func(e string) []string { return []string{"n: u32 = len(" + e + ")"} }, "i32_bits_u32(n)"},
		{"store", func(e string) []string { return []string{"(" + e + ")[1] = u8(40)"} }, "i32(a[1]) + i32(b[1])"},
		{"store-var", func(e string) []string { return []string{"(" + e + ")[at] = u8(40)"} }, "i32(a[1]) + i32(b[1])"},
	},
	"record": {
		{"field-index", func(e string) []string { return []string{"x: u8 = (" + e + ").data[1]"} }, "i32(x)"},
		{"field-scalar", func(e string) []string { return []string{"n: u32 = (" + e + ").pos"} }, "i32_bits_u32(n)"},
		{"field-len", func(e string) []string { return []string{"n: u32 = len((" + e + ").data)"} }, "i32_bits_u32(n)"},
		{"field-slice", func(e string) []string { return []string{"x: u8 = (" + e + ").data[u32(1):u32(3)][1]"} }, "i32(x)"},
	},
	"string": {
		{"len", func(e string) []string { return []string{"n: u32 = len(" + e + ")"} }, "i32_bits_u32(n)"},
	},
	"array": {
		{"index", func(e string) []string { return []string{"x: u8 = (" + e + ")[1]"} }, "i32(x)"},
		{"index-var", func(e string) []string { return []string{"x: u8 = (" + e + ")[at]"} }, "i32(x)"},
		{"len", func(e string) []string { return []string{"n: u32 = len(" + e + ")"} }, "i32_bits_u32(n)"},
		{"slice", func(e string) []string { return []string{"x: u8 = (" + e + ")[u32(1):u32(3)][1]"} }, "i32(x)"},
	},
}

// inPlaceForm is how the value is yielded: the expression, given the two
// arms' statements, and whether an arm holds statements before its value.
type inPlaceForm struct {
	name       string
	expression func(a, b []string) string
	statements bool
}

func inPlaceBlock(lines []string) string {
	return "{\n  " + strings.ReplaceAll(strings.Join(lines, "\n"), "\n", "\n  ") + "\n}"
}

var inPlaceForms = []inPlaceForm{
	{"plain", func(a, b []string) string { return "flag ? " + a[len(a)-1] + " | " + b[len(b)-1] }, false},
	{"block", func(a, b []string) string { return "flag ? " + inPlaceBlock(a) + " | " + inPlaceBlock(b) }, false},
	{"busy", func(a, b []string) string { return "flag ? " + inPlaceBlock(a) + " | " + inPlaceBlock(b) }, true},
	{"literal-match", func(a, b []string) string { return "pick ? | 1 => " + inPlaceBlock(a) + " | _ => " + inPlaceBlock(b) }, false},
	{"variant-match", func(a, b []string) string {
		return "sel ? | .Some(k) => " + inPlaceBlock(a) + " | .None => " + inPlaceBlock(b)
	}, false},
	{"nested", func(a, b []string) string {
		return "flag ? " + inPlaceBlock([]string{"flag ? " + inPlaceBlock(a) + " | " + inPlaceBlock(b)}) + " | " + inPlaceBlock(b)
	}, false},
}

func inPlaceProgram(before, statements []string, result string) string {
	return inPlaceProgramWith("", before, statements, result)
}

// inPlaceProgramWith is inPlaceProgram with further declarations after the
// prelude's.
func inPlaceProgramWith(declarations string, before, statements []string, result string) string {
	lines := []string{"flag: Bool = true", "pick: u32 = 1", "sel: Opt = .Some(u32(1))", "at: u32 = 1"}
	lines = append(lines, before...)
	lines = append(lines, statements...)
	lines = append(lines, result)
	return inPlacePrelude + declarations + "main: (): i32 {\n  " + strings.ReplaceAll(strings.Join(lines, "\n"), "\n", "\n  ") + "\n}\n"
}

// inPlaceTwin is one generated case: the program and its oracle. refused
// says the twin is a store into a value that has no name, which the
// compiled lanes refuse (OAK-T1106) and its oracle, a store into a local,
// is not.
type inPlaceTwin struct {
	name, kind, use string
	source, oracle  string
	refused         bool
}

var inPlaceBound = regexp.MustCompile(`\(t\)([\[.])`)

// inPlaceTwins generates every twin, in a fixed order.
func inPlaceTwins() []inPlaceTwin {
	var twins []inPlaceTwin
	for _, value := range inPlaceValues {
		outer := append(value.owners("a", 1), value.owners("b", 5)...)
		for _, use := range inPlaceUses[value.kind] {
			// The oracle binds the value of the arm that is taken, in a block
			// of its own when the use stores through it, so that the owner
			// is read again afterwards.
			var bound []string
			bound = append(bound, value.derived("a")...)
			bound = append(bound, "t: "+value.typ+" = "+value.value("a"))
			for _, statement := range use.statements("t") {
				bound = append(bound, inPlaceBound.ReplaceAllString(statement, "t$1"))
			}
			if strings.HasPrefix(use.name, "store") {
				bound = []string{inPlaceBlock(bound)}
			}
			oracle := inPlaceProgram(outer, bound, use.result)
			for _, form := range inPlaceForms {
				var before []string
				arms := map[string][]string{}
				for _, arm := range []string{"a", "b"} {
					if form.statements {
						arms[arm] = append([]string{"junk" + arm + ": [4]u8 = [4]u8{ 9, 9, 9, 9 }", "junk" + arm + "[0] = u8(8)"}, value.derived(arm)...)
					}
					arms[arm] = append(arms[arm], value.value(arm))
				}
				before = append(before, outer...)
				result := use.result
				if !form.statements {
					before = append(before, value.derived("a")...)
					before = append(before, value.derived("b")...)
					if strings.HasPrefix(use.name, "store") && value.name != "span" {
						// The spans are bound before the conditional and stay
						// live: the store is read back through them.
						result = "i32(sa[1]) + i32(sb[1])"
					}
				}
				twins = append(twins, inPlaceTwin{
					name:   form.name + "/" + value.name + "/" + use.name,
					kind:   value.kind,
					use:    use.name,
					source: inPlaceProgram(before, use.statements(form.expression(arms["a"], arms["b"])), result),
					oracle: oracle,
				})
			}
		}
	}
	return twins
}

// The second table: the same conditional over the element types. A
// container of each element type (an owned array, a view of one, a slice,
// a span, the result of a call) is yielded by the arms and used where it
// stands. The element decides how the container is spelled in C, and an
// element with no name of its own (a function type, an instance of a
// generic sum) was an unknown container after the first table compiled.
//
// The stores of this table are of two kinds. Through a span the store
// reaches the array the arm borrowed, and the twin builds. Into an owned
// array that the conditional or a call yields it reaches no binding: the
// twin is refused where code is generated, and its oracle, which stores
// into the local the value is bound to, builds.

// inPlaceElement is an element type: what it needs declared, how it is
// written, four values for each of two arrays, and one element read as the
// program's result.
type inPlaceElement struct {
	name, declarations, typ string
	a, b                    [4]string
	project                 func(element string) string
}

func inPlaceRecords(first int) (values [4]string) {
	for i := range values {
		values[i] = fmt.Sprintf("Rec { data: [%d, %d, %d, %d], n: u32(%d) }", first, first+1, first+2, first+3, first+i)
	}
	return values
}

func inPlacePairs(first int) (values [4]string) {
	for i := range values {
		values[i] = fmt.Sprintf("Pair { a: u8(%d), b: u8(%d) }", first+i, first+i+1)
	}
	return values
}

var inPlaceElements = []inPlaceElement{
	{"i64", "", "i64", [4]string{"i64(1)", "i64(2)", "i64(3)", "i64(4)"}, [4]string{"i64(5)", "i64(6)", "i64(7)", "i64(8)"},
		func(e string) string { return "i32_trunc_i64(" + e + ")" }},
	{"f32", "", "f32", [4]string{"f32(1.0)", "f32(2.0)", "f32(3.0)", "f32(4.0)"}, [4]string{"f32(5.0)", "f32(6.0)", "f32(7.0)", "f32(8.0)"},
		func(e string) string { return "i32_trunc_f32(" + e + ")" }},
	{"bool", "", "Bool", [4]string{"true", "false", "true", "true"}, [4]string{"false", "true", "false", "false"},
		func(e string) string { return "(" + e + " ? 3 | 4)" }},
	{"refined", "Slot: type = u16 where value < u16(8)\n", "Slot", [4]string{"1", "2", "3", "4"}, [4]string{"5", "6", "7", "0"},
		func(e string) string { return "i32(u16(" + e + "))" }},
	{"sum", "", "Opt", [4]string{".Some(u32(1))", ".Some(u32(2))", ".None", ".Some(u32(4))"}, [4]string{".None", ".Some(u32(6))", ".Some(u32(7))", ".None"},
		func(e string) string { return "(" + e + " ? | .Some(found) => i32_bits_u32(found) | .None => 9)" }},
	{"generic-sum", "Gen[T]: type = Full: T | Empty\n", "Gen[u16]",
		[4]string{"Gen.Full(u16(1))", "Gen.Full(u16(2))", "Gen.Empty", "Gen.Full(u16(4))"},
		[4]string{"Gen.Empty", "Gen.Full(u16(6))", "Gen.Full(u16(7))", "Gen.Empty"},
		func(e string) string { return "(" + e + " ? | .Full(found) => i32(found) | .Empty => 9)" }},
	{"record", "", "Rec", inPlaceRecords(1), inPlaceRecords(5),
		func(e string) string { return "(i32_bits_u32(" + e + ".n) + i32(" + e + ".data[2]))" }},
	{"generic-record", "Pair[T]: type = struct { a: T, b: T }\n", "Pair[u8]", inPlacePairs(1), inPlacePairs(5),
		func(e string) string { return "(i32(" + e + ".a) + i32(" + e + ".b))" }},
	{"function", "inc: (x: u16): u16 = x + u16(1)\ndec: (x: u16): u16 = x - u16(1)\n", "((u16) -> u16)",
		[4]string{"inc", "dec", "inc", "inc"}, [4]string{"dec", "inc", "dec", "dec"},
		func(e string) string { return "i32(" + e + "(u16(4)))" }},
	{"row", "", "[3]u8", [4]string{"[1, 2, 3]", "[4, 5, 6]", "[7, 8, 9]", "[10, 11, 12]"},
		[4]string{"[13, 14, 15]", "[16, 17, 18]", "[19, 20, 21]", "[22, 23, 24]"},
		func(e string) string { return "i32(" + e + "[1])" }},
}

// inPlaceContainer is how an arm yields a container of the element: the
// function it calls, if any, the expression for an arm's letter, and the
// kind of the container.
type inPlaceContainer struct {
	name, kind string
	helper     func(typ string) string
	value      func(arm string) string
}

var inPlaceContainers = []inPlaceContainer{
	{"array", "array", func(string) string { return "" }, func(s string) string { return s }},
	{"view", "view", func(string) string { return "" }, func(s string) string { return "view(&" + s + ")" }},
	{"slice", "view", func(string) string { return "" }, func(s string) string { return s + "[0:3]" }},
	{"span", "span", func(string) string { return "" }, func(s string) string { return "span(&" + s + ")" }},
	{"array-call", "array", func(t string) string { return "pass: (x: [4]" + t + "): [4]" + t + " = x\n" }, func(s string) string { return "pass(" + s + ")" }},
	{"view-call", "view", func(t string) string { return "through: (x: []" + t + "): []" + t + " = x\n" }, func(s string) string { return "through(view(&" + s + "))" }},
}

// inPlaceElementTwins generates the second table, in a fixed order.
func inPlaceElementTwins() []inPlaceTwin {
	var twins []inPlaceTwin
	for _, element := range inPlaceElements {
		outer := []string{
			"a: [4]" + element.typ + " = [" + strings.Join(element.a[:], ", ") + "]",
			"b: [4]" + element.typ + " = [" + strings.Join(element.b[:], ", ") + "]",
		}
		for _, container := range inPlaceContainers {
			declared := map[string]string{"array": "[4]", "view": "[]", "span": "[*]"}[container.kind] + element.typ
			uses := []inPlaceUse{
				{"index", func(string) []string { return nil }, "(%s)[1]"},
				{"len", func(string) []string { return nil }, "len(%s)"},
			}
			if container.kind != "span" {
				uses = append(uses, inPlaceUse{"slice", func(string) []string { return nil }, "(%s)[u32(1):u32(3)][1]"})
			}
			if container.kind != "view" {
				// A span stores through to `a`. An owned array is held by
				// value: the store would reach no binding, and it is
				// refused where code is generated (docs/spec/90-backend.md
				// section 5b).
				uses = append(uses, inPlaceUse{"store", func(e string) []string { return []string{"(" + e + ")[1] = " + element.a[3]} }, "a[1]"})
			}
			for _, use := range uses {
				result := func(e string) string {
					switch use.name {
					case "len":
						return "i32_bits_u32(" + fmt.Sprintf(use.result, e) + ")"
					case "store":
						return element.project(use.result)
					}
					return element.project(fmt.Sprintf(use.result, e))
				}
				bound := []string{"t: " + declared + " = " + container.value("a")}
				for _, statement := range use.statements("t") {
					bound = append(bound, strings.ReplaceAll(statement, "(t)[", "t["))
				}
				if use.name == "store" {
					bound = []string{inPlaceBlock(bound)}
				}
				prelude := element.declarations + container.helper(element.typ)
				oracle := inPlaceProgramWith(prelude, outer, bound, strings.ReplaceAll(result("t"), "(t)[", "t["))
				for _, form := range inPlaceForms {
					// The three ways the value reaches the access: where it
					// stands, through statements, and through a match.
					if form.name != "plain" && form.name != "busy" && form.name != "variant-match" {
						continue
					}
					arms := map[string][]string{}
					for _, arm := range []string{"a", "b"} {
						if form.statements {
							arms[arm] = []string{"junk" + arm + ": [4]u8 = [4]u8{ 9, 9, 9, 9 }", "junk" + arm + "[0] = u8(8)"}
						}
						arms[arm] = append(arms[arm], container.value(arm))
					}
					expression := form.expression(arms["a"], arms["b"])
					twins = append(twins, inPlaceTwin{
						name:    form.name + "/" + element.name + "/" + container.name + "/" + use.name,
						kind:    container.kind,
						use:     use.name,
						source:  inPlaceProgramWith(prelude, outer, use.statements(expression), result(expression)),
						oracle:  oracle,
						refused: container.kind == "array" && use.name == "store",
					})
				}
			}
		}
	}
	return twins
}
