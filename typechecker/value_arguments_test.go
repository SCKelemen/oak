package typechecker

import (
	goast "go/ast"
	goparser "go/parser"
	gotoken "go/token"
	"os"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/object"
)

// checkerSource is what the test of the sites reads of the checker's own
// source: for each function, the functions it calls, and whether it makes
// a constant (a ConstIntType composite literal).
type checkerSource struct {
	calls map[string]map[string]bool
	makes map[string]bool
}

func readCheckerSource(t *testing.T) checkerSource {
	t.Helper()
	entries, err := os.ReadDir(".")
	if err != nil {
		t.Fatal(err)
	}
	source := checkerSource{calls: map[string]map[string]bool{}, makes: map[string]bool{}}
	files := gotoken.NewFileSet()
	for _, entry := range entries {
		name := entry.Name()
		if entry.IsDir() || !strings.HasSuffix(name, ".go") || strings.HasSuffix(name, "_test.go") {
			continue
		}
		parsed, err := goparser.ParseFile(files, name, nil, 0)
		if err != nil {
			t.Fatal(err)
		}
		for _, declaration := range parsed.Decls {
			function, isFunction := declaration.(*goast.FuncDecl)
			if !isFunction || function.Body == nil {
				continue
			}
			caller := function.Name.Name
			if source.calls[caller] == nil {
				source.calls[caller] = map[string]bool{}
			}
			goast.Inspect(function.Body, func(node goast.Node) bool {
				switch n := node.(type) {
				case *goast.CallExpr:
					switch callee := n.Fun.(type) {
					case *goast.Ident:
						source.calls[caller][callee.Name] = true
					case *goast.SelectorExpr:
						source.calls[caller][callee.Sel.Name] = true
					}
				case *goast.CompositeLit:
					if made, isName := n.Type.(*goast.Ident); isName && made.Name == "ConstIntType" {
						source.makes[caller] = true
					}
				}
				return true
			})
		}
	}
	return source
}

// callersOf lists the functions that call callee, sorted.
func (source checkerSource) callersOf(callee string) []string {
	var callers []string
	for caller, callees := range source.calls {
		if callees[callee] {
			callers = append(callers, caller)
		}
	}
	sort.Strings(callers)
	return callers
}

// TestEveryValueArgumentIsHeld reads the checker's source and holds the
// list of the sites that give a value parameter its argument closed
// (docs/spec/20-types.md section 11.0, value_arguments.go): an instance of
// a generic function or of a generic record is made by the functions
// named here and no other, each of them asks holdValueArgument or is
// handed arguments that were asked, and a constant is made of a literal or
// of a length in one place each.
//
// A site that did not ask took a value its kind cannot hold: a type
// application (`Buf[N: u8]` at 300) and the name of a generic function as
// a value. A function that instantiates and is not in this table is a new
// site: it asks, and is listed.
func TestEveryValueArgumentIsHeld(t *testing.T) {
	source := readCheckerSource(t)

	// Who makes an instance, and through whom.
	callers := map[string][]string{
		// A generic function's instance.
		"instantiateFunctionTemplate": {"checkGenericFunctionValue", "instantiateAt", "specializeConstrainedCall"},
		"instantiateAt":               {"checkGenericFunctionValue", "invokeInstantiated"},
		"invokeInstantiated":          {"resolveGenericInvocation"},
		// A generic record's instance. substituteNamedADTParameters makes
		// one from the arguments of an instance that exists, which were
		// held where they were given.
		"instantiateRecordTemplate":        {"instantiateApplication", "substituteNamedADTParameters"},
		"instantiateApplication":           {"parseGenericTypeApplication", "resolveRecordTemplateApplication"},
		"parseGenericTypeApplication":      {"parseTypeExpression"},
		"resolveRecordTemplateApplication": {"parseTypeExpression", "parseTypeExpressionNonIntersection"},
	}
	for callee, want := range callers {
		if got := source.callersOf(callee); strings.Join(got, ", ") != strings.Join(want, ", ") {
			t.Errorf("%s is called by %s; the sites that give a value parameter its argument are held for %s: a new caller asks holdValueArgument and is listed here",
				callee, strings.Join(got, ", "), strings.Join(want, ", "))
		}
	}

	// Who asks.
	asks := []struct{ function, asked string }{
		// A call, written or inferred.
		{"resolveGenericInvocation", "checkConstArguments"},
		{"checkConstArguments", "holdValueArgument"},
		// The name of a generic function as a value.
		{"checkGenericFunctionValue", "holdValueArgument"},
		// A call of a constrained generic function.
		{"specializeConstrainedCall", "holdValueArgument"},
		// A type application: both resolvers hold what they are handed
		// before they read it.
		{"parseTypeExpression", "checkTypeArguments"},
		{"parseTypeExpressionNonIntersection", "checkTypeArguments"},
		{"checkTypeArguments", "checkTypeApplication"},
		{"checkTypeApplication", "holdApplicationArgument"},
		{"holdApplicationArgument", "holdValueArgument"},
		// A generic refinement's application: the judgment, and its own
		// report.
		{"refinementApplication", "valueArgumentFits"},
		// The one judgment.
		{"holdValueArgument", "valueArgumentFits"},
	}
	for _, ask := range asks {
		if !source.calls[ask.function][ask.asked] {
			t.Errorf("%s does not call %s: a value argument given there is not held to its kind", ask.function, ask.asked)
		}
	}

	// The import of a generic package gives a value parameter its
	// argument in the module pass, and the checker holds it where the
	// obligations of an import are discharged
	// (docs/spec/83-modules.md section 6.7).
	if callees, declared := source.calls["checkValueParameter"]; declared && !callees["checkConstArguments"] && !callees["holdValueArgument"] {
		t.Errorf("checkValueParameter asks neither checkConstArguments nor holdValueArgument: a generic package's value argument is not held to its kind")
	}

	// A constant is the number the program wrote: it is made of a literal
	// by valueArgumentOf and of an owned array's length by bindTypeParams,
	// and nowhere by hand, where the mark of a literal of 2^63 and above
	// would be lost again.
	var makers []string
	for maker := range source.makes {
		makers = append(makers, maker)
	}
	sort.Strings(makers)
	if got, want := strings.Join(makers, ", "), "bindTypeParams, valueArgumentOf"; got != want {
		t.Errorf("a ConstIntType is made in %s, want %s: a constant of a literal is made by valueArgumentOf", got, want)
	}
}

// TestValueArgumentFitsTheKind holds the judgment over the whole range of
// every kind, for each data model: the widths of `int` and `uint`, and of
// `ptr` and `uptr`, are the target's (docs/spec/20-types.md section 11).
func TestValueArgumentFitsTheKind(t *testing.T) {
	constant := func(value int64) *ConstIntType { return &ConstIntType{Value: value} }
	wide := func(magnitude uint64) *ConstIntType { return &ConstIntType{Value: int64(magnitude), Wide: true} }
	const (
		maxI64 = int64(9223372036854775807)
		two63  = uint64(9223372036854775808)
		maxU64 = uint64(18446744073709551615)
	)
	type row struct {
		kind     string
		argument *ConstIntType
		fits     bool
	}
	fixed := []row{
		{"u8", constant(0), true}, {"u8", constant(255), true}, {"u8", constant(256), false}, {"u8", constant(-1), false}, {"u8", wide(maxU64), false},
		{"byte", constant(255), true}, {"byte", constant(256), false},
		{"u16", constant(65535), true}, {"u16", constant(65536), false},
		{"u32", constant(4294967295), true}, {"u32", constant(4294967296), false}, {"u32", wide(two63), false},
		{"rune", constant(4294967295), true}, {"rune", constant(4294967296), false},
		{"u64", constant(0), true}, {"u64", constant(maxI64), true}, {"u64", wide(two63), true}, {"u64", wide(maxU64), true}, {"u64", constant(-1), false},
		{"i8", constant(-128), true}, {"i8", constant(127), true}, {"i8", constant(128), false}, {"i8", constant(-129), false}, {"i8", wide(maxU64), false},
		{"i16", constant(32767), true}, {"i16", constant(32768), false}, {"i16", wide(maxU64), false},
		{"i32", constant(2147483647), true}, {"i32", constant(2147483648), false}, {"i32", constant(-2147483648), true}, {"i32", wide(two63), false},
		{"i64", constant(maxI64), true}, {"i64", constant(-maxI64 - 1), true}, {"i64", wide(two63), false}, {"i64", wide(maxU64), false},
	}
	models := []struct {
		intBits, ptrBits int
		rows             []row
	}{
		{64, 64, []row{
			{"int", constant(maxI64), true}, {"int", wide(two63), false},
			{"uint", wide(maxU64), true}, {"uint", constant(-1), false},
			{"ptr", constant(maxI64), true}, {"ptr", wide(maxU64), false},
			{"uptr", wide(two63), true}, {"uptr", wide(maxU64), true},
		}},
		{32, 64, []row{
			{"int", constant(2147483647), true}, {"int", constant(2147483648), false},
			{"uint", constant(4294967295), true}, {"uint", constant(4294967296), false}, {"uint", wide(maxU64), false},
			{"ptr", constant(maxI64), true}, {"ptr", wide(two63), false},
			{"uptr", wide(maxU64), true},
		}},
		{32, 32, []row{
			{"int", constant(2147483647), true}, {"int", constant(2147483648), false},
			{"uint", constant(4294967295), true}, {"uint", constant(4294967296), false},
			{"ptr", constant(2147483647), true}, {"ptr", constant(2147483648), false},
			{"uptr", constant(4294967295), true}, {"uptr", constant(4294967296), false}, {"uptr", wide(two63), false}, {"uptr", wide(maxU64), false},
		}},
	}
	for _, model := range models {
		tc := NewWithPlatformSizes(object.NewEnvironment(), model.intBits, model.ptrBits)
		for _, r := range append(append([]row{}, fixed...), model.rows...) {
			if got := tc.valueArgumentFits(r.argument, r.kind); got != r.fits {
				t.Errorf("int %d, ptr %d: %s within %s: %t, want %t", model.intBits, model.ptrBits, r.argument, r.kind, got, r.fits)
			}
		}
	}
}

// TestAConstantIsTheNumberWritten holds the constant to the number through
// each of its spellings: a literal of 2^63 and above is that number in the
// instance's name, in the literal an instance holds and in the syntax a
// backend reads back from the name, and two numbers are two constants.
func TestAConstantIsTheNumberWritten(t *testing.T) {
	literal := func(value int64, wide bool) *ast.IntegerLiteral { return &ast.IntegerLiteral{Value: value, Wide: wide} }
	for _, c := range []struct {
		written *ast.IntegerLiteral
		atom    string
	}{
		{literal(0, false), "0"},
		{literal(300, false), "300"},
		{literal(9223372036854775807, false), "9223372036854775807"},
		{literal(-9223372036854775808, true), "9223372036854775808"},
		{literal(-1, true), "18446744073709551615"},
	} {
		constant := valueArgumentOf(c.written)
		if got := constant.String(); got != c.atom {
			t.Errorf("the constant of %s is spelled %s", c.atom, got)
		}
		if got := ValueArgumentAtom(c.written); got != c.atom {
			t.Errorf("the atom of %s is %s", c.atom, got)
		}
		if atom, ok := typeAtom(constant); !ok || atom != c.atom {
			t.Errorf("the name atom of %s is %q, %t", c.atom, atom, ok)
		}
		held := constant.Literal()
		if held.Value != c.written.Value || held.Wide != c.written.Wide || held.Token.Literal != c.atom {
			t.Errorf("the literal an instance holds for %s is %q with value %d, wide %t", c.atom, held.Token.Literal, held.Value, held.Wide)
		}
		read, isLiteral := ArgumentAtomSyntax(c.atom).(*ast.IntegerLiteral)
		if !isLiteral || read.Value != c.written.Value || read.Wide != c.written.Wide {
			t.Errorf("the atom %s is read back as %#v", c.atom, ArgumentAtomSyntax(c.atom))
		}
	}
	if valueArgumentOf(literal(-1, true)).Equals(&ConstIntType{Value: -1}) {
		t.Errorf("18446744073709551615 and -1 are one constant")
	}
	if !valueArgumentOf(literal(-1, true)).Equals(valueArgumentOf(literal(-1, true))) {
		t.Errorf("18446744073709551615 is not the constant it is")
	}
	for _, atom := range []string{"u8", "Tag_4", "", "18446744073709551616", "-1"} {
		if _, isLiteral := ArgumentAtomSyntax(atom).(*ast.IntegerLiteral); isLiteral {
			t.Errorf("the atom %q is read back as a constant", atom)
		}
	}
}

// TestAValueArgumentIsRefusedWhereItIsGiven holds the place and the words
// of the refusal (docs/spec/20-types.md section 11.0): once, at the
// literal an application or a call writes, at the name where a generic
// function stands as a value, and at the application in the template
// where a generic declaration hands its own parameter on.
func TestAValueArgumentIsRefusedWhereItIsGiven(t *testing.T) {
	for _, c := range []struct {
		name, source string
		line, column int
		says         string
	}{
		{"a type application", "Buf[N: u8]: type = struct { bytes: [N]u8 }\nmain: (): i32 {\n  b: Buf[300]\n  0\n}\n",
			3, 10, "Buf: literal 300 does not fit in type u8 (const parameter N)"},
		{"the second argument of an application", "Ring[T, N: u8]: type = struct { buffer: [N]T }\nmain: (): i32 {\n  r: Ring[u16, 256]\n  0\n}\n",
			3, 16, "Ring: literal 256 does not fit in type u8 (const parameter N)"},
		{"an application read twice", "Buf[N: u8]: type = struct { bytes: [N]u8 }\nread: (b: Buf[300]): u8 = b.bytes[0]\nmain: (): i32 = 0\n",
			2, 15, "Buf: literal 300 does not fit in type u8 (const parameter N)"},
		{"a hexadecimal literal", "Buf[N: u8]: type = struct { bytes: [N]u8 }\nmain: (): i32 {\n  b: Buf[0x12C]\n  0\n}\n",
			3, 10, "Buf: literal 300 does not fit in type u8 (const parameter N)"},
		{"a literal of 2^63 and above", "Tag[N: i64]: type = struct { x: u8 }\nmain: (): i32 {\n  t: Tag[18446744073709551615]\n  0\n}\n",
			3, 10, "Tag: literal 18446744073709551615 does not fit in type i64 (const parameter N)"},
		{"a parameter handed on by a type", "Buf[N: u8]: type = struct { bytes: [N]u8 }\nPair[M: u16]: type = struct { left: Buf[M] }\nmain: (): i32 {\n  p: Pair[300]\n  0\n}\n",
			2, 37, "Buf: literal 300 does not fit in type u8 (const parameter N)"},
		// An instance of a function holds the literal where the template
		// names the parameter, so the place is the argument's own.
		{"a parameter handed on by a function", "Buf[N: u8]: type = struct { bytes: [N]u8 }\nsize[M: u16]: (): u32 = size_of[Buf[M]]()\nmain: (): i32 = i32_bits_u32(size[300]())\n",
			2, 37, "Buf: literal 300 does not fit in type u8 (const parameter N)"},
		{"the name of a generic function as a value", "len_of[N: u8]: (v: [N]u8): u32 = u32(N)\nmain: (): i32 {\n  f: ([300]u8) -> u32 = len_of\n  0\n}\n",
			3, 25, "len_of: literal 300 does not fit in type u8 (const parameter N)"},
		{"a call at a literal of 2^63 and above", "count[N: i8]: (): i8 = N\nmain: (): i32 = i32(count[18446744073709551615]())\n",
			2, 48, "count: literal 18446744073709551615 does not fit in type i8 (const parameter N)"},
	} {
		t.Run(c.name, func(t *testing.T) {
			tc := checkedGeneric(t, c.source)
			var found []string
			for _, d := range tc.Diagnostics() {
				if d.Code != CodeLiteralRange {
					continue
				}
				found = append(found, d.Message)
				if !strings.Contains(d.Message, c.says) {
					t.Errorf("says %q, want %q", d.Message, c.says)
				}
				if line, column := int(d.Range.Start.Line)+1, int(d.Range.Start.Character)+1; line != c.line || column != c.column {
					t.Errorf("at %d:%d, want %d:%d (%q)", line, column, c.line, c.column, d.Message)
				}
			}
			if len(found) != 1 {
				t.Errorf("want one %s, got %d: %v among %v", CodeLiteralRange, len(found), found, tc.Errors())
			}
		})
	}
}
