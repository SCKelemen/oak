package pkgreach

// The spliced bootstrap library and the names it takes from the language.
//
// A float intrinsic and a compiler-known library step aside for a binding
// of their name at every stage that knows them, and each stage asks by the
// spelling. The spliced library stands in the flat program beside the
// root, whose declarations keep their names, so what the library wrote for
// the language's was the program's: with `is_nan[T]: (x: T): Bool = true`
// in a file that imports the testing library, test_ulp_distance_f64 called
// the program's function and gave 0 for 1.0 and 2.0, in the built program
// and for both provers; a declaration that did not fit the library's call
// was refused in the library's file.
//
// A row is one such name that a spliced file uses: the float intrinsic it
// calls, the library it names a member of. The program declares the name
// as a function, as a generic function and as a binding, in a file given
// alone and in a directory, and each program has a twin: one states a true
// theorem about a library function that uses the name, the other a false
// one. Every program builds and gives 42: its own declaration is what its
// own name means, and the library's function gives what it gives where the
// program declares nothing.
//
// A function is declared twice more, with a function of the program that
// calls it by uniform call syntax (docs/spec/10-syntax.md section 13). The
// label of such a call is left as it is written where the declaration
// takes the root's internal spelling, and it names what an identifier of
// its spelling names at the call: the program's function.
//
// The testing library is most often imported by a test file of a package
// whose own file declares the name, so each of its rows has that program
// too, as a test build: `oak test` refused it in the library's file, and
// a package with a top-level `c` could not be tested.

// SplicedName is one name the spliced library takes from the language.
type SplicedName struct {
	// Name is the spelling: a float intrinsic, a compiler-known library.
	Name string
	// Import is the bootstrap import that splices the file that uses it.
	Import string
	// Uses says what the library does with the name.
	Uses string
	// function, generic and binding declare the name in the program; each
	// own is true exactly when the name means that declaration there.
	function, ownFunction string
	generic, ownGeneric   string
	binding, ownBinding   string
	// through is a function of the program that calls the program's
	// function by uniform call syntax, and each ownThrough is true exactly
	// when that call is of the program's declaration.
	through                               string
	ownThroughFunction, ownThroughGeneric string
	// extra is what else the program declares to reach the library's
	// function; holds is true of that function and fails is false; right
	// is true when the function gives what it gives without the
	// program's declaration.
	extra, holds, fails, right string
}

const sixteen = "[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]"

// SplicedNames lists the rows: every float intrinsic a spliced file calls
// and every compiler-known library a spliced file names a member of. The
// compiler's test holds the list to the spliced texts
// (compiler/package_reach_test.go), so a library file that starts to use
// another one fails it until the name has its row.
func SplicedNames() []SplicedName {
	return []SplicedName{
		{
			Name: "is_nan", Import: "testing", Uses: "test_ulp_distance_f64 calls the intrinsic",
			function: "is_nan: (x: f64): Bool = true", ownFunction: "is_nan(0.5)",
			generic: "is_nan[T]: (x: T): Bool = true", ownGeneric: "is_nan(0.5)",
			binding: "is_nan: Bool = true", ownBinding: "is_nan",
			through:            "through: (x: f64): Bool = x.is_nan()",
			ownThroughFunction: "through(0.5)", ownThroughGeneric: "through(0.5)",
			holds: "test_ulp_distance_f64(1.0, 2.0) != u64(0)",
			fails: "test_ulp_distance_f64(1.0, 2.0) == u64(0)",
			right: "test_ulp_distance_f64(1.0, 1.0) == u64(0) && test_ulp_distance_f64(1.0, 2.0) != u64(0)",
		},
		{
			Name: "c", Import: "testing", Uses: "test_check reports through c.UInt32(id)",
			function: "c: (x: u32): u32 = x + u32(1)", ownFunction: "c(u32(1)) == u32(2)",
			generic: "c[T]: (x: T): T = x", ownGeneric: "c(u32(2)) == u32(2)",
			binding: "c: u32 = 2", ownBinding: "c == u32(2)",
			through:            "through: (x: u32): u32 = x.c()",
			ownThroughFunction: "through(u32(1)) == u32(2)", ownThroughGeneric: "through(u32(2)) == u32(2)",
			extra: block("checked: (ok: Bool): u32", "test_check(ok, u32(1))", "u32(42)"),
			holds: "checked(true) == u32(42)",
			fails: "checked(true) == u32(41)",
			right: "checked(true) == u32(42)",
		},
		{
			Name: "simd", Import: "std", Uses: "bytes_equal compares sixteen bytes at a time with simd.xor_u8x16",
			function: "simd: (x: u32): u32 = x + u32(1)", ownFunction: "simd(u32(1)) == u32(2)",
			generic: "simd[T]: (x: T): T = x", ownGeneric: "simd(u32(2)) == u32(2)",
			binding: "simd: u32 = 2", ownBinding: "simd == u32(2)",
			through:            "through: (x: u32): u32 = x.simd()",
			ownThroughFunction: "through(u32(1)) == u32(2)", ownThroughGeneric: "through(u32(2)) == u32(2)",
			extra: block("same: (): Bool", "a: [16]u8 = "+sixteen, "b: [16]u8 = "+sixteen, "bytes_equal(view(&a), view(&b))"),
			holds: "same()",
			fails: "!same()",
			right: "same()",
		},
	}
}

// uniformLeft is Program.Left of a program whose function gave its
// spelling up and is called by uniform call syntax.
const uniformLeft = "refused with OAK-T0000 (no method or function of the label's spelling): the label of a uniform call is looked up as it is written, until the call asks what an identifier of that spelling means in the root (D43)"

// spliced builds the cells of the rows: for each name, each kind of
// declaration and each way to give the program to a command, the program
// with the true theorem and its twin with the false one.
func spliced() []Cell {
	var cells []Cell
	for _, row := range SplicedNames() {
		for _, declared := range []struct{ kind, decl, own, left string }{
			{"a function", row.function, row.ownFunction, ""},
			{"a generic function", row.generic, row.ownGeneric, ""},
			{"a binding", row.binding, row.ownBinding, ""},
			{"a function it calls by uniform call syntax", lines(row.function, row.through), row.ownThroughFunction, uniformLeft},
			{"a generic function it calls by uniform call syntax", lines(row.generic, row.through), row.ownThroughGeneric, uniformLeft},
		} {
			for _, alone := range []bool{true, false} {
				program := func(role, theorem, statement string, holds bool) Program {
					text := lines(
						"import("+row.Import+")",
						declared.decl,
						row.extra,
						theorem+": theorem () { "+statement+" }",
						"main: (): i32 = ("+declared.own+" && "+row.right+") ? 42 | 1",
					) + "\n"
					files := map[string]string{"main.oak": text}
					if !alone {
						files = module(files)
					}
					return Program{Role: role, Files: files, Alone: alone, Builds: true, Value: 42, Theorem: theorem, Holds: holds, HostLinked: row.Import == "testing", Left: declared.left}
				}
				where := "in a directory"
				if alone {
					where = "in a file given alone"
				}
				cells = append(cells, Cell{
					Kind:     row.Name + ", which the spliced " + row.Import + " library takes from the language",
					Position: "declared by the program as " + declared.kind + ", " + where,
					Programs: []Program{
						program("holds", "holds", row.holds, true),
						program("fails", "fails", row.fails, false),
					},
				})
			}
		}
		if row.Import != "testing" {
			continue
		}
		// The package's own file declares the name and a test file of
		// the package imports the library: the test build is the program
		// that splices it.
		for _, declared := range []struct{ kind, decl, own string }{
			{"a function", row.function, row.ownFunction},
			{"a generic function", row.generic, row.ownGeneric},
			{"a binding", row.binding, row.ownBinding},
		} {
			cells = append(cells, Cell{
				Kind:     row.Name + ", which the spliced " + row.Import + " library takes from the language",
				Position: "declared by the package's file as " + declared.kind + ", where a test file imports the library",
				Programs: []Program{{Role: "control", Tests: true, Builds: true, Value: 42, Files: module(map[string]string{
					"main.oak": rootFile("",
						declared.decl,
						"answer: theorem () { "+declared.own+" }",
						"main: (): i32 = ("+declared.own+") ? 42 | 1"),
					"main_test.oak": rootFile("import("+row.Import+")",
						row.extra,
						block("TestOwn: (): ()", "test_check("+declared.own+", u32(1001))", "test_check("+row.right+", u32(1002))")),
				})}},
			})
		}
	}
	return cells
}
