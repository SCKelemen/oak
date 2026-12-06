package genericargs

import "strings"

// The rows that are written out one by one: an argument whose spelling
// the instance holds for something else, two arguments that were one
// instance, the package's own text spelling its argument, what an
// argument may not be, and the forms the chapter does not settle.

// written is one such row before it is placed in each importer.
type writtenRow struct {
	kind, use string
	// generic are the generic packages of the row and others its other
	// packages, by path; im is the importer's text.
	generic, others map[string]string
	im              importer
	// twinOthers and twinIm are the twin's. A row with a code has none.
	twinOthers map[string]string
	twinIm     importer
	code, open string
	// asTwin says the twin may be refused, and the row is held to what
	// it is told.
	asTwin bool
	// importers are the importers the row is placed in: the root, a
	// nested module and a package where it is nil.
	importers []string
}

// refinementOf is a refinement of a builtin under a name.
func refinementOf(name, base, bound string) string {
	return name + ": type = " + base + " where value > " + bound + "\n"
}

// pub exports every declaration of a text.
func pub(text string) string {
	lines := strings.Split(strings.TrimRight(text, "\n"), "\n")
	for i, line := range lines {
		lines[i] = "pub " + line
	}
	return strings.Join(lines, "\n") + "\n"
}

// one is the import of `g` at an argument under the alias inst.
func one(arg string) string { return "inst := " + imp("g") + "[" + arg + "]" }

// spelledLike is a row whose argument is a type the importer declares
// under a spelling the generic package holds for something else. types
// are the importer's declarations; the twin has them in package t.
func spelledLike(use, params, text, arg, types, call, writtenText string) writtenRow {
	return writtenRow{
		kind:       "spelled-like",
		use:        use,
		generic:    map[string]string{"g/g.oak": "package g[" + params + "]\n\n" + text},
		im:         importer{imports: []string{one(arg)}, decls: []string{types}, run: strings.ReplaceAll(call, "%I", "inst")},
		twinOthers: map[string]string{"t/t.oak": "package t\n\n" + pub(types), "gw/gw.oak": "package gw\n\n" + imp("t") + "\n\n" + writtenText},
		twinIm:     importer{imports: []string{imp("gw")}, run: strings.ReplaceAll(call, "%I", "gw")},
	}
}

func writtenRows() []writtenRow {
	sized := "pub probe: (): u32 = u32(size_of[T]())\n"
	made := "pub probe: (): u32 = u32(T(42))\n"
	wide := refinementOf("T", "u64", "50")
	narrow := refinementOf("U", "u16", "5")
	middle := refinementOf("V", "u32", "5")
	rows := []writtenRow{
		// Two parameters, and the arguments are types of the importer
		// under the other parameter's name.
		spelledLike("another-parameter-swapped-size", "T, U", sized, "U, T", wide+narrow, "%I.probe() + 40", "pub probe: (): u32 = u32(size_of[t.U]())\n"),
		spelledLike("another-parameter-swapped-value", "T, U", made, "U, T", wide+narrow, "%I.probe()", "pub probe: (): u32 = u32(t.U(42))\n"),
		// Three parameters, each argument under the next one's name.
		spelledLike("another-parameter-rotated-size", "T, U, V", sized, "U, V, T", wide+narrow+middle, "%I.probe() + 40", "pub probe: (): u32 = u32(size_of[t.U]())\n"),
		spelledLike("another-parameter-rotated-value", "T, U, V", made, "U, V, T", wide+narrow+middle, "%I.probe()", "pub probe: (): u32 = u32(t.U(42))\n"),
		// The first argument is under the second parameter's name, and
		// the second argument is a builtin.
		spelledLike("another-parameter-chained-size", "T, U", sized, "U, u8", narrow, "%I.probe() + 40", "pub probe: (): u32 = u32(size_of[t.U]())\n"),
		// A type of the importer under the name of a value parameter.
		spelledLike("a-value-parameter", "N: u32, T", "pub probe: (): u32 = u32(size_of[T]()) + N\n", "40, N", refinementOf("N", "u16", "5"), "%I.probe()", "pub probe: (): u32 = u32(size_of[t.N]()) + 40\n"),
		// A member of the generic package under the argument's name.
		spelledLike("a-member-of-the-package", "T", "pub Item: type = struct { a: u8 }\n"+sized, "Item", refinementOf("Item", "u16", "5"), "%I.probe() + 40", "pub Item: type = struct { a: u8 }\npub probe: (): u32 = u32(size_of[t.Item]())\n"),
		// A parameter of a function of the package.
		spelledLike("a-parameter-of-a-function", "T", "pub probe: (howmany: u32): u32 = howmany + u32(size_of[T]())\n", "howmany", refinementOf("howmany", "u16", "5"), "%I.probe(u32(40))", "pub probe: (howmany: u32): u32 = howmany + u32(size_of[t.howmany]())\n"),
		// A local of a function of the package.
		spelledLike("a-local-of-a-function", "T", "pub probe: (): u32 {\n  howmany: u32 = 40\n  howmany + u32(size_of[T]())\n}\n", "howmany", refinementOf("howmany", "u16", "5"), "%I.probe()", "pub probe: (): u32 {\n  howmany: u32 = 40\n  howmany + u32(size_of[t.howmany]())\n}\n"),
		// A type parameter of a generic function of the package.
		spelledLike("a-type-parameter-of-a-function", "T", "pub probe[X]: (v: X): u32 = u32(size_of[T]())\n", "X", refinementOf("X", "u16", "5"), "%I.probe[u64](u64(1)) + 40", "pub probe[X]: (v: X): u32 = u32(size_of[t.X]())\n"),
	}
	// A parameter of the package under a builtin type's name: no
	// declaration of the importer is in it, so the row is the same in
	// every importer.
	rows = append(rows, writtenRow{
		kind:       "spelled-like",
		use:        "a-parameter-named-like-a-builtin",
		generic:    map[string]string{"g/g.oak": "package g[T, u8]\n\n" + sized},
		im:         importer{imports: []string{one("u8, u16")}, run: "inst.probe() + 41"},
		twinOthers: map[string]string{"gw/gw.oak": "package gw\n\npub probe: (): u32 = u32(size_of[u8]())\n"},
		twinIm:     importer{imports: []string{imp("gw")}, run: "gw.probe() + 41"},
	})
	// An import alias of the generic package under the argument's name.
	library := "package lib\n\npub forty: (): u32 = 40\n"
	rows = append(rows, writtenRow{
		kind:    "spelled-like",
		use:     "an-alias-of-the-package",
		generic: map[string]string{"g/g.oak": "package g[T]\n\n" + imp("lib") + "\n\npub probe: (): u32 = u32(size_of[T]()) + lib.forty()\n"},
		others:  map[string]string{"lib/lib.oak": library},
		im:      importer{imports: []string{one("lib")}, decls: []string{refinementOf("lib", "u16", "5")}, run: "inst.probe()"},
		twinOthers: map[string]string{
			"lib/lib.oak": library,
			"t/t.oak":     "package t\n\n" + pub(refinementOf("lib", "u16", "5")),
			"gw/gw.oak":   "package gw\n\n" + imp("lib") + "\n" + imp("t") + "\n\npub probe: (): u32 = u32(size_of[t.lib]()) + lib.forty()\n",
		},
		twinIm: importer{imports: []string{imp("gw")}, run: "gw.probe()"},
	})

	// A name the generic package binds by a selective import under the
	// argument's name.
	rows = append(rows, writtenRow{
		kind:    "spelled-like",
		use:     "a-selective-name-of-the-package",
		generic: map[string]string{"g/g.oak": "package g[T]\n\n{ forty } := " + imp("lib") + "\n\npub probe: (): u32 = u32(size_of[T]()) + forty()\n"},
		others:  map[string]string{"lib/lib.oak": library},
		im:      importer{imports: []string{one("forty")}, decls: []string{refinementOf("forty", "u16", "5")}, run: "inst.probe()"},
		twinOthers: map[string]string{
			"lib/lib.oak": library,
			"t/t.oak":     "package t\n\n" + pub(refinementOf("forty", "u16", "5")),
			"gw/gw.oak":   "package gw\n\n{ forty } := " + imp("lib") + "\n" + imp("t") + "\n\npub probe: (): u32 = u32(size_of[t.forty]()) + forty()\n",
		},
		twinIm: importer{imports: []string{imp("gw")}, run: "gw.probe()"},
	})
	// An alias of the generic package under the argument's name, where
	// the parameter stands before a dot: `T.Left(42)` is a variant of the
	// argument, and was read as a member of the package behind the alias.
	sum := "lib: type = Left: u32 | Right: u32\n"
	rows = append(rows, writtenRow{
		kind:    "spelled-like",
		use:     "an-alias-of-the-package-before-a-dot",
		generic: map[string]string{"g/g.oak": "package g[T]\n\n" + imp("lib") + "\n\npub probe: (): u32 {\n  made: T = T.Left(2)\n  (made ? .Left(v) => v | .Right(w) => w + 100) + lib.forty()\n}\n"},
		others:  map[string]string{"lib/lib.oak": library},
		im:      importer{imports: []string{one("lib")}, decls: []string{sum}, run: "inst.probe()"},
		twinOthers: map[string]string{
			"lib/lib.oak": library,
			"t/t.oak":     "package t\n\n" + pub(sum),
			"gw/gw.oak":   "package gw\n\n" + imp("lib") + "\n" + imp("t") + "\n\npub probe: (): u32 {\n  made: t.lib = t.lib.Left(2)\n  (made ? .Left(v) => v | .Right(w) => w + 100) + lib.forty()\n}\n",
		},
		twinIm: importer{imports: []string{imp("gw")}, run: "gw.probe()"},
	})
	// A parameter of a function of the package that holds a function and
	// is spelled like a builtin that is called by its name, `len`, under
	// which the importer declares a type. The loader gives such a binder
	// and its uses an internal name (compiler/builtin_shadow.go), by the
	// spelling, and the argument is no use of the binder. The type is a
	// record and no refinement: a refinement of the root takes the call
	// of its name in every text of the program, the library's too
	// (requests note, D94), which is another matter than this row's.
	held := "pub probe: (len: (u32) -> u32): u32 = u32(size_of[%T]()) + len(u32(0))\n"
	forty := "forty: (x: u32): u32 = x + 40\n"
	underLen := "len: type = struct { a: u16 }\n"
	rows = append(rows, writtenRow{
		kind:    "spelled-like",
		use:     "a-function-held-under-a-builtins-name",
		generic: map[string]string{"g/g.oak": "package g[T]\n\n" + at(held, "T")},
		im:      importer{imports: []string{one("len")}, decls: []string{underLen, forty}, run: "inst.probe(forty) - 0"},
		twinOthers: map[string]string{
			"t/t.oak":   "package t\n\n" + pub(underLen),
			"gw/gw.oak": "package gw\n\n" + imp("t") + "\n\n" + at(held, "t.len"),
		},
		twinIm: importer{imports: []string{imp("gw")}, decls: []string{forty}, run: "gw.probe(forty) - 0"},
	})

	// A type member of the signature a sealed import of the generic
	// package is held to, under the argument's name. The members of a
	// signature name each other (section 6.3), and the argument is none of
	// them: `pass: (T) -> T` at `u16` is over the builtin, where the
	// loader read the signature's own member `u16`. The twin's member has
	// a name of its own, since one spelling cannot say both.
	sealedBy := func(member string) string {
		return "package lib\n\npub " + member + ": type = struct { v: u32 }\npub pass: (x: u16): u16 = x\n"
	}
	rows = append(rows, writtenRow{
		kind:    "spelled-like",
		use:     "a-type-member-of-a-sealed-signature",
		generic: map[string]string{"g/g.oak": "package g[T]\n\nh: { u16: type, pass: (T) -> T } = " + imp("lib") + "\n\npub probe: (x: T): u32 = u32(h.pass(x))\n"},
		others:  map[string]string{"lib/lib.oak": sealedBy("u16")},
		im:      importer{imports: []string{one("u16")}, run: "inst.probe(u16(42))"},
		twinOthers: map[string]string{
			"lib/lib.oak": sealedBy("Key"),
			"gw/gw.oak":   "package gw\n\nh: { Key: type, pass: (u16) -> u16 } = " + imp("lib") + "\n\npub probe: (x: u16): u32 = u32(h.pass(x))\n",
		},
		twinIm: importer{imports: []string{imp("gw")}, run: "gw.probe(u16(42))"},
	})

	// Two arguments that had one identity: an application of a generic
	// type and a type whose name is the application's customary symbol.
	// In the root that name is Wrap_u8; in another package the internal
	// name of Wrap_8 is the one that met it.
	for _, name := range []string{"Wrap_u8", "Wrap_8"} {
		types := "Wrap[X]: type = struct { v: X }\n" + refinementOf(name, "u64", "5")
		rows = append(rows, writtenRow{
			kind:    "one-identity",
			use:     "an-application-and-" + name,
			generic: map[string]string{"g/g.oak": "package g[T]\n\n" + sized},
			im: importer{
				imports: []string{"first := " + imp("g") + "[Wrap[u8]]", "second := " + imp("g") + "[" + name + "]"},
				decls:   []string{types},
				run:     "second.probe() + first.probe() + 33",
			},
			twinOthers: map[string]string{
				"t/t.oak":           "package t\n\n" + pub(types),
				"gfirst/gfirst.oak": "package gfirst\n\n" + imp("t") + "\n\npub probe: (): u32 = u32(size_of[t.Wrap[u8]]())\n",
				"gother/gother.oak": "package gother\n\n" + imp("t") + "\n\npub probe: (): u32 = u32(size_of[t." + name + "]())\n",
			},
			twinIm: importer{imports: []string{imp("gfirst"), imp("gother")}, run: "gother.probe() + gfirst.probe() + 33"},
		})
	}
	// An array type and a type whose name is the array's atom.
	arrayTypes := refinementOf("u8_2", "u64", "5")
	rows = append(rows, writtenRow{
		kind:    "one-identity",
		use:     "an-array-and-u8_2",
		generic: map[string]string{"g/g.oak": "package g[T]\n\n" + sized},
		im: importer{
			imports: []string{"first := " + imp("g") + "[[2]u8]", "second := " + imp("g") + "[u8_2]"},
			decls:   []string{arrayTypes},
			run:     "second.probe() + first.probe() + 32",
		},
		twinOthers: map[string]string{
			"t/t.oak":           "package t\n\n" + pub(arrayTypes),
			"gfirst/gfirst.oak": "package gfirst\n\npub probe: (): u32 = u32(size_of[[2]u8]())\n",
			"gother/gother.oak": "package gother\n\n" + imp("t") + "\n\npub probe: (): u32 = u32(size_of[t.u8_2]())\n",
		},
		twinIm: importer{imports: []string{imp("gfirst"), imp("gother")}, run: "gother.probe() + gfirst.probe() + 32"},
	})

	// The generic package's own text spells a declaration of its
	// importer, which is its argument: the text names nothing of the
	// importer (section 3.4), at this argument as at any other.
	rows = append(rows, writtenRow{
		kind:    "own-text",
		use:     "spells-its-argument",
		generic: map[string]string{"g/g.oak": "package g[T]\n\n" + sized + "pub other: (): u32 = u32(size_of[Ow]())\n"},
		im:      importer{imports: []string{one("Ow")}, decls: []string{refinementOf("Ow", "u16", "5")}, run: "inst.probe() + inst.other() + 38"},
		code:    "OAK-T1002",
	})

	// What an argument may not be (section 6.7; sections 6.1 and 3.4 for
	// a name of another package).
	lib := "package t\n\npub Ow: type = u16 where value > 5\nHidden: type = u16 where value > 5\npub helper: (): u32 = 2\npub LIMIT: u32 = 2\n"
	refused := func(use, arg, code string, imports, decls []string, others map[string]string) writtenRow {
		return writtenRow{
			kind:    "no-argument",
			use:     use,
			generic: map[string]string{"g/g.oak": "package g[T]\n\n" + sized},
			others:  others,
			im:      importer{imports: append(append([]string(nil), imports...), one(arg)), decls: decls, run: "inst.probe() + 40"},
			code:    code,
		}
	}
	withLib := map[string]string{"t/t.oak": lib}
	rows = append(rows,
		refused("a-type-its-package-keeps-private", "t.Hidden", "OAK-M0106", []string{imp("t")}, nil, withLib),
		refused("a-name-its-package-does-not-declare", "t.Nothing", "OAK-M0105", []string{imp("t")}, nil, withLib),
		refused("a-function-of-a-package", "t.helper", "OAK-M0302", []string{imp("t")}, nil, withLib),
		refused("a-constant-of-a-package", "t.LIMIT", "OAK-M0302", []string{imp("t")}, nil, withLib),
		refused("a-function-of-the-importer", "helper", "OAK-M0302", nil, []string{"helper: (): u32 = 2\n"}, nil),
		refused("a-constant-of-the-importer", "LIMIT", "OAK-M0302", nil, []string{"LIMIT: u32 = 2\n"}, nil),
		refused("a-builtin-the-loader-does-not-list", "any", "OAK-M0302", nil, nil, nil),
	)
	// A value parameter is held to its kind where the import writes the
	// argument, as a generic function holds its own (OAK-T1501).
	rows = append(rows, writtenRow{
		kind:    "no-argument",
		use:     "a-value-outside-its-kind",
		generic: map[string]string{"g/g.oak": "package g[N: u8]\n\npub probe: (): u32 = u32(N)\n"},
		im:      importer{imports: []string{one("300")}, run: "inst.probe() - u32(258)"},
		code:    "OAK-T1501",
	})

	// The kinds of a value parameter are those of a generic function's
	// (docs/spec/20-types.md section 11.0). Any other name after the colon
	// is a requirement the package declares, and a builtin type is none:
	// `package g[N: Bool]` was a value parameter of a package, where a
	// generic function is told that it names no requirement (OAK-T0101).
	for _, kind := range []string{"Bool", "u128", "f32", "string"} {
		rows = append(rows, writtenRow{
			kind:    "no-argument",
			use:     "a-value-of-the-kind-" + kind,
			generic: map[string]string{"g/g.oak": "package g[N: " + kind + "]\n\npub probe: (): u32 = 42\n"},
			im:      importer{imports: []string{one("3")}, run: "inst.probe()"},
			code:    "OAK-T0101",
		})
	}

	// A builtin type that the loader's list does not hold, beside a
	// declaration of the importer under its name: the name written where
	// a type stands is the builtin, so the instance is the one the root
	// makes today, in every importer.
	for _, name := range []string{"any", "never"} {
		beside := []string{refinementOf(name, "u16", "5")}
		rows = append(rows,
			writtenRow{
				kind:    "unlisted-builtin-beside-a-declaration",
				use:     name + "-size",
				generic: map[string]string{"g/g.oak": "package g[T]\n\n" + sized},
				im:      importer{imports: []string{one(name)}, decls: beside, run: "inst.probe() + 40"},
				code:    "OAK-R0303",
			},
			writtenRow{
				kind:       "unlisted-builtin-beside-a-declaration",
				use:        name + "-unread",
				generic:    map[string]string{"g/g.oak": "package g[T]\n\npub probe: (): u32 = 42\n"},
				im:         importer{imports: []string{one(name)}, decls: beside, run: "inst.probe()"},
				twinOthers: map[string]string{"gw/gw.oak": "package gw\n\npub probe: (): u32 = 42\n"},
				twinIm:     importer{imports: []string{imp("gw")}, decls: []string{refinementOf("Own", "u16", "5")}, run: "gw.probe()"},
			},
		)
	}

	// The import of the argument's package is written after the import
	// that names it: an alias is a name of the package, in every file.
	rows = append(rows, writtenRow{
		kind:       "import-order",
		use:        "the-arguments-package-imported-after",
		generic:    map[string]string{"g/g.oak": "package g[T]\n\n" + sized},
		others:     map[string]string{"t/t.oak": typesPackage()},
		im:         importer{imports: []string{one("t.Ow"), imp("t")}, run: "inst.probe() + 40"},
		twinOthers: map[string]string{"t/t.oak": typesPackage(), "gw/gw.oak": "package gw\n\n" + imp("t") + "\n\npub probe: (): u32 = u32(size_of[t.Ow]())\n"},
		twinIm:     importer{imports: []string{imp("gw")}, run: "gw.probe() + 40"},
	})

	// The abstract type of a sealed import. The importer names its fresh
	// type (section 6.3), which is opaque for the importer and for no
	// other package: whether an instance may hold it is not settled, and
	// an argument named through a sealed import is refused until it is.
	sealedLib := "package t\n\npub Key: type = struct { v: u16 }\npub make: (v: u16): Key = Key { v: v }\npub read: (k: Key): u16 = k.v\n"
	sealed := "h: { Key: type, make: (u16) -> Key, read: (Key) -> u16 } = " + imp("t")
	rows = append(rows, writtenRow{
		kind:    "sealed",
		use:     "an-abstract-type-passed-through",
		generic: map[string]string{"g/g.oak": "package g[T]\n\npub probe: (x: T): T = x\n"},
		others:  map[string]string{"t/t.oak": sealedLib},
		im:      importer{imports: []string{sealed, one("h.Key")}, run: "u32(h.read(inst.probe(h.make(42))))"},
		code:    "OAK-M0302",
	})

	// A parameter of a function of the package under the name of the
	// package's value parameter: the function's parameter is its own.
	rows = append(rows, writtenRow{
		kind:       "own-binder",
		use:        "a-parameter-under-the-value-parameters-name",
		generic:    map[string]string{"g/g.oak": "package g[N: u32]\n\npub pick: (N: u32): u32 = N\npub probe: (): u32 = N\n"},
		im:         importer{imports: []string{one("3")}, run: "inst.pick(u32(39)) + inst.probe()"},
		twinOthers: map[string]string{"gw/gw.oak": "package gw\n\npub pick: (N: u32): u32 = N\npub probe: (): u32 = 3\n"},
		twinIm:     importer{imports: []string{imp("gw")}, run: "gw.pick(u32(39)) + gw.probe()"},
	})

	// A nested module of a generic package.
	rows = append(rows, writtenRow{
		kind:    "nested-in-the-package",
		use:     "a-module-that-reads-the-parameter",
		generic: map[string]string{"g/g.oak": "package g[T]\n\nmodule inner {\n  pub probe: (): u32 = u32(size_of[T]())\n}\n\npub probe: (): u32 = inner.probe()\n"},
		im:      importer{imports: []string{one("u16")}, run: "inst.probe() + 40"},
		twinOthers: map[string]string{
			"gw/gw.oak": "package gw\n\nmodule inner {\n  pub probe: (): u32 = u32(size_of[u16]())\n}\n\npub probe: (): u32 = inner.probe()\n",
		},
		twinIm: importer{imports: []string{imp("gw")}, run: "gw.probe() + 40"},
	})

	// A method declared on the parameter: the receiver's type is the
	// argument, which the instance does not declare (section 6.5).
	rows = append(rows, writtenRow{
		kind:    "method-on-the-parameter",
		use:     "a-type-of-the-importer",
		generic: map[string]string{"g/g.oak": "package g[T]\n\npub fn (s: T) twice(): u32 = s ? .Left(v) => v + v | .Right(w) => w\npub probe: (x: T): u32 = x.twice()\n"},
		im:      importer{imports: []string{one("Sum")}, decls: []string{shapes["sum"].decl}, run: "inst.probe(Sum.Left(21))"},
		code:    "OAK-M0114",
	})

	// The package's own names under the spelling of its parameter. The
	// chapter does not say what they mean; a generic function refuses
	// the same forms as a limit of its copy (OAK-T1007,
	// docs/spec/20-types.md section 11.2).
	notSettled := "the chapter does not say what a name the package binds under its parameter's spelling means"
	rows = append(rows,
		writtenRow{
			kind:    "own-binder",
			use:     "a-local-under-the-parameters-name",
			generic: map[string]string{"g/g.oak": "package g[T]\n\npub probe: (): u32 {\n  T: u32 = 40\n  T + u32(size_of[u16]())\n}\n"},
			im:      importer{imports: []string{one("Ow")}, decls: []string{refinementOf("Ow", "u16", "5")}, run: "inst.probe()"},
			open:    notSettled,
		},
		writtenRow{
			kind:    "own-binder",
			use:     "a-type-parameter-under-the-parameters-name",
			generic: map[string]string{"g/g.oak": "package g[T]\n\npub same[T]: (x: T): T = x\npub probe: (): u32 = u32(size_of[T]())\n"},
			im:      importer{imports: []string{one("Ow")}, decls: []string{refinementOf("Ow", "u16", "5")}, run: "inst.same[u32](u32(40)) + inst.probe()"},
			open:    notSettled,
		},
		writtenRow{
			kind:    "own-binder",
			use:     "a-member-under-the-parameters-name",
			generic: map[string]string{"g/g.oak": "package g[T]\n\nT: type = struct { a: u8 }\npub probe: (): u32 = u32(size_of[T]())\n"},
			im:      importer{imports: []string{one("Ow")}, decls: []string{refinementOf("Ow", "u16", "5")}, run: "inst.probe() + 40"},
			open:    notSettled,
		},
	)
	rows = append(rows, ownLabels()...)
	rows = append(rows, lostUses()...)
	rows = append(rows, behindThePass()...)
	rows = append(rows, asACallSays()...)
	return rows
}

// lostUses are the rows of the one form the copy cannot keep: the
// parameter written as a callee, or as a type argument in brackets after
// a callee, inside the scope of a value the function binds under the
// parameter's spelling. The checker reads a builtin's forms before it
// asks the scope, so at a builtin the instance used to read the type
// there; a copy that leaves the name to the function's binder would call
// the binder. The package is refused as a generic function is for a
// binder under its type parameter's name (OAK-T1007,
// docs/spec/20-types.md section 11.2), at a builtin and at a declared
// type alike.
func lostUses() []writtenRow {
	callee := "pub probe: (): u32 {\n  T: u32 = 40\n  u32(T(2)) + T\n}\n"
	applied := "same[X]: (v: X): X = v\npub probe: (): u32 {\n  T: u32 = 40\n  u32(same[T](2)) + T\n}\n"
	lost := func(use, text, arg string, decls []string) writtenRow {
		return writtenRow{
			kind:    "lost-use",
			use:     use,
			generic: map[string]string{"g/g.oak": "package g[T]\n\n" + text},
			im:      importer{imports: []string{one(arg)}, decls: decls, run: "inst.probe()"},
			code:    "OAK-T1007",
		}
	}
	own := []string{refinementOf("Ow", "u16", "1")}
	return []writtenRow{
		lost("a-callee-under-a-local-at-a-builtin", callee, "u16", nil),
		lost("a-callee-under-a-local-at-a-declared-type", callee, "Ow", own),
		lost("a-type-argument-under-a-local-at-a-builtin", applied, "u16", nil),
		lost("a-type-argument-under-a-local-at-a-declared-type", applied, "Ow", own),
	}
}

// ownLabels are the rows of a label of the generic package under the
// spelling of its parameter: a field, a variant and a method are named
// after a dot, and name nothing in scope. The name after a dot was written
// over with the argument, so `r.T` read the field under the argument's
// spelling where the record has one.
func ownLabels() []writtenRow {
	label := func(use, text string) writtenRow {
		return writtenRow{
			kind:       "own-label",
			use:        use,
			generic:    map[string]string{"g/g.oak": "package g[T]\n\n" + text},
			im:         importer{imports: []string{one("Ow")}, decls: []string{shapes["refinement"].decl}, run: "inst.probe()"},
			twinOthers: map[string]string{"gw/gw.oak": "package gw\n\n" + text},
			twinIm:     importer{imports: []string{imp("gw")}, run: "gw.probe()"},
		}
	}
	record := "pub Rec: type = struct { T: u32, Ow: u32 }\n"
	sum := "pub Own: type = T: u32 | Ow: u32\n"
	return []writtenRow{
		label("a-field-read", record+"pub probe: (): u32 {\n  r := Rec { T: 42, Ow: 7 }\n  r.T\n}\n"),
		label("a-field-written", record+"pub probe: (): u32 {\n  r := Rec { T: 1, Ow: 7 }\n  r.T = 42\n  r.T\n}\n"),
		label("a-variant", sum+"pub probe: (): u32 {\n  s: Own = .T(42)\n  s ? .T(v) => v | .Ow(w) => w + 100\n}\n"),
		label("a-method", sum+"fn (s: Own) T(): u32 = 42\nfn (s: Own) Ow(): u32 = 7\npub probe: (): u32 {\n  s: Own = .T(1)\n  s.T()\n}\n"),
	}
}

// behindThePass are the rows of the stages behind the module pass that
// copy a type or a name: the specialization of a generic function and of
// a generic type, derivation, the operator rewrite and the source
// inliner. What the instance holds for its parameter is read by each of
// them where it stands, and means there what the importer's scope gave
// it. Each row is held to what its twin is told.
func behindThePass() []writtenRow {
	own := func(use, text, call, writtenText, twinCall string, needs bool) writtenRow {
		row := writtenRow{
			kind:       "behind-the-pass",
			use:        use,
			generic:    map[string]string{"g/g.oak": "package g[T]\n\n" + text},
			im:         importer{imports: []string{one("Ow")}, decls: []string{shapes["refinement"].decl}, run: strings.ReplaceAll(call, "%I", "inst")},
			twinOthers: map[string]string{"t/t.oak": typesPackage(), "gw/gw.oak": "package gw\n\n" + imp("t") + "\n\n" + writtenText},
			twinIm:     importer{imports: []string{imp("gw")}, run: strings.ReplaceAll(twinCall, "%I", "gw")},
			asTwin:     true,
		}
		if needs {
			row.twinIm.imports = append([]string{imp("t")}, row.twinIm.imports...)
		}
		return row
	}
	builtin := func(use, text, call string) writtenRow {
		return writtenRow{
			kind:       "behind-the-pass",
			use:        use,
			generic:    map[string]string{"g/g.oak": "package g[T]\n\n" + text},
			im:         importer{imports: []string{one("u16")}, run: strings.ReplaceAll(call, "%I", "inst")},
			twinOthers: map[string]string{"gw/gw.oak": "package gw\n\n" + at(strings.ReplaceAll(text, "T", "%T"), "u16")},
			twinIm:     importer{imports: []string{imp("gw")}, run: strings.ReplaceAll(call, "%I", "gw")},
			asTwin:     true,
		}
	}
	width := "width[X]: (): u32 = u32(size_of[X]())\n"
	pair := "pub Pair: type = struct { first: T, second: T }\npair_eq: (a: Pair, b: Pair): Bool = derive.equal\npub probe: (x: T, y: T): u32 = pair_eq(Pair { first: x, second: y }, Pair { first: x, second: y }) ? 42 | 1\n"
	vec := "pub Vec: type = struct { x: T }\noperator(+) add: (a: Vec, b: Vec): Vec = Vec { x: a.x + b.x }\npub probe: (a: T, b: T): u32 {\n  s := Vec { x: a } + Vec { x: b }\n  u32(s.x)\n}\n"
	record := writtenRow{
		kind:    "behind-the-pass",
		use:     "a-derive-over-a-record-of-the-parameter",
		generic: map[string]string{"g/g.oak": "package g[T]\n\n" + pair},
		im:      importer{imports: []string{one("Rec")}, decls: []string{shapes["record"].decl}, run: "inst.probe(Rec { key: 1 }, Rec { key: 2 })"},
		twinOthers: map[string]string{
			"t/t.oak":   typesPackage(),
			"gw/gw.oak": "package gw\n\n" + imp("t") + "\n\n" + strings.ReplaceAll(strings.ReplaceAll(pair, ": T", ": t.Rec"), "T,", "t.Rec,"),
		},
		twinIm: importer{imports: []string{imp("t"), imp("gw")}, run: "gw.probe(t.Rec { key: 1 }, t.Rec { key: 2 })"},
		asTwin: true,
	}
	return []writtenRow{
		own("a-generic-function-written-at-the-parameter", width+"pub probe: (): u32 = width[T]()\n", "%I.probe() + 40",
			width+"pub probe: (): u32 = width[t.Ow]()\n", "%I.probe() + 40", false),
		own("a-generic-function-inferred-at-the-parameter", "same[X]: (v: X): X = v\npub probe: (x: T): u32 = u32(same(x))\n", "%I.probe(Ow(42))",
			"same[X]: (v: X): X = v\npub probe: (x: t.Ow): u32 = u32(same(x))\n", "%I.probe(t.Ow(42))", true),
		own("a-generic-type-applied-to-the-parameter", "Hold[X]: type = struct { v: X }\npub probe: (): u32 = u32(size_of[Hold[T]]())\n", "%I.probe() + 40",
			"Hold[X]: type = struct { v: X }\npub probe: (): u32 = u32(size_of[Hold[t.Ow]]())\n", "%I.probe() + 40", false),
		own("a-function-inlined-into-its-importer", "pub probe: (x: T): u32 = u32(x) + u32(size_of[T]())\n", "%I.probe(Ow(40))",
			"pub probe: (x: t.Ow): u32 = u32(x) + u32(size_of[t.Ow]())\n", "%I.probe(t.Ow(40))", true),
		builtin("a-derive-over-a-record-of-the-parameter-at-a-builtin", pair, "%I.probe(u16(1), u16(2))"),
		builtin("an-operator-over-a-record-of-the-parameter-at-a-builtin", vec, "%I.probe(u16(40), u16(2))"),
		record,
	}
}

// asACallSays are the rows of a value parameter at a literal that the
// checker reads by its two's complement today (2^63 and above): the
// import is held to what a call of a generic function says of the same
// literal under the same kind, and moves with it.
func asACallSays() []writtenRow {
	var rows []writtenRow
	for _, kind := range []string{"i64", "u64"} {
		const literal = "18446744073709551615"
		rows = append(rows, writtenRow{
			kind:    "value-as-a-call-says",
			use:     kind + "-at-two-to-the-64-less-one",
			generic: map[string]string{"g/g.oak": "package g[N: " + kind + "]\n\npub probe: (): u32 = 42\n"},
			im:      importer{imports: []string{one(literal)}, run: "inst.probe()"},
			twinIm:  importer{decls: []string{"howmany[N: " + kind + "]: (): u32 = 42\n"}, run: "howmany[" + literal + "]()"},
			asTwin:  true,
		})
	}
	return rows
}

// written places every written row in its importers.
func written() []Row {
	var rows []Row
	for _, w := range writtenRows() {
		importers := w.importers
		if importers == nil {
			importers = []string{Root, Nested, Package}
		}
		for _, where := range importers {
			files := map[string]string{}
			for name, text := range w.generic {
				files[name] = text
			}
			for name, text := range w.others {
				files[name] = text
			}
			row := Row{Kind: w.kind, Importer: where, Use: w.use, Files: place(where, w.im, files), Code: w.code, Open: w.open, AsTwin: w.asTwin}
			if w.code == "" && w.open == "" {
				row.Twin = place(where, w.twinIm, w.twinOthers)
			}
			rows = append(rows, row)
		}
	}
	return rows
}
