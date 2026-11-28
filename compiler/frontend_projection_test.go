package compiler

import (
	"strings"
	"testing"
)

func TestCheckedProjectionAuthority(t *testing.T) {
	const decl = "Row: type = struct { cells: [2]u8, value: u8 }\n"
	for _, c := range []struct{ name, source, diagnostic string }{
		{"view field", "put: (rows: []Row): () { rows[0].value = 1 }", "cannot write through a read-only view"},
		{"view nested element", "put: (rows: []Row): () { rows[0].cells[1] = 1 }", "cannot write through a read-only view"},
		{"span nested element", "put: (rows: [*]Row): () { rows[0].cells[1] = 1 }", ""},
		{"borrowed record", "f: (): u8 { row: Row\n seen: []u8 = view(&row.cells)\n row.cells[1] = 9\n seen[1] }", "OAK-B0103"},
		{"borrowed element", "f: (): u8 { rows: [2]Row\n seen: []Row = view(&rows)\n rows[0].value = 9\n seen[0].value }", "OAK-B0103"},
		{"field name shares owner spelling", "f: (): u8 { cells: [1]u8\n s: [*]u8 = span(&cells)\n row: Row\n row.cells[0] = 9\n row.cells[0] + s[0] }", ""},
		{"index uses borrowed owner", "f: (): u8 { data: [1]u8\n s: [*]u8 = span(&data)\n row: Row\n row.cells[data[0]] = 9\n s[0] }", "OAK-B0102"},
		{"borrow ends", "f: (): u8 { row: Row\n { seen: []u8 = view(&row.cells)\n _ = seen[1] }\n row.cells[1] = 9\n row.cells[1] }", ""},
		{"conditional first owner", "f: (flag: Bool): u8 { a: [1]u8; b: [1]u8; v: []u8 = flag ? view(&a) | view(&b); a[0] = 1; v[0] }", "OAK-B0103"},
		{"conditional second owner", "f: (flag: Bool): u8 { a: [1]u8; b: [1]u8; v: []u8 = flag ? view(&a) | view(&b); b[0] = 1; v[0] }", "OAK-B0103"},
		{"span choice suspends first source", "f: (flag: Bool, a: [*]u8, b: [*]u8): u8 { s: [*]u8 = flag ? a | b; a[0] = 2; s[0] }", "OAK-B0107"},
		{"span choice suspends second source", "f: (flag: Bool, a: [*]u8, b: [*]u8): u8 { s: [*]u8 = flag ? a | b; b[0] = 2; s[0] }", "OAK-B0107"},
		{"span choice holds both owners", "f: (flag: Bool): u8 { a: [1]u8; b: [1]u8; s: [*]u8 = flag ? span(&a) | span(&b); b[0] = 2; s[0] }", "OAK-B0102"},
		{"span choice restored after use", "f: (flag: Bool, a: [*]u8, b: [*]u8): u8 { { s: [*]u8 = flag ? a | b; s[0] = 1 }; a[0] = 2; b[0] }", ""},
		{"inline sliced borrow remains live", "f: (): u8 { a: [2]u8; v: []u8 = view(&a)[0:2]; s: [*]u8 = span(&a)[1:2]; s[0] = 2; v[1] }", "OAK-B0105"},
		{"conditional alias escape", "f: (flag: Bool, src: []u8): []u8 { b: [1]u8; v: []u8 = flag ? src | view(&b); alias: []u8 = v; alias }", "OAK-B0113"},
		{"escaping arm local", "f: (flag: Bool): u8 { b: [1]u8; v: []u8 = flag ? { a: [1]u8; view(&a) } | view(&b); v[0] }", "OAK-B0109"},
		{"zero view alias", "f: (): u32 { empty: []u8; alias: []u8 = empty; len(alias) }", ""},
		{"suspended span field", "Holder[R]: type = struct { data: Span[u8, R] }\nf[R]: (h: Holder[R]): u8 { alias: [*]u8 = h.data; h.data[0] = 1; alias[0] }", "OAK-B0107"},
		{"record and its span field as arguments", "Holder[R]: type = struct { data: Span[u8, R] }\nboth[R]: (h: Holder[R], b: [*]u8): u8 { h.data[0] = 1; b[0] }\nf[R]: (h: Holder[R]): u8 = both(h, h.data)", "OAK-B0108"},
		{"duplicate named span arguments", "both: (a: [*]u8, b: [*]u8): u8 { a[0] = 1; b[0] }\nf: (s: [*]u8): u8 = both(s, s)", "OAK-B0108"},
		{"scalar argument finishes before entry", "peek: (a: [*]u8): u8 = a[0]\nput: (a: [*]u8, x: u8): u8 { a[0] = x; a[0] }\nf: (s: [*]u8): u8 = put(s, peek(s))", ""},
		{"parent and inline child", "both: (a: [*]u8, b: [*]u8): u8 { a[0] = 1; b[0] }\nf: (s: [*]u8): u8 = both(s, subslice(s, 0, 1))", "OAK-B0107"},
		{"shared named view arguments", "both: (a: []u8, b: []u8): u8 = a[0] + b[0]\nf: (s: []u8): u8 = both(s, s)", ""},
		{"disjoint named span arguments", "both: (a: [*]u8, b: [*]u8): u8 { a[0] = 1; b[0] }\nf: (): u8 { data: [4]u8; s: [*]u8 = span(&data); a := subslice(s, 0, 2); b := subslice(s, 2, 2); both(a, b) }", ""},
		{"record brackets", "f: (row: Row): u8 = row[value]", "index expression not supported"},
		{"array dot", "f: (data: [2]u8, i: u32): u8 = data.i", "index expression not supported"},
		{"bracket ADT case", "Flag: type = | On | Off\nf: (): Flag = Flag[On]", "undefined variable"},
	} {
		t.Run(c.name, func(t *testing.T) {
			_, err := New().WithSource("projection.oak", decl+c.source).Check().Get()
			if c.diagnostic == "" {
				if err != nil {
					t.Fatal(err)
				}
			} else if err == nil || !strings.Contains(err.Error(), c.diagnostic) {
				t.Fatalf("want %q, got %v", c.diagnostic, err)
			}
		})
	}
}

func TestCheckedGlobalBorrowAcrossCalls(t *testing.T) {
	const decl = `Row: type = struct { cells: [2]u8 }
store: Row
read: (): u8 = store.cells[0]
write: (input: []u8): u8 { store.cells[0] = 1; input[0] }
outer: (input: []u8): u8 = write(input)
keep: (input: []u8): []u8 { store.cells[0] = 2; input }
cycle_a: (stop: Bool): u8 = stop ? read() | cycle_b(true)
cycle_b: (stop: Bool): u8 = stop ? { store.cells[0] = 1; store.cells[0] } | cycle_a(true)
`
	for _, c := range []struct{ name, body, diagnostic string }{
		{"callee reads global under span", "held: [*]u8 = span(&store.cells); read()", "OAK-B0102"},
		{"callee reads global under view", "held: []u8 = view(&store.cells); read()", ""},
		{"callee writes global under view", "held: []u8 = view(&store.cells); outer(held)", "OAK-B0103"},
		{"inline call argument", "outer(view(&store.cells))", "OAK-B0103"},
		{"inline retained argument", "held: []u8 = keep(view(&store.cells)); held[0]", "OAK-B0103"},
		{"slice call argument", "outer(store.cells[0:1])", "OAK-B0103"},
		{"cycle propagates strongest access", "held: []u8 = view(&store.cells); cycle_a(false)", "OAK-B0103"},
		{"cycle with independent view", "local: [2]u8; held: []u8 = view(&local); cycle_a(false)", ""},
		{"independent storage", "local: [2]u8; outer(view(&local))", ""},
	} {
		t.Run(c.name, func(t *testing.T) {
			_, err := New().WithSource("global.oak", decl+"f: (): u8 { "+c.body+" }").Check().Get()
			if c.diagnostic == "" {
				if err != nil {
					t.Fatal(err)
				}
			} else if err == nil || !strings.Contains(err.Error(), c.diagnostic) {
				t.Fatalf("want %q, got %v", c.diagnostic, err)
			}
		})
	}
}
