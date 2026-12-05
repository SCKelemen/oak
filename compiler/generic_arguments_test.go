package compiler

import (
	"errors"
	"fmt"
	goast "go/ast"
	goparser "go/parser"
	gotoken "go/token"
	"path/filepath"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
)

// identifierFieldsOfTheTree reads the declarations of the syntax tree
// (../ast) and lists the fields that hold an identifier by its own type:
// `*Identifier` and `[]*Identifier`.
func identifierFieldsOfTheTree(t *testing.T) map[string]bool {
	t.Helper()
	packages, err := goparser.ParseDir(gotoken.NewFileSet(), "../ast", nil, 0)
	if err != nil {
		t.Fatal(err)
	}
	identifier := func(expr goast.Expr) bool {
		star, isPointer := expr.(*goast.StarExpr)
		if !isPointer {
			return false
		}
		name, isName := star.X.(*goast.Ident)
		return isName && name.Name == "Identifier"
	}
	holds := func(expr goast.Expr) bool {
		if list, isList := expr.(*goast.ArrayType); isList && list.Len == nil {
			return identifier(list.Elt)
		}
		return identifier(expr)
	}
	fields := map[string]bool{}
	for _, pkg := range packages {
		for name, file := range pkg.Files {
			if strings.HasSuffix(name, "_test.go") {
				continue
			}
			for _, decl := range file.Decls {
				general, isGeneral := decl.(*goast.GenDecl)
				if !isGeneral {
					continue
				}
				for _, spec := range general.Specs {
					declared, isType := spec.(*goast.TypeSpec)
					if !isType {
						continue
					}
					record, isStruct := declared.Type.(*goast.StructType)
					if !isStruct {
						continue
					}
					for _, field := range record.Fields.List {
						if !holds(field.Type) {
							continue
						}
						for _, fieldName := range field.Names {
							if fieldName.IsExported() {
								fields[declared.Name.Name+"."+fieldName.Name] = true
							}
						}
					}
				}
			}
		}
	}
	if len(fields) < 30 {
		t.Fatalf("read %d fields that hold an identifier from ../ast", len(fields))
	}
	return fields
}

// An instance of a generic package is a copy in which each parameter is
// replaced by its argument (docs/spec/83-modules.md section 6.7). Where
// the parameter stands as an expression the copy writes the argument. A
// field of the syntax tree that holds an identifier by its own type is
// one of two things: a name of a type or of a value in scope, where the
// argument is written too (argumentNameFields), or a name the text gives
// something of its own, a binder, a declaration, a state, a label, which
// the copy leaves as it is written (ownNameFields). The copy once wrote
// the argument's spelling on every one of them, so a function's
// parameter spelled like a value parameter of the package was named 3,
// and the build of a program `oak vet` accepted stopped in the C
// compiler. A field added to the tree fails here until it is in one of
// the two lists.
func TestEveryIdentifierFieldIsANameOrAUse(t *testing.T) {
	fields := identifierFieldsOfTheTree(t)
	var names []string
	for field := range fields {
		names = append(names, field)
	}
	sort.Strings(names)
	for _, field := range names {
		switch {
		case argumentNameFields[field] && ownNameFields[field]:
			t.Errorf("%s is listed as a name of something in scope and as a name of the text's own", field)
		case !argumentNameFields[field] && !ownNameFields[field]:
			t.Errorf("%s holds an identifier and is in neither list of compiler/generic_arguments.go: say in argumentNameFields that it names a type or a value in scope, where an instance writes the argument of a parameter, or in ownNameFields that it is a name the text gives something of its own, which an instance leaves as it is written", field)
		}
	}
	for _, list := range []map[string]bool{argumentNameFields, ownNameFields} {
		for field := range list {
			if !fields[field] {
				t.Errorf("%s is listed, and the syntax tree has no such field that holds an identifier", field)
			}
		}
	}
}

// placesOfAModule checks the module at root as `oak vet` does and returns
// its errors, each as its code, its file in the module and its place.
func placesOfAModule(t *testing.T, root string) []string {
	t.Helper()
	_, err := New().WithPackageDir(root).WithCodegenChecks().Check().Get()
	if err == nil {
		return nil
	}
	var refusal *DiagnosticError
	if !errors.As(err, &refusal) {
		t.Fatalf("the module failed without diagnostics: %v", err)
	}
	resolved, _ := filepath.EvalSymlinks(root)
	var out []string
	for _, d := range refusal.Diagnostics {
		if d == nil || d.Severity != diagnostic.SeverityError {
			continue
		}
		file := d.File
		for _, prefix := range []string{root, resolved} {
			if prefix != "" {
				file = strings.TrimPrefix(file, prefix+string(filepath.Separator))
			}
		}
		out = append(out, fmt.Sprintf("%s %s:%d:%d", d.Code, filepath.ToSlash(file), d.Range.Start.Line+1, d.Range.Start.Character+1))
	}
	return out
}

// A diagnostic about the body of an instance stands in the generic
// package's file, at the parameter the argument stands for, and one about
// an argument stands at the argument, in the importer's file
// (docs/spec/83-modules.md section 6.7). The copy of an argument kept the
// line and the column it has in the importer's file and took the name of
// the generic package's: `g/g.oak:3:38` for a file whose third line is
// empty.
func TestADiagnosticOfAnInstanceStandsAtTheParameter(t *testing.T) {
	importer := func(argument, declared string) string {
		return "package main\n\nsized := import(\"example.com/hello/g\")[" + argument + "]\n" + declared + "\nmain: (): i32 = i32(u8_trunc_u32(sized.width() + 40))\n"
	}
	own := "Ow: type = u16 where value > 5\n"
	for _, tt := range []struct {
		name  string
		files map[string]string
		want  string
	}{
		{
			name: "the parameter read as a value, at a type of the root",
			files: map[string]string{
				"g/g.oak":  "package g[T]\n\n\n\npub width: (): u32 = T\n",
				"main.oak": importer("Ow", own),
			},
			want: "g/g.oak:5:22",
		},
		{
			name: "the parameter read as a value, at a type of a package",
			files: map[string]string{
				"g/g.oak":  "package g[T]\n\n\n\npub width: (): u32 = T\n",
				"m/m.oak":  "package m\n\nsized := import(\"example.com/hello/g\")[Ow]\n" + own + "pub width: (): u32 = sized.width()\n",
				"main.oak": "package main\n\nimport(\"example.com/hello/m\")\n\nmain: (): i32 = i32(u8_trunc_u32(m.width() + 40))\n",
			},
			want: "g/g.oak:5:22",
		},
		{
			name: "the parameter inside an application of the argument",
			files: map[string]string{
				"g/g.oak":  "package g[T]\n\n\npub width: (): u32 =\n  T\n",
				"main.oak": importer("Wrap[u16]", "Wrap[X]: type = struct { v: X }\n"),
			},
			want: "g/g.oak:5:3",
		},
		{
			name: "an argument its package keeps private",
			files: map[string]string{
				"g/g.oak":  "package g[T]\n\npub width: (): u32 = u32(size_of[T]())\n",
				"t/t.oak":  "package t\n\nHidden: type = u16 where value > 5\npub zero: (): u32 = 0\n",
				"main.oak": "package main\n\nimport(\"example.com/hello/t\")\nsized := import(\"example.com/hello/g\")[t.Hidden]\n\nmain: (): i32 = i32(u8_trunc_u32(sized.width() + 40 + t.zero()))\n",
			},
			want: "main.oak:4:40",
		},
		{
			name: "a value outside its kind",
			files: map[string]string{
				"g/g.oak":  "package g[N: u8]\n\npub width: (): u32 = u32(N)\n",
				"main.oak": importer("300", ""),
			},
			want: "main.oak:3:40",
		},
	} {
		t.Run(tt.name, func(t *testing.T) {
			tt.files["oak.mod"] = helloManifest
			got := placesOfAModule(t, writeModule(t, tt.files))
			if len(got) == 0 {
				t.Fatalf("accepted, want a diagnostic at %s", tt.want)
			}
			// The place, whatever the code.
			if _, place, _ := strings.Cut(got[0], " "); place != tt.want {
				t.Fatalf("got %v, want the first at %s", got, tt.want)
			}
		})
	}
}
