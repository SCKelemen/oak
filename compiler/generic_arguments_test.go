package compiler

import (
	goast "go/ast"
	goparser "go/parser"
	gotoken "go/token"
	"sort"
	"strings"
	"testing"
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
