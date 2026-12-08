package compiler

import (
	goast "go/ast"
	goparser "go/parser"
	gotoken "go/token"
	"sort"
	"strings"
	"testing"
)

// typeFieldsByForm are the fields of the syntax tree that hold a type
// where the form of their node says so, and a value otherwise, each with
// how the module pass reads it (builtinTypesWrittenAlone).
var typeFieldsByForm = map[string]string{
	"IndexExpression.Left":          "the element of an array type; the base of a type application, which is the declaration's; a value that is indexed",
	"IndexExpression.Index":         "the arguments of a type application; the length of an array type and a subscript are values; the whole of a single bracket is decided by the kind of the name in scope",
	"RecordField.Value":             "a field's type where the record literal is a record type written in place; a field's value in a record literal",
	"RecordField.Manifest":          "the shared definition of a signature's type member, read with the record type it stands in",
	"RecordLiteral.Fields":          "the fields of RecordLiteral.FieldOrder by their names",
	"SplitField.Ordered":            "no place of the tree, and no pass reaches it: in the report of a field that two nodes hold (RecordLiteral.SplitFields), the node RecordField.Value holds, a type or a value as that is",
	"SplitField.Mapped":             "no place of the tree: in the same report, the node RecordLiteral.Fields holds for the field",
	"InfixExpression.Left":          "an operand of an intersection of record types, where the operator is & and a type stands; a value otherwise",
	"InfixExpression.Right":         "an operand of an intersection of record types, where the operator is & and a type stands; a value otherwise",
	"ADTVariant.Literal":            "the shape of a struct declaration and an intersection of shapes, whose fields hold types; a tag's value otherwise",
	"InvocationExpression.Function": "a called name: the declaration's where that is a refinement or a function, the builtin's conversion beside a type that is no refinement",
	"TypeParameter.Constraint":      "the kind of a value parameter where the name is one of the checker's integer kinds, and then the builtin; a requirement the program declares otherwise",
	"ImportStatement.Arguments":     "the arguments of a generic package: the walk that renames does not enter them, and the loader reads them itself (argumentAtom)",
	"ImportExpression.Arguments":    "the arguments of a generic package in the form the parser makes an import statement of",
}

// valueFields are the fields of the syntax tree that hold a value and
// never a type.
var valueFields = []string{
	"ADTType.Refinement",
	"ArrayLiteral.Elements",
	"AssignmentStatement.Value",
	"ExpressionStatement.Expression",
	"FieldTag.Value",
	"FunctionStatement.Body",
	"IfStatement.Condition",
	"IndexAssignmentStatement.Value",
	"InvocationExpression.Arguments",
	"LawClause.Argument",
	"LiteralPattern.Value",
	"MatchArm.Body",
	"MatchExpression.Scrutinee",
	"PrefixExpression.Right",
	"ProtocolDeclaration.Init",
	"ProtocolLiveness.From",
	"ProtocolLiveness.Target",
	"ProtocolTransition.Guard",
	"REPLCommand.Args",
	"ReturnStatement.Value",
	"SliceExpression.High",
	"SliceExpression.Low",
	"SliceExpression.Seq",
	"TryExpression.Operand",
	"VariableDeclaration.Value",
	"VariantExpression.Payload",
	"WhileStatement.Condition",
}

// fieldsThatCanHoldAType reads the declarations of the syntax tree
// (../ast) and lists the fields whose type can hold a type as it is
// written: an expression, a list or a map of expressions, and a record
// literal, which is a record type where one stands.
func fieldsThatCanHoldAType(t *testing.T) map[string]bool {
	t.Helper()
	packages, err := goparser.ParseDir(gotoken.NewFileSet(), "../ast", nil, 0)
	if err != nil {
		t.Fatal(err)
	}
	holds := func(expr goast.Expr) bool {
		switch e := expr.(type) {
		case *goast.Ident:
			return e.Name == "Expression"
		case *goast.ArrayType:
			name, isName := e.Elt.(*goast.Ident)
			return isName && name.Name == "Expression"
		case *goast.MapType:
			name, isName := e.Value.(*goast.Ident)
			return isName && name.Name == "Expression"
		case *goast.StarExpr:
			name, isName := e.X.(*goast.Ident)
			return isName && name.Name == "RecordLiteral"
		}
		return false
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
	if len(fields) < 40 {
		t.Fatalf("read %d fields that can hold a type from ../ast", len(fields))
	}
	return fields
}

// Where a type stands is a closed list of fields of the syntax tree
// (typePlaces), read before the checker by the pass that renames a
// package's names: a builtin type's name in one of them is the builtin,
// whatever the package declares under it (docs/spec/20-types.md section
// 11.0c). The list first held the type of a parameter and of a variable, a
// result and the fields of a declaration, and a type was read as a name,
// an array type or an application. A function type, the kind of a value
// parameter, a record type written in place and the signature of a sealed
// import were in neither, and `(u8) -> u8` in a package that declares `u8`
// was the declaration's where one file reads the builtin (requests note,
// D85). So every field of the tree that can hold a type is one of three:
// a place of a type, a field read by the form of its node, or a value. A
// field added to the tree fails here until it is one of them.
func TestEveryFieldThatCanHoldATypeIsClassified(t *testing.T) {
	fields := fieldsThatCanHoldAType(t)
	classes := map[string][]string{}
	for node, names := range typePlaces {
		for _, name := range names {
			field := node.Name() + "." + name
			classes[field] = append(classes[field], "a place of a type (typePlaces)")
		}
	}
	for field := range typeFieldsByForm {
		classes[field] = append(classes[field], "read by the form of its node (typeFieldsByForm)")
	}
	for _, field := range valueFields {
		classes[field] = append(classes[field], "a value (valueFields)")
	}
	var names []string
	for field := range fields {
		names = append(names, field)
	}
	sort.Strings(names)
	for _, field := range names {
		switch listed := classes[field]; len(listed) {
		case 0:
			t.Errorf("%s can hold a type and is in no list: say in typePlaces (compiler/unqualified.go) that a type stands there, or in this file that its node's form decides or that it holds a value; a name in a place the module pass does not know is renamed to a declaration of the package where one file reads the builtin", field)
		case 1:
		default:
			t.Errorf("%s is listed as %s", field, strings.Join(listed, " and as "))
		}
	}
	for field, listed := range classes {
		if !fields[field] {
			t.Errorf("%s is listed as %s, and the syntax tree has no such field that can hold a type", field, listed[0])
		}
	}
}
