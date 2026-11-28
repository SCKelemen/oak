package server

import (
	"os"
	"path/filepath"
	"sort"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/lsp"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/token"
	"github.com/SCKelemen/oak/typechecker"
)

// Completion answers textDocument/completion (docs/spec/115-tooling.md
// section 4) from the document's own syntax and the package's last model
// that compiled: a document being typed rarely compiles at the cursor
// (`geo.` is not a program), so the model of the last version that did
// stands in for the types and the imported packages' members.
//
// After `alias.` the items are the imported package's exported members;
// after `name.` they are the fields of the record type name has; after a
// `.` that follows no name they are the variants of the sum types in
// scope (`.Line(3)`). Anywhere else they are the enclosing function's
// parameters and the locals declared above the cursor, the package's
// declarations, the import aliases, the names the checked program binds
// (the standard library prelude among them), the builtin types and the
// keywords. Items are filtered by the identifier prefix before the cursor
// and sorted by label, so the answer is deterministic.

// completionItem is an LSP CompletionItem.
type completionItem struct {
	Label  string `json:"label"`
	Kind   int    `json:"kind"`
	Detail string `json:"detail,omitempty"`
}

// LSP CompletionItemKind values.
const (
	completionMethod     = 2
	completionFunction   = 3
	completionField      = 5
	completionVariable   = 6
	completionInterface  = 8
	completionModule     = 9
	completionKeyword    = 14
	completionEnumMember = 20
	completionStruct     = 22
)

// primitiveTypeNames are the primitive type names (typechecker/generalization.go).
var primitiveTypeNames = []string{
	"Bool", "bf16", "byte", "f16", "f32", "f64", "f8e4m3", "f8e5m2",
	"i16", "i32", "i64", "i8", "int", "ptr", "rune", "string",
	"u128", "u16", "u32", "u64", "u8", "uint", "uptr",
}

func (s *Server) completion(path string, position lsp.Position) interface{} {
	text, ok := s.document(path)
	if !ok {
		return map[string]interface{}{"isIncomplete": false, "items": []completionItem{}}
	}
	before := lineBefore(text, position)
	prefix := trailingIdentifier(before)
	head := before[:len(before)-len(prefix)]
	program := parser.New(scanner.New(text)).ParseProgram()
	model := s.checkedModel(filepath.Dir(path))

	var items []completionItem
	if strings.HasSuffix(head, ".") {
		receiver := trailingIdentifier(head[:len(head)-1])
		switch {
		case receiver != "":
			items = memberCompletions(program, model, receiver, position)
		default:
			items = variantCompletions(s.packagePrograms(path, program), model)
		}
	} else {
		items = s.scopeCompletions(path, program, model, position)
	}

	seen := map[string]bool{}
	out := []completionItem{}
	for _, item := range items {
		if !strings.HasPrefix(item.Label, prefix) || seen[item.Label] {
			continue
		}
		seen[item.Label] = true
		out = append(out, item)
	}
	sort.SliceStable(out, func(i, j int) bool { return out[i].Label < out[j].Label })
	return map[string]interface{}{"isIncomplete": false, "items": out}
}

// lineBefore is the text of the position's line before the position.
func lineBefore(text string, position lsp.Position) string {
	lines := strings.Split(text, "\n")
	if position.Line < 0 || position.Line >= len(lines) {
		return ""
	}
	line := strings.TrimSuffix(lines[position.Line], "\r")
	cut := lsp.UTF16ToUTF8Offset(line, position.Character)
	if cut < 0 || cut > len(line) {
		cut = len(line)
	}
	return line[:cut]
}

// trailingIdentifier is the identifier that ends text, if any.
func trailingIdentifier(text string) string {
	i := len(text)
	for i > 0 && isIdentifierByte(text[i-1]) {
		i--
	}
	return text[i:]
}

func isIdentifierByte(b byte) bool {
	return b == '_' || '0' <= b && b <= '9' || 'a' <= b && b <= 'z' || 'A' <= b && b <= 'Z'
}

// imports maps each import binding of a program to its import path: the
// explicit alias, else the path's last segment.
func imports(program *ast.Program) map[string]string {
	bindings := map[string]string{}
	if program == nil {
		return bindings
	}
	for _, stmt := range program.Statements {
		imp, ok := stmt.(*ast.ImportStatement)
		if !ok || imp.Path == nil {
			continue
		}
		path := imp.Path.Value
		name := path[strings.LastIndex(path, "/")+1:]
		if imp.Alias != nil {
			name = imp.Alias.Value
		}
		bindings[name] = path
	}
	return bindings
}

// memberCompletions are the items after `receiver.`: an import binding's
// exported members, or the fields of a record-typed name.
func memberCompletions(program *ast.Program, model *compiler.SemanticModel, receiver string, position lsp.Position) []completionItem {
	if path, isImport := imports(program)[receiver]; isImport {
		return packageMembers(model, path)
	}
	typeName := declaredTypeName(program, model, receiver, position)
	if typeName == "" {
		return nil
	}
	var items []completionItem
	if model != nil && model.TypeChecker != nil {
		if order, fields, ok := model.TypeChecker.RecordFields(typeName); ok && !opaqueElsewhere(model, typeName) {
			for _, name := range order {
				items = append(items, completionItem{Label: name, Kind: completionField, Detail: modules.DemangleText(fields[name].String())})
			}
		}
	}
	if items == nil && program != nil {
		// The model predates the type: the document's own declaration.
		for _, stmt := range program.Statements {
			if adt, ok := stmt.(*ast.ADTType); ok && adt.Name != nil && adt.Name.Value == typeName {
				if record := recordOf(adt); record != nil {
					for _, field := range record.FieldOrder {
						items = append(items, completionItem{Label: field.Name, Kind: completionField})
					}
				}
			}
		}
	}
	// Methods declared on the type in this document.
	if program != nil {
		for _, stmt := range program.Statements {
			if fn, ok := stmt.(*ast.FunctionStatement); ok && fn.Name != nil && fn.Receiver != nil && fn.Receiver.Type != nil && fn.Receiver.Type.String() == typeName {
				items = append(items, completionItem{Label: fn.Name.Value, Kind: completionMethod, Detail: signatureOf(fn)})
			}
		}
	}
	return items
}

// packageMembers lists the exported members of the package at path, from
// the last checked model's export tables (compiler.ModuleInfo.Exports).
func packageMembers(model *compiler.SemanticModel, path string) []completionItem {
	if model == nil || model.Tree == nil || model.Tree.Modules == nil {
		return nil
	}
	var items []completionItem
	for name, member := range model.Tree.Modules.Exports[path] {
		if !member.Exported {
			continue
		}
		item := completionItem{Label: name}
		switch member.Kind {
		case modules.KindType:
			item.Kind = completionStruct
		case modules.KindInterface:
			item.Kind = completionInterface
		default:
			item.Kind = completionVariable
			if model.TypeChecker != nil {
				if scheme, ok := model.TypeChecker.Env().Get(modules.Mangle(path, name)); ok && scheme != nil && scheme.Type != nil {
					if _, isFunction := scheme.Type.(*typechecker.FunctionType); isFunction {
						item.Kind = completionFunction
					}
					item.Detail = modules.DemangleText(scheme.Type.String())
				}
			}
		}
		items = append(items, item)
	}
	return items
}

// opaqueElsewhere reports a type another package exports opaquely: its
// fields are that package's own (docs/spec/83-modules.md section 6.2).
func opaqueElsewhere(model *compiler.SemanticModel, typeName string) bool {
	if model.Tree == nil || model.Tree.Modules == nil {
		return false
	}
	_, opaque := model.Tree.Modules.OpaqueTypes[typeName]
	return opaque
}

// declaredTypeName is the type name of a parameter, local or top-level
// binding called name, as declared or as the checked model inferred it.
func declaredTypeName(program *ast.Program, model *compiler.SemanticModel, name string, position lsp.Position) string {
	if program != nil {
		for _, stmt := range program.Statements {
			fn, ok := stmt.(*ast.FunctionStatement)
			if !ok || !enclosesLine(fn, position.Line+1) {
				continue
			}
			for _, parameter := range fn.Parameters {
				if parameter != nil && parameter.Name != nil && parameter.Name.Value == name && parameter.Type != nil {
					return parameter.Type.String()
				}
			}
			if fn.Receiver != nil && fn.Receiver.Name != nil && fn.Receiver.Name.Value == name && fn.Receiver.Type != nil {
				return fn.Receiver.Type.String()
			}
			found := ""
			walkDeclarations(fn.Body, func(decl *ast.VariableDeclaration) {
				if found == "" && decl.Name != nil && decl.Name.Value == name && decl.Type != nil {
					found = decl.Type.String()
				}
			})
			if found != "" {
				return found
			}
			if inferred := inferredLocalType(model, fn.Name, name); inferred != "" {
				return inferred
			}
		}
	}
	if model != nil && model.TypeChecker != nil {
		if scheme, ok := model.TypeChecker.Env().Get(name); ok && scheme != nil {
			if record, isRecord := scheme.Type.(*typechecker.RecordType); isRecord && record.Name != "" {
				return record.Name
			}
		}
	}
	return ""
}

// inferredLocalType is the record type the checked model inferred for a
// local without an annotation (`p := geo.make(1, 2)`), found by function
// and local name in the model's tree.
func inferredLocalType(model *compiler.SemanticModel, function *ast.Identifier, name string) string {
	if model == nil || model.Tree == nil || model.Tree.Root == nil || model.TypeChecker == nil || function == nil {
		return ""
	}
	found := ""
	for _, stmt := range model.Tree.Root.Statements {
		fn, ok := stmt.(*ast.FunctionStatement)
		if !ok || fn.Name == nil || fn.Name.Value != function.Value {
			continue
		}
		walkDeclarations(fn.Body, func(decl *ast.VariableDeclaration) {
			if found != "" || decl.Name == nil || decl.Name.Value != name {
				return
			}
			if record, isRecord := model.TypeChecker.Env().CheckedDeclarationType(decl).(*typechecker.RecordType); isRecord && record.Name != "" {
				found = record.Name
			}
		})
	}
	return found
}

// recordOf is the record literal of a record type declaration.
func recordOf(adt *ast.ADTType) *ast.RecordLiteral {
	if len(adt.Variants) != 1 || adt.Variants[0] == nil {
		return nil
	}
	record, _ := adt.Variants[0].Literal.(*ast.RecordLiteral)
	return record
}

// variantCompletions are the variants of the sum types the package declares
// and the exported, transparent sum types of the packages it imports.
func variantCompletions(programs []*ast.Program, model *compiler.SemanticModel) []completionItem {
	var items []completionItem
	add := func(adt *ast.ADTType, owner string) {
		if adt.Name == nil || (len(adt.Variants) == 1 && adt.Variants[0] != nil && adt.Variants[0].Name != nil && adt.Variants[0].Name.Value == adt.Name.Value) {
			return // a record or an alias: no variants to name
		}
		for _, variant := range adt.Variants {
			if variant != nil && variant.Name != nil {
				items = append(items, completionItem{Label: variant.Name.Value, Kind: completionEnumMember, Detail: owner})
			}
		}
	}
	for _, program := range programs {
		for _, stmt := range program.Statements {
			if adt, ok := stmt.(*ast.ADTType); ok {
				add(adt, nameOf(adt.Name))
			}
		}
	}
	if model != nil && model.Tree != nil && model.Tree.Root != nil {
		for _, stmt := range model.Tree.Root.Statements {
			adt, ok := stmt.(*ast.ADTType)
			if !ok || adt.Name == nil {
				continue
			}
			if path, name, mangled := modules.Demangle(adt.Name.Value); mangled && adt.Exported && !adt.Opaque {
				add(adt, path+"."+name)
			}
		}
	}
	return items
}

func nameOf(ident *ast.Identifier) string {
	if ident == nil {
		return ""
	}
	return ident.Value
}

// scopeCompletions are the names visible at the position.
func (s *Server) scopeCompletions(path string, program *ast.Program, model *compiler.SemanticModel, position lsp.Position) []completionItem {
	var items []completionItem
	if program != nil {
		for _, stmt := range program.Statements {
			fn, ok := stmt.(*ast.FunctionStatement)
			if !ok || !enclosesLine(fn, position.Line+1) {
				continue
			}
			if fn.Receiver != nil && fn.Receiver.Name != nil {
				items = append(items, completionItem{Label: fn.Receiver.Name.Value, Kind: completionVariable, Detail: typeText(fn.Receiver.Type)})
			}
			for _, parameter := range fn.Parameters {
				if parameter != nil && parameter.Name != nil {
					items = append(items, completionItem{Label: parameter.Name.Value, Kind: completionVariable, Detail: typeText(parameter.Type)})
				}
			}
			walkDeclarations(fn.Body, func(decl *ast.VariableDeclaration) {
				if decl.Name != nil && decl.Name.Token.Line <= position.Line+1 {
					items = append(items, completionItem{Label: decl.Name.Value, Kind: completionVariable, Detail: typeText(decl.Type)})
				}
			})
		}
	}
	// A declaration the parser could not recover (`y := p.` while typing)
	// still names a local: an identifier that opens its line, followed by
	// `:=` or `:`, between the enclosing function's first line and the
	// cursor. The locals above, which the parser kept, come first and keep
	// their types (the first item of a label wins).
	items = append(items, lexicalLocals(s.textOf(path), program, position)...)
	for _, other := range s.packagePrograms(path, program) {
		for _, stmt := range other.Statements {
			switch d := stmt.(type) {
			case *ast.FunctionStatement:
				if d.Name != nil && d.Receiver == nil {
					items = append(items, completionItem{Label: d.Name.Value, Kind: completionFunction, Detail: signatureOf(d)})
				}
			case *ast.VariableDeclaration:
				if d.Name != nil {
					items = append(items, completionItem{Label: d.Name.Value, Kind: completionVariable, Detail: typeText(d.Type)})
				}
			case *ast.ADTType:
				if d.Name != nil {
					items = append(items, completionItem{Label: d.Name.Value, Kind: completionStruct})
				}
			case *ast.InterfaceType:
				if d.Name != nil {
					items = append(items, completionItem{Label: d.Name.Value, Kind: completionInterface})
				}
			}
		}
	}
	for name, importPath := range imports(program) {
		items = append(items, completionItem{Label: name, Kind: completionModule, Detail: importPath})
	}
	if model != nil && model.TypeChecker != nil {
		// What the checked program binds beyond the document: the standard
		// library prelude of import(std), and the package's other names.
		// Internal names (a package-qualified `a__b`, generated helpers)
		// are not spellable and stay out.
		for _, name := range model.TypeChecker.Env().Names() {
			if modules.Reserved(name) || name == "" || !isIdentifierStart(name[0]) {
				continue
			}
			item := completionItem{Label: name, Kind: completionVariable}
			if scheme, ok := model.TypeChecker.Env().Get(name); ok && scheme != nil && scheme.Type != nil {
				if _, isFunction := scheme.Type.(*typechecker.FunctionType); isFunction {
					item.Kind = completionFunction
				}
				item.Detail = modules.DemangleText(scheme.Type.String())
			}
			items = append(items, item)
		}
	}
	for _, name := range primitiveTypeNames {
		items = append(items, completionItem{Label: name, Kind: completionStruct, Detail: "builtin type"})
	}
	for _, keyword := range token.Keywords() {
		items = append(items, completionItem{Label: keyword, Kind: completionKeyword})
	}
	return items
}

// lexicalLocals finds the local declarations above the cursor from tokens
// alone: inside the function whose declaration line is the last one at or
// above the cursor, an identifier first on its line and followed by `:=`
// or `:`.
func lexicalLocals(text string, program *ast.Program, position lsp.Position) []completionItem {
	start := 0
	if program != nil {
		for _, stmt := range program.Statements {
			if fn, ok := stmt.(*ast.FunctionStatement); ok && fn.Token.Line <= position.Line+1 && fn.Token.Line > start {
				start = fn.Token.Line
			}
		}
	}
	if start == 0 {
		return nil
	}
	var items []completionItem
	tokens := tokensOf(text)
	for i := 0; i+1 < len(tokens); i++ {
		tok := tokens[i]
		if tok.Line <= start || tok.Line > position.Line+1 || tok.TokenKind != token.IDENT {
			continue
		}
		if i > 0 && tokens[i-1].Line == tok.Line {
			continue // not first on its line
		}
		if next := tokens[i+1].TokenKind; next == token.COLON_ASSIGN || next == token.COLON {
			items = append(items, completionItem{Label: tok.Literal, Kind: completionVariable})
		}
	}
	return items
}

func isIdentifierStart(b byte) bool {
	return b == '_' || 'a' <= b && b <= 'z' || 'A' <= b && b <= 'Z'
}

// textOf is an open document's text.
func (s *Server) textOf(path string) string {
	text, _ := s.document(path)
	return text
}

// packagePrograms are the parsed files of the document's package: the
// document itself and the package's other .oak files, open text first.
func (s *Server) packagePrograms(path string, program *ast.Program) []*ast.Program {
	var programs []*ast.Program
	if program != nil {
		programs = append(programs, program)
	}
	dir := filepath.Dir(path)
	entries, err := os.ReadDir(dir)
	if err != nil {
		return programs
	}
	for _, entry := range entries {
		other := filepath.Join(dir, entry.Name())
		if entry.IsDir() || !strings.HasSuffix(entry.Name(), ".oak") || other == path {
			continue
		}
		text, ok := s.document(other)
		if !ok {
			data, err := os.ReadFile(other)
			if err != nil {
				continue
			}
			text = string(data)
		}
		if parsed := parser.New(scanner.New(text)).ParseProgram(); parsed != nil {
			programs = append(programs, parsed)
		}
	}
	return programs
}

// typeText renders an optional type annotation.
func typeText(typ ast.Expression) string {
	if typ == nil {
		return ""
	}
	return typ.String()
}

// signatureOf renders a function's parameters and result.
func signatureOf(fn *ast.FunctionStatement) string {
	params := make([]string, 0, len(fn.Parameters))
	for _, parameter := range fn.Parameters {
		if parameter == nil || parameter.Name == nil {
			continue
		}
		if parameter.Type != nil {
			params = append(params, parameter.Name.Value+": "+parameter.Type.String())
		} else {
			params = append(params, parameter.Name.Value)
		}
	}
	result := ""
	if fn.ReturnType != nil {
		result = ": " + fn.ReturnType.String()
	}
	return "(" + strings.Join(params, ", ") + ")" + result
}
