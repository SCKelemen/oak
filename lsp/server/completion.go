package server

import (
	"os"
	"path/filepath"
	"sort"
	"strings"
	"unicode/utf8"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/lsp"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/token"
	"github.com/SCKelemen/oak/typechecker"
)

// Completion answers textDocument/completion (docs/spec/115-tooling.md
// section 4) from the document's own syntax, live workspace/stdlib sources,
// and the package's last model that compiled: a document being typed rarely
// compiles at the cursor (`geo.` is not a program), so the model of the last
// version that did stands in for checked types while live sources reflect
// newly added imports and removed declarations.
//
// After `alias.` the items are the imported package's exported members;
// after `name.` or `call().` they are the fields (and methods) of the
// receiver's non-opaque record type; after a bare `.` (not preceded by a
// value receiver such as `)` or `]`) they are the variants of the sum types
// in scope (`.Line(3)`). Inside comments and string literals completion
// returns no items. Anywhere else items are ranked by SortText tiers:
//
//	0_ locals and parameters
//	1_ current package declarations, fields, methods, and variants
//	2_ import aliases and imported members
//	3_ prelude / stdlib globals
//	4_ builtin types and keywords

// completionItem is an LSP CompletionItem.
type completionItem struct {
	Label         string `json:"label"`
	Kind          int    `json:"kind"`
	Detail        string `json:"detail,omitempty"`
	Documentation string `json:"documentation,omitempty"`
	SortText      string `json:"sortText,omitempty"`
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

// SortText priority tier prefixes.
const (
	sortTierLocal   = "0_"
	sortTierPackage = "1_"
	sortTierImport  = "2_"
	sortTierPrelude = "3_"
	sortTierBuiltin = "4_"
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
	if isInsideCommentOrString(text, position) {
		return map[string]interface{}{"isIncomplete": false, "items": []completionItem{}}
	}
	before := lineBefore(text, position)
	prefix := trailingIdentifier(before)
	head := before[:len(before)-len(prefix)]
	program := parseProgram(text)
	model := s.bestModel(filepath.Dir(path))

	var items []completionItem
	if strings.HasSuffix(head, ".") {
		beforeDot := head[:len(head)-1]
		if !strings.HasSuffix(beforeDot, ".") {
			receiver := trailingIdentifier(beforeDot)
			switch {
			case receiver != "":
				items = s.memberCompletions(path, text, program, model, receiver, beforeDot, prefix, position)
			case isCallOrIndexReceiver(beforeDot):
				items = s.receiverExprCompletions(path, text, program, model, prefix, position)
			case isBareVariantContext(beforeDot):
				items = s.variantCompletions(path, text, program, model)
			}
		}
	} else {
		items = s.scopeCompletions(path, text, program, model, position)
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
	sort.SliceStable(out, func(i, j int) bool {
		si, sj := out[i].SortText, out[j].SortText
		if si == "" {
			si = out[i].Label
		}
		if sj == "" {
			sj = out[j].Label
		}
		if si != sj {
			return si < sj
		}
		return out[i].Label < out[j].Label
	})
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

// trailingIdentifier returns the valid Unicode identifier ending text, if any.
// Numeric runs like `123` are not identifiers and return "".
func trailingIdentifier(text string) string {
	i := len(text)
	for i > 0 {
		r, size := utf8.DecodeLastRuneInString(text[:i])
		if r == utf8.RuneError && size == 1 {
			break
		}
		if !isIdentContinueRune(r) {
			break
		}
		i -= size
	}
	ident := text[i:]
	if ident == "" {
		return ""
	}
	first, _ := utf8.DecodeRuneInString(ident)
	if !isIdentStartRune(first) {
		return ""
	}
	return ident
}

// isCallOrIndexReceiver reports whether beforeDot ends with a closing delimiter
// of an expression such as `geo.origin().` or `items[0].`.
func isCallOrIndexReceiver(beforeDot string) bool {
	if beforeDot == "" {
		return false
	}
	last := beforeDot[len(beforeDot)-1]
	return last == ')' || last == ']'
}

// isBareVariantContext reports whether a `.` following beforeDot opens a bare
// sum-type variant (`.Line(3)`, `(.Dot)`, `? .Dot =>`) rather than a member
// access on a value expression (such as `geo.origin().`, `arr[0].`, or `123.`).
func isBareVariantContext(beforeDot string) bool {
	if beforeDot == "" {
		return true
	}
	lastRune, _ := utf8.DecodeLastRuneInString(beforeDot)
	endsWithSpace := lastRune == ' ' || lastRune == '\t'
	trimmed := strings.TrimRight(beforeDot, " \t")
	if trimmed == "" {
		return true
	}
	prevRune, _ := utf8.DecodeLastRuneInString(trimmed)
	switch prevRune {
	case '(', '[', '{', ',', '=', ':', '?', '|', '>', '<', '+', '-', '*', '/', '%', '&', '!', '^', ';':
		return true
	case ')', ']', '}', '"':
		return false
	}
	if endsWithSpace {
		// Allow keywords that take an expression directly, e.g. `return .None`.
		word := trailingIdentifier(trimmed)
		return token.Lookup(word).IsKeyword()
	}
	return false
}

// imports maps each import binding of a program to its import path: the
// explicit alias, else the path's last segment. It falls back to scanning the
// source tokens if mid-edit syntax errors prevented full parsing.
func importsWithFallback(program *ast.Program, text string) map[string]string {
	bindings := imports(program)
	if text == "" {
		return bindings
	}
	tokens := tokensOf(text)
	for i := 0; i < len(tokens); i++ {
		if tokens[i].TokenKind != token.IMPORT {
			continue
		}
		if i+3 >= len(tokens) || tokens[i+1].TokenKind != token.LPAREN || tokens[i+2].TokenKind != token.STRING || tokens[i+3].TokenKind != token.RPAREN {
			continue
		}
		importPath := tokens[i+2].Literal
		if importPath == "" {
			continue
		}
		// Skip `open import(...)` and `{ a, b } := import(...)`.
		if i > 0 && tokens[i-1].TokenKind == token.IDENT && tokens[i-1].Literal == "open" {
			continue
		}
		if i >= 2 && tokens[i-1].TokenKind == token.COLON_ASSIGN && tokens[i-2].TokenKind == token.RBRACE {
			continue
		}
		alias := modules.LastSegment(importPath)
		if i >= 2 && tokens[i-1].TokenKind == token.COLON_ASSIGN && tokens[i-2].TokenKind == token.IDENT {
			alias = tokens[i-2].Literal
		}
		if _, exists := bindings[alias]; !exists {
			bindings[alias] = importPath
		}
	}
	return bindings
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
		if !ok || imp.Path == nil || imp.Open || len(imp.Names) > 0 {
			continue
		}
		path := imp.Path.Value
		name := modules.LastSegment(path)
		if imp.Alias != nil {
			name = imp.Alias.Value
		}
		bindings[name] = path
	}
	return bindings
}

// memberCompletions returns the items after `receiver.`: an import binding's
// exported members (live workspace files, checked model, or stdlib), or the
// fields and methods of a record-typed receiver (including chained `a.b.`).
func (s *Server) memberCompletions(path, text string, program *ast.Program, model *compiler.SemanticModel, receiver, beforeDot, prefix string, position lsp.Position) []completionItem {
	// Check for chained field access (`a.b.`) before treating `b` as a standalone name.
	beforeReceiver := beforeDot[:len(beforeDot)-len(receiver)]
	if strings.HasSuffix(beforeReceiver, ".") {
		return s.receiverExprCompletions(path, text, program, model, prefix, position)
	}

	if importPath, isImport := importsWithFallback(program, text)[receiver]; isImport {
		return s.packageMembers(filepath.Dir(path), model, importPath)
	}

	dir := filepath.Dir(path)
	impMap := importsMap(program)
	pkgPath, typeName := "", ""
	var recType *typechecker.RecordType

	// 1. Check declared or inferred local/param/global type.
	if raw := declaredTypeName(program, model, receiver, position); raw != "" {
		pkgPath, typeName = splitTypeOwner(raw, impMap)
	}
	// 2. If still unknown (e.g. a newly written inferred local `q := geo.make(1, 2)`),
	// infer from the local's initializer expression.
	if typeName == "" {
		if fn := enclosingFunction(program, position.Line+1); fn != nil {
			var foundDecl *ast.VariableDeclaration
			walkAllDeclarations(fn.Body, func(decl *ast.VariableDeclaration) {
				if decl != nil && decl.Name != nil && decl.Name.Value == receiver && decl.Name.Token.Line <= position.Line+1 {
					foundDecl = decl
				}
			})
			if foundDecl != nil {
				if typ, p, n := s.inferLocalTypeFromExpr(path, text, program, model, foundDecl.Value, position); typ != nil || n != "" {
					if rec, ok := typ.(*typechecker.RecordType); ok {
						recType = rec
						pkgPath, typeName = splitTypeOwner(rec.Name, impMap)
					} else if n != "" {
						pkgPath, typeName = p, n
					}
				}
			}
		}
	}
	if typeName == "" && recType == nil {
		return nil
	}
	return s.recordMemberItems(path, text, dir, program, model, pkgPath, typeName, recType)
}

// receiverExprCompletions resolves fields/methods for a call, index, or chained
// field receiver right before `.` (such as `geo.origin().` or `a.b.`).
func (s *Server) receiverExprCompletions(path, text string, program *ast.Program, model *compiler.SemanticModel, prefix string, position lsp.Position) []completionItem {
	tokens := tokensOf(text)
	dotCol := position.Character - lsp.UTF8ToUTF16Offset(prefix, len(prefix)) - 1
	if dotCol < 0 {
		return nil
	}
	dotIdx := -1
	for i, tok := range tokens {
		if tok.TokenKind == token.DOT && tok.Line-1 == position.Line && tok.Column-1 == dotCol {
			dotIdx = i
			break
		}
	}
	if dotIdx <= 0 {
		return nil
	}
	pkgPath, typeName, recType := s.resolveReceiverRecordType(path, text, program, model, tokens, dotIdx, position)
	if typeName == "" && recType == nil {
		return nil
	}
	return s.recordMemberItems(path, text, filepath.Dir(path), program, model, pkgPath, typeName, recType)
}

// recordMemberItems builds field and method completion items for a resolved
// record/struct type, respecting cross-package opacity.
func (s *Server) recordMemberItems(path, text, dir string, program *ast.Program, model *compiler.SemanticModel, pkgPath, typeName string, recType *typechecker.RecordType) []completionItem {
	lookupName := typeName
	if pkgPath != "" && typeName != "" {
		lookupName = modules.Mangle(pkgPath, typeName)
	}
	// Opaque types declared in another package never expose their fields.
	if pkgPath != "" && model != nil && opaqueElsewhere(model, lookupName) {
		return nil
	}
	var declSources []packageSourceFile
	if pkgPath != "" {
		declSources, _ = s.resolveImportSources(dir, pkgPath)
		for _, src := range declSources {
			if src.Program == nil {
				continue
			}
			for _, stmt := range src.Program.Statements {
				if adt, ok := stmt.(*ast.ADTType); ok && adt.Name != nil && adt.Name.Value == typeName && adt.Opaque {
					return nil
				}
			}
		}
	} else {
		declSources = s.packageSourceFiles(path, text, program)
	}

	var items []completionItem
	fieldDocs := map[string]string{}
	for _, src := range declSources {
		if src.Program == nil {
			continue
		}
		for _, stmt := range src.Program.Statements {
			if adt, ok := stmt.(*ast.ADTType); ok && adt.Name != nil && adt.Name.Value == typeName {
				if rec := recordOf(adt); rec != nil {
					for _, f := range rec.FieldOrder {
						if doc := docCommentBefore(src.Text, f.Token.Line); doc != "" {
							fieldDocs[f.Name] = doc
						}
					}
				}
			}
		}
	}

	if model != nil && model.TypeChecker != nil {
		if lookupName != "" {
			if order, fields, ok := model.TypeChecker.RecordFields(lookupName); ok && !opaqueElsewhere(model, lookupName) {
				for _, name := range order {
					items = append(items, completionItem{
						Label:         name,
						Kind:          completionField,
						Detail:        formatCheckedType(model.TypeChecker, fields[name]),
						Documentation: fieldDocs[name],
						SortText:      sortTierPackage + name,
					})
				}
			}
		}
		if len(items) == 0 && recType != nil && !opaqueElsewhere(model, recType.Name) {
			order := recType.Order
			if len(order) != len(recType.Fields) {
				for k := range recType.Fields {
					order = append(order, k)
				}
				sort.Strings(order)
			}
			for _, name := range order {
				items = append(items, completionItem{
					Label:         name,
					Kind:          completionField,
					Detail:        formatCheckedType(model.TypeChecker, recType.Fields[name]),
					Documentation: fieldDocs[name],
					SortText:      sortTierPackage + name,
				})
			}
		}
	}
	if len(items) == 0 && typeName != "" {
		// Fall back to the struct's AST declaration (handles uncompiled or newly added structs).
		for _, src := range declSources {
			if src.Program == nil {
				continue
			}
			for _, stmt := range src.Program.Statements {
				if adt, ok := stmt.(*ast.ADTType); ok && adt.Name != nil && adt.Name.Value == typeName {
					if rec := recordOf(adt); rec != nil {
						for _, field := range rec.FieldOrder {
							detail := ""
							if field.Value != nil {
								detail = field.Value.String()
							}
							items = append(items, completionItem{
								Label:         field.Name,
								Kind:          completionField,
								Detail:        detail,
								Documentation: docCommentBefore(src.Text, field.Token.Line),
								SortText:      sortTierPackage + field.Name,
							})
						}
					}
				}
			}
		}
	}

	// Methods declared on the type in its declaring package.
	if typeName != "" {
		for _, src := range declSources {
			if src.Program == nil {
				continue
			}
			for _, stmt := range src.Program.Statements {
				fn, ok := stmt.(*ast.FunctionStatement)
				if !ok || fn.Name == nil || fn.Receiver == nil || fn.Receiver.Type == nil {
					continue
				}
				if pkgPath != "" && !fn.Exported {
					continue
				}
				if fn.Receiver.Type.String() == typeName {
					items = append(items, completionItem{
						Label:         fn.Name.Value,
						Kind:          completionMethod,
						Detail:        signatureOf(fn),
						Documentation: docCommentBefore(src.Text, fn.Name.Token.Line),
						SortText:      sortTierPackage + fn.Name.Value,
					})
				}
			}
		}
	}
	return items
}

// packageMembers lists the exported members of the package at importPath.
// For local workspace packages it reads the live source files (so newly added
// or removed `pub` declarations appear immediately even before recompiling) and
// enriches types from the last checked model when available. For standard
// library packages it consults the checked model and embedded stdlib sources
// directly (so `strs.` works immediately after `strs := import("strings")`).
func (s *Server) packageMembers(fromDir string, model *compiler.SemanticModel, importPath string) []completionItem {
	sources, isStdlib := s.resolveImportSources(fromDir, importPath)

	// Collect doc comments and live AST exports from resolved sources.
	var liveItems []completionItem
	docsByName := map[string]string{}
	for _, src := range sources {
		if src.Program == nil {
			continue
		}
		for _, stmt := range src.Program.Statements {
			item, ok := exportedCompletionItem(stmt, src.Text, model, importPath)
			if !ok {
				continue
			}
			if item.Documentation != "" {
				docsByName[item.Label] = item.Documentation
			}
			liveItems = append(liveItems, item)
		}
	}

	// For workspace packages on disk, live source files are authoritative
	// (so removed `pub` members never linger from a stale checked model).
	if !isStdlib && len(sources) > 0 {
		return liveItems
	}

	// For stdlib (or model-only packages), use checked exports when present,
	// falling back to live parsed stdlib AST when newly imported.
	if model != nil && model.Tree != nil && model.Tree.Modules != nil {
		if exports, hasExports := model.Tree.Modules.Exports[importPath]; hasExports && len(exports) > 0 {
			var items []completionItem
			for name, member := range exports {
				if !member.Exported {
					continue
				}
				item := completionItem{
					Label:         name,
					Documentation: docsByName[name],
					SortText:      sortTierImport + name,
				}
				switch member.Kind {
				case modules.KindType:
					item.Kind = completionStruct
				case modules.KindInterface:
					item.Kind = completionInterface
				default:
					item.Kind = completionVariable
					if model.TypeChecker != nil {
						if scheme, ok := model.TypeChecker.Env().Get(modules.Mangle(importPath, name)); ok && scheme != nil && scheme.Type != nil {
							if _, isFunction := scheme.Type.(*typechecker.FunctionType); isFunction {
								item.Kind = completionFunction
							}
							item.Detail = formatCheckedType(model.TypeChecker, scheme.Type)
						}
					}
				}
				items = append(items, item)
			}
			return items
		}
	}

	return liveItems
}

// exportedCompletionItem builds a completionItem for a `pub` top-level
// declaration from source AST, enriching with checked types when available.
func exportedCompletionItem(stmt ast.Statement, text string, model *compiler.SemanticModel, importPath string) (completionItem, bool) {
	enrichFromModel := func(name string, item *completionItem) {
		if model == nil || model.TypeChecker == nil || importPath == "" {
			return
		}
		if scheme, ok := model.TypeChecker.Env().Get(modules.Mangle(importPath, name)); ok && scheme != nil && scheme.Type != nil {
			if _, isFn := scheme.Type.(*typechecker.FunctionType); isFn {
				item.Kind = completionFunction
			}
			item.Detail = formatCheckedType(model.TypeChecker, scheme.Type)
		}
	}

	switch d := stmt.(type) {
	case *ast.FunctionStatement:
		if !d.Exported || d.Name == nil || d.Receiver != nil {
			return completionItem{}, false
		}
		item := completionItem{
			Label:         d.Name.Value,
			Kind:          completionFunction,
			Detail:        signatureOf(d),
			Documentation: docCommentBefore(text, d.Name.Token.Line),
			SortText:      sortTierImport + d.Name.Value,
		}
		enrichFromModel(d.Name.Value, &item)
		return item, true
	case *ast.VariableDeclaration:
		if !d.Exported || d.Name == nil {
			return completionItem{}, false
		}
		item := completionItem{
			Label:         d.Name.Value,
			Kind:          completionVariable,
			Detail:        typeText(d.Type),
			Documentation: docCommentBefore(text, d.Name.Token.Line),
			SortText:      sortTierImport + d.Name.Value,
		}
		enrichFromModel(d.Name.Value, &item)
		return item, true
	case *ast.ADTType:
		if !d.Exported || d.Name == nil {
			return completionItem{}, false
		}
		return completionItem{
			Label:         d.Name.Value,
			Kind:          completionStruct,
			Documentation: docCommentBefore(text, d.Name.Token.Line),
			SortText:      sortTierImport + d.Name.Value,
		}, true
	case *ast.InterfaceType:
		if !d.Exported || d.Name == nil {
			return completionItem{}, false
		}
		return completionItem{
			Label:         d.Name.Value,
			Kind:          completionInterface,
			Documentation: docCommentBefore(text, d.Name.Token.Line),
			SortText:      sortTierImport + d.Name.Value,
		}, true
	case *ast.ProtocolDeclaration:
		if !d.Exported || d.Name == nil {
			return completionItem{}, false
		}
		return completionItem{
			Label:         d.Name.Value,
			Kind:          completionInterface,
			Detail:        "protocol",
			Documentation: docCommentBefore(text, d.Name.Token.Line),
			SortText:      sortTierImport + d.Name.Value,
		}, true
	case *ast.TagDeclaration:
		if !d.Exported || d.Name == nil {
			return completionItem{}, false
		}
		return completionItem{
			Label:         d.Name.Value,
			Kind:          completionStruct,
			Detail:        "tag",
			Documentation: docCommentBefore(text, d.Name.Token.Line),
			SortText:      sortTierImport + d.Name.Value,
		}, true
	}
	return completionItem{}, false
}

// opaqueElsewhere reports a type another package exports opaquely: its
// fields are that package's own (docs/spec/83-modules.md section 6.2).
func opaqueElsewhere(model *compiler.SemanticModel, typeName string) bool {
	if model == nil || model.Tree == nil || model.Tree.Modules == nil || typeName == "" {
		return false
	}
	_, opaque := model.Tree.Modules.OpaqueTypes[typeName]
	return opaque
}

// declaredTypeName is the type name of a parameter, local or top-level
// binding called name, as declared or as the checked model inferred it.
func declaredTypeName(program *ast.Program, model *compiler.SemanticModel, name string, position lsp.Position) string {
	if fn := enclosingFunction(program, position.Line+1); fn != nil {
		for _, parameter := range fn.Parameters {
			if parameter != nil && parameter.Name != nil && parameter.Name.Value == name && parameter.Type != nil {
				return parameter.Type.String()
			}
		}
		if fn.Receiver != nil && fn.Receiver.Name != nil && fn.Receiver.Name.Value == name && fn.Receiver.Type != nil {
			return fn.Receiver.Type.String()
		}
		found := ""
		walkAllDeclarations(fn.Body, func(decl *ast.VariableDeclaration) {
			if found == "" && decl != nil && decl.Name != nil && decl.Name.Value == name && decl.Type != nil {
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
		walkAllDeclarations(fn.Body, func(decl *ast.VariableDeclaration) {
			if found != "" || decl == nil || decl.Name == nil || decl.Name.Value != name {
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
	if adt == nil || len(adt.Variants) != 1 || adt.Variants[0] == nil {
		return nil
	}
	record, _ := adt.Variants[0].Literal.(*ast.RecordLiteral)
	return record
}

// variantCompletions are the variants of the sum types the package declares
// and the exported, transparent sum types of the packages it imports.
func (s *Server) variantCompletions(path, text string, program *ast.Program, model *compiler.SemanticModel) []completionItem {
	var items []completionItem
	add := func(adt *ast.ADTType, owner, srcText, tier string) {
		if adt.Name == nil || recordOf(adt) != nil {
			return
		}
		if len(adt.Variants) == 1 && adt.Variants[0] != nil && adt.Variants[0].Name != nil && adt.Variants[0].Name.Value == adt.Name.Value {
			return // an alias: no variants to name
		}
		doc := ""
		if srcText != "" {
			doc = docCommentBefore(srcText, adt.Name.Token.Line)
		}
		for _, variant := range adt.Variants {
			if variant != nil && variant.Name != nil {
				detail := owner
				if variant.Payload != nil {
					detail = owner + "(" + variant.Payload.String() + ")"
				}
				items = append(items, completionItem{
					Label:         variant.Name.Value,
					Kind:          completionEnumMember,
					Detail:        detail,
					Documentation: doc,
					SortText:      tier + variant.Name.Value,
				})
			}
		}
	}
	for _, src := range s.packageSourceFiles(path, text, program) {
		if src.Program == nil {
			continue
		}
		for _, stmt := range src.Program.Statements {
			if adt, ok := stmt.(*ast.ADTType); ok {
				add(adt, nameOf(adt.Name), src.Text, sortTierPackage)
			}
		}
	}
	// Live imported workspace/stdlib sum types.
	dir := filepath.Dir(path)
	seenImported := map[string]bool{}
	for _, importPath := range importsWithFallback(program, text) {
		if seenImported[importPath] {
			continue
		}
		seenImported[importPath] = true
		sources, _ := s.resolveImportSources(dir, importPath)
		for _, src := range sources {
			if src.Program == nil {
				continue
			}
			for _, stmt := range src.Program.Statements {
				if adt, ok := stmt.(*ast.ADTType); ok && adt.Exported && !adt.Opaque {
					add(adt, importPath+"."+nameOf(adt.Name), src.Text, sortTierImport)
				}
			}
		}
	}
	// Also include transparent sum types from the checked model (e.g. prelude Option/Result).
	if model != nil && model.Tree != nil && model.Tree.Root != nil {
		for _, stmt := range model.Tree.Root.Statements {
			adt, ok := stmt.(*ast.ADTType)
			if !ok || adt.Name == nil {
				continue
			}
			if pkgPath, name, mangled := modules.Demangle(adt.Name.Value); mangled && adt.Exported && !adt.Opaque {
				if !seenImported[pkgPath] {
					add(adt, pkgPath+"."+name, "", sortTierImport)
				}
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

// lexicalTopLevelDecls collects identifiers declared at column 1 of text
// (e.g. `foo: ...`, `pub foo: ...`, `foo := ...`) so declarations after a
// mid-edit parse error are not mistaken for removed declarations.
func lexicalTopLevelDecls(text string) map[string]bool {
	out := map[string]bool{}
	tokens := tokensOf(text)
	for i := 0; i < len(tokens); i++ {
		tok := tokens[i]
		if tok.Column != 1 {
			continue
		}
		nameIdx := i
		if tok.TokenKind == token.PUB {
			nameIdx = i + 1
			// Skip `pub(opaque)`
			if nameIdx < len(tokens) && tokens[nameIdx].TokenKind == token.LPAREN {
				for nameIdx < len(tokens) && tokens[nameIdx].TokenKind != token.RPAREN {
					nameIdx++
				}
				nameIdx++
			}
		}
		if nameIdx >= len(tokens) || tokens[nameIdx].TokenKind != token.IDENT {
			continue
		}
		after := nameIdx + 1
		// Skip optional `[T, ...]` type parameters.
		if after < len(tokens) && tokens[after].TokenKind == token.LBRACK {
			depth := 0
			for after < len(tokens) && tokens[after].Line == tokens[nameIdx].Line {
				if tokens[after].TokenKind == token.LBRACK {
					depth++
				} else if tokens[after].TokenKind == token.RBRACK {
					depth--
					if depth == 0 {
						after++
						break
					}
				}
				after++
			}
		}
		if after < len(tokens) && (tokens[after].TokenKind == token.COLON || tokens[after].TokenKind == token.COLON_ASSIGN) {
			out[tokens[nameIdx].Literal] = true
		}
	}
	return out
}

// scopeCompletions are the names visible at the position, ranked by SortText tier.
func (s *Server) scopeCompletions(path, text string, program *ast.Program, model *compiler.SemanticModel, position lsp.Position) []completionItem {
	var items []completionItem

	// Tier 0: Locals, parameters, receiver, and pattern bindings in enclosing function.
	if fn := enclosingFunction(program, position.Line+1); fn != nil {
		if fn.Receiver != nil && fn.Receiver.Name != nil {
			items = append(items, completionItem{
				Label:    fn.Receiver.Name.Value,
				Kind:     completionVariable,
				Detail:   typeText(fn.Receiver.Type),
				SortText: sortTierLocal + fn.Receiver.Name.Value,
			})
		}
		for _, parameter := range fn.Parameters {
			if parameter != nil && parameter.Name != nil {
				items = append(items, completionItem{
					Label:    parameter.Name.Value,
					Kind:     completionVariable,
					Detail:   typeText(parameter.Type),
					SortText: sortTierLocal + parameter.Name.Value,
				})
			}
		}
		walkAllDeclarations(fn.Body, func(decl *ast.VariableDeclaration) {
			if decl != nil && decl.Name != nil && decl.Name.Token.Line <= position.Line+1 {
				detail := typeText(decl.Type)
				if detail == "" {
					if checked := checkedLocalType(model, path, fn, decl.Name.Value, decl.Name.Token.Line); checked != nil {
						detail = formatCheckedType(model.TypeChecker, checked)
					}
				}
				items = append(items, completionItem{
					Label:         decl.Name.Value,
					Kind:          completionVariable,
					Detail:        detail,
					Documentation: docCommentBefore(text, decl.Name.Token.Line),
					SortText:      sortTierLocal + decl.Name.Value,
				})
			}
		})
		walkPatternBindings(fn.Body, func(ident *ast.Identifier, _ *ast.VariantPattern, _ *ast.MatchExpression) {
			if ident.Token.Line <= position.Line+1 {
				items = append(items, completionItem{
					Label:    ident.Value,
					Kind:     completionVariable,
					SortText: sortTierLocal + ident.Value,
				})
			}
		})
	}
	// Lexical locals recovered even when a mid-edit expression fails to parse.
	items = append(items, lexicalLocals(text, program, position)...)

	// Tier 1: Current package declarations (from live open/disk files).
	pkgSources := s.packageSourceFiles(path, text, program)
	liveRootDecls := map[string]bool{}
	for _, src := range pkgSources {
		for name := range lexicalTopLevelDecls(src.Text) {
			liveRootDecls[name] = true
		}
		if src.Program == nil {
			continue
		}
		for _, stmt := range src.Program.Statements {
			switch d := stmt.(type) {
			case *ast.FunctionStatement:
				if d.Name != nil && d.Receiver == nil {
					liveRootDecls[d.Name.Value] = true
					detail := signatureOf(d)
					if d.Theorem {
						detail = formatTheoremSignature(d)
					}
					items = append(items, completionItem{
						Label:         d.Name.Value,
						Kind:          completionFunction,
						Detail:        detail,
						Documentation: docCommentBefore(src.Text, d.Name.Token.Line),
						SortText:      sortTierPackage + d.Name.Value,
					})
				}
			case *ast.VariableDeclaration:
				if d.Name != nil {
					liveRootDecls[d.Name.Value] = true
					items = append(items, completionItem{
						Label:         d.Name.Value,
						Kind:          completionVariable,
						Detail:        typeText(d.Type),
						Documentation: docCommentBefore(src.Text, d.Name.Token.Line),
						SortText:      sortTierPackage + d.Name.Value,
					})
				}
			case *ast.ADTType:
				if d.Name != nil {
					liveRootDecls[d.Name.Value] = true
					items = append(items, completionItem{
						Label:         d.Name.Value,
						Kind:          completionStruct,
						Documentation: docCommentBefore(src.Text, d.Name.Token.Line),
						SortText:      sortTierPackage + d.Name.Value,
					})
				}
			case *ast.InterfaceType:
				if d.Name != nil {
					liveRootDecls[d.Name.Value] = true
					items = append(items, completionItem{
						Label:         d.Name.Value,
						Kind:          completionInterface,
						Documentation: docCommentBefore(src.Text, d.Name.Token.Line),
						SortText:      sortTierPackage + d.Name.Value,
					})
				}
			case *ast.ProtocolDeclaration:
				if d.Name != nil {
					liveRootDecls[d.Name.Value] = true
					items = append(items, completionItem{
						Label:         d.Name.Value,
						Kind:          completionInterface,
						Detail:        "protocol",
						Documentation: docCommentBefore(src.Text, d.Name.Token.Line),
						SortText:      sortTierPackage + d.Name.Value,
					})
				}
			case *ast.TagDeclaration:
				if d.Name != nil {
					liveRootDecls[d.Name.Value] = true
					items = append(items, completionItem{
						Label:         d.Name.Value,
						Kind:          completionStruct,
						Detail:        "tag",
						Documentation: docCommentBefore(src.Text, d.Name.Token.Line),
						SortText:      sortTierPackage + d.Name.Value,
					})
				}
			}
		}
	}

	// Tier 2: Import aliases.
	for name, importPath := range importsWithFallback(program, text) {
		items = append(items, completionItem{
			Label:    name,
			Kind:     completionModule,
			Detail:   importPath,
			SortText: sortTierImport + name,
		})
	}

	// Tier 3: Prelude / stdlib globals from the checked model, filtering out
	// any root-package declarations that have since been removed.
	if model != nil && model.TypeChecker != nil {
		staleRootDecls := map[string]bool{}
		if model.PublicRoot != nil {
			for _, decl := range declarations(model.PublicRoot) {
				staleRootDecls[decl.name] = true
			}
			for _, stmt := range model.PublicRoot.Statements {
				if p, ok := stmt.(*ast.ProtocolDeclaration); ok && p.Name != nil {
					staleRootDecls[p.Name.Value] = true
				}
			}
		}
		for _, name := range model.TypeChecker.Env().Names() {
			if name == "" || modules.Reserved(name) {
				continue
			}
			first, _ := utf8.DecodeRuneInString(name)
			if !isIdentStartRune(first) {
				continue
			}
			// Filter out declarations removed from the current package.
			if staleRootDecls[name] && !liveRootDecls[name] {
				continue
			}
			item := completionItem{
				Label:    name,
				Kind:     completionVariable,
				SortText: sortTierPrelude + name,
			}
			if scheme, ok := model.TypeChecker.Env().Get(name); ok && scheme != nil && scheme.Type != nil {
				if _, isFunction := scheme.Type.(*typechecker.FunctionType); isFunction {
					item.Kind = completionFunction
				}
				item.Detail = formatCheckedType(model.TypeChecker, scheme.Type)
			}
			items = append(items, item)
		}
	}

	// Tier 4: Builtin types and keywords.
	for _, name := range primitiveTypeNames {
		items = append(items, completionItem{
			Label:    name,
			Kind:     completionStruct,
			Detail:   "builtin type",
			SortText: sortTierBuiltin + name,
		})
	}
	for _, keyword := range token.Keywords() {
		items = append(items, completionItem{
			Label:    keyword,
			Kind:     completionKeyword,
			SortText: sortTierBuiltin + keyword,
		})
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
			items = append(items, completionItem{
				Label:    tok.Literal,
				Kind:     completionVariable,
				SortText: sortTierLocal + tok.Literal,
			})
		}
	}
	return items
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
			text, ok = readRegularSourceFile(other)
			if !ok {
				continue
			}
		}
		if parsed := parseProgram(text); parsed != nil {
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
